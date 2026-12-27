import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34800 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211615) (lf 7969885260326791331908) (lf 155653)) (node (lf 123708011454617) (lf 105557411708956) (lf 123708011454617) (lf 123708011454617)) (node (lf 1026937276964839618) (lf 9371954901322555981888) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 135805726957799) (lf 1130512371275055172) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1155211) (lf 94567328481308) (lf 1155211) (lf 1155211)) (node (lf 15637815461) (lf 8855247897879028072492) (lf 15637815461) (lf 15637815461)) (node (lf 1062970472097464460) (lf 9372026978707803340900) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203907735759) (lf 111059801817096) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403111059) (lf 1144019867797536832) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678124) (lf 7822284277342989189172) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14564253847) (lf 16845537300) (lf 14564253847) (lf 14564253847)) (node (lf 2023655) (lf 107762072190996) (lf 2023655) (lf 2023655))) (node (node (lf 720660063086346376) (lf 1008889885857628184) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 532533) (lf 1035927976967716918) (lf 532533) (lf 532533)) (node (lf 140202833862863) (lf 1130512369127571492) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162391) (lf 104464745218086) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335431) (lf 3391851) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 1080969471201902620) (lf 11476983971) (lf 11476983971)) (node (lf 729159) (lf 9371927886321861476428) (lf 729159) (lf 729159)) (node (lf 9076870067985174806694) (lf 1130525566756962392) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918828891447050372) (lf 94567328596012) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 783720904639398026) (lf 1035922479140782124) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714443) (lf 1130491476527284232) (lf 16040714443) (lf 16040714443)) (node (lf 132507192107241) (lf 8191327221019652587528) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516071190661) (lf 1026943867054456839) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174817457) (lf 9150539922645040398388) (lf 16174817457) (lf 16174817457)) (node (lf 5973385241) (lf 16845553686) (lf 5973385241) (lf 5973385241)) (node (lf 2007277) (lf 107762206408726) (lf 2007277) (lf 2007277))) (node (node (lf 86871821664394) (lf 954846691000483864) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115691372703) (lf 954875276826345530) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025179297) (lf 1130525563401519142) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195173) (lf 108863060230186) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 2483200005) (lf 2483200005)) (node (lf 12148121765) (lf 1117009263874179100) (lf 12148121765) (lf 12148121765)) (node (lf 12101532535097922191368) (lf 1117009263874359380) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 16175145189) (lf 81372987424776) (lf 16175145189) (lf 16175145189))) (node (node (lf 1433759) (lf 1035926877187244039) (lf 1433759) (lf 1433759)) (node (lf 97318390243469) (lf 8855419034664868462636) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 1130531058946473992) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 8560027917512914272268) (lf 2007267) (lf 2007267))) (node (node (lf 100615582834835) (lf 810731499300290584) (lf 100615582834835) (lf 100615582834835)) (node (lf 3557072917) (lf 981884780365168694) (lf 3557072917) (lf 3557072917)) (node (lf 52232909840411) (lf 1130496975293464602) (lf 52232909840411) (lf 52232909840411)) (node (lf 3187075) (lf 118757591285786) (lf 3187075) (lf 3187075))) (node (node (lf 6375612447) (lf 918828887084204060) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047604256) (lf 1026943867054456890) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1035953273856082082) (lf 1130507971886301232) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309873) (lf 118759067680816) (lf 3309873) (lf 3309873)))) (node (node (node (lf 581639) (lf 100064618266635) (lf 581639) (lf 581639)) (node (lf 10847144912193109417990) (lf 1144039658134208540) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 981896882577490058) (lf 9150612004428334268512) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1957999) (lf 8560009900915381501960) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 123154631229498) (lf 10805715085) (lf 10805715085)) (node (lf 4228243495) (lf 819754092120686644) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 1130512367516958732) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007253) (lf 7231979437793722482700) (lf 2007253) (lf 2007253))) (node (node (lf 48930482233365) (lf 9150359763266782461976) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015642742935) (lf 9150449851752004452406) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305045) (lf 16845635616) (lf 15101305045) (lf 15101305045)) (node (lf 3227913) (lf 7969759141945038684196) (lf 3227913) (lf 3227913))) (node (node (lf 14966841503) (lf 1026919677798285340) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 8265060184905422045248) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 16443441240) (lf 1892455) (lf 1892455)) (node (lf 3375433) (lf 118760544075846) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 155659) (lf 3440993) (lf 8781695121958818873412) (lf 155659)) (node (lf 1008911880453079192) (lf 123151745237020) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1026937276964839556) (lf 1035933474525855808) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 128108608413863) (lf 1103509465208782916) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155085) (lf 3892543499) (lf 1155085) (lf 1155085)) (node (lf 127555161342116) (lf 7084369473998944649260) (lf 127555161342116) (lf 127555161342116)) (node (lf 647243) (lf 9150666050922397696102) (lf 647243) (lf 647243)) (node (lf 1144046262788341966) (lf 130851011411976) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 7748434236364146507923) (lf 1080976070084001868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124835161333661712) (lf 8855301945472603127860) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16577519767) (lf 1103500665894404116) (lf 16577519767) (lf 16577519767)) (node (lf 1693419988264484952) (lf 127553281785876) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 972865490711134344) (lf 8412580072309605793816) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 434205) (lf 1144014369366818870) (lf 434205) (lf 434205)) (node (lf 14967070879) (lf 1103509463061299236) (lf 14967070879) (lf 14967070879)) (node (lf 3293463) (lf 118758396592166) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3244399) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 981896874993221660) (lf 15235113123) (lf 15235113123)) (node (lf 5973270537) (lf 8855464088253328293964) (lf 5973270537) (lf 5973270537)) (node (lf 7047274597) (lf 1130534363252768862) (lf 7047274597) (lf 7047274597))) (node (node (lf 81605370723245044590002182) (lf 94565113888775) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95668988559498) (lf 1144008871808286764) (lf 95668988559498) (lf 95668988559498)) (node (lf 1071978770998051014) (lf 1130496974085505032) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1085498367919587504) (lf 7010429357724455305228) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 810731505810817156) (lf 1080987064931844192) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466419) (lf 9150593965840568942644) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 1130512368188047382) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089087) (lf 122055857782806) (lf 2089087) (lf 2089087))) (node (node (lf 981871590588432522) (lf 9150566928849641881624) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200551833775) (lf 112157300195386) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709958095008) (lf 16845717546) (lf 123709958095008) (lf 123709958095008)) (node (lf 3260711) (lf 127554758180906) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3473785) (lf 11074084997) (lf 11074084997)) (node (lf 15369412773) (lf 1035947767908483100) (lf 15369412773) (lf 15369412773)) (node (lf 58829979639883) (lf 8855446081551400173658) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076604459) (lf 6272568599774962565128) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187857) (lf 864791188308672523) (lf 1187857) (lf 1187857)) (node (lf 1062946280693907620) (lf 9371954890327439704108) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14295916691) (lf 1130485979237498892) (lf 14295916691) (lf 14295916691)) (node (lf 2023651) (lf 93467883945996) (lf 2023651) (lf 2023651))) (node (node (lf 10671546515) (lf 954846689523630104) (lf 10671546515) (lf 10671546515)) (node (lf 134152566751380) (lf 100062672142390) (lf 134152566751380) (lf 134152566751380)) (node (lf 121510733373595) (lf 1130507970409906202) (lf 121510733373595) (lf 121510733373595)) (node (lf 3252619) (lf 91270202834976) (lf 3252619) (lf 3252619))) (node (node (lf 4228112407) (lf 1026915279751708700) (lf 4228112407) (lf 4228112407)) (node (lf 12953567392) (lf 1117018059967332410) (lf 12953567392) (lf 12953567392)) (node (lf 1603336999258325028) (lf 1130522265537675312) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424567) (lf 7305793455477668479024) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1630343) (lf 83572212318232) (lf 1630343) (lf 1630343)) (node (lf 12282355879) (lf 131948912394268) (lf 12282355879) (lf 12282355879)) (node (lf 5167996941) (lf 9371981940512506298464) (lf 5167996941) (lf 5167996941)) (node (lf 62129856929839) (lf 91268592222216) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11879587985) (lf 7114014727) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 864790088797077556) (lf 11879702695) (lf 11879702695)) (node (lf 121510330671253) (lf 1130525561656688652) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 82473304375316) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330573015638421454868) (lf 7822230218754297856024) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1107989974220161174) (lf 9371864823832450269238) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826911) (lf 1130514567882424352) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 104464611000356) (lf 3244301) (lf 3244301))) (node (node (lf 35736342732825) (lf 1116991671687872540) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 8412670166292385923136) (lf 1613893) (lf 1613893)) (node (lf 61029808365639) (lf 16443572328) (lf 61029808365639) (lf 61029808365639)) (node (lf 3195211) (lf 118760812511306) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 136347495383068) (lf 1335331) (lf 1335331)) (node (lf 127007486173379) (lf 1144019866924957760) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941383) (lf 1130525565549002822) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81000833945388945089052676) (lf 116557561364508) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127555161325704) (lf 9150404810258172526636) (lf 127555161325704) (lf 127555161325704)) (node (lf 5302214727) (lf 1144046255204073578) (lf 5302214727) (lf 5302214727)) (node (lf 9372026984762097385646) (lf 7453367386077380771848) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 46732801155093) (lf 1080980467862077524) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686383) (lf 8412634130898297126964) (lf 16174686383) (lf 16174686383)) (node (lf 1108004269683425430) (lf 1130534358286712852) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 136905708437736) (lf 84672461881366) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 50031738724379) (lf 7822338305145354944536) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956091) (lf 954868679756480570) (lf 69823350956091) (lf 69823350956091)) (node (lf 9371954918371161129118) (lf 1130500274633703462) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195163) (lf 7231979452087373643814) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348927599370608674) (lf 1080976068271767580) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 565257) (lf 9150566961834990714964) (lf 565257) (lf 565257)) (node (lf 66528037642341) (lf 6051162634893771505672) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433745) (lf 1144008872681259052) (lf 1433745) (lf 1433745)) (node (lf 26941055131661) (lf 9371810775139363586092) (lf 26941055131661) (lf 26941055131661)) (node (lf 925773) (lf 16845438984) (lf 925773) (lf 925773)) (node (lf 974947) (lf 6272586616372495335436) (lf 974947) (lf 974947))) (node (node (lf 954862087049461892) (lf 1080989263955099748) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12282405043) (lf 8855473082258443518004) (lf 12282405043) (lf 12282405043)) (node (lf 14564368537) (lf 1130525562327777302) (lf 14564368537) (lf 14564368537)) (node (lf 1720444884563509310) (lf 87971265249306) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 15944730714125) (lf 8855446045267516456984) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019871287656606) (lf 1080980466318344250) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 6913040483) (lf 1130514568553513002) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 7305793452179133595690) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 1035951066443415580) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385855918090) (lf 1035947768177016922) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630361895557480490) (lf 7305586267904576503816) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 139277) (lf 1008906381149601846) (lf 139277) (lf 139277)) (node (lf 1433647) (lf 9150611975841031946284) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 1130491476795719692) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 8560081960708442816524) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 83569997479960) (lf 1253401) (lf 1253401)) (node (lf 34638307680279) (lf 7527136373262611120182) (lf 34638307680279) (lf 34638307680279)) (node (lf 9224371956933029675210) (lf 1130525562596212762) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 118757993938976) (lf 3350935) (lf 3350935))) (node (node (lf 10805829783) (lf 1144008871808172060) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 1117019159478976570) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 1130534360165761072) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309887) (lf 111063425695806) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9731907717) (lf 1026904286984699928) (lf 9731907717) (lf 9731907717)) (node (lf 8486322024707295297670) (lf 810742494819418156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 9372026976508780085344) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076833871) (lf 6494019600652427411464) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1812111379) (lf 139647305891898) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 1008905279020417076) (lf 12819226795) (lf 12819226795)) (node (lf 9003002017000365523092) (lf 1130485979774369812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798647) (lf 7010483405318030360596) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307280507029) (lf 810731502924365848) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228341787) (lf 8265123229802647207990) (lf 4228341787) (lf 4228341787)) (node (lf 105785658228184424664121374) (lf 1130534359092019232) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162383) (lf 127554355527716) (lf 3162383) (lf 3162383))) (node (node (lf 87045020344130017658339344) (lf 918834384642424860) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 55531042086981) (lf 9371900858127027437632) (lf 55531042086981) (lf 55531042086981)) (node (lf 65427854647335) (lf 1130512370872401982) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342673) (lf 130856380121176) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 1008911876090232860) (lf 11208532131) (lf 11208532131)) (node (lf 581701) (lf 8265096220299510841420) (lf 581701) (lf 581701)) (node (lf 9076870068535266394278) (lf 1130522267282505802) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 774698310208405636) (lf 126450682527755) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 90067113590792198824411146) (lf 954857684640153644) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 1130480481410842632) (lf 7449731143) (lf 7449731143)) (node (lf 62129856913457) (lf 7969885227341442498568) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 83418980840614172431630340) (lf 1035947770391609434) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16174686381) (lf 8412670159695316156468) (lf 16174686381) (lf 16174686381)) (node (lf 6510288981) (lf 1130494776001740822) (lf 6510288981) (lf 6510288981)) (node (lf 2089211) (lf 7305631311597431685142) (lf 2089211) (lf 2089211))) (node (node (lf 85232590831888008332066826) (lf 9371864807339775852568) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96111964126363120197550110) (lf 105560230330426) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510288929) (lf 1130511269750145062) (lf 6510288929) (lf 6510288929)) (node (lf 3211553) (lf 8560262118987189125158) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483101701) (lf 3359091) (lf 2483101701) (lf 2483101701)) (node (lf 12148056227) (lf 1026937269984591900) (lf 12148056227) (lf 12148056227)) (node (lf 860249) (lf 9371954912317672259668) (lf 860249) (lf 860249)) (node (lf 132506789404901) (lf 7231754255613330292744) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1695883) (lf 918833289358835764) (lf 1695883) (lf 1695883)) (node (lf 26941055082509) (lf 8855392013067104190508) (lf 26941055082509) (lf 26941055082509)) (node (lf 794641) (lf 1130512367248523272) (lf 794641) (lf 794641)) (node (lf 811059) (lf 87970325725196) (lf 811059) (lf 811059))) (node (node (lf 10256524826167014998022) (lf 131948912394247) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12282388627) (lf 9150666023434607001652) (lf 12282388627) (lf 12282388627)) (node (lf 123709622493337) (lf 1103469879971020826) (lf 123709622493337) (lf 123709622493337)) (node (lf 1148555360443678942) (lf 93468823470106) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1302559) (lf 810742494416699420) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1035947767908483130) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 1130531061228175402) (lf 15369789635) (lf 15369789635)) (node (lf 3178801) (lf 104465416306736) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 1144037459110920220) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416439491) (lf 1080983764853407834) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906676941) (lf 84671522357256) (lf 15906676941) (lf 15906676941))) (node (node (lf 3288604689) (lf 105557411708939) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 1116987273641803820) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522401300) (lf 1130500272888872972) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1728691) (lf 111060070252556) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768329) (lf 6641602569237720039448) (lf 18143619768329) (lf 18143619768329)) (node (lf 93696104730988573316399126) (lf 8412580088802280210486) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956382669815962) (lf 1130494776672829472) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3547567) (lf 8560172043696106668064) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 918833285130780700) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 139646433312826) (lf 14161584323) (lf 14161584323)) (node (lf 9003074085041039229092) (lf 16443293766) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211591) (lf 111063828348996) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106507) (lf 1080947482513244184) (lf 106507) (lf 106507)) (node (lf 11879637129) (lf 8264952087519248678956) (lf 11879637129) (lf 11879637129)) (node (lf 130305886822541) (lf 1080989262411546724) (lf 130305886822541) (lf 130305886822541)) (node (lf 110621361578709332299202606) (lf 7969786148149640167432) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10134659219) (lf 1026926277485690944) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 1080962874132086836) (lf 16040583343) (lf 16040583343)) (node (lf 14967054535) (lf 1130494775867523092) (lf 14967054535) (lf 14967054535)) (node (lf 16712130743) (lf 91269397528596) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520954912905) (lf 819738698957897752) (lf 88520954912905) (lf 88520954912905)) (node (lf 532539) (lf 9371954895824997842998) (lf 532539) (lf 532539)) (node (lf 140202833862875) (lf 16443015204) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293455) (lf 7969885242734605287460) (lf 3293455) (lf 3293455))) (node (node (lf 123705863954585) (lf 1035927976698888220) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377247941) (lf 9371927879724791709760) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214755541699262988326) (lf 1130531062570352702) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473749) (lf 7305793463174249873470) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 8560181070686570725444) (lf 286725)) (node (lf 123708011454609) (lf 112155286781980) (lf 123708011454609) (lf 123708011454609)) (node (lf 954875284410613892) (lf 8486529200181396406336) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777095) (lf 1103492972534120516) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1269899) (lf 98959536390155) (lf 1269899) (lf 1269899)) (node (lf 15637717129) (lf 9150395803058917769260) (lf 15637717129) (lf 15637717129)) (node (lf 8707854107422429315212) (lf 1080990361923174502) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735727) (lf 118756383326216) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013723795) (lf 981896878281670732) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 8265006135112823734324) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16577667223) (lf 1130507970007253012) (lf 16577667223) (lf 16577667223)) (node (lf 16577781943) (lf 108861583835156) (lf 16577781943) (lf 16577781943))) (node (node (lf 7969714099905612644488) (lf 1143997876692008984) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 532525) (lf 8855473083357955145782) (lf 532525) (lf 532525)) (node (lf 140202833862815) (lf 1130514568150859812) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211543) (lf 107763280150566) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597575) (lf 3441003) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 1116998268757737500) (lf 12013854883) (lf 12013854883)) (node (lf 860231) (lf 8412724216084984234060) (lf 860231) (lf 860231)) (node (lf 1908841) (lf 1130531064315183192) (lf 1908841) (lf 1908841))) (node (node (lf 253969) (lf 981879286095626284) (lf 253969) (lf 253969)) (node (lf 783720904639398026) (lf 94565114003500) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 1103472077786349576) (lf 14966972615) (lf 14966972615)) (node (lf 132507192107185) (lf 8560262102494514708488) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117108257235077) (lf 1026943869403299936) (lf 117108257235077) (lf 117108257235077)) (node (lf 16174686353) (lf 9371900851529957670964) (lf 16174686353) (lf 16174686353)) (node (lf 66526426865689) (lf 1130507970141470742) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007261) (lf 108861718052886) (lf 2007261) (lf 2007261))) (node (node (lf 981871590588432522) (lf 8855392002071987912728) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200686117047) (lf 981896874993221690) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709890961569) (lf 1130531060959739942) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162407) (lf 111062083518506) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 1144030862041055260) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 9150666041026793046100) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 7969660047360073564168) (lf 16712016101) (lf 16712016101))) (node (node (lf 1695903) (lf 1116991672963498036) (lf 1695903) (lf 1695903)) (node (lf 130304007577741) (lf 8486511174787770613804) (lf 130304007577741) (lf 130304007577741)) (node (lf 1745107) (lf 1103512759717183496) (lf 1745107) (lf 1745107)) (node (lf 2007251) (lf 91268860657676) (lf 2007251) (lf 2007251))) (node (node (lf 100615985504407) (lf 819738698689249304) (lf 100615985504407) (lf 100615985504407)) (node (lf 1387137825643986964) (lf 1008906378532044854) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 50033349713947) (lf 1130500273828397082) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195139) (lf 127553684439066) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 954857684640038940) (lf 2080595991) (lf 2080595991)) (node (lf 106115691323553) (lf 123152416636986) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 1130512369932877872) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 122057602613296) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122439) (lf 112159246352395) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 126450951569436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982089117834) (lf 1035951066711900256) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856929895) (lf 6272631650169745866760) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456909) (lf 125353654517818) (lf 11879456909) (lf 11879456909)) (node (lf 7449468967) (lf 7084369478396991160372) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237829) (lf 1130514566540247052) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007221) (lf 8560172032700990390284) (lf 2007221) (lf 2007221))) (node (node (lf 48929945329673) (lf 810731499703140376) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802505322663) (lf 8043699250522946633782) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305037) (lf 1130507970812559392) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 8560054952304818077732) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140627843104918) (lf 1035926877187244060) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161633475) (lf 8412634137495366893632) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 16846094424) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408201) (lf 122059079008326) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 286731) (lf 3490145) (lf 8191327255104513048646) (lf 286731)) (node (lf 1008911880453079184) (lf 125351036928028) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1630279) (lf 8855473088855513284672) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 1130534361507938372) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 24740152582149) (lf 9328607260) (lf 24740152582149) (lf 24740152582149)) (node (lf 1044931881714614408) (lf 8264961094718503436332) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 647239) (lf 9372026979807314968678) (lf 647239) (lf 647239)) (node (lf 1144046262788341934) (lf 7231979435594699227144) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1220629) (lf 1117004867103031372) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 9150449850652492824628) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568621060294) (lf 1130525562193559572) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 206716307161192) (lf 130851816718356) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 972865490711117960) (lf 864774698452910104) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 368669) (lf 9372026953419035902006) (lf 368669) (lf 368669)) (node (lf 140202699612367) (lf 1130531060825522212) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326231) (lf 122056931524646) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 1008918473160097820) (lf 1351717) (lf 1351717)) (node (lf 7047012361) (lf 9150611993433217990732) (lf 7047012361) (lf 7047012361)) (node (lf 66528037642343) (lf 1103512766159634536) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187979) (lf 94567328989228) (lf 1187979) (lf 1187979)) (node (lf 1417261) (lf 8412580083304722071596) (lf 1417261) (lf 1417261)) (node (lf 794703) (lf 1103478674856214536) (lf 794703) (lf 794703)) (node (lf 132507124990128) (lf 7231790286609372577804) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 954846693886673028) (lf 1117015860944044039) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3691421747) (lf 8486529193584326639668) (lf 3691421747) (lf 3691421747)) (node (lf 8120901657) (lf 1130514567211335702) (lf 8120901657) (lf 8120901657)) (node (lf 69826438225983) (lf 8191210135125922136086) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888236565) (lf 9371927857734559154200) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551833759) (lf 1117004865827602490) (lf 140200551833759) (lf 140200551833759)) (node (lf 123709958062240) (lf 1130507971483648042) (lf 123709958062240) (lf 123709958062240)) (node (lf 3309863) (lf 130853293113386) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (node (lf 15369281669) (lf 119853881704476) (lf 15369281669) (lf 15369281669)) (node (lf 58829979607107) (lf 9150593986731289870426) (lf 58829979607107) (lf 58829979607107)) (node (lf 58830516477995) (lf 6493929528659879837704) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1140957193) (lf 864791193341919286) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693907596) (lf 8486529189186280128556) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1794259) (lf 1103466580496564236) (lf 1794259) (lf 1794259)) (node (lf 2023635) (lf 7969759128750899150860) (lf 2023635) (lf 2023635))) (node (node (lf 12282159251) (lf 1008889885857382424) (lf 12282159251) (lf 12282159251)) (node (lf 1098977826827436180) (lf 1080963973643714614) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610245066955) (lf 1130511268944838682) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 96767761055776) (lf 3260675) (lf 3260675))) (node (node (lf 6375596055) (lf 94565113888796) (lf 6375596055) (lf 6375596055)) (node (lf 106115624206496) (lf 1144039658134208570) (lf 106115624206496) (lf 106115624206496)) (node (lf 1603338648727093284) (lf 1130525564072607792) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3522871) (lf 7969876242132420296752) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 918817895927611416) (lf 1122313) (lf 1122313)) (node (lf 15503581351) (lf 136347495776284) (lf 15503581351) (lf 15503581351)) (node (lf 5167947789) (lf 1080987063388291168) (lf 5167947789) (lf 5167947789)) (node (lf 69826572574823) (lf 7231871349203642138632) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 792721505079361672) (lf 9329000506) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12819243183) (lf 918833285130829876) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406084) (lf 1103509461450686476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 84672327663636) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573015638421438472) (lf 8264952076524132401176) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1107986125593821334) (lf 8265096208204882935862) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825498701915) (lf 1130525562998865952) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260685) (lf 108862657576996) (lf 3260685) (lf 3260685))) (node (node (lf 53328528777241) (lf 1144013269854748700) (lf 53328528777241) (lf 53328528777241)) (node (lf 5704884293) (lf 8486457142587358347328) (lf 5704884293) (lf 5704884293)) (node (lf 61029808365607) (lf 16846225512) (lf 61029808365607) (lf 61029808365607)) (node (lf 3244363) (lf 122059347443786) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424613) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 139646432919580) (lf 2617548835) (lf 2617548835)) (node (lf 15503777987) (lf 9150666030031676768320) (lf 15503777987) (lf 15503777987)) (node (lf 131407143297191) (lf 1103509465343000646) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 119856096296988) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 9371765739143089799212) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1144050653250650218) (lf 6375989323) (lf 6375989323)) (node (lf 1144045712428351662) (lf 7969876220142187741192) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 46732801187861) (lf 1008926172358901850) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607919) (lf 8855355988668131672116) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568620961942) (lf 1130488178931875862) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 136905708437720) (lf 7010456384819777716246) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 50031738740763) (lf 8265060162915189489688) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956087) (lf 981890277923356730) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 16443031590) (lf 1843297) (lf 1843297)) (node (lf 3244315) (lf 7969876236634862157862) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 1117004865827602460) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7047159877) (lf 8412724220483030745172) (lf 7047159877) (lf 7047159877)) (node (lf 7584161893) (lf 6272523563778688778248) (lf 7584161893) (lf 7584161893))) (node (node (lf 1695889) (lf 819754097556504628) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 8265060173910305767468) (lf 3020251173) (lf 3020251173)) (node (lf 7584096333) (lf 1130507969201946632) (lf 7584096333) (lf 7584096333)) (node (lf 974931) (lf 84671790792716) (lf 974931) (lf 974931))) (node (node (lf 954862087250813060) (lf 1080989264223535204) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12148170915) (lf 9150620987438333214772) (lf 12148170915) (lf 12148170915)) (node (lf 16711950553) (lf 1103509462121775126) (lf 16711950553) (lf 16711950553)) (node (lf 140204310388927) (lf 7010483408616565243930) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143888187405) (lf 9150593950447406153752) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019871287591070) (lf 1117009263874179130) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7181475939) (lf 1130522265135022122) (lf 7181475939) (lf 7181475939)) (node (lf 3244331) (lf 8560172049193664806954) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436549) (lf 123152416636956) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385788735498) (lf 8855473103149164445786) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177957) (lf 7453160220494521352200) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731785) (lf 100064887128118) (lf 2214731785) (lf 2214731785)) (node (lf 3288719403) (lf 1035922479409578028) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 1130493675819008012) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 104463000387596) (lf 2056371) (lf 2056371))) (node (node (lf 18143619768341) (lf 1080947480969052184) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307581975) (lf 7822284278442500816950) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675162) (lf 1130531060154433562) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3449251) (lf 122056528871456) (lf 3449251) (lf 3449251))) (node (node (lf 12819112095) (lf 819754091852234780) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 1144040757645852730) (lf 5033746499) (lf 5033746499)) (node (lf 130307766132933) (lf 16443228222) (lf 130307766132933) (lf 130307766132933)) (node (lf 3350935) (lf 118760007204926) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10268778629) (lf 1026904287253135384) (lf 10268778629) (lf 10268778629)) (node (lf 11879637157) (lf 7084360466799689891884) (lf 11879637157) (lf 11879637157)) (node (lf 121509793849485) (lf 9372063005305799114848) (lf 121509793849485) (lf 121509793849485)) (node (lf 61030076833839) (lf 7231889363602151653384) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1812127763) (lf 954868679756480519) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 1026919677798334516) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834291348) (lf 1130488178797658132) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114800375) (lf 7969714097152671875092) (lf 17114800375) (lf 17114800375))) (node (node (lf 88520954929289) (lf 8855247886883911794712) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959775259) (lf 8486484158687564480566) (lf 3959775259) (lf 3959775259)) (node (lf 12913288357932668928030) (lf 1130494776941264932) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211535) (lf 130852890460196) (lf 3211535) (lf 3211535))) (node (node (lf 87046200935750735069642768) (lf 954863182198259740) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747289283) (lf 8265123235300205346880) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798918) (lf 1130514569895690302) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375445) (lf 127558247841886) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 1026926274868150300) (lf 11476967587) (lf 11476967587)) (node (lf 5973270597) (lf 8855392030659290234956) (lf 5973270597) (lf 5973270597)) (node (lf 8781695141208057757862) (lf 1130525565817438282) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 918813498284261508) (lf 9329000476) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 90068884478223274941366282) (lf 981879282807029804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1130484879457419272) (lf 7449862223) (lf 7449862223)) (node (lf 7584210993) (lf 8560181037701221892104) (lf 7584210993) (lf 7584210993))) (node (node (lf 99516071190675) (lf 119856096428122) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607917) (lf 8486457135990288580660) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769429) (lf 1130496975025029142) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056411) (lf 91269531746326) (lf 2056411) (lf 2056411))) (node (node (lf 85232590957989897477251082) (lf 8265096191712208519192) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96114251527134608856825886) (lf 1080969471201902650) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1585320401457315872) (lf 1130512369261789222) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3244321) (lf 96768432144426) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3391859) (lf 1409392645) (lf 1409392645)) (node (lf 15369281699) (lf 1035944469373550620) (lf 15369281699) (lf 15369281699)) (node (lf 729097) (lf 8855464092651374805076) (lf 729097) (lf 729097)) (node (lf 15638257893) (lf 7453115184498247565320) (lf 15638257893) (lf 15638257893))) (node (node (lf 1302663) (lf 981883684142137396) (lf 1302663) (lf 1302663)) (node (lf 97318390292645) (lf 9150539918246993887276) (lf 97318390292645) (lf 97318390292645)) (node (lf 925713) (lf 1130514566271811592) (lf 925713) (lf 925713)) (node (lf 1666396739890462770) (lf 7010483400919983849484) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10256632912558071889926) (lf 1117024658043895920) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 819754100241744018) (lf 864791188308705334) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 136903762026649) (lf 1130491477735243802) (lf 136903762026649) (lf 136903762026649)) (node (lf 1148555360443678910) (lf 96767358402586) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 2214846491) (lf 819749693805658140) (lf 2214846491) (lf 2214846491)) (node (lf 4362592305) (lf 119853881704506) (lf 4362592305) (lf 4362592305)) (node (lf 15369789603) (lf 1130534359763107882) (lf 15369789603) (lf 15369789603)) (node (lf 3211569) (lf 107763951239216) (lf 3211569) (lf 3211569)))) (node (node (node (lf 73735) (lf 3441023) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 1035953265466703900) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8043708269824413548682) (lf 1117012562409242714) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906676909) (lf 7969687068957837836296) (lf 15906676909) (lf 15906676909))) (node (node (lf 270353) (lf 105562444922938) (lf 270353) (lf 270353)) (node (lf 3154468903) (lf 1144008871808679980) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 16442818572) (lf 119311307530437) (lf 119311307530437)) (node (lf 9224480056518695862450) (lf 118756651761676) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 48930482233367) (lf 7084324427007554584600) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015642841255) (lf 8486367065097252634678) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305051) (lf 1130496975696117792) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 8560262115688654241824) (lf 3383707) (lf 3383707))) (node (node (lf 14966579355) (lf 954862082686615580) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 1117024657037197370) (lf 15235326147) (lf 15235326147)) (node (lf 9003056068993060733092) (lf 16845946950) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3227975) (lf 118760409858116) (lf 3227975) (lf 3227975)))) (node (node (node (lf 221195) (lf 1116976279532273688) (lf 221195) (lf 221195)) (node (lf 15637815463) (lf 8412526040109193527340) (lf 15637815463) (lf 15637815463)) (node (lf 1062970472097464516) (lf 1117018059967381604) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735783) (lf 104462731952136) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403094675) (lf 105560230330375) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 1116991671687921716) (lf 1450033) (lf 1450033)) (node (lf 16577716441) (lf 1130496974890811412) (lf 16577716441) (lf 16577716441)) (node (lf 17114783975) (lf 93468420816916) (lf 17114783975) (lf 17114783975))) (node (node (lf 119307817394325) (lf 7084369463003828371480) (lf 119307817394325) (lf 119307817394325)) (node (lf 483381) (lf 8486529194683838267446) (lf 483381) (lf 483381)) (node (lf 15101321423) (lf 16845668388) (lf 15101321423) (lf 15101321423)) (node (lf 3326223) (lf 8781623046772594769956) (lf 3326223) (lf 3326223))) (node (node (lf 123708011454623) (lf 100062672109596) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747289221) (lf 8412724209487914467392) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777123) (lf 1103512763341062206) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490133) (lf 7969885257028256448574) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 8560199085085080240196) (lf 548869)) (node (lf 864779649745617040) (lf 116553870163996) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1026932878448541828) (lf 8855464081656258527296) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777063) (lf 1103500669115629636) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1400971) (lf 98965375057948) (lf 1400971) (lf 1400971)) (node (lf 15637815433) (lf 9371756731943835041836) (lf 15637815433) (lf 15637815433)) (node (lf 1062970472097415308) (lf 1117019159479009382) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203773452495) (lf 122054918258696) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12013756563) (lf 1008918476045942860) (lf 12013756563) (lf 12013756563)) (node (lf 91882494649641645491191824) (lf 8412580087702768582708) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14161600663) (lf 1130512368053829652) (lf 14161600663) (lf 14161600663)) (node (lf 2023607) (lf 118757188632596) (lf 2023607) (lf 2023607))) (node (node (lf 972865490711134356) (lf 7822284261949826400280) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 532509) (lf 9371981917422762115126) (lf 532509) (lf 532509)) (node (lf 14967070927) (lf 1103500666968145956) (lf 14967070927) (lf 14967070927)) (node (lf 3227927) (lf 108862791794726) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3457387) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 1144019866924613660) (lf 15235080355) (lf 15235080355)) (node (lf 581641) (lf 9150593979034708475980) (lf 581641) (lf 581641)) (node (lf 62129454243941) (lf 1130534362850115672) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 385055) (lf 1026915282369413164) (lf 385055) (lf 385055)) (node (lf 95669055742090) (lf 1080958476085575724) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040714439) (lf 1130493675550572552) (lf 16040714439) (lf 16040714439)) (node (lf 132507192074417) (lf 8560289124092278980616) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117110136316053) (lf 1035951068658057312) (lf 117110136316053) (lf 117110136316053)) (node (lf 132504104607889) (lf 8412697181293080428596) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120967257) (lf 1103489670912180246) (lf 8120967257) (lf 8120967257)) (node (lf 1941725) (lf 111060741341206) (lf 1941725) (lf 1941725))) (node (node (lf 119857371897994) (lf 9150539907251877609496) (lf 119857371897994) (lf 119857371897994)) (node (lf 140200686117039) (lf 1008918473160097850) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709958095064) (lf 1130534359494672422) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211559) (lf 118758665027626) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 1008926169741606940) (lf 15369347237) (lf 15369347237)) (node (lf 50032947060803) (lf 9372062998708729348180) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712081641) (lf 8559955857719852957704) (lf 16712081641) (lf 16712081641))) (node (node (lf 1695919) (lf 100059450884103) (lf 1695919) (lf 1695919)) (node (lf 130303739076749) (lf 8855446056262632734764) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 1130534357481406472) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 7231871351402665394188) (lf 2007219) (lf 2007219))) (node (node (lf 10671562903) (lf 83566776254488) (lf 10671562903) (lf 10671562903)) (node (lf 99517816152213) (lf 1026920777309962294) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224275482) (lf 16442933274) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3219847) (lf 8191210137324945391642) (lf 3219847) (lf 3219847))) (node (node (lf 4228112411) (lf 981879282806915100) (lf 4228112411) (lf 4228112411)) (node (lf 106115624206496) (lf 1144037459110920250) (lf 106115624206496) (lf 106115624206496)) (node (lf 1603338648727339076) (lf 1130514568956166192) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473717) (lf 127555160834096) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1237127) (lf 123154362793995) (lf 1237127) (lf 1237127)) (node (lf 12282290339) (lf 1080990361923141660) (lf 12282290339) (lf 12282290339)) (node (lf 1679437) (lf 8855473106447699329120) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 6493992579054663139336) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10805715081) (lf 126450682773515) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 8412535051706494795828) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237781) (lf 1103500665357533196) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023543) (lf 8560262104693537964044) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233353) (lf 7084360455804573614104) (lf 48930482233353) (lf 48930482233353)) (node (lf 855784546461073558) (lf 8486421108292781178934) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832804045) (lf 1130511269347491872) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 7969786163542802956324) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 98963160465436) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 8855355995265201438784) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 16443490398) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457353) (lf 127556637229126) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 8560262136579375169606) (lf 286739)) (node (lf 8265006124671624741008) (lf 7114014748) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12027736546106338197510) (lf 9371981922920320254016) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526567) (lf 1130514570432561222) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 42334217805837) (lf 105562444922908) (lf 42334217805837) (lf 42334217805837)) (node (lf 127554490237064) (lf 819749697295401004) (lf 127554490237064) (lf 127554490237064)) (node (lf 778319) (lf 9372063008604333998182) (lf 778319) (lf 778319)) (node (lf 1080995317645164718) (lf 7305766411889671651336) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 29139004497941) (lf 981901276328181844) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849709) (lf 9371810779537410097204) (lf 132503030849709) (lf 132503030849709)) (node (lf 999917878626533526) (lf 1103509461987557396) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 206716307161176) (lf 7453367392674450538516) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1269787) (lf 8855301930079440338968) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 9372062982216054931510) (lf 1564735) (lf 1564735)) (node (lf 17114587343) (lf 1130534359360454692) (lf 17114587343) (lf 17114587343)) (node (lf 3490073) (lf 127554489745446) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 1026932871938015260) (lf 55528894341157) (lf 55528894341157)) (node (lf 729157) (lf 9371981929517390020684) (lf 729157) (lf 729157)) (node (lf 7584161895) (lf 1130534363923857512) (lf 7584161895) (lf 7584161895))) (node (node (lf 1187975) (lf 1080958477897957420) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 864785693569187884) (lf 26941055131685) (lf 26941055131685)) (node (lf 925775) (lf 1130500272620437512) (lf 925775) (lf 925775)) (node (lf 132507124957360) (lf 7453151215494289850380) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 954862087250813074) (lf 1117015861950873696) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3959857203) (lf 8855464075059188760628) (lf 3959857203) (lf 3959857203)) (node (lf 15101272277) (lf 1103500666028621846) (lf 15101272277) (lf 15101272277)) (node (lf 1720444884563640414) (lf 7453367393773962166294) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143888236557) (lf 8412724187497681911832) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144030826654) (lf 1144026463994478650) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709823844512) (lf 1130511270018580522) (lf 123709823844512) (lf 123709823844512)) (node (lf 3326247) (lf 7231979454286396899370) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 1144034160575987740) (lf 99517413499013) (lf 99517413499013)) (node (lf 99739700883462732043010058) (lf 9371954915616207143002) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630363545429098570) (lf 82472499068936) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214731789) (lf 918834388870463542) (lf 2214731789) (lf 2214731789)) (node (lf 1062944631225090188) (lf 1026915280154820652) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728707) (lf 1130488178260787212) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 8560054939110678544396) (lf 2023603) (lf 2023603))) (node (node (lf 12282224791) (lf 1026904284635299864) (lf 12282224791) (lf 12282224791)) (node (lf 134152566636692) (lf 1116992771199549494) (lf 134152566636692) (lf 134152566636692)) (node (lf 122610245066907) (lf 1130512368456482842) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 104464342564896) (lf 3293443) (lf 3293443))) (node (node (lf 6375858207) (lf 1080958476085461020) (lf 6375858207) (lf 6375858207)) (node (lf 12953452704) (lf 126450951569466) (lf 12953452704) (lf 12953452704)) (node (lf 128108474425541) (lf 1103509463866605616) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244351) (lf 8560262124484747264048) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1677860873) (lf 981868290979348504) (lf 1677860873) (lf 1677860873)) (node (lf 15503646887) (lf 139646433312796) (lf 15503646887) (lf 15503646887)) (node (lf 121509793849541) (lf 1117015860944126048) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826572574799) (lf 7969741112153366380552) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1204243) (lf 131950724382778) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 954862082686664756) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406036) (lf 1130531059214909452) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800679) (lf 7010456383720266088468) (lf 8523800679) (lf 8523800679))) (node (node (lf 88520954929301) (lf 8412526029114077249560) (lf 88520954929301) (lf 88520954929301)) (node (lf 1107989974220062870) (lf 9150539923744552026166) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825364451407) (lf 1103509462792863776) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293453) (lf 111061680865316) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293661) (lf 100059450884124) (lf 53330676293661) (lf 53330676293661)) (node (lf 6778626117) (lf 8855392024062220468288) (lf 6778626117) (lf 6778626117)) (node (lf 65428391780391) (lf 16443621486) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342667) (lf 127556905664586) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1106053) (lf 3457381) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 918839882200645660) (lf 2885984291) (lf 2885984291)) (node (lf 15503843527) (lf 9372026958916594040896) (lf 15503843527) (lf 15503843527)) (node (lf 135805189808295) (lf 1130531063107223622) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552868493) (lf 123154362794012) (lf 112711552868493) (lf 112711552868493)) (node (lf 58827831877675) (lf 864785690750566444) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 9372063014101892137072) (lf 7449731147) (lf 7449731147)) (node (lf 1974385) (lf 8191237149027105013768) (lf 1974385) (lf 1974385))) (node (node (lf 83417800140907063963435012) (lf 1008926172627337306) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953460909) (lf 9371864822732938641460) (lf 12953460909) (lf 12953460909)) (node (lf 1108007568218308758) (lf 1130491477466808342) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1121531563521933528) (lf 8191048005539336503318) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 50031738707987) (lf 8855355973274968883224) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705591) (lf 1008911876090232890) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338137) (lf 16845684774) (lf 6510338137) (lf 6510338137)) (node (lf 3293467) (lf 8191237165519779430438) (lf 3293467) (lf 3293467)))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 10773348927598900822020) (lf 1144026463994478620) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5973254153) (lf 1008922871877861460) (lf 5973254153) (lf 5973254153)) (node (lf 8121032805) (lf 6493884492663606050824) (lf 8121032805) (lf 8121032805))) (node (node (lf 1302667) (lf 98959939239947) (lf 1302667) (lf 1302667)) (node (lf 24741897609229) (lf 9150503889449974857772) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583932433) (lf 1103489669972656136) (lf 7583932433) (lf 7583932433)) (node (lf 974899) (lf 7010456379322219577356) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 1117018061242564708) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 9371981916323250487348) (lf 12148170899) (lf 12148170899)) (node (lf 15101272217) (lf 1130531059885998102) (lf 15101272217) (lf 15101272217)) (node (lf 140204310257855) (lf 90170288537626) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214830101) (lf 9371954879332323426328) (lf 2214830101) (lf 2214830101)) (node (lf 9371810785588483047582) (lf 1144030862041055290) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7181492323) (lf 1130525563669954602) (lf 7181492323) (lf 7181492323)) (node (lf 3260715) (lf 7969885246033140170794) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 1080987063388209180) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410416455883) (lf 9150621008329054142554) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177933) (lf 8559964864919107715080) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288473609) (lf 1144014369366392843) (lf 3288473609) (lf 3288473609)) (node (lf 3288719399) (lf 8855473077860397006892) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522516036) (lf 1130494775330652172) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1859795) (lf 107761535320076) (lf 1859795) (lf 1859795))) (node (node (lf 13745439023113) (lf 1116976278524887064) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424633159703) (lf 8043645207327418089526) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029609626) (lf 1130534358689366042) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3482023) (lf 7969849211738563002400) (lf 3482023) (lf 3482023))) (node (node (lf 14966595743) (lf 98959939239964) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 131948912394298) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 16845881406) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440961) (lf 127556100358206) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10268844169) (lf 1035911486239457304) (lf 10268844169) (lf 10268844169)) (node (lf 11208532105) (lf 7527082324569524437036) (lf 11208532105) (lf 11208532105)) (node (lf 130305886871693) (lf 8855473108646722584676) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438324303) (lf 96766150443016) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3422773267) (lf 954868679756480523) (lf 3422773267) (lf 3422773267)) (node (lf 12819226791) (lf 1035926877187293236) (lf 12819226791) (lf 12819226791)) (node (lf 14967054547) (lf 1130491477332590612) (lf 14967054547) (lf 14967054547)) (node (lf 16712130791) (lf 6493992585651732906004) (lf 16712130791) (lf 16712130791))) (node (node (lf 119307817394327) (lf 9150395792063801491480) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638576050203) (lf 9371927874227233570870) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357382577569822) (lf 1130496975964553252) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244303) (lf 7231979450987862016036) (lf 3244303) (lf 3244303))) (node (node (lf 87046201075363972919787536) (lf 1008906378532012060) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840311491) (lf 8412697187890150195264) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 1130522266477199422) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391829) (lf 130856782774366) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 1035933474257109020) (lf 12013838499) (lf 12013838499)) (node (lf 7047012421) (lf 9150539935839179931724) (lf 7047012421) (lf 7047012421)) (node (lf 9076843046387410583718) (lf 1130531063375659082) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046280383705464964) (lf 136348770959388) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884532267570048622602) (lf 1008900880973905964) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 1130485978969063432) (lf 13893198023) (lf 13893198023)) (node (lf 7584161841) (lf 7969903241739952013320) (lf 7584161841) (lf 7584161841))) (node (node (lf 117108257235091) (lf 1144034161180262490) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030833297) (lf 954862084163272756) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287332377) (lf 1130500273559961622) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056429) (lf 7231871356900223533078) (lf 2056429) (lf 2056429))) (node (node (lf 85232590957989897410068490) (lf 8412670144302153367576) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251527134608588390430) (lf 1116998268757737530) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123710025212121) (lf 1130514568285077542) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277089) (lf 7969786166841337839658) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3506547) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 116555346771996) (lf 125905692565667) (lf 125905692565667)) (node (lf 860169) (lf 9150611997831264501844) (lf 860169) (lf 860169)) (node (lf 16175145191) (lf 7969624018563054534664) (lf 16175145191) (lf 16175145191))) (node (node (lf 1433735) (lf 1008905281637974068) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 8486484153190006341676) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716473472877428752) (lf 1130522262853320712) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 2023669) (lf 90169349013516) (lf 2023669) (lf 2023669))) (node (node (lf 10256632915856673923078) (lf 1117024658312331376) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1482805) (lf 918834384642457654) (lf 1482805) (lf 1482805)) (node (lf 1117015867454554264) (lf 1130493676758532122) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 1148555360443547838) (lf 104463939911706) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 2214846487) (lf 94561892663324) (lf 2214846487) (lf 2214846487)) (node (lf 4362592289) (lf 1080983764853276730) (lf 4362592289) (lf 4362592289)) (node (lf 15504007363) (lf 16443113520) (lf 15504007363) (lf 15504007363)) (node (lf 3244337) (lf 108863462883376) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 3473791) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 125351439925276) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 927853687049044106) (lf 1144034160576118874) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906480301) (lf 8559982879317617229832) (lf 15906480301) (lf 15906480301))) (node (node (lf 401425) (lf 112159514787898) (lf 401425) (lf 401425)) (node (lf 4228243499) (lf 9150666019036560490540) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 16845471756) (lf 119311307530389) (lf 119311307530389)) (node (lf 2040053) (lf 127552744914956) (lf 2040053) (lf 2040053))) (node (node (lf 48929945346057) (lf 7822194189957278826520) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841239) (lf 864791191127326774) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853205) (lf 1130500274231050272) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 91270471270436) (lf 3178761) (lf 3178761))) (node (node (lf 12819095703) (lf 981883680853491740) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 1144046255204073530) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 16443326538) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3260743) (lf 127556503011396) (lf 3260743) (lf 3260743)))) (node (node (node (lf 352267) (lf 1143997877296545816) (lf 352267) (lf 352267)) (node (lf 15637733513) (lf 8486313016404165951532) (lf 15637733513) (lf 15637733513)) (node (lf 990904631520952460) (lf 1144039658134257764) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192058063) (lf 107761266884616) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013707411) (lf 1116998270033264704) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446957) (lf 1144013269854797876) (lf 62126769446957) (lf 62126769446957)) (node (lf 14967054487) (lf 1130500273425743892) (lf 14967054487) (lf 14967054487)) (node (lf 2089207) (lf 96766955749396) (lf 2089207) (lf 2089207))) (node (node (lf 119307280490633) (lf 9371765728147973521432) (lf 119307280490633) (lf 119307280490633)) (node (lf 483373) (lf 9150611981338590085174) (lf 483373) (lf 483373)) (node (lf 17114603743) (lf 1130507971080994852) (lf 17114603743) (lf 17114603743)) (node (lf 3195157) (lf 93469628776486) (lf 3195157) (lf 3195157))) (node (node (lf 106113677861009) (lf 1080963973643681820) (lf 106113677861009) (lf 106113677861009)) (node (lf 125907840311429) (lf 8855446067257749012544) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608643271) (lf 1130534361105285182) (lf 128108608643271) (lf 128108608643271)) (node (lf 3440987) (lf 8191327250706466537534) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286727) (lf 3342687) (lf 8560262135479863541828) (lf 286727)) (node (lf 1008894837821472912) (lf 119852807700508) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1026937276495052932) (lf 9371972915721065496640) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805324288199) (lf 1130525565414785092) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1663115) (lf 100064886702108) (lf 1663115) (lf 1663115)) (node (lf 96768164659336) (lf 819749694074175532) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695823) (lf 1144040757645885542) (lf 1695823) (lf 1695823)) (node (lf 140203773452463) (lf 127552476479496) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161240211) (lf 1026932874555457612) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333678096) (lf 8486367063997741006900) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966907031) (lf 1130514567077117972) (lf 14966907031) (lf 14966907031)) (node (lf 2039929) (lf 122055723565076) (lf 2039929) (lf 2039929))) (node (node (lf 972861642219094152) (lf 8265006119719660945432) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 434221) (lf 1080963973644107830) (lf 434221) (lf 434221)) (node (lf 17114587355) (lf 1130525563267301412) (lf 17114587355) (lf 17114587355)) (node (lf 3277079) (lf 111061815083046) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3162479) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 954875276826345500) (lf 12013887651) (lf 12013887651)) (node (lf 7047159879) (lf 8486529206778466173004) (lf 7047159879) (lf 7047159879)) (node (lf 66527500755045) (lf 1130531064717836382) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647215) (lf 1035922481624170540) (lf 647215) (lf 647215)) (node (lf 94569476931722) (lf 1116987273641410604) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040845519) (lf 1130494775062216712) (lf 16040845519) (lf 16040845519)) (node (lf 132507124990184) (lf 81373255860236) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117110136283269) (lf 1080987063388209159) (lf 117110136283269) (lf 117110136283269)) (node (lf 8855301943827497320592) (lf 8412724202890844700724) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510288921) (lf 1130511268676403222) (lf 6510288921) (lf 6510288921)) (node (lf 137455329968348) (lf 118757322850326) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 119857170497674) (lf 9371900836136794882072) (lf 119857170497674) (lf 119857170497674)) (node (lf 140200686117023) (lf 1035940071326974010) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976714764448) (lf 1130500274902138922) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227943) (lf 122057199960106) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 12148056197) (lf 1026940568519524380) (lf 12148056197) (lf 12148056197)) (node (lf 58829979623499) (lf 1008926170412744794) (lf 58829979623499) (lf 58829979623499)) (node (lf 1117024664621465828) (lf 5682272789415183171592) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7600842271574581133446) (lf 100064886734902) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 792728653582860428) (lf 9150593961442522431532) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 1130484879725854732) (lf 14295916739) (lf 14295916739)) (node (lf 2056439) (lf 7453232280287582666764) (lf 2056439) (lf 2056439))) (node (node (lf 12282175639) (lf 864774695634042904) (lf 12282175639) (lf 12282175639)) (node (lf 134152566751396) (lf 1035927976698921014) (lf 134152566751396) (lf 134152566751396)) (node (lf 122610379350219) (lf 16845586458) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227907) (lf 8560172040397571784730) (lf 3227907) (lf 3227907))) (node (node (lf 6375596059) (lf 1008900880973791260) (lf 6375596059) (lf 6375596059)) (node (lf 12953567408) (lf 1080989262411497530) (lf 12953567408) (lf 12953567408)) (node (lf 1603338648727339044) (lf 1103500667773452336) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3359031) (lf 130853695766576) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 83572212072472) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 1144040757645852700) (lf 15503515811) (lf 15503515811)) (node (lf 5167996997) (lf 9150621011627589025888) (lf 5167996997) (lf 5167996997)) (node (lf 62129856929871) (lf 90169080578056) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879456905) (lf 126453166161978) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 9150404814656219037748) (lf 11879702699) (lf 11879702699)) (node (lf 119311307415701) (lf 1130522263121756172) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523817079) (lf 6124994653782087483412) (lf 8523817079) (lf 8523817079))) (node (node (lf 84628054144109948558278664) (lf 7527082313574408159256) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1107989974220161190) (lf 918834386655871030) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1008927827197329612) (lf 1130512368859136032) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3195149) (lf 8560081973902582349860) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293663) (lf 1080962874132037660) (lf 53330676293663) (lf 53330676293663)) (node (lf 8338874188302428700867) (lf 8265096213702441074752) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 16846143582) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162443) (lf 130855172161606) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548883) (lf 3375461) (lf 8560289168072744091736) (lf 548883)) (node (lf 1008911880453030032) (lf 131948912001052) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13893165251) (lf 1080969471202246720) (lf 13893165251) (lf 13893165251)) (node (lf 127008828350631) (lf 1130522267014070342) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 80999653353768227677749252) (lf 112159514787868) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127555161342088) (lf 8855256905078282829868) (lf 127555161342088) (lf 127555161342088)) (node (lf 909391) (lf 1117024657037197418) (lf 909391) (lf 909391)) (node (lf 1144046262788145326) (lf 7305793433487435923464) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 46731190542357) (lf 1008922873824018516) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460911) (lf 7822338320538517733428) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568621060246) (lf 1130531059751780372) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 206716307046488) (lf 6125012669280108625942) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 50029725442067) (lf 9371810764144247308312) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244535) (lf 918839882200645690) (lf 35738356244535) (lf 35738356244535)) (node (lf 17114587295) (lf 1130496976098770982) (lf 17114587295) (lf 17114587295)) (node (lf 3162395) (lf 130853024677926) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3375473) (lf 1597603) (lf 1597603)) (node (lf 10773132750418740527108) (lf 1035940071326973980) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 860229) (lf 9150666036628746534988) (lf 860229) (lf 860229)) (node (lf 8121032807) (lf 5534653800828964536328) (lf 8121032807) (lf 8121032807))) (node (node (lf 1302673) (lf 1116987274916986924) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 8855301941074556616748) (lf 3288703019) (lf 3288703019)) (node (lf 794701) (lf 16442785800) (lf 794701) (lf 794701)) (node (lf 132506990739632) (lf 82472767504396) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 7822230218758660702340) (lf 1144037459715145824) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959873587) (lf 9371972909123995729972) (lf 3959873587) (lf 3959873587)) (node (lf 16711885013) (lf 1130522263792844822) (lf 16711885013) (lf 16711885013)) (node (lf 1720444884563640382) (lf 7969885235038023893014) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214830107) (lf 8486511163792654336024) (lf 2214830107) (lf 2214830107)) (node (lf 1144019871287656622) (lf 1008922871206674490) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1859683) (lf 1130512369530224682) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 8781505956480817807402) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 1026943867054456860) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291179273090748661770) (lf 1026940568922259546) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098538) (lf 7231799291609604079624) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288473613) (lf 981884783653765174) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693858444) (lf 8855464070661142249516) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728659) (lf 1103469879031496716) (lf 1728659) (lf 1728659)) (node (lf 2056419) (lf 7969786150348663422988) (lf 2056419) (lf 2056419))) (node (node (lf 6715326495144419672198) (lf 1035911484024258584) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 1144014369366425654) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 1130514567479771162) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 108862389141536) (lf 3318163) (lf 3318163))) (node (node (lf 10805829787) (lf 1116987273641295900) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 1080990361923141690) (lf 1597507) (lf 1597507)) (node (lf 128108474425509) (lf 1130531061630828592) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277119) (lf 108864402407486) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9739988966106397196292) (lf 1008889888475185176) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875298467) (lf 1144046255204073500) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886871749) (lf 9150666047623862812768) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438324327) (lf 8191102041038283653128) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1543675923) (lf 136348770959418) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 981883680853540916) (lf 11745452199) (lf 11745452199)) (node (lf 9002984002601856041108) (lf 1130534357749841932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800631) (lf 87970862596116) (lf 8523800631) (lf 8523800631))) (node (node (lf 84122774184073) (lf 8486313005409049673752) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 9371900852629469298742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913153249393756454942) (lf 1130531060557086752) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326221) (lf 118758262374436) (lf 3326221) (lf 3326221))) (node (node (lf 53330676293657) (lf 864791188308672540) (lf 53330676293657) (lf 53330676293657)) (node (lf 6778691653) (lf 9150539929242110165056) (lf 6778691653) (lf 6778691653)) (node (lf 61029808136231) (lf 16846274670) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178833) (lf 127557845188696) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3506533) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 954868679756480540) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 9372062987713613070400) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394310) (lf 1130534361642156102) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112711552835717) (lf 123154631229468) (lf 112711552835717) (lf 112711552835717)) (node (lf 58827831861283) (lf 918828887084318764) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 1103458883646619656) (lf 6375989319) (lf 6375989319)) (node (lf 7584211049) (lf 8560172030501967134728) (lf 7584211049) (lf 7584211049))) (node (node (lf 83418980732527781374738436) (lf 1035947770123173978) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686289) (lf 8265096207105371308084) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 1130493676490096662) (lf 1777753) (lf 1777753)) (node (lf 136905574121688) (lf 87970996813846) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 85231410240267290920763402) (lf 9150503878454858579992) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216672799) (lf 1026926274868150330) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510338081) (lf 1130507971215212582) (lf 6510338081) (lf 6510338081)) (node (lf 3178785) (lf 7969885243834116915238) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 11611185315) (lf 1008922871206674460) (lf 11611185315) (lf 11611185315)) (node (lf 7046995977) (lf 9150593983432754987092) (lf 7046995977) (lf 7046995977)) (node (lf 8121098345) (lf 76974940848136) (lf 8121098345) (lf 8121098345))) (node (node (lf 1433739) (lf 98965375107124) (lf 1433739) (lf 1433739)) (node (lf 3288703013) (lf 8265096202707324796972) (lf 3288703013) (lf 3288703013)) (node (lf 925793) (lf 1103490769484300296) (lf 925793) (lf 925793)) (node (lf 811091) (lf 7453178237092054122508) (lf 811091) (lf 811091))) (node (node (lf 84022336846697872777953286) (lf 126450951569415) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 1116991671688314932) (lf 12282388643) (lf 12282388643)) (node (lf 16711884953) (lf 1130534358420930582) (lf 16711884953) (lf 16711884953)) (node (lf 140203773386943) (lf 91269800181786) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1946329101) (lf 9372062965723380514840) (lf 1946329101) (lf 1946329101)) (node (lf 1144019320927797406) (lf 1008926169741606970) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15504023779) (lf 1103509463463952426) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 8781541985277836836906) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 1117015860944044060) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 9371981937213971415130) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177901) (lf 8781325793804024987656) (lf 16175177901) (lf 16175177901))) (node (node (lf 139273) (lf 1144014370239397942) (lf 139273) (lf 139273)) (node (lf 4228259887) (lf 1080958476085968940) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522515988) (lf 1130496974353940492) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1859763) (lf 108861046964236) (lf 1859763) (lf 1859763))) (node (node (lf 48929945346069) (lf 1143997876691763224) (lf 48929945346069) (lf 48929945346069)) (node (lf 11437512784544503578646) (lf 8265006136212335362102) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224362949183415074970) (lf 1130493677161185312) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3514795) (lf 8191210140623480274976) (lf 3514795) (lf 3514795))) (node (node (lf 10671579287) (lf 864790088797028380) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 136347495776314) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 16443277380) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162439) (lf 108864805060676) (lf 3162439) (lf 3162439)))) (node (node (node (lf 684626317392527492) (lf 83572212711448) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15637733541) (lf 7822230229749414133804) (lf 15637733541) (lf 15637733541)) (node (lf 121509793800333) (lf 9150621013826612281444) (lf 121509793800333) (lf 121509793800333)) (node (lf 110620845065368920025317422) (lf 7231916385199915925512) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570256915) (lf 1008911878707740736) (lf 5570256915) (lf 5570256915)) (node (lf 16040452263) (lf 98963160514612) (lf 16040452263) (lf 16040452263)) (node (lf 14564352199) (lf 1130493676355878932) (lf 14564352199) (lf 14564352199)) (node (lf 2040055) (lf 90169885884436) (lf 2040055) (lf 2040055))) (node (node (lf 119307280507017) (lf 9371756720948718764056) (lf 119307280507017) (lf 119307280507017)) (node (lf 32439015923739) (lf 9150593966940080570422) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321435) (lf 1130500274499485732) (lf 15101321435) (lf 15101321435)) (node (lf 3260687) (lf 7305793448880598712356) (lf 3260687) (lf 3260687))) (node (node (lf 106113677910169) (lf 1026920777309929500) (lf 106113677910169) (lf 106113677910169)) (node (lf 125908377182403) (lf 8855419045659984740416) (lf 125908377182403) (lf 125908377182403)) (node (lf 108202919607636519910162470) (lf 1130525565012131902) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3424597) (lf 130857453863016) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 105560230330396) (lf 15235063971) (lf 15235063971)) (node (lf 4765294601) (lf 9150566957436944203852) (lf 4765294601) (lf 4765294601)) (node (lf 9076870068535266164902) (lf 1130534361910591562) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828891648401546) (lf 139647305891868) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 90068884532267569981440010) (lf 1026915279751823404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 1130488177992351752) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792662138928) (lf 8560199052099731406856) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 117110136283283) (lf 1144034161448697946) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460881) (lf 8855392017465150701620) (lf 12953460881) (lf 12953460881)) (node (lf 8120901717) (lf 16442900502) (lf 8120901717) (lf 8120901717)) (node (lf 2056413) (lf 104463671476246) (lf 2056413) (lf 2056413))) (node (node (lf 120407194820755) (lf 8486457120597125791768) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691372719) (lf 1144019866924613690) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025212065) (lf 1130522264866586662) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178789) (lf 8560081977201117233194) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436579) (lf 1080980466318344220) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047159817) (lf 9150621005030519259220) (lf 7047159817) (lf 7047159817)) (node (lf 16712016103) (lf 5534689829625983565832) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695879) (lf 1026919680415924276) (lf 1695879) (lf 1695879)) (node (lf 95119232770189) (lf 981879283881033772) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1130525561388253192) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 7969732107153134878732) (lf 2056437) (lf 2056437))) (node (node (lf 10256632915856606773254) (lf 774702701744455704) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557187621) (lf 954863182198292534) (lf 3557187621) (lf 3557187621)) (node (lf 1794139) (lf 1130494776270176282) (lf 1794139) (lf 1794139)) (node (lf 1148555359906676926) (lf 108861986488346) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 4228128799) (lf 864785690750451740) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 1144034160575987770) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 16845766704) (lf 15504007331) (lf 15504007331)) (node (lf 3260721) (lf 111062486171696) (lf 3260721) (lf 3260721)))) (node (node (node (lf 319495) (lf 83571943604235) (lf 319495) (lf 319495)) (node (lf 10847144912192639614982) (lf 1080989262411497500) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981897982156300426) (lf 9372026973210245202010) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1080994217999302828) (lf 87970057289736) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9731940489) (lf 119856096297018) (lf 9731940489) (lf 9731940489)) (node (lf 7449468971) (lf 9372026947921477763116) (lf 7449468971) (lf 7449468971)) (node (lf 121510330785941) (lf 1130507969470382092) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007269) (lf 130851279847436) (lf 2007269) (lf 2007269))) (node (node (lf 18143619751945) (lf 8264916047727113371672) (lf 18143619751945) (lf 18143619751945)) (node (lf 100617327796375) (lf 8855301946572114755638) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853197) (lf 16442982432) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 93469494558756) (lf 3211529) (lf 3211529))) (node (node (lf 14966579351) (lf 1008905279020367900) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 1144050653250650170) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041038983332) (lf 16845979722) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293511) (lf 111063962566726) (lf 3293511) (lf 3293511)))) (node (node (node (lf 614411) (lf 1143997877564981272) (lf 614411) (lf 614411)) (node (lf 11879620745) (lf 810742498040643628) (lf 11879620745) (lf 11879620745)) (node (lf 1062962225558880396) (lf 9150666049822886068324) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192058031) (lf 108860778528776) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161191059) (lf 1144019866924613643) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 7527136372163099492404) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16577667271) (lf 16442884116) (lf 16577667271) (lf 16577667271)) (node (lf 17114783927) (lf 104463537258516) (lf 17114783927) (lf 17114783927))) (node (node (lf 119307817394313) (lf 864774695634288664) (lf 119307817394313) (lf 119307817394313)) (node (lf 483357) (lf 9371972910223507357750) (lf 483357) (lf 483357)) (node (lf 15101321375) (lf 1130511269615927332) (lf 15101321375) (lf 15101321375)) (node (lf 3227925) (lf 96768163708966) (lf 3227925) (lf 3227925))) (node (node (lf 123705863905425) (lf 1144014369366392860) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377182341) (lf 9150593972437638709312) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608643239) (lf 1103490773510832196) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162463) (lf 8781695118660283990078) (lf 3162463) (lf 3162463)))))))
set_option maxRecDepth 524288 in
private def p34800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xedc1368dbf19ba0ac438e86ab0d361c6456a8adf15ad209e6f7913d014643fc86482f50e32209c0e983b3076e0d846df8cdd0772123c8a04adf8cde2b7a413c2f50e320f341d783b3069e0d840f081d91b7e0b7c03e8cdd0562033c6f38d210936017405487710e821ee41818699104e09f46f5514180fa0ac40678006a27f41d4708513d814643fc8648da8a2771e1409b513981da03cc8708d40a26f353483a8d4ea26b01bc0008136860b0c140545131811e0bfc894c767223321443dd40a3a2320bd4040910f1bde1c6405181b903c207740ec81d3079a0ebc1a782751a4244a46df5125a24a02a2894d12d104d1f063e080a8a24f20fc3c24c0b8e323054607866f181544963c2911b907e1dd2413ccb100ba0b6406a8d611a8e446c0ac80f30f831ddc82d813681470bd488891190102443c0338def0e320ecc1db80c707720d8487791250556028a182c779060a1d3e3a787c08147121c38e871b2262028c052912722520bfc3dc8741104e44cc251849f0d5644d40e18d2b0d3619245ea819318b144d66a78d4d0d36192433b82770bc6354a899d1331aa2072c68951338386071c69851319b7e44b424380dd000f0b6438d82ff21861ee4003805d00c21d0468d8d290f5e41d414d912f8c9234aa896c07b00fa3502892c219009e020438e86d30da21b3c35f809d22460d24084825520aa09dc1fa85d6a2330bd4040910f00ce37bc38c911907660edc1dc83612222031c87791251b5234846df8d4705be070c03d848700ba44ae06e90c2a253350c0e18d1ca24f35040e18d1aa24b36fc890d1211af5448e04090b6a2430ab46d4511f909e1e0288cd1191af533de04081ab0132013467b5119a23236fa874c05d21d1447602e803901a6056485ec06f015242f43ae51199bde0bd4040910f1b5207740f081b9055a037416f807d22321ee43a08771223734846f3805d093602a288cc2df222f1a6c1815115875e444e1db81d30799444638c80af01c242aa6bfcd7f194a107c6c0510f84420aa2886c5e10819442e1758719062a0eca884c2d500be1c6405490c30eea0ee43a483af0f4e0d3c12d5107a18a44161dc834f075d435686a87a2a2070bd41b55101909e1e8a87fc71d21fb0b2c167808505e243e287dc2cf21f3086c15450f781c20f3287ac1d30e320bac1e183b2a1e71e5c0f950e581e6017487250ad8e3242b244dc89b052a222a878d0bd0f2d43be38d90ed8106069285cd0b9035a020467750b18da61b1c032806706d642c2875c7410eba01ba874c0f321cf02a4872c77521c71d243c28138a1c3076485050df81f2053a86ec25b21b71e1c41587a8a1b304dc03790d78f024356427875c8efb21443be50d390ae20e2864c0852191434602290cf82e601da866d0750a2920864298820a1971eac054874f0ef106a638d81a8a1930bc415250c7810606a2862c21704b506a608081a8a1870bfc860c0a9217f1ee485ec84f0ee142ee38d80dd05fe1ee43a087710152122424590b2a17306ac0d68d1119de42de0268098a16b1c6c24b84932167385c83a8e1ea1631c6405d80bd076d42be38c80af106b02c41db47558eaa20d2856c0b101ce42ae1e683b2a153037c03b50a78dce1cbc80e8708a14b1b3c363826d0c31428e1248346a1431c6c84fc0830351427628785110946094a80fc6e7203d0ec636886c7082e128c28743af876203041d7509b8e320be434980c30765426638e87cb86421aba3acc7590f951c4e370852f0e25425e11182250db542561bf89c8a127135c3abc7fb0e1a1d5c425475b8eb62152848c14706d51cc637387308f87210c42987c2a11f1b8c847475b8eb62104386508f86620d22846caab06f22a7a845c6f90fed422636e86450e21421e373870ca10b414c01850838dde1cc23e3c8570f8d1fde36e87128f93211c3fb478d8eae1e323a9c19113910c963a987c906ad0c4e1928313018d4206015802d0b810a8617882a0a0ff0bbc1514809908a211c404507d803200b420150798ac241e283dc56320f3082410381d3078d41de1a280fd025140b61ee902ca0eb021c24e83dd08c50d1e3718346a0e705b4838c0f9025141be2fe86daa0db41842118e98a0d70c0c834c7a320cf213c3dc50658e321c9a831c0b30186081a830c43908423a6a82fc0690e02105a82ec06301ca05e403b505b90561e1a82cc069093a415e20b85fd0c0e1b6a82ac0b9017e00c2829c21d043e1b6a286c7010a1a01a424e8416a0a3021c65f849f08c5413e07281d102e60812826c6a70d5e0bb4825c4a7018d41262b18480a08f1b2436a850e8e2b1bd438a5045891212f2821c0e503a205cc103504181ca018c81fc17f00ed40f60bd853c8fff213c3ff503b82da40e607c812a841f158c2424209841e02bc10450378cba1c9a38bc6dd0e2d40d636e86f30e2540ce060820aa0631c645ec502f81d20c9a348c2ed0d2140b6043849d08b5144e28986cb0a1940ae65d8541197d40a637182490bbd094e03483d5082d08fe26684cf0db21b0c1a38253047e00c2813c2f30549409638585c72047210c408c8531021408636c86cb04da0daa80fc70b0e5e4076420901b90ae21520d1c10703454066375870ca02f405c1bc8385141d405e510837f1735405626384c9006119a633386690151404e11082ef04e1404625884b71849) (ReplayFast.packedGroup 6 0x4a8b5cd29084a32728b4c719075e09b484d516781861a4c34791658c7a1aba8b1c49709261d2285bc0df22ad33ce05780b5216d331e8b18cf3198e06ac6664cf3836606b4679516399ea34ec0d88cd0a1571c6434586930d2a121c182503fa156344c0dd8d1498d740fc6358cd6a29f0564037514d8e3636c483a8daea213021417882a505520aac1089108a27b02a4883c829218942be41f87a6a07f0ae41588d749a5f1e6c693c83f0ec1313e02f8c4e957f1c6c24a84990e93367483a8d9a86ef01743a44301814637bc6df830106ee349c6ce871b20ea366c24c8d1900ba037416c87190da61b1c1b5913d075e074c3b383b905e22afc6c7807d0e8302a43b887410d361ee41834d27860237bc6df80a30e361b4c36390b106d644f48578767016e0314178910720ea118c00e802d07ae43848a68d291a4e107c20d8c9d207e34ba8a6d12d0e3641d402f82d91b52376c6a38217093217bc0e1914d04b9441e1bb8ddea1a72f3c1bd8b30a1a317942f78e14a183030c1db4c0b81b203546504c098e323024605866b18211d1610b805f0e320a6c3d787b10e821d143dc87a5220e0bfa3a4c0a90eea1d243c2813ea15706f40e18d3a901f1ec488c830286ef028c180913d03a643bc6a38def01460c0489e876705e236a43248377092a01fc6df82d90e3a1aac06e869b101d31ae1568cd2970f1c645c48b870cd62e02627c03700dd2afe0e190ef1a7d1d9e38c86d30d8e074c1b583b68603028c85583008cef36742f78e0c86030c041bb467190a21d9a2f4d0c106050dde0518d94860337bc05181dd035219dc1bb85e921a244b46f7821700be36fc16c8719157e19c414d87af0f621d043a287b90f4a43141a783af07721a6c18046719bde19c4331866f1b7e1c7438d87190d56317c5ee80dd0326442255fcdef1b7e0b6438e87190d560374247869b101e19bc14a8bdc901f085c02f871b0e3231645ea8c4f03261d0405487b90eea0c1c3a483b90f4e0ebc1a790c48bd31c6c69f8d4f0bde41d46a64377a1a207740d486771b7e028c6f7871f0e3a1c6c38c864906ee34fc2f78d4d0a0e354434d86ab18b232442b58c6b0a0216921bbcdef21a2077433b8dbf01460e341bb81a9225a19248a78da10a0e366c2f485e32296368c324849505b21c7438c880f055e0dcc8698aa317b21d0416482410cd61ee457b83810601203e38e871b101e08ac15682c9157d453e38e871b0e32150462e866b0d563162869c7710f5e0a6c14e8215032635cc054828301aa329a1bbcdef21a207740d4912d0cee36fc1578376989f1dc43d780a903260a7a407c71d0e361c6462e866b18b21aa4322864118b6313c2e387310bdb406c40745eb99c2141c67443778bca17ac2f6821700be192416c871d0e361c6414d87af0f621d043a287b90f4a43141a783af07720c043358adb18ba40c416482450a860ddc1158c7d0b8e1aec869880ea2370dcc5dd50d183ba06a489686771bde36fc16c80a30e361c646c78d4100be17bc6d790750a0e43446d88db5092a071c2a080a90ee21dcc3ba87410e8a1d243dc87e90f4e446c12d834f075e0ee4183866b0cc6317288dc71b0bde36bc83a8db1092a1c7438c801108a6198c33786ab18bd2b7e02780988cef07740d48def1b7e0b64051871b15be41d428386772156363c6da8d411b62126c03f90d100be141c6da8719038e446c05490c30eea0ee43a483af0f4e0d3c13050d180ca032406c80d5019e356c65490d119ad446e0ee85071b6a15040e3807f00be0aac88d80a9019203540678ca922ae335a88dc2ab00fe017c38c87730eea1d143a487910fd21e9c130825d069e003400890af076e066422680b708ca023404f8cd6a157021417882a50552453c11b828921fe0774032871d0e32011406f828300ee0b240b982f1215524de03e805f042e450c14d87a510a21ec233bcdef014636fc56f81dd0d3619da414d11b0f4d19de28381a905b2458c24a86490cee20a43a487a7126e368449cc05f228524de38e871b12721aa431e893722ca314249cc71b127231648b2d1430a8234fa8b1c07d0a0e1c6c83a81a905b2353c6ce8e1b00be450c24d81c7229b1e9c3a48775229303740544adf95be028c8a586c70d9e18840ee81a91bde36fc16c871d229234fc8a187a30e821ee435580dd0d3645328a4c71d01461b1c36786211bde36fc355869b229145860dd81ad015202448afc771109e1d9256fcadf0146453c8aecca922b710946d7514f810a0bc4152914f21fd2b7e0ee80650e322b7c04282f1054a0aa41d990ff0036037c03b81730799456606782b90605455e04080450131455638c8bd30cca2f328a4c71b18a62f3c0c88a6495bf37bc6d7849903ba06a489680a322961b1c367862100ca36fc16c871d0e361aac06e869b18a62f3c8a48421083202c46d98dad02ee2b7a8a9c495093238323a8c0a90ea21dea8a8c7750151453e04082f1054a0afc143514983ba06a438c83b3076e0ee41a783070f721d043b887a3015209848a447df8f5620143ef514d99062f3c14a8302a297017c0308d9aa293064c69f514784ba451610882a8a287085c12e51418bde417289ec7190da61b1c1b583cd075d41761e9840c99bb0f3c20b4adf809601da413c04720b906a604181a8814737bc38c82f5014643fc89e88270372)) (q (ReplayFast.packedGroup 6 0x30c060805b0e3219a441587770f52096c130800b0bc202a434991b1893642d2334d1bd05c223640d481d90da61b1c12b836f031a06940e781b90186030402d8719236246fc46a91c106321a3c5c58d710cc619a4414c82904c1470638c8b4f23062a4c14a8d5aa37f073c06180c10e321cac6b8868f087a35ba8dec8d903b2073c0dc805b22f6358c069815900de1d744278781027935be6b786a51ae146ee38d871916ea0e445a051b99ad241d46b351b18f0e06e402d8159027943c6054839d0eee20ac3e748d9a3622362678c0a921e207d246cc18d034a073c0ec81a900b61c6468a8d2301a60b8467883cb235e0efc83588d9072a23fa835c1a9039e34540ec8d23077e076c69891b50372030438c80a921861dc4155884f23061ee468d8307052a1a548358b9ea1d743ac3b84cf18352076c69891b503b2348c17081cf1a2a034c0dc805b018246dc0548771109e1d748bc8cf1006e057c03751b780fa01e468d91a1199146d638d8493092e34ac83a8d28a363073c0ec805b06a645ec6b180d302b201bc3ae884f0f0246c28d9c2a90056069a8d8c1d9039e358c0ac81b900b645e468180ef027146be6e083531a3946b638c82eb230946ae8938792a3532b6c5cc51a79aee369c04290f8a34b0bb434951a3a346355215dc21b0575468e1ba8dba8f2b071403d8794a343020415e82a4a33f1c642438abf1b4a0bb48cec6a50d1d1e561cc81970fa220143ca515fa2be02a28cdc85123331dcc054519785da1a9a8cac0d322fe35628c9cda706ea37028c8c08505dd0aee04282bb054d2c760aa8b1ca31f34bc0f851878d9e1b1c38c9192a2eb0dd40cb51739a4e1da2888c0f3026d443e17583b2a1c301f414c509b85ce0aa2849c05b01a606f40f88137224e1e6a58ec15f1a2928f63f887d30edd268604080e305822b7a3eac8450fa91d463a887f085df088417782a892e326844b88b1d021e27924d0c9a1021a044451e49a19342044c4a8506b83521c6406181db0d1e34c43958d36a0cf14540ba850aa06300640d34c9182da0f22643c4c10a46424a63ec6e70e1521164238844959b1de40544a8d9a9206a469147f590a61fd20d2ca8d034a351c5668dd497130aa46d54acd83522e2456686d30d8e0da25c4c6d30d8e0da456dc3b9171246448184acd878e1d123d7c7af20ce0bfa556c71915462b6c1c88aac8e8b2e245cc430980be431412d91451a81069654681a50e3245dc1808acd1a860c2469f805f05aa1d141d783b321360d3c06181d30bc21a3c69d82610d2a03648354745951a06945668d43061234fc16a805f222a43fc040830122ee1c641dc90b122220f340e983b7018e0d3c2508d4f00fe03743a282ff1a821ef4154883f04222b5e3d3825a8613445487f808122ee443c1844acda2ee1b4c36380830352461c870802b06d60aa41848dbe951b069436986c70e322a348bb8acd1a8e06a48c381d907660dac18a832104da2b5c345917515a52b3654691770d7e1b4c36786c70e321c7456d8319062a32441d783b303b2077463e836a951b45cc35f86d30d9e1b1c38c871d231e35245468319062a2e24566839119220d9c63ec27304f609b46a985d9190e189463e4acda2e6463c6a48a8d062a2e2418583190da61b1c566826d06cd2b3638c868b18123552546d18f1a9245cc35f86d30d9e1b1c38c871d15b60e441ca8aad151a0c8456b836704e609ec1368d530bb22b4c3128acc97131c645c4838f072a30425c4c71917120e445ae518f835245cc36986c70e320da48c7831515b64654546518f8da61b1c1b491730e32463c5ae8c11232b0e546ea518f8da61b1c1b491730e3237541c8838f171145ce36986c720622a8c18a830b173245cc6a381a906d2463a8c9c6190c3a129434751738e320ecc0ec8d46834b1b4c363871906fa40c48b981a522ee351c0d4918703b20ecc1b5832104da2f545e6868b22e906961be81a51a8d46461c98b48a31b09cc1b341a5a0621b4c36381a906d22d240d2918d17310696475871b0792073c0d2517386fa45cc6a381a920621b4c36383c706d22e648c7cb49231b0e4c6ea5173a2e6351a8c5c1dd06d546266f984951bf9460e0419182a30f1c648bb918583b20eda8c1c2a7054a00ac06090a0a3030844153517f839e43ba8bed171079906a60eb81a8a2f3020c38d9178a2f7020c38d80371a0645e607d81a6a2ef0be41758300a2eb19ac6f7517383b243ba8b8c0e12245215642b88550e6145be6a086491a9d42b605780e5215940ae8158c9ea2db1c6438e84a722d71abc347513381e60dda88ac2fb0e320c0417c911521920c2417d830105f242c436986c70e320d3c1b581dd07660ee41e69133094a1a4c301828f051203948b4c173009201da899d13901ba44ca8aec6cf0d8e1c64349868f0c7a187289cc2d305aa363a899d14b05fe1ef441f87a7226644e48628d94a273452c6c78daf04c2096c2f382131b720a0c6ba513385fe1ef441f87a7229644cc862915ca267366c2128ca6a157129c2c8430985f60c0417c871922d20ee41e681d3076e0d3c13683610d161a4c34a9099094a129c13b827d01ba45ac18487bd107e1d1c3c2913305a642aa899c05d1b6a44e40e5813ea157017417c87190d26129c25284a100fa42ac89981cb21c2384465f8d871c3603b410a803907a6) (ReplayFast.packedGroup 6 0x97c09a80010da61b1c1c6836f0ada235467c8de6a33f06e406180c10e36467c13087ab100a1de405484490cea386c714907522b9467e06180c10e32178433786931c5133e61a982e119f1465610b837521cb0aac14c4cf983aa2d5607981b900b604fc3c3882b0f52436a46acd5103aa34ea2b6c35305c204d400080c301821b1c38c86d10ad215b446a872b1aaa1a4c28a860315af10f46a948d58e3223542b48135000206e402d871b0d8e1b4428a90751a9e124c06b80a906ee1dd4006883f15ad15b61c68135000215a40f191bb0e3201b41c8819113fd01b6079807b03721c645a7856d0ad60ddc5a181f900da25e23c0c71b0e3246ec1c78393177d19a638d871916aa2fe41ca8b9284bf19a46ca871904be0d3c1d781e5079a07840ac80d3000206e402d8d471bce03cc67c8d7b0f022b6a67cc0011a8e01ec0ac80d30372016c15d8da921ca0b6c24680a895b7016c56d4669a2f606e48ca866902b2034c17090d88cd34654000866902b2034c0dc80c100b634fc6cb80f32222467c849878519aa06ac41f8cf90f9a33cc8d98d8f05ba47161ba8398a3670aac02d91a1057e36446b982d700720bfc0378d279a4e1ef28cfc0011a7e01ec334815901a606e406080b500b606b40f88b1d0f3a0dd44158d8f0ed60a941558035011d2c76079807b163919a638c83b90cd20d3c1d791959b2a0d4c8bd47818eba213c3c081389713030405a8211042e2e228bdc1e5226b04d400081e321d71094871c43b1be213e46fa4b1d832e2afe87187928cd305640698135000206e402d825f1a7e01ec88887810f0e213c415875d0eee19a40548abf1ae62b6e01c806e957f034c05780b500b601bc019803519aa268404c8d91057e44e23ebc03521d519a606180c10e361b4c36786c70e322afc69a8da51b421a4c0f0836f1b2e46ec1df8adb089236446ce919f20ea187212fc15901a600040dc917b0cd2350c12f8d3d05761f5c6a0425f82b2034c00081b90186030402d87190426436489a82e3100a35543d5825e8cd306e48bd866902b2034c02d91110f02213c3ae8b1d19b200d4037517b82b2034c16a90d8963b016c0ac81b922221e1c41587a90f02213c3ae80d30186030438c8b1d21b201bc1718003007242f412fc25f2277178434950eb835a023a85ecdbb0576363258ec1590372034c3ebc2db21b119a602d8159037219a48888781109e1d743c3882b0f52056406981b90186030402d871921b201bc16a82db05c6000c01c91a704be46842f086931b7519a60ac80d3000206e406090d905aa0b6c6a191a11a81000606080b50e36076c3348001217a3682000c1db035246448ca87d7091a00023ebc71b0d8e1b4403e807f219a36c2000d1910fae2c740e781db03b206a40dc805b22f636ac6ad80d302b246cc054877521d620fc000913aa367464406180c10d8e1c6436882e5236636ea875cb1d039e46446ad815901a643aa8bdcb1d039e45ec8dac1591ac145ee06b87d7163a07640dc805b236a00048bd813705ba44928e1c2dd05a637028dac1db03b206a40dc80c30182016c36387190da2035c87580a905ba0b7c6fe91b38d26184c28a50eb80b643aa8cac1db1bcd1f5e0ed87d71bcd45ae06180c10e32124424a8e111c52458e3098692a29f192470d47d78cd2030405a871b0fae42f685e91b31b1d42f6334914f1a6a2c740e78d5902b207646cb91950372016c03e82dd2179453e01b917919f134d638d91628faf123458e81cf03b2016c69a87d7109e1d748b58039236a453c6b151b5a2d600e469a87d7109e1d748c88b1d039e016c8da8d5b229f034c8a751bd85ca36ea8dacd350fb620fc3ba81cf037201f48de516b9a6a1f6c41f87752322073c0ec81b91b5245ac03e91bd1af945ae8c88da9031a069406180c10e321c741398277236a377c324916b1bdd46f602d82dd1ac2034c05451b7877e0c1a8dac1db03521c6c36386d1219934d638d8d35236a35fc6ef827720ea37ac2158dda9aff030c05a806b0e36360c83a846307ae35fa8dac05b03b20d3c69a910d232246d46d4510d8186030405d80b50e3637cc83a84631be200bc1e7910d04e146d603e8b1d039e06e416e911d1ac134d68c8818d034a34d43248da8a28b44746ba4d35869e016c69a91450bc241746f786131bb5451606180c101761c6413886930432363269ac07f23222c740e781d90372030c0608719228a1a4c03f919100b6178482e86131be2359c69a8daea28b37f46b88dbb1a6b0b7488e4b1d8352348246cc0c301821c643498613119234a42158d349193030c06087190c0a1a4a334c1cf03b607640d481b90182016c46c86691a2a348c69880d305c246d446491b701521dd441f87a7018202d4862825b228a346a464c1a903b219a469182e1039e345406988d90da61b1c12b836f031a069402d83cb1a3a0efc464906a8cd3073c0358669163a034c6058d5c963b23640e781a9037246f417090d9163a05648e0d17919e9436e06080b5218a096c8a28d5aa1b3016c89a88050f56096c006800321b119a646c81cf03b606e406080b500b646f417090db0cd235ac0ac9135100a1eac862825b237f45146da513580b61d8c3c49134a1b746f417088d9039e06e4060805b01a6032c6689179234233d46ad815501de431486d81368cd346f417088d90372))) (q (q (ReplayFast.packedGroup 6 0x85c5aa44978e36124c24b913684c344fc06180c10e320ef434985e115ae07440dc805b0e3601ec1308b8901ae2d54249849723712e2606080b50422085c66e426180f601b489f80c301821c641de86930bc206e405a805b0d9e1b1c0698b890c461874205919f04220034001821705524534249854101521dc43b987750eee213c428883f10561d743c887a7100601bc0ce819904c20e540f585709713034c03d913f0186030438c83bd0d2617840dc805b1712084c8cf4b8981a601ec036913f01861c6406083bd0d1e1a5456b81d104be06e402d8b891ade350c05483bf217e0c1a6b7c0c301821c6434980b50926125c6a983bf2392084410b82a92299354e6e786031b85350e00083bd1a862b5c0e8866101861c64060868f1b1635ba6a1cd43073a354a6b7cd6f1ab9362e061871901820ef43498ad703a2097c5c48dcf0c0610946e14b8981861c6406086930e3e1c6c36786c7073a18746c585a920ea0aec2cb8e1d1b721504546c375176d01b689f80c301821c641de86930bc22b5c0e881dd04be01b40dc805b151a358c5c48df700f6034c8cfc48d16a944fe061871901820ef43478ad703ba02d489f82e105aa0b6c6d58e071b8144fe061871901820ef43478ad703ba02d46cb82dd05ae363c6c88e0786320a921decad703ba0ef43ebc7d705c60b946cb47d79b4a0b846fe43bd9bde035c56b81dd04be000438d83bd1b4237dc6a887d71b6a0dd470384950932446e89f8e1a9c0f1f5c6da82170002354403d81b9018602d402d871b01521dcc42887b1053e19246a5ce1b20ea118c70883d7083e381a3ebc0011aa201ec0dc80c3018202ec05a805b0e360aa4017821108c6386c24a8b550bc217bc20b8e10877b035c56b81d103ba1c6c38c87d707960ef46a5911b233e35646cb8d9d1b221cac8e3519fa33e07740e883cb018202d438d87190422084c5c482a9234e1cac6ad8db1238f0efc2a08bf8a33f126c0dc805b00f602a43bb882b10061dd441f87a70ee2213c3dc81dd03a20f2c5aa825b069e472c395919f238e35a42a08780a397126c0dc80c1016a37cc6d58dc10a820a9415583030cd615d28cfc72b238e0efc8cf8780a38f01ec24d871b0e322fe48e5919f8a8237126a5cad703ba07441e5849b000206e406080b50e3234fc6a48d3b1a86350439583bf055223fc10891ca877b2b5c0ee81d10fae0f2c24d8001037201f41de8d3f1a9234ec6a18217077e472a3ebc49b01ae000406180b50e361f5c0d28d3f233e45bc83a84631a9a0f5c20f8d4aa33f00040dc80c3018202ec05a805b055246840178211199a01e45aa85e10bde105c6a647d78936035c56b81d103ba06e402d807b01521ddc4158803077a446c3eb8d631ad21cac2a085748faf126c06b81b900b601ec05483bd22361ddc41588030ee2213c3b28ad703ba030405a91c70e56467c2a08db1054a468415587d719c5471e03d80c1016a36ac15291a105561f5c66f519f837215d28cec371177d446e06180c1016a1c6c2218463005e0f5c1548dad083e45321dec0d70e362b5c0ee81d1093606e402d807b01521ddc41587cf077a41d488d84251acd446e12f8ad703a21c7c2d4871b03ba126c0dc805b00f602a43bb882b0f9e0ef483a87190ece1cac1ba90f18b2e2f123b3c4251be10ef60dc871b19f20ef43b38df2877b1cac1ba83bd073533e638d8cf91ac5432e3248bba99f335a41ba86490a822eea5aad0cb04b92b5e0368d208ecf15042b6c64922350e7606180c10e32467212fc06d03be3482036c6d30d8e04d412f8d950ada1d9c1c6836f00da0d4c1ce80f305c20e3409a80010372016c5aa81e31bce475410991cc91ab1c6c24a8499237101b612f8d950ada1d9c1a981350da61b1c1c6836f073a0b8402d80d511aa01b45aa8ad71c512d561a98cf907392b5e03d82e10e361c6456b8db506ea2d045a7919f16912b5e0dc80c3018202d438d82a9054a00bc15584632186125470d406d80b60b841a980d511aa0e7403d80010372030405a8b5500da2b5c395849b21e12b5e85d91a305560a9246ac0c301821c64349868f0bc21a543d1d1c704c10e7617080010372030c06080b50e32235418487a30f4e213c41f87b90f9a0e743958d550d1e1a5456b8d4301aa0c1a56bc0c30e32030434780010d4a2b5a8eac0c100da0dd48d38da9057635ea036c71b00da2d023b3c7671ba9474e3248daaa3970b8c02d80d501521dc43ba884f107e1ee43d3830704ba1a5433185e11811472616a80c301821c64349868f0bc21a5412e91c7a0d20c1a3b3c0c1026a097c3b38d6099bb0aa46ad456d84be04d400080c10ada46cc66e8d490ece34ea8d9c1d503c2358a66ec0c1026a097c2b691b30772365406180b50e3247248e58cdd05aa0b6c17191c7235d33765c480f300f606e406180c10176016c38d871901ae123405487730eea214441f87430fd21e9c12e85e10d2637f42f78df120ea37cc2a08cdd015e02d402d8013089a00cc01a84650136337a8e8c3850331473e429883b90761aea8e5cb8901e606e402d91cb239b46ec12d51cb8186030405a871905aa0b6c1718dc1238f36ac6fe91c7054947266ca825f026a030c06087190ece0ebc1a78b5505aa0b6c1718d5d1ab635c486491c786321a3a8ddc7ab100a1e2409f51b39bee1d9c6b5456d9b2a) (ReplayFast.packedGroup 6 0x44b40dc8d671a52341e0ac90e899f300040369191225a109433381b900b642ec4648def05be02a43b988510f621c6c0c88cf91a16384267cc191000201b48c8912d000e109433381b900b642ec60788c91bde0b7c0548775107e1e143b988510f621c6c2a08cf920ea35a40d581ad1a0e338c4d08d7f19e533e60c781b91ace30446944c0f80da109433391912176000489681b900b61c6c0ee90bf06ea0b740548cf90ee621443c887b11192065c0068299053e0aac6078e111c5241d48a74c0f800201b48c8912d0372016c0548779100a20b43bb882b0f9e109400380af01821afc36787190e3a1504859872b07360ee4193827304f6303c34a85d90cf218a45e546678186030438d90e5236238448b58666a1cb0bf42468e1099f301b48c884252176077485f82dd06ea000489681b900b61c6c05487730eee214441587b10f9e232467c8e111c52342e6b59075035606b470d8d0b19d2192467982ab053933e685f82dd06ea1c6c2a090b30e560e6c8728d6720ea33e2872c71f0e3206ac0f681e9178a260c2d381711a0142ce38d90b29193109403680c30182232417e8e15887a385285fc71b1be237dc83a85411be542ee8a685411b6942d60798d1aa12736ac16f8dfc91b3304446c4deb82b207c488291109b1b304469045758e5615d26bfc2ab1afd362e06180af016a1c7c38d871d0132027c00e805108c611ea6bfc00100da46448968299053a08546c686491afd359639585970ae1352e6ad81ab19f5350e10a90e49823016c0ac8138981f09ec6f54c0987160a725cfc06d2322000458ec1a522de3552229c64908a52356000806d232235040dc805b11a91d8603691911ab600046a081b900b6335c0d687611b6a23560ef8d1b02b2444458e838f03e11d8638d87190e561504526474585ba46f21dec6c70da214521b9c15916390c16324829f053a00341c5819685fb1c648b1425f85ba0dd40078011033a112c14f40079b7e01b406180c10e321c7400383bd0d1d001e12f800100da464489681b900b6028c24b80072366358c6a48dfd1b5637dc0e8866d1a4602a4079877305fa21442a0879106e60672003c30500da4644051825f00021c646f7866d000e34ec6ad83cb06ea2e7c5cc86490e8919b624a866c800f07546f780070e56379a003c00100da464489680a3092e06e402d80a90eee20ac3e78305073607446f78da9000201b48c8912d03720dd40d28295000d0c1602d800100da097c0519191092e0eec1824745818602d438d872b0e8a07546b4907508c6359c1eb841f1ac91d1606180b50e36352a336c71b11aa126c24c81d52235199e83a8e1a860b464489681b92366358c6a48df703a2123469180a901e61dcc428879105fa15048e842fd837212340548775107e1f6c886834f06ed097e03680c301821c6412f868f01461d8412f806d01861c64060868f014607941e5830505fa464424b8001225a06e402d90bb000201b48c8912d0372016c86187190cce19b460842fd81861c64060868f00da464417e8dfd1b561a641568df904ee35f217ec2fd01861c64060868f00da46440008c0f17321d148d1826d1811303e17e80c30e3203043478c0f173e33de3328dee981f01b48c882951b510c160f2806d01861c64060825f0d1e028c1e5919100021c6c1828761182a2fdc5cd8c0f052a36ec6a08dab0e5606540c883951b6a077c68d815921251d861df8dd4860b01b48c880c30e32030412f868f0146125c0f283cb000206e402d8761225a1c641828c151736303c33a91a31bf91d861df8dfd091e00040369191225a06e402d85e884bf079403691910e3a097c6a180a30d520f2c24b876104ee0b2256bc15922212ab68a98e170922387a3b0cad70ec123666fb81df1a451d8634a800100da464489681b900b61d846c58cf703be42d415888d922f6348a46cc719077e23645568305156219d46aa50b58002077c03691910372016c38c8d411b56346c0d683bf01e62c74849839514491d8602d803900de1d8441f87bd060646dc1568daa99ef01b48c88001037202bc02d8d8b03be42d468b8d7d1a7a334c67b8d7506ea2c7285ac27700d9362e13b8d869a8701b438e83bc9a6b1dc40544ad795ae077c6f34ad782b2348246cc3bf06ea2a5212fc06d0e3a097c24d90b5077b2324357425f8d2a00040369191225a06e402d871d04be028c3548497232209dc1de425f800201b48c8912d0372016c12f849701521dc442787b9236e375224bd1c305ae36aa1dec0a90bd21dc442787b9236e36ac1568d7c84bf01b438c81dd03ca46441e683af069e097c1698da884bf00040369191225a06e402d80a90eea20fc3c288d902b244446a3406d800206e406180c100b61c6412f8ad703ba07441de868f0d2a44fc0368d3f1ab2365c6d08d3500f6034c0548771109e1ee424b91b71b21125e03683bd073a098621e8da280db44fc06180c10e320ef434985e115ae074412f8001016a016c03682611aa235ac03d80d31a8635bc6e583bf2392084410b84969adf030c38c80c10d261c6c36786c7073a187483a84891c35350e0dc80a90eea20fc3d380c1016a2d548a191be892f0aa46da4261a27e030c0608719077a1a4c2f08ad703a200040dc80b500b61c6c1308d3b01a6125c66e82a9005e08442318b5500fe353a66ed12d1a82)) (q (ReplayFast.packedGroup 6 0x213c3b2807b00b6360c66983d3006a063e0c7808ea16b0b9403d81c500b602a43ba883f0fb636c46c791371b5e141c85a513780b6450289ac66721e2387c2448dbb010a0bbc6d2838d0fae071403d84251c2e141c6f58d36a25f1dd441f87a70ee2213c3ae8dbb010a0bbc6d2838d0fae000402d90bd05ce084c56d82a904b60544010802b069e0d4c0a78d36a1e3129c878919105ee0bf48ad50f18002129c0e28dfd220a43c4886850709f2424c6c78db31a36057486cc35321b1443624584891c19441616b82e11b2143c60008dfd094e071403d805b0e3202a43ba883f0f4e10948728daf20d20bcc89d50e5894e071403d85072126363c85acdeb1a35424e38c871d05e61a3c34986030d5d41a602d8d9b1b5e021417991469bfb1c6c38c84a70b22071403d871f0d9e1b1c176868f0d261a9430e80690a0e13e42d680e9018e02146d88d8f1a360b842448deb81e60d4c1bb4d8d842e35fe2f78b5497bb1c6438e869b0d562f743378bd49acb178c5e64d4d9b4238a436786c71c2218846a5c5ef1799350e17391a08ccf199c6f34445981e023c222818f831e004a333c6670e3641d46484d0b8cca19ac8aa8d058322298a67cce17083e382a607c03501252f4e70f86cf0d8e1c64310867717a52fe638f87190b5243c46b44b9f860e41a48624abf855e0a624d5d07508c60f5c21288d588623802464c59711c11d8685883128ceb10948a646678a82377a0cac07b091206546da82db22790656244807b010a0a9488483151b9501b604282f3055200bc38d84a108c5001e2f08b548003035c03680010186030438d8425000e353483a82fd173d001e212800100da464489681b90186030402d8195000e07440e981d50e8a199c054877310a21e443d887e90cea0bf43b0819911aa42d23b0c71b0cea41d446483730ec2340a1b9cd3706e637f2464cd1b0ec303cc1bf819c8ceb34a46d78df106e703cc1ba819c800f0654212800100da464489681b90186030402d871b0e3226ac0f081df0e8a23240038abf20ea1d8446a879110a21dcc0548d4323120dd45df8bbb06e619d46b848d58332066c07983751a451d8606080c300da10940f087450002464489681b900b633e446a80a8800f23244d581e1032a109438d87190ec2001c5fc907523120dd45df8bbb0cea342a5fcc48f1c2d001e3b088c90182030c0368425135607843a281df032a001c0009191225a06e4057805b0e3602a43b988510f221ec43f48bf9181e41d468180f3033a0dd489a4d039a4634ac12f8452981f37c41ba8d048ec3232406080c300da10944d581e10e8a077c8c88cf90ec126ae0369191135623246f782df1b5126ae464806d000e109433381950002464489681b900b602a44d581dd1bde00040369191225a06e402d80a90ee621443f481950e36303c64890751a06003c07984531a55340e6b0800100da464489681b900b602a43ba883f0f0a3632648c4251bb5303e0368c09a32236a24d5c7771056200c3b988510fd21ec43c8912d03721c6c0f189ab033606640078c0906ea37c46fe907508a637ca604c7771056200c6d58d5b1b6a35946dd49ab837202bc05a871b13562fe46048df11ac641d40d581ad1be6340c66f8649009a1144232809a98131c6c38c83751a0a2efc5dd90750e56453a5fccd711bfa42e41ba82ab033a003414c49ab8e361c646d58d5b1a9636d46dd872b0ae207b40f58bf9192226aa46cc77b01510656212800100da464489681b90186030402d871b032a07440e981d5217e1d1485d866706ea02a43b9877710a220ac3c887b10f9e23246ed9075035e19b446c80f3032d23661ba88d91c361cac1c2839a91b30dd43248c088cdb34c42a08d2a835f38a42a090b2832b109403681b90186030438d8c0f03c2077c0d78745032a236455f907505fa46241ba8d4306e619b26a1cd37092a34aa1b9c05b06e52afe0ef81e1084a00040369191225a06e402d8d671a52350c0798159157d23668c88daf05fa33e23a2c74505ba0b7c6f882fd1bf91d168c88dab1b5e0bf43a24195835e303c0ef81e1084a00040369191225a06e406180c100b61c6c054877310a21e443d88d4320ea0bf446a8195032e0034079829f225e34da0cacc0f035e23543ba883f0f0a07842b481b9032a0dd446c8d6291ab1dd441f87850ee2213c3cb81e100da46446d588d51ab5350e6948daf1be203cc8ba41af835e23246a1466d8cda35c26a1c425091e342e24490b29a0f20fc3a34cf9a29a12546dd41af981e077c0f0806d232233e40d7829d8e8a424a0d7cc0f03c2077c67c8191084a001c000806d232244b40dc80af016a016c38d80a90ee621443c887b10fd21d846829075035e35c48d98d6904be1924227829d08ca0234155809f19a134166b381ab035a341467089a119e6350c6c04761800201b48c8912d0372016c0548775107e1e143b8884f0f2e10940038dab229a356c68d8dbb0ec226848a24cf9884a001c000806d232244b40dc80c301820bf46b38d291b5e37c40d682dd19c2268488e8d80981f1094000806d232244b40dc805b0e3242ec3338c0f03c623246f782df01521dc43ba884f107e1e5c3c28cf91a0e34c46f58d6a9a0f01b48c884252176000460788c91bde0b7c333912d03721c6c2a08d0b20ea35a46838d2a9a171094000806d2322) (q (ReplayFast.packedGroup 6 0x10940c7807b0002016c38d871904c21f5c05487771056200c48e8069002236846d2872b177e247c2b883750b2e363c6ac82e701d2031a008c71b20ea01ec0e2805b01521dcc42887e9031e1c6421d801119da0dd45df8453038a01ec0c7877310a21e441b985011c4933b63bb882b10061dcc42887e9038a063c03d8e21225d0046034807b038a016c003c3cf0022001c20b445388a6453248ec71b0d9e1b1c38c8e111c2e18843958c57177e317448e866306ea317c6d782e722e90986000871b0e3219d4176868f0d2601a483a86a50bc245d48b18261038a063c03d800100b61c6c17080a90ee621443f4843d1c3a36e4226846906ea33b446f80e3018d458e8b18260a2eb0214152831d018d45be0748206a2c700440e2807b00b60b845aa4575884a063c03d805b0e36121c2ba8df71be2071c83a84a51be61f5c6f780a90ee621443c887e922b6003c0ce837f0331456e229844d1b5611a46a18cdea29b1cac70d4e218e3e1c6c38c871d1c421cac2b884af089a30848a68d430901388670d8db5089a350c2348ce88aeb109402d818f22b6121c03d81c50fae02a470591630eee20ac401916f087607142438d990aea34c42808e209c171dcc42887b10f22071403d90b3225e097c705516f8e361c646d08da522d71cac8ce4e0b8ee621443f48487016602e40c7807b21661134232846708d2382c67780510135458e06280b9031e1c6c36786c70e32384470b86210e562efc62e8c5706ea198c6d78e0718bd456e0e28487018a02e403d84a1094a38346cd82e101521dc43b9884f10a21d943c887b10fd23804226800504be438e6d78d43054a338415580929c030b8405980b900f6119423384691c0233846a180511b5e465404e4d539b1e350c66a4a8d8e3e16a40c7871b1c5235c4897859715192eb666f8d431b55063e06b818e8ccf13e42d6418f884a2eb46a99155031e028c871418f831e2eb4333871b0e3200042c884251aa645546f7848f232201ec38f82e921c60edc87a834f06c240fc899c5ad09f236bc69482df2265455617e8dda9aa7199c0008bad1aa6438c18091538e361c642c8871f0da61b1c17590f5076e16b427e836a9aa710945d6818f0cce1c6438e915322aa0b4434786930d5e188c3018d5305aa366a8aac667031e2eb48a9842521c61e8e000805b0e321c7417c83b3076e1a3c34983b9069e1a5435785e10c46180c6a987a31b35438e2128667031e438a8a9c71b0e3200042c8871f0cea0bb427c868f0b5a1a9487a914f887a37e23edc7190e3a1f6a81fc18d0e3206ec81f8d6306c20eda8a3c71b228b021c23151418d2a1c645ec866b17512eb633384a319212ea68aa8bce974f1c7c38e808908d2120438c8ba9175a19bc5d3418f81ae063a89fc353227b19245a4513b80ce0ba406350d99b76350c67746758d9e1b1c38c8674860b1e443d8830493571c6438e848f0fb642ca0c7c71b0cce063c24f808713550a7e043871b08c60f5c011845f0e3a0ba406380e3041d063e0c781c50cce0a7c243848b2276383428384f91a5638640ae90d905fa123c70f42fd85ee0bf286ccd2b05ba43646ce513b89120a7e0c782dd038a199c03d805b01521dcc3ba8851107e1e443d88785084a0a7c1828e0d0a0e34ac07984f90272057470c429f884a063c16e807b038a016c0548775107e1e143338d811b9244dc6bf829f1b3238342838d2aa26f1c6417b86931c2a18148b64dc980b6385c6e484f901e604e40ae8e249c2b0ba438c82fd0d1e1a9470a429f8e36199c38c80011b0216442c9818f05ba01ec0e2805b01521dd441f87850ee621443d88771109e1fbc1ba8d7f042e0a7c2238d991b9237ac34491358d2a41126f5c05b000d372670b85071a6d36660e2807b1bd5360625184a71c2d33e61c58298860b0dd416e81c500f60c123edc2f70d1e1a4c30286ae8ceb0bb434786930d4a18720c7c1c50cce01ec0c784430cea1f6c036848b091e42ca3edc4430916453233ac71b093e021c23183d7079e008c0179075071a016c33a82ef00da0aa43eb82e701521dd441f87db19f236646c08d9a9b33016c206841f0bde366233ac4430ce9063e89a848f226a0b940e2866700f6016c0548775107e1e140c79191084a0ec66d785071a3603cc27c813902ba36ca0c7d13505ca071433390b5031e109433381c505ca01ec02d80a90eea20fc3c283b11aff016c6cd85071a3203cc27c813902ba367a1d8c08505ca016c0548775107e1e143b8884f0f720e346bf80bd1b02141c27c8d8307620a9c15583bb05fd0ec63ba883f0f4e016c017821104ba17841d84d8380b646bc6e48d1d02ba04f26c0c0850eea20fc3d38771109e1ee43ae82e50002016c6e18d8305560a9c01582110436096c6c0834f06a62b6c6948151029d360e17291169aff0214000871f0e361c6438e82a505520aac010821104360b3c6bf84a30b22031c27c80e10b5935fe3b8884f0f721e7c1728dc31b0200e4222c22f07020bfa0c7c08500f6016c054866700020b9c15d8d43054a0aa415580210422063c66984451c19334e38f871b0e32128c2c880c709f203a42d644458ee621443a18771109e1d9403d805b1b02338401c8444831f01ec02d80a90ee621443a18771109e1d9466980391afe367466a83d3031d35fe02d8d7e99a71dcc42887430ee2) (ReplayFast.packedGroup 6 0x10940c7807b00b61c6c38c8dc11b8637443a281c505ca021417780a91b221dd441f87850ae2372c39580f7033515c628384f91b05066e0e2807b00b60b940548779100a20b43bb882b1006063c3958571096e19e207bcc5d0cc6317a007c425000a003c07b8ad70fb503de00280f703361e8c89c82d52126366a0cdc0010e320be41db834f00f6016c25384a51b36384416a81c7221202a48838dae81ef370c252909305fa1e8c0cd8da6801f1094002818f00f6016c325800f23221f6c24b84a7094a2af46f88daf01520dd43b988510f221ec40ce800d157d003e212800f038a070c55e8df101eb141c691400f884a192c41d800500f6016c38c800f1be2365c84982d51b56085c6f586930d1202dc05886950bd20aac15882ad19be2b7c6be400f884a192c3308005031e01ec02d871b0e321c7416b80a90ee621443c8800f0d5e188c3a4837517762efc0ce800d01ee03d44298bb90b6a1bb42f9881ba39e206a429c6031bd6366a3a4c0050e3a003c357807b00b6109432582d701521dd441f87a710761d246d780690c0610c420b83d51b591d2638c82f321261a4c2f09068801f01ec02d84250c960b5c054877310a21fa43c8883b031e1c6c38c868910a60dd40ce8bbd001e00342588deb089a1d22429c719084a192c41d86890bc21a3c179807b00b602a43ba883f0f4e41a4301843d1b7120ee0c7807b00b61c6405c80c5094e129455e8d9b1be20b8405487710eea213c41f87b90f4e20ec2f0868b0d2a17a418382ab0f020a941a790c51b5d20ee6cd805b228641a2325c661000a063c03d805b0e361c6438e8dc11b86071483a84a52126371417e8da723263644882821717762efc6f580a90c961a245dc87730d5e1bb442886230be61e4440d819d10a603dc07a883a92371a6c14f47678e5617bc62b47619be6192462c47458e361c648c98dd117762efc3328bbc853f1c6c38c8c5f18b219bc629419b85b63642002c001000a066c243871b0e32122c247848904c242cc2c882fd053e38322b6c71b0e320dd43958bbe833700141748001033607140e1903f21ea2af469185070ecd066e0cd800505d2464403d80010e3e1c6c38c856d21ea0edc1a78361084a1d148aa8def0ec244cc2c8476180f6016c6da891b05be44923a2c4250ada0014000871905d20edc1b0834f076643d40cd9191031e1c7c38d8569189216a46f782fd0d1e359c3b08597122915b60cd800505d2019c0c7807b0002016c38d84250e8a02a43ba883f0f0a15b448f8c911bde37dc6f8907519a6245c6f94c9185d24644033818f00021c6c38c8a8d0b22372414f83b106ea2eec46f864919a638321d8c05b07612a3638d8e111b6a38a483a83752196386a48fc2fd226e38422b6c07b00b6066c00282e9084a1d140549191031e1c6c546891f0ad92a360cd8e150009247e0cd800505d24644033818f031a000438d8719151a03a406388df123e1cac8d14a8d8eee20ac4018569000a46440c7871b0e322a343958bbf0ae20dd42cb8d5a920711a4481419b800a0ba48c880010e32066c1c690f5076e40fc1a78361084a2b5c6248dee9237016c48d8d6a989301ec02d8da905be02a43ba883f0f0a34848da911095af12946ed419b884a066c0e28abd094637c20cdc425000a46440cd818f0e362b5c2b6cdab1be237bc83a856d1be52b5e002919103360a7403d805b015210940c7871b0e321c747058ad718920dd45dd8bbf0c9219943378bbd17721a9c3048e11093e3832624cdb5094636ba56bc71b0e3245aa0cdc0052322063c03d805b094e129455e84251be236bc1ba82dd01521dcc42887910f62066c0ce800d19f12af60e281c71bed246e56b8d30800b0004002891b090e122c8a982609237246c00282eb00021c641d990f5031e1c7c38d91530b522af46ac8da10b2e313462389150ec21a3c67b8c48957b43d448c82eb00021c641d98abd123b37bc190868e923702e400282eb000242c487a891d123606ec48c8cd31acd246e48e8005123637bc05c8d9505d600048588abd19a6376a55ecc9100021c6417583b7069e43d438f85a9157a379a648d0f51ac12af603d805b05c6063c38d87190b2e3134623866f1051247600290f5123a06ec6b0491d923637bc6ca80010e32001417583b7069e01ec02d82e30bde20a641480a8923712946484919838e06ec6b549178e3602148e9891a8aeb37bc6cb871b0d9e1b1c38c840b0bde188448b891918a22ee462b80c70cca0b9c6298dab061a0a5455e445f86360a92003ccf90335001600290eb000d0dce42887e8800b001c0c78001000a121c245848f09120dcc8594005838a001c0c7807b0002016c38f871b0e3200142c883730fae02a43b9877510a220fc3c887b10fd21e14212845f1b9235fc03490750a0e13e46cc8d030b5a42d4074808505ce031a22fc4251b36366469484fd0876383a229c08708bd0dce38d867505da01a483a8cd31bfa00461ba88de800b001c25184a70fae00142128d9a800b01ec0e2805b01521dcc42887e90f621dc44278765093e128c06280b9031e10946c08e0d1c0211442268649000a438a003c18f00f6016c38d84250aea09840088df71b2e37c40e3806920ea37cc1b987d71bde02a43b988510fd2001c8ad43738e320bb434786a5229d098638d848d0912446a008c1c50aea))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4c363836f0e3e1c6c38e80f501ce031c0408481060a37cc85f890319bd0c1638d8375118e237c47588dd0cda111c1a98d9c81eb1b4c363836f00021c6c6538c9d196640ac07a420d85da1b4c363836f00021c7c38d871d195236ac6d88d8f1a36018c073835300221294063808111a6233c0cec481088e2332008c6c70da219a428a40079b52001c58e8011041a12a46d48007163a08340ce8507081600440738065053a1c6c1828df31ac642fc6f789170c92031c3a28a4b035a337a182c50708162c7489683750aea0c143ed80a6860b0dd428380e700ca1c6c24a864911d22eec4758541060a031c6b588510ee602a4066874519d115d61ba85070816039c032871b1ae206bc46f80c70e8a281c0d68cee8953413c0b980e700ca1b4c3638367029e009418780c6833b1b1c36786210022039c0ce8df31b2e37c46f785750bde19243f4419d8d8e1b3c31080e700ca0dd40ce8d9d1c1a387c2f78ba911ce0c2618880c6833b0dd436386cf0c42067427e8285061219245e690d11b36178c6d143099c2e38942138e2c833b0dd438c819d0c922f643958d4c833b1b1c36786211c2e38a42a08285033908360038da90e3e0044184820d094614042d29042841b00440b980b3095215ec10682850642377c36386cf0c42200c6cb8def1bf2434432486971905200e1ba8def100319243c8d14117a90c266d48007090e0a7489683090a0e452c3c88d9d1c1a20ec6c68e1e8f231b1c00386cf225a36a400883090a0e188414e87911b2e37c46f785ef0c92097c3f4cd0517991e461ba86c70d9e18848a584870f2219241828bcd10a21dcc05480db1ab217bc6b34791890e02cc03286d30d8e36946b8821701b602a43b988510f221ec414c82ab2172065c07680f11a2205bc1b3814e86130c246f98e1b1c3e0dd43edc72b17f10c2638f85a9090e0a741848df71b4238a46b5805f01b6466c18243098e3615041848d631bde165c3248c4686131c6c1ba856d176e165c6b8419d8e360dd42b68bb91b4a179c716401180021c6c36786c7194e32cc65d8cc506ea19245dd902b0a0e18846a58cb8800f36a4032800105da0c2407480070cea031c2838017033a004464f419d81d20194867401180021c6c81580111965001e18482ed00021b3c3638719094a001c64f904f050a1f6a003c4a71bbe379c252914b090e0c246d4829d225a001c42887731002067405447db86421874345419d8a82121c25c856e800f150425284a7090e02e4074871f0fd2001c0b9819d1be20f4c226846508d2337c022809d20820c542d2820c833b129c0ce40078f621e442a08001000e32ca184c2ed00ca0a74000871f0e3a1f6c0d28d4f193e34ec07380db061219d4063850701020bbc2d48d510902111c2cb89048fb70bb46d4829d225a1c643ed86750d26141c2f088031b42386c6b5805f042e1224429c0db16a9200e38f85070b52102c17680650002200c81590bf0a82039c1ba8d691192031a401c71f0a0e16a4176806500021c6c40183751966358c0738597122a031a401c2ed00ca000438d88df176e031c28080e70b2a32f23edcda9053a129c18487db1076200c06d8d6a9077036c6b4480386ea1c7c2d4871b0a8212e45db47db81b6358a0cec7b10f221504003c375033a001a3d1c00101b632823a2c0e70616455a14ec29d05ba0b6c6cb429d853a36aa184c4a52296129c243912d01521d141e483091a8e121c252914b01521dd441f87a7094e00043c08cb31b2e37c414291430bce37e23c0c34f01ee377c3b0c5411bcd0c2624384a5229602a43ba883f0f4e02e41768761061234fa3b0c487094a452c0548775107e1e9c25386d30d8e0d9c8628d971b3a36842a080f6833b003410b819d1b3a15046d04749a30e1a2a3a2c7771056200c2438db11a8236d46ad85410b2e15ba334c4a70ce9192e1b591ac88c7118c69b40059b8a369c3248dd0800300040028d468ae316842884497a386125c6d34001800243ba231c6491a350ec66dd85ef1b1d0bbe38f871b0e3a020c0408087199a12044818d4e853b0b846c742618392073469881a91aa1097e6cb8def0e361b3c36386211be217bc628400581ae00120cdc05b173d063e38e916481ef1e0433440a78e36446a007c48700da424c8864005800a063c38d86d30d8e003c24380a70916123c2448261216626ac3d1819b20ea141c6f98d9d01ee43c20cdc48b0912121c38d8e0d010e118c1eb88d481ef0dbc69580f586ea0d4c5a0400f800a003c18080050e3a003c3558425031e01ec02d871b01ee03d48c8829d0ae207140548775107e1e140cd869b05de2ef454683750761066e00780f523220a7403d805b031e1094002871d0d5603dc2b881c501521dcc42887e90f621e440c6871b04bd03d607b80050e3a003c3558425031e066c32581c5038603d455e464b801e1f5c07b80050e3a1aac212818f00f6016c3258def1b2e15c434d891b010a17842f48b5505564602325c00f0fae01ec02d80a90ee2213c3dc80f7000a1c74355818f0e361c64325869b18be2ef41c883068c97003c3eb818f084a001438e86ab01ee066c6d2843b1c4a14046cc8d368ae31c6c6f78df11b561a6c83a876084bf42cc6dd91a304be2ef4258844c85df1c6c38c869b0e56317a0cdc6cf0d8e385c310891a81ef001438e800f0d56) (ReplayFast.packedGroup 6 0x34541d88cc888bf356c6c78cd71a3611a40d6835313e1078e36986c701ea0dbc053840b000e000436881e308be15d407b902b008a4104287457581861c64060868f0636362a22fc71f0e3a19b4240845f06ea0674254c3531b29117e38d8d8f19ae42ec234835316c503d600380c30e32030434780b51c0e001c0ef81d1014e102c03d829d01ea117c2ba8da1042e12a22bac1d10a820f2407b44a980be077c0e880c101861c6434985e1037235bc4298d6a88bf1c7c2d4871b0e32356c85d8db50b2e2dc46268395176d0ef66748d6b076306b42348a0285df1c7c2d480010e3640ac65f8ca10b2e2eda0cec71b16922d042238b3c81eb053400340a79baa1b1c00380c30cea1b3c31080c1016a1b4c38c80a71b3a387c33b819d018619d470f86770d8e1b3c310871b0e32077c70d872b17a6315c0c88a66814f001c06186750fae1b1c3678621155a452c03d81b9018202d4369826106de0bbc0ea83bd014e0a4c15d8d43054a0aa4155821101ea0ec46cd8d191ab2354c6b983d301e606b401e80cd0026200c04743b186a634a468a8cc90bde03345aa40f580020ec407a8d9b194e178c1428da281eb0ec407a828521a10ec638d83b081eb000465c8c99194217bc0d689f8814f1b1c36786210022029c14280f51b36363c6d183750c9235921dec6c70d9e1884000871b198a369469b8e17050a0d4c71685e707632d1c5b9819113f10bbe1de82618d8e001c36981d103be0d9c1e4876101ed06761b78d2b06a62d1c5c08b8506ea0e443328db116b6117c5c140f586a615d41ba8d1a814f06741ba913c8023000465483750951001e6a38011000e021417382a90042000438e80a7196637bc07a840b19a60a1417790bf0d4e37e434b829e81eb001c14980a7175a0aec6be803d1b2e017c00891891bde37cc03d808505ce0aa41088df107a617bc07a8d2301e6004c3a188510fb2417207acd97002237bc6f885ef0d8e1b3c31080011966001c1498bad1be6021417382a9005600846a1871f0da61c741b3814f090205bc0b98469198e28ba053c07b0022001c04282e70552008415282ab1a860aec14986d30d8e1c6438e81c501ea102c66983b104c20dbc17782850d4e1d9c70e8d9d1c3e029c34b85e50e56322a3b3c71d0d4e1c7c240866d0ece1e043da8353053e1a5c6d147818e3220ec5c3866f0cc62e2a3b3cda506a61d9a177c6cf0d8e0bba3b3c71b21b206bc2348b628763000412f8cba84c3001c04282e70552008407a8cd30056350c36986c706ce053c0b781730792331c3c0876684bf00046628495194e017c12f40f5838a01ec00880070da61b3c363862104c20dbc1d88d9d1a56387c33b835301e90ec638e871f1a86120404282e7054a0aac15486c70d9e18848a5821105260ec44628d950e3a1c7c240871906a633246948469174e17bc1ca8c2c918b350c1498719107623244628d5290771c6c41d8b7291931c642f78ce1118b11a45b3866f16d120ee5c0844716c90ec603d8d3721b242f470b80f31075098636380110d9e1884556914b000e021417382a90056008415282ab1a860aec149871f0da61c7413084810762039c0638367029e05bc0bb81730af6331c6f788c51aa6367c6ac8599145611a46ef48c59bb635846f185ef0b3229423b3c71913fe27b41c889ee84c30044003808505ce0aa413086c70d9e1884000871b0e32329c6628cb920561d9c65f4011800e021417382a900021b1c36888c5094e129400888c9193d004600388c5094a129c04282e70552000436386d1002232cc464c2610a29231604282e70552008438c91750d1d004603d8011000e021417382a505560aa46a182bb229619a488683b104c223146ce8d2b19c60b841a980f301a20dda462c6690d8e1b4c1b7914b00f6350c04282e70552084415282ab057619b407988c50a820c5407b48c59c22361c674883b87a600f423480d10126004c401cd070ed119b638e871f09021c6c38c866d199211a45d18c21072a2d8a1d8c00104be32ea130c02b00421b4c36386d106ce053c0bb850a84bf00046538ca519320b840c9c03d08d20344045d15f0125001e36786c7000e004458e81c503862af46f98d971b5637bc69185070c9218846f8825f0bde064c5e64011811635240e482610022344a045c1c503862af469180118a0e19a2003d12d000e004458e83b11baa1b4c363836f053a1c641ba808b1b3a34ac70f805f042e03cc1a98b4f169219bc3f4d1bb04c5022e36986c706de0a741ba84a901ce022c3edcd9506a634822b6c7b5151a15b46f747b58a8219b41a98da081170dd438d88c5118e2d045a4844908c6192422580f31b4a085c6cc813f0f0e20ac3a587b500260a64019808b05560264677474593da0e4c500457586a634a469b84631a9512a60008ca7193a44fc66243b180222c74003829d000232a46d58d8f1a36017c0798353027e1e1c41587a904fe0c166ba821304b50bbe1428618841b1c6c38c8db521761cac5ba419d8d9e1b1c6d78621076203d61b88b4680231b4c363800706de000438f871d05da03d40d28d491a9e327c69f8d1300c6039c1a98011094a031c040819d05dd03d617680070e3e1c6438e820d002201a420584a50d26180c07a8cd3010213e424083051bf210e46fa43058e360dd446f88eb11ba111c6ef40f585da)) (q (ReplayFast.packedGroup 6 0x350c38f871d09020aea003c00503521b4c363836f000e01dc13f87d701ce0a740a88ddf0352078c0c681a508c607242548d95027a1e1c41587a9218a0c120cec6c7033a06a436880fb2142076c046817d0a1d0a76046819d81061c6c8184077800a06a436986c706de001c07382ed050a0ec418c9183079200140d486d30d8e0dbc14e8ddf01ee018c0d481e3031a069438f871d00fe11242238da91a420724254819d090245e40228d95218a1eac40280770ef21e24054813701de036c67a43b18e321d2215dc0f71bbe111c69084a9033b06745a841e380ba017c68c4007831a06940d4808300021c6c38c8ca71976328464e805f05c201fc0df8353000e331424a86491952460c15d8d4305ce0aa41558ca5193200ac066803d0116428422381db16ea1cac65f400780fe017c00082ed0f4612240548775107e1e9c00382630422085c1548ca8800f0bb400087190bc21a2c34986a5094a33042f38cb8800b351c6ea800723221b4c363871d07620eec1ba82ef04fa09d41e382c91bbe0ef4357845f000a15b41b481e28adb1c7435786c70d9e141c30b8def17ba2ea2002cdcf000a374434b8bd488bf0bdc8b643bd86ea1c6c6df8de70a822a6c1568d7a8777302400343b1800e0e7613c82ee85fb074406342ef800232c20f1c1e31bdd0a6606c80cd19b1098606d80d119a1097e25282fc84bb021481340079a8e001c6ea400f85e61a4a003c00f000e1c7435586d30d8e0f1c6f78dbf06ce0eec34d8719173630541ca8b5e833b1c640ce839116d1078e1ba81e2841b198c62b41938c9238a203bc15100ed063e02f825c814f021438e90fb054900461be8a00801f00440078dde80231c74003801105e61c648b3400f8e3a001c008808505e60a94154821b059e003c0708021018e129c3b08260801f00441798085054a0aac0039105038a01ec0538d9d1b8a35a402f83bf01b2003c86140a7800e1c7400882f30e32459c38e808505e60a94154821b059e084401082ab220a071403d8001001e029c25380c701be083465640a7879644140e2807b0e3e1c6c0c7820d01be031c25285a92296064c6ac80a71b41064e03d81c5220a064c3ba883f0f4e1dc442787b90e3209742f0868b0d2a0bbc6b580d9236d08360008ca71942302c02f83bf2185063e38f871b0e3235746e585410b52165c5f98bb707223132008c01101861c6406086930d1e001c0c740118022377a07ac0e5011b018c03b40119b2a001c0089105038a01ec38d871900be023407a84a70b22168412f820d06ea085c1ce82ab1b7e0a643db88050ef212248a4439d81ca455a106d1051b4e36cc06e820c84bf129c38d87190b2216842b491050e3e1c74165848104be12241ce8cd919ce03746cc8cc9084217aa1cec48906ea039403180d108d2366454b82b1056a34748b48d7684bf44146d38cd71b66033c106c48921ca10846d740f580be44140e280f504be0dd410b82ef0912039403d8dcb01ba0834054425f85de36d207ac71f0e3a0b2c24080f506ea097c67482ef8a82098636986c706ce0f1c07b425f8e3611a454b8ba3056215046e540f58e361b4c363871919ae36d42a08469174630841ca836716c50236003801100c6441438f871b0e320f2c04680df008a03d425385910b5a14d403b40f581be017c0e2807b01ea0dd410b8193041b1dcc42887b1053206be15591568327122405480dd01b6357207ac71f0b521c6c6d38d5b1b6a029e1df85410b2e2fca046c00707961c7c38d86d30d8e1c6438e8481011a129c2c885ad09fa0dbc1d8408d8e3a0b2c38f871b0b52029c1ba83bd0a82281c5d18bb717262a6c04681ed19a1029e38f85a91b4e335c6ad8db508d20efc2cb8be0802344140e2807b0002329c6548cad00be03742448375042e02a43b9877710a220ac3d887cf05320aac15882ad19323294040804f0022038404c401186ea0714000871f0e361c6465082ef077e129c2c891c50b5a0d4c27e8c9c800f001c05a80c1037200446a48d4f1a7e01fc02f82e1014e2c746aa82bb1a860a9424a8d3d199a0aac0c940a79a7e0b8402f8d4f00fe06e406180c1016a1c6434985e1091203d46a182a9199a084405340f59a9e122406080c30e321a4c2f08d3f037206bc06880f5199906be170805f19b900460088dd481eb030c38c80c10aea1a3a053c0d116a900466ef8007018202d400882a9005e0a941558d4305761b1c07a80a700f606e406180bb0d9e097c1428619082d004600381af0da61b1c130836f01ea1f5c00841e38c9246a2008c0110d9e1b1c38e82850d4e18640f1837510021b3c36386190e3a1a9c6d28d371c5a0d4c5a3862d1695078e6dd8d8f08be17946dc41af8da61b1c130836f01ea029c20580070372030405a81af05260aec6a182a50556102c03d86cf0d8e097c14286190ecd06be0f183750ada06ba0f1cdbb1b1e346c1a9820c835f1c6c5a48b410c9206ba07ac0a7000e06e406180c1016a1c641ce86930d1e178407a8d9d1c3a078c695866d1c0e36c2336c35301e60b8402f82170fd1078e21c85011c3103d600380c30e32030434780b51c0e1b4c36380f506de001c06080c30e321a3c0f181d5076215d618c8d8a88bf075403d81b91ab6363c68d848901b6017c1a9882887631c7c38e848108be0dd40ce857506a635641d88cd48aeb) (q (ReplayFast.packedGroup 6 0x1f43d78003053d1f5e89381388fa7435c03747d187b60f6436d47cf875a0ebc17c87cd8dfa15f42f547a9819e00f415c87ae827f1ea482d813e8f6f1c141b7436d8e0a0d9a1b2c3650d9a0db23dac2ab08ca02723d8c0f3027d0a7e169829e8f5f01e4898408b80f2022a3d5c05f16a91e9e06691608f4701a482b47a1808e02320cdc2d503351e760de911c8a1b1434287479187ba41623c7c2d7236d1e1e311906c857706f415d4785837a30423c0c079181d1dfe21d90608ef71c6c828406f80b601ba0cbc07b032d096e02f825a812701e4049429b80fa0a6a0ccc07b0331023e03c808e889f01fc227440d80c21032131c05f04c504fe02e813e8273017409c413b80ba04ea09ec05d027904de02e8136889b01fc226445180fe1142048c07901211de6423881c8eef211c4094711907e1c423bac83f0efd1dce4278d348ee3213c3f34767901a202a3b0c80d0ff51d3641b88248e9720dc40f4749906e1f923a3c83710291c4e42b87128e87215c40c473f8fa6201a39ec7d30fe11cee402882c8e7320ac3ce46a590a21a9238ac8510f411aee41e86ba8e2720e435d40138e96004a388c74700251a963a180128533034c02d829887330dd40e282dd07311a5e37b87128cef021483f42a1810a0a8233ac6dd0e2919b6029907688b7021c22d40a18102028204ec0810139176636f85d886971b8c1a5445d810e1172230c08708c109c603382708553021415442a3810a0a8a152c08505490a9e04282a68cd31c6439f464b8e321cea2f5c7190e71177e38c873c89db1b8427645538e36154a2aac71b0aa9155e38d85568aa31c6c2a8441780d2105a0a7c065029d026e040809a8133020404c409f8102027a2ebc6df0bad177636f85de8bb71b7c2ed45758dbe1772279c6e109e513be37084ee89d71b8427544f18dc213c21a4c6e306910d36371834c8adb1b7438841a38106068a0d0c0830341069e04181a68ab31c6c2ac40a78886029a254c0852135125e025904088c7019c809445f800232fa225c001197911260008cba8797000465c43bd800232b21ddc00119510ec60008c98860b0004660429f8f5e0a6a14ec6590e4d0a668c7806e84c30744032816d21bd097e06a8c4e841b197416441e3a2321ec20d4c65d08f506960228063215106760ea85a1040d06562c884cb0aad064e40287d081ef0b8402f81c5238a43143d3883f0f9902a67c383531e49029e00286d30d8e029c0d4864a814f00141758719014e0edc06183af0e361b3c36380f7015231741778321050a1a3c62c8619032637ba054c0f7034a00141758719014e02a207bcd47000a029c1758719076e0bbc06183af0e361b3c36380f706420a14347819481ef0014175871901530edc0f08760814f001417586d30d8e1c641b581dd0766029c18a90c8814f0bbc00282eb0e321b1c369836b03ba0ecc36780a9014e069407b85070cd218846f783210e361c640ce87910e3206445368d0b14d103de0d282eb0e3207741d982eb0e361b3c3638719064209fc14283b10c3237bc07b8541033b317414f81938cd6314207bcda11b6a33a46c38e2705b60ad42f2893681531b1c369836b216e00140ee910a814f001436386d306d643d438f871b0d9e1c7405385070cd218846f78b1d0c92363c6ad8cd71b5e06b42f78a49088e120451740a78e3e001487a82eb0e321b1c369836b03ba0ecc38e80a71a7635446a08ccd090216a42cb8469174a0a5418a8ab2814f001487a82eb0e321b1c369836b03ba0ecc05480b9014e356c324891c814f1c6c05385411126237c0d68cd7052a0c5445140a781721c646da8193014e33a2054c00521ea246417780e70d8e1b4c1b581dd21620bac03f80c7090e03dc6ac8d6b1ab6334402f82db0a8219246f784a504c2359c054846907a61dec22687d30fd903de00282ef05d61c6436386d306d607741d9834f0e361b3c07b8321050a0ec40cac6191bde0a7c332820c81ef0bac87a89190e320ecc2a08da119d2017c0668194814f1a3c0d6831b11362202003c765109e1e3a002cddf000e45fc00240079baa001400382ef00fe063436986c703520da40d283c701ee1124053919104ea125c0ce84971b7e35840e4805d01b20efc89090c2833b01fc0d48d151a3a0eec1df825e814f00140c686d30d8e06a41b481a5000e0f1c07b844905de01fc04181e30fb6441405390ef018202bc0dc82991b7e06746b090f901b20efc86180a916761dd414a883f19f61e1415d419d833a001214cc1a91a2a347406c906a835f01e406782b9007a023a053c3cb0352078c36986c706de0c1403f818d034a441407b84490896111c1dd90ef018202bc0538d591aae0d4c5c490db0f5620143a691c101de0a72053c1c9220a06a40f180a722f20ef406c83bf035e430a053c299014e117c1df8c6b2185117e66c8d771b4e0ad401e808a877b078c6c88cfd1aee46bc10990dd05750eee0d48d151a3a345c0df80d9077e430c15582ad2306346a182c001196632b48bf82d70609097e8c8806111f634a412f8462860b01fc0d48001195a302c64e8ca100ba07248bc8c9b01de054c87781db197e124c87342bb81de054c09b40078002001c13c8cb08327064c6da429d8082004a003c00522fe001a03bc02d0032101a003cdd5000a06340d486d30d8e0dbc0d283c9000e) (ReplayFast.packedGroup 6 0x223636b834a910b021c041855d098a155a196c0b5116e0cb4012814f195a2212443c5fb0db522161bf889c90b7064479e484d8cae0b2a398c73111ae0e444654731871e0e5448043578e4a02140408730865b0cb445b8ca906ae1c94040808506fa1cc444047598996161c2ac4731862a0b2a281c24105990d5e1bf88b6865f216c442432d804a02d40a7873109fa140c0b88517116e04d4196832f110e0d5c1c683950bbe227a197c8b7004a02d40a7873102e221340ba8758865b0ca4197832d069222ca426c91510990d5e375835690b732c477881b11d75213645b837f11251cc645b888d016a009445b814f026a213410085a7197a15a45c1837f0dd60cbc44f83950e620c96192885a910b32cc799484d910a22dc09a8b4106fe221c44b88910a3621341c688da909b1bac19783568eb3064404080831e623acc0d98eea86af0d5c3868759109922ee13f83cc910b02d40128915116e053c05b826119760edc65e88bb110a042c47e8c5106fe225a628c51b06fe224247ecb8306fe22442608c509177224c1bd88bb024a23f465c4cbd8afa169a65dc261079232a2442c12506fe0dec4424ca9911a22da5c1c37f110d22361bf8379111924560438083121b132c2ab48fd921a146c48a48db810a020c7a08fa506ea3f4a463c37911f922de44588c7004a02d40a7813511b632b447786eb1952145c0b881750e1a21043e388b717060d5a45bc32906560d2445b4ca991b632a41c58ba9114132e604080831e823b6c0d68f50995302d4012814f11b632b447780810106080413088e10a4a32a2659ceed03663ad2658c1ab035a3aa246dc025016a053c46d88ef195b1bdc29b87f691bf15ac46f48db91b6231c01280b5029e02dc1d68cad11b6231c05a80b7075a02ac040808304c2082c42b88f107263cf476981b11dfd32b60408cad19660e3c6584cb39da606b47a64cb1995a02041c988f110ae23840f68eb903623bbc0b885251ea132b60418f311e7a07b41c7839311c2215c4784ca99e0a3d040d88eda994f014404e4ca5828e130c84e84ea844f089c11486da994311748a2855f1711327e090834c857b038c15e809c993b07640d04c9b8dda1cba64cc0e91923074c0634c8b81d207540634c8388623c02635cedd00763c2262fc3831809215642a88408a8b13042a24c5da0461c2a627c065189d17262d985c898b311a42338eaa98af21143274c538d3e1d544244c51a032210c3fa84d6989f01a42894c4d894a17aa624c4f907c217ac30584168fdb19243f64c47806a11a40484c2d80a604ba610c33d0675305604282f1018d304617583ac981f395c3248e528f270174873419781de06c40e187d70f26065a605c057006130262de8bf98e061b6a0f1c2d305fe078c8704bf38d360c1a411c49d10452f860de912502792f7617583b68d23129c3484bd5a0361cb25e9cafd070e2aa25e6c201177f15842d64bbb97760de41bf837d048226fa5ddcbbb14020e0c12089bc97770e141c5824115292ee6502838517212ede0f2859a975b16c42e34ba9862a0f325d3c241068d2e8e0928348973f15843934b938ac213aa5c4c4cb0aa504ce07d81a0825b04cc00c812c970f19943974b83871a0f22411c3dd082d1dde3bb88228813194c3574401880200742044b818dae15d25bac6f70fed1ade3fa88110b8a1adc26a4b738dbe1c9a5b8c4c509e12da6127834a96cf0fe42784b65828e2d8e382851496ab1c141b44b49898613ba5a3c24906990f6636a85d90bae015c1ec84029683130c2764b3d86620d2a58ec3f90ae92b7e382814706d12b5e3718726957f1c140a385310a1d2af62dd803095670c841e6429d8dbe0a72556c5bb0b7200c254dc4c50aa11a0e34180c6951b0be434648e58a5a169244cc89906fe2392536c31b0d5529a610d82a2949701fc03e8650908b21144114a49862a0f1a328c5b30ca127c61789184892b01fc24a87729357020407080c6926f157c2ab481b903617d248fc0510135083e229914507ae083a0e2c1c50386247a0e2c1c51e26072c7a241c5839207140e68f14923f071c0e28f2a923b447c3b2491b8366023a48cc045013516162c2891789961542482c1d7020206823ccc08f0f3207ca481c105034104de0e48353026d23ee265855b0aee1542475c0fb11d3073c0d047ed855a08543f646118c16184436d42c38b821b6a160c0e922e2013416182c1013620f4473c56511bb1b8439348d587c20f7c36d40a981523f42469c7d10805233e26184ea919b1a042f548c986620d1a462c48d0ee5228e0719122913701940ee80c690af1bf42be85de83bf077c0a74853a23e43ca0b6c16d04090bf603282fc90a3032c01a806e909f1954393484783c220da41fc0e7011920f6095813301fa0d1a41dc05708051e66338879890731f442034299806a06b414c483785f2412a416cd2f03e520ae23580909053119420148258aca13b2009c13920b6004a40fc3d508052076017840490331b7439348158ee643ca409c13923560662401c80307590b161628726901f1594393480d894a094a405c2ab0131201e024808c900b0ebc1d686fd10070be42f548018dfa17aa3fdc0f9029d1fc60e180f302711fb6169880f05351fa639b82f907691f9e0158103069209523f2c5d5080d1f6e2ea829f87aa101a001c2b105a6)))) (q (q (ReplayFast.packedGroup 6 0x233e31184f4917b01a40318e7e90eb18bc31a8637124a248c43a8928912b10c480044ad8aca233a09ec7e510d601a409e84e710fa3f8209ec931125a01a4487851f1fc2008c00a840710ca01a4033806500c6016481e8e7f1a263e147918f4f01ae10f40de8fe508be3dac56d875d0c8218ec88f8929124a04f42568d3090fb1f94498892d10d614ac4378125112a0e2445e487b887610f4806486b90d601a4781487990861fd426c48718aca130c278486b884a018c720480b87d216bc2e685c512451f962c982328f4f16dc2ec479d8daa1b242884767803e0054095476380f61e9a30fc7011a5d186e30f86c90c3513ee2b28b4089eb13d421b841f1fc913d67eb842b1fb9117e01180150fc908ce22f893100d2019c03280630046007c00a8021097202fc6ec8e7f1f0a3c8c7f1843b087a34f47f08fe504663c0c273853d207a101c0a884fb09ea3d3c2e185cd0baa06f436d8f6b00722b6c109875d0ebe447c38a813d046a0d3c610423380d202fc0318e7f1fc6019479180671f0a12bc25c84b70176042c0aa80ef0ece1d743af8763223e19c43a781371f9e1e7476b880b046633d40c04233817e018c0348e7f00ca3c8c0aa810b0465202e03480671f0a02b400a8fbd05aa202c181479d80c601a473f8037021602ec032802101221e040d982ab1e9e0a8467a8fa105623ef23b3c06300d239fc01b80651e460554037447988f21c9a255c5d30e4d08ce218843d087602fc25584af097212dc498806910f621ac38788431082212c408901b0ece166c3ce887110f221f429e8233200121f6261856516cd21e6806900307f214f243ac6390e02341a3cec8791a8e21d43ce86610cf621f4488c6e70e591e7603480670e0218842d785c48f0b0d4c1708be0846701940348f2f037a019c7cb80210b8617547bc803915b6084c3ae875f223e1c543c2813d046600241a982ab0f3a3fec16d82a11f6902fe25b89310842108c2128419017e24ec387884310961fd43b38bb7122213642cd810b03ca01940318e83030214f25dbcd5b084a10840318bb71d05356e211842500c63a1a05fc4250846018c05f8e869ab3008c00a86550ca6101205fc419084a018c05f8e7c889b0f4c2264d37838643a269ac0bb003e427a46ec6d90a2902fe0118015017e190420340bf9a6a108422f88dd1a6e02fc6abc6fd1a5d02fe370845f017e02ec2c88d558aba1c9a22fc0bf0176018c38c871b0b22117a46ecd3509c623725dbc419084a1b8403182ef1cfa138c5db87271a6b008c00a86550ba610125dbc4250832018c73e84e700ca393472085170c4612dc498893b0e1e212c3b38bb71a6a054c2cd4bb780ca018c5db81809aa7195422e486380c601e403f88631c6e11c47404d518f2614c442f4d4f9a7a39fa6a6c06900c639fc2118e869a971bcc2b64d498ca6175a6a3c5b10b89350e18d83cc9a83157c56b4d3f886205547904d2380ca018c691493196ea14bc68b8063004600543218d3f080e24c44878d41124524c601180150c86101c25b864500c624444988d4187de39f269fcd170c86008c00a840700d234f621284311fad34ee03380631cd134de03480631d4210948054d3590de12dc43c4d3195b61d7412c87729a5f01a403284c30a2134ae741815b1c99348e6908d231c8201940318d2982a63932691c0651a42018c72f4d219a4205640af8ee89a433bbc0aa8f16827f04fc1314d1d8176054405682069a3713943934d1982b23d4a68bc6f70ad9345637c856c901f19544074d1380d201940318f231cfe05647a74d118cb6093c685cb81068d341e0348067038f16dc30e41998e0a2352003c0d1038e06c42a0882b000e0662682c2131a070b8c0c74cfda0aa105a67dc4a5082d33e605980b10e6e1a4a67bc3d708b533d607483c3041608142d08186833303c40d881988f671bfc325429b807a0b7c10a82b50e221ecc14d454d8a9a427a3d8c1c30f612b3602e81cb159933be0708098902713341f286da8b0b015420244558abe11542c240f3838603cc0d5815310252d2e375857d19de405c3e18b4a99df215c375837f13fa0e8c80b4ced8dc640da51cc4a107ca11724cec57d11c925b64b6899d129a044451c499d821a044c4ce496d92da27840878b1899d3210c40885c499cf19ec37d85ea99c71ba43844ce18986337e38286da99bb0fbc3e2c5b30b891f0e37f83a30bbd1ae626585511046145235ac3ed0c6a17121a1c6310d6a1d1c2e386b10d721c2c3e183428d6b1f1442483430d6a1c2a60ac1d318293366373870899af0fbc35b4cd58e0a142a669c335023e0d2a668c6630b6a1932666c3c719930bec34f4cc79cd23e0c20f8f84998b3df47c386491f1d32fe65f888099830204042865b049e0b3265fc081010a0c5465ec241058d222e120834c8a7714ec3fb4881910222841c5888a99773ea476e82b11f8932e615c8ec89963157c6584cb38dee422214cc1bb05311bd637a856c9963021c0408029002e32c4203847c9963021c0408659090132a62998b7491030df44404c51840206125c1c20107991aee35d89158ec21352480c6530e4d23f67778eeb035a3a9a440c37f1101236e12282c691af0204042831b1099232e39282ca8e7715842968b408cf319e439d8acc916f0e5480f48b38ab6081a449c08701021202448c5b30b8d) (ReplayFast.packedGroup 6 0x180c67d4221844219da0b6c1d101c205b21e5c8b3213d0f0610c827084b71a24062868a846b084c12d82350e2a1e921aac05101310afe025808c83e71ba42d88ce90e1504f62f78d02811f06cc04741378aca13c2079c4c109a902fe3ad872c817706d40f940ad8a9e427a02cc6c30d7a145200fc1bd003d008e03c807f1d8d00862a080f2803f03643c9401580c600840328015084a393200ac13d002a0554610801f00c6005409e815505de32bc43c872702161cec3c2401f802a04f40858d1d1a450056010813d00ca018c15f8e4d01de10fc20c848b1a9a39f405f81cb06aa39d41e080150796018c15f813d00ca3934077843f0042106473e81370f06007c6a680671cd232bc177805900461e1422f8e6704261a941e98e8108da1c9a011c10b017602b439d8531040d005603182bf087e008420c8e7d1a9a32bc1778023002a100c20284e3095510de29c820487970afc0318021083239f403c88631c6e1194697435580c6019472680671cd2008c00a82d501ba1e4c6a8882910c502fe00f82bf00c6008420c8e7d1a9a108c21f851700ce39a403480651d0a168405f8931125a0d544688365071a21f449787370e6a3a241b585ef0dae18844924355926224b40318e8500ca39340338e6900d20d4c1aa8e7b10fa1c2449788430e6e1cd44088e890bde24944058620826f007c15f80630042106473e8d4d084610fc28b813d00ca393407780671cd201a409b8e7b017a3a142d080bf126224b443e892f0e6e1cd474485ef124a188436b880b06d61d1c468884906aa1c2200fc2bf00c60084245813d00ca3934077810b0302397c42f81bd01b6341c3eb801e878301041408e66803f018c0328e4d037a019c7348059003e1e6c8a881f305c206ac5f08e7a857f1094010425f9fea3fac3248fa6846706f409cc0ef027102f60e58138804301a445e8d3d117a01a4010843d1fc9008609e806500d23c8c45e8155006e035c5ea88bd027a01940348f2302aa03bc416843701ae08cc2d08fe3039612341e085a31bb2018c1e580211f7a0f0c05e8726804301a40338f8500c6016401082fb05aa0afa119c8bd00d204f40328f2302aa035c07780671f0a018c02c802104663f8c0e5848d07821f047de82d504be1d7415fc77300fa01e47d08ed7050e0afc15047c1917a04f403280691e460554077882d01ae08cc7f181cb091a0f0405d80ad0786082a1e0c06500d23c8c0338f8500b20d947e782e106a621843e0423380d220b40328f23086e188c28b80671f0a15a44988233125a21bc1e0838d06a60d9446843c180d23ef40f28fcf078623dc1e087d50e1d21be45e813d00ca01a47918155086e15a4119886f00ce018c17d82870a62117a21bc8bd00d210da697c0ad002a026a047c2b9011d02f605e80ad004600546ac83270cba196c202482d80d23d3c69788bd01a604f401b806900ca341c4168f229a0f164c6834d2f803e02ec09e81a1035601a479f482d837a20b2689c2e305b63eda683c597046533d60d980cd012121e601180150ac221e2003c043000d32962b1884e993b175c627c6d509e11cfe438853c827b1cfc09e8c2180d2018c43a8e7e97c3327472c482d82b220b4037473f88621cfa5eac75d00dd2ede296812a96cf0ae4049473f884a04f40348fd68adf15bc39f878a8ea31d4425e48d991b224ee39f856e922719ac2f9486b85de1c9a09ec86b00d2018c09e84e70ecf390414ec4251e0504f609e806305de0a7209ec86b027a01a4011801509c6100c2b1855f08da34d449d84251e063f7c79f87670a8205ec48985971e9d24ee0318023002a138c201855f1a6a11b42b18e411d0239643b3854102f6244c2cb8e5e92731b643668514921f39fc21a8fd6885310a420d8e7c90d704f42b48c4e884f109c2198e8e887f01a44358437884a10ec7f0442b8856400421f9002885710d421b900c883f107c2158429200d04f64878425027a243c21d80691fc124a616d893892471c14652490f827a21aa43ec85518f921e62b1840290d701a40318e7f08423a0a3f2c7150f7517c615c85e88b3b3a6c20d8e968977195c393413d8976018c742886b027a12ec3f280630b3a10642f8853905de32bc73e87850e4d17c603185f11cf9219605384488fcb22f425dc001027a01a40118015097616743f285391a7a101c3c28b728fcb21ac03485f11a791e160118015080e1964201461f884a3d3a2f8c4e70ecd12ee03484251fc50a760118015080e0a74201413d827a10943f28931125a12ec492862f0be2145c374870910861fd409e886b00c6106473e84e709b2243a25dc5f10a2e04f43f28931125a2194435806900ce0194031805900460054212861f0c4621e42738d3b1d0a393481e853d080e1c0472f81510c72173449486210976198424587851cf6429c39b892e90f304f4212806310eb106473e461f884a24c4496806310ea3a1a2f8c13d084a21e43f28931125a018c2f8861f124a18bc43e8ea28be321e409e87e500ce018c311887d1cda17c430f89248be324c449685f10bde1c246ab884117aa24ba43cc13d0fca24c44968063121e147c491887908323a4a43cc7e5126224b4487851f00c6248c03483e90f0e21e2491c7e5126224b4487851f027a107c215890f10f321e4387413d827a248a44ac8951d31248e03480631a9d)) (q (ReplayFast.packedGroup 6 0x3e8638086db08bf16f422f4ef18b7e3bc225fc3e9097d3e5e1f984f08e1b1b9c3864f7985ae44aa7b5c239048e00c27abc22b068d3d5638290909ea719542424f4f899a3022572c38115c931c633d86a6856f091c1a542b3856e20c4408882111220acc6b24c698e12408c44845c99afe1722632cc6518d231c26e2c5ed11211dde1c38ad4856f16cc34f82af056e1ddc6b2c5b30c9d1f262508d648a8b1f242a24dc39b8a0e046e14dc59b8a2c127a5c50f0a22128c2c84f4584fe1762799c49f08a53cbe12485da9e57133436d47fd88860fa423d47c98ffa1f240794f258cca360a790c6cd0ad93c562238cd09e27190c2b64c698cc631a2781c49f08b93bc6133861c9ddb16dc2ed4ec78ca6368a75dc3eb01e51ede0a387b69d6b006c01784029d57012c1454bf98dbe16dc5fc4ea98c82092c2ee4e5787ea15d2729c5211365315e62b870a9873149461c4e2d987214a44d34b778a322dda714c52517cd389e3748b3496533894594851916413896292851f162d2dae28f8b6a936726cc28c89a49c433d6c2cb900e970b1b9c37586e91709387e2dd823b0ae938762da86630c9d386e2ca85991ead38667aa85971ff9364683a84531b221452480c6df1201385e33289109c2b18dc3874e118e0609b42db863b0c3112fe25f84ea9c1f0f5c2304e0d8c6e18d463c4df3829e14524f2cdf313c929fe33086a893cb29fc4f24e0b8e0616fc36d4e0784f21ab241bc83713d1380681187089bfb16ec11d85d88c73194c2db86390bad37e638086da886f16a421b85a49bef15742628df580ae014c2784a6d8cae29b262ecc5d0f8936d61f78cdd122b245440b49d793ae29ce1c083891b6927261c489c893af29cc4eb4df3870e0e244e54df1870e271a6f7c3f10d6d25de08789769bd71af436086169b3337546cc4de78ac616924edca770716276a6d5cdab102d378e1c589e09bbf1d0c4204abd8bba17641fe8abc9bb70c841e34dd5a32e1aba6e8c6410d5d373e8d286ae9b971c0c1b54dc9899633526e2c3871555370e1c18a7a9b831c140a3850e9b7f0c84355430986460c226ddc63519b91be637c90889b731bcc2f54db5870e26fa4ebc9b90706275a6cfc6e91b3d028633086aa809f013c0504a73870a29ca6d9c387138527261c389c894ff0e2c53f4a73871629ca6d8c04f013536be17d82c89b5b0e044ef4b0387122c0a6d5c76109b136a61f285c09b4f0a443c282ce9b4b0e0450e4da38b6e18e42ec4aff93b20e1457f4da18dce367e313870a9b3b0c643574d9b87ba127422e4d9989421a4a45ac2450591222617c86aa9107220c1c4837b1111220e441837f1169365e239872691ff0efc39588fe9ae71c6437e86da935b07b40f489ac9a631c043104b0b9ae62c2a496c087006204a449648099a62286a2cdc59b10121c226c8c0c3029d363e0ec83b29b1b0e046034d8b899a00c2643c111190d361e18c82ce9b071bbc1c9872e9b030dfc4ee4d7f8ec2205a114c229043617626bec9e3070a2c1a671c62b19c535de31b87089aeb16dc6ba41d783ae431a6bac63b0c2d35ce1c4838114452c2e4f48385161535c6250868e9adf210c3874d6590264512586cd6516191cb6376866b0e5935ae0bf82069ad332b41034d67990639026b2c389070228926b1cf4b0b2e3f0a632c6650cde31926b0c1130222255a3c3c4cf0db51dfe3c3877e9abb19bc80f4d5b899e052c5b14d598d6e210a636c057080d316e636856b18b521561c489ee8eaf1d5c26c470d90aa1c3257bccb115ed355e18a82ce9aa318ec2ec4d4d8cca429a6a3c9e7070a2c22586c9eb070a2c32128c3fd04a215d264dc66b193534ee0e780c68eef1ddc2e34d3590861c22624ca01189134c60f589889a5f0dfc4eb4d23960a2c061c289e0942f2c041c48381142d2c064ed8385160134760f7894095f32be41bf89e69a0f1bcc2ef4d0386f6251267ac317059d2bc6578838919d30dec5044af195e20dfc4ef4ce186f60e245024aed93b60dfc5764cb187120dec5064a0187020e241bd8a0099330bcc3474c49989231de1c2837913a92bde57b837f13c931264eb837f15d10a6e03c829a984313fc6244799819a1e623f3c0f90fcd1ebe06787ae83e7189c0f9408f81b2023a489c6ed12252fce4428cb096cf03745f949238a62248a001c0cf0005066e06a819a8f8302043e043cb839e0f2a215c03d16cd107e20f842a97c31b84670482b81a220aa5eac2eb1931246e01d891a8f1f03643c74bb9807633d23f4c62517591e060f087e88577017415d477b81961e02000c0010ef515360ed854c92cb013c12a49318c7a105a497c45308ba1314496c3d709e11bd625382f3018d18fe31f86f48f670e8c3d9492590621a7a48cc6fd0c9523de07c8019005a101c27d840491a31b5c30e48bda1aa01ba459c6d906d521f625082f30d1921ee25381e10e6e164243cc587171121be1bd837912c9218e029813090c32ee41bc837f142d217e7f68ff70c923ea241bc38907162a0a416c1130a3e25d2414c9490a3e2552405c56109d91f5e319862d0c6e31da3c3c7d70f0d1dfe3eb877f1d451f5e212887a8fab1c14283836a8a9b041c2a647c180c6037c41b478581be24623adc04701f205bc095468b938227241f889c28d1313142a9467783b604ca255c6db0fa2117e2df8030887f) (q (ReplayFast.packedGroup 6 0x1ad650c86b514aa20cc1508849062a294c332874c8d6b1ca41508843102235a452b863d14a216c435a8a2b1b3e271c6e88ce999d2277a6e8c32104822acc10683c71192074c17883b69b3f0a8442188111ad2295c31e8a510b621ad45158833070e07cc5d689df07de08ac51b83470aca1b4c56b4d698642295c37382a11082406c6b4483394ae1b9c15088412036188c4198a4f0c6229541908d698d5219846e8872e9067295c4198ccd14a920ce311862b14a216dc2ec82450fd309243bcd111138d0a866b489c70fd2367c52a82a10ef2295c63e91210c6229443d38a4e8ef318fc2b68a510d9a1b241a385d913be293c11686251ee10a866cf8a550c4631f452b863f0c86294452785b10cd60a8417d869f106220cc40887791227171420c89128543367c52a862318fa295c31f8a510cd6190c5278d690fd2442c34f9115138e08b415c82ad13be0d1c1a683c7079a0ccc8b882a11d91442e417901b193637461c683c69b3f367c311864518fa295a6cfc7e9199a293c1908d691b3e18a431a8a510c7e295a6cfc9c718fa295c8858291216e0ef2666c3211ba11fa66b489c7221a29443f48a55199a295c6cf911a999b0c8411589c7222a446a3f4d10d14a208ac6b489c70cd6446452785ed8c4a1fa42f68811071a20c466651218c5631f288ec4cf0a2144366b489c7221a446e5279119849244461c389dea21b18fc8884d69862a44345278d6904564454888d11114ad445631f8a51078e0e342f68a550c8a1aba2f6cc9b0bda1fa26b4c315059e445452b83c7079a03840e98d68a21718fc8855115a21a293c888c63518f9443618a82450592443452b8c7d0c4617642db862f14a1443631f864322173454879c4630511430e06e848d21851d362d987470e9a43cc2e34d418e363502841c0571d9d1bbe2f785e51fc90c963778325210544263048252a20f072c09c41198f061df408c46898aba1a22794d10706dd096612c85f49a333ca468c8e84a20f0e34386510587860a3a87dc4cb0b0e145287cc6d70d920daa87ac55d0aa143ce6b2822b05260b22878c09b059d43be17d83c6a1d707841db50c7844e0aa2047c03b011d2d9e16c8b668467054c1194ea98c7a431a690c6531d51094632e8250963b196458e47c183c21f0263bc38118ed10ae067842a9237033448d482d8ab6348211ec65b047911fe087882c88fb11fc392847c9a6f01ec69b50e98632090414850e780aa41f409546878df61a1c32550e580aa100a871c33506912d7610190dc8d0714e440546818d021a0a4fdc9fb070a2d72870d0dd0c96177c1e483c721bf0bb464550dd874e0e94063499d8ac226726e7cdcf0d4d30d628f85251869436e7828e8302aa3c9a86cc0b101661a3a86bc0c101861a3a86ac24920a9120e04080870905107620f8e93083a3a8a868c82308f5433e0a5851117be143a865c14b06d5415e81f9056828305041b550c7862219fc35650c58ca60ff475450bf8c8242f632987ca813b037c04e50bb8b720fdc2eb50b98bba17642dc8402a16b194c1ff8ea8a16743d400250a98dae1b241b44979872225e2850c6531ba1368e32086531b4616dc1368f9b0496207a7cec1e107653e6e381861c982f2ca45b6c38117dd2dae5b58b6c847b16ec11e85d8845308a4154412f80aa04ba5c6cb8d182d3d9626683e69e571c147954d29a0961aaa186c2cd059e0c341544d218aee2e221decf711dba0ad47d443bb9a42397c6948e4087630ef41dd83b09ec318bc59a4f5f87ee131c27847878e021e1a65ccf9b19723d7a767c08721413b2e38d90a89d7f3afc7ce8ecf056a3d9275fcebf055a0ae47654ebf9d7e0ac47b050b187260e4454350a9a07e337a7dcc2e70549337e2658cde8aab06542aa4f6996ca3352769c2e7054520ae7dc8ed305723da21ddd0c9222a0ac41dd403f807e20aa10dc21b054d429e2c88cd4a1430f5c018509d8a4a147c5d7509b88c216e41eb8574950b0df41bd8a84a1270c6c1674c37986e0fac612507f85e20aa283bd14700092dae2928b6a8f2b0b743ca506d829a0daa3cac3750f293a6617c869297bf128c20b4b8d97be0e3c5c6461f8c3e397a20ec41d1d3141ae67d86ac969b1c0c81f86da93672d344d9506987aa4142830c0b1015e0eca82ecfc11ede0ab47d24b3795f60a5459b5059884610f473f50578e0a1e1a82ac5d90dae0d1a828c333066a00c281fc337207d413e56385191575412e05880b30d2540fe19c80309ca71a4c35640bf8dce02fa5b0c6b309a926ce5ce839516c1149e72989b30a4e30da714ccd306960ccc0184c398e0a133c19c86da97232e445ffc51f18712dde0a3836496cb2d9429e4b6d96ee2db25f7ce2917de14645ff4e298a3e38a25c8cc450a3231ca4c1c38f13052d4e5c8839516a52d361c98391169940c60a68b62a05703f407f86daa04f074c1d94c1f8ad612bc60f4e278e1631f47135023848a0b32809c38d170d40362958968a017147c295895ca0071c0430c50018a22077c2854ffd8b661ad25c5c6e70dd62e2a7fdc69b0ea13fd613085109edb3d7c7b986491ed93fae3198b389fc716cc3264fd7851e201c1444fd18c5232227e7cb850e113f0e3758c5c9f7b3dac1a34fb78cca314c66c4fb58afa339a51eca3d097917262e480f29f4f09dc1b5479581e21e526c8cf331b21) (ReplayFast.packedGroup 6 0x2aca21ac435195d0c9639181f90afe169a150c6dd0dc62c2c37086e30a3e285a0ffc43903fe145c08586bd0dba1b8437186c3165245543e5863d111e0a84287851117be208c251802d030a458406383250d02192c1d28b6c864b145c8b084a30e461afc0d0819485431b8436e85170d7a1c8437186c3026a051c15083250a1612943558321182d0c9635e83110e4215a42538dbf06490c462c688cc85431b8436e814716d6051428b87cb111e18f48aa81ff0e461b0c06383110a0e208c12985510542198434088891722225c45b909c912f1c8c390847b0dba1b8462d8c1f184a30dc62584471c050a8637086dd0dc6305c18886e10dba1af428385eb17221b8c59483b919c21b8c36e86e116521c84089851905410c460ff85170f96223c1884889828a051c09a851722aa1a0417c8ddb064b1b8436e832516d50c4637086dd028a145c8aa80c706221c8444b8bef1112376a44bc6c30dc21b7435e85170a1615a40a29155028e2dac09a872107720c9434086aa864b1b743708bef0dc62ca419583251721223e35e86c3005202e44988511028e0cb23e5c1ff0a2e042c39187210f9641340418081010e332c240888f095e225a826d1691ba91f2e8b087210f96082a0ffc517209a1c8c0ff504d8dc61b743708b2916da07f45594dd58e421a9c6ea91550d7a1b0c82680c7094a142a8b4c14522c206128b3c04b053d459636f86e1053d458e06187212099458635e86c303aa0744287515b8dba1b843718b21134a04345205157948204444f4432587260c928aac6bd0d8601940348510a2a70c44134828ea29f437c35341ff83fe16b23a0c0dd0e813716381836e970f37145c34c578b6a198c3158c56a29b119c6684daf852636ba2a5c2fb0e990f8e1f1854b2289452e8158030a2930e8c52451438cee154235bc6b71a6945064a5837f1301207600d881ca27f091432d85d8a27b03941034fcb88623f2a89cc56507f213aa82bd057006144de1d187c30f660f241e390df894e437a899c6fd0b1e177a728c05b00ba0184728513181aa0b4c10a8039055a0bfc3f2822e8f530efc16b87a8a25f130c896c705028e14426aac6e10e363552488c56b12210276022809ca25741dc1eb8004957f130c55f51259b76147c70051218e761584296911b80aa13aa88ac6650c9d442e25390ee91874454461910a888b1e9485787150f7a111288cc6590bb944560d9910a9de31c0477888590061444612d868d094e177a179c2f30551443613682889a7343742ef4ccf8aca13ca38bc3ed0b89191632287169997333c69c81b31995333e0d881ab199d442e75c81ab1d65000e0d88002918706c479848af926a22bc11688c2a1df0be434747bf8e721efa695cd2b02ca05647934b9f8dc22e7a838c02b0251409601484048547089c1514cf7893e33da80fc2b105a60bfa809c1a11c37006470d4f7986f62a92790c1db03413ac603e807b1d611d0616c87409e07085415681e29c3700b42024e19835a00f40484a5194a2253c0f78a1c9be3386c70c4dd1808e41c24abc9571802263c0f58a2492af255c52c81e91369255e0f781ed12ad36861eb8f029067194c4194d9f8c5617e26a8c5b71aa135ae0d282869acb195c1644ce98aba21e2666c2010afa16aa64dc14703112eb6092834c94eb0e2453a4a5385ee0f02522c859207e3d52515c05704a9257e33e8618924b188c68b491784923c841a3485da0a200c408d834890b316f4209861c90631bfc19888c9211e0e8c5d1805306d240ec1e4482f8ca609246fe90290bb20d2c1ed8055023600c23f4c6d50aa6155c1f28f028e5b1b64366850e8c4f189c4af851b12b91ad655d8ac70a3a2582313c5290a462ada2f6c66b0c5622da157ca19054217b43f482af14ae1ad43138a548d6b0c843228ab31bb61c5c14881d301ca35aa313ca510cd6189c17d8315138e1ad45158659149e294c3128bad12491ad62328a510c4e0c544e386950cbe190c2b686cd21464442313c3c7079a0e3464d885d0d6a293c321856d0e2e0a4436484970bb50abe3f48a5105421c9450c8ccd14aa19ac313865b0cb2271c5298a2b0b6a1cb417d83c7071a326c42c8821055e193a396c62b0cd61a7c418882f1042406c668872d0886111c2b489171489189e3f48a5114320a845278ccd0c4e2952666c6570ca6271c5278a530cde2eb44218da08fd30a842f68a190e521fa4190863d1566376c14481d304d609b41db47e994321fa41504bad9042359414a8a088fd3295431f87e9149e19642588a2a8fd3295c313c6e70c6231f4420901b0c4e271c18a83c72026294a313c37d141117b650c822b0fd2293c2f68a510c7e295c3738a530b6618d481245ed8e5217b452a8657138e189c52b8bad222117b633585ec8fd3196c3f44bad8c7e0c845598ddb0c8a15b438b86cd069205ec8318e990d59189e3138bad0e8e21246d049f5891a07347bc491383ee0e841e246b58c4a16c43a3874b12250a8650c82a1109221043aa901b0d6a18fc52889f5149e32cc52a86250cd6326c6cf869e93eb190c2b686cd0d92428c4fa85d88d6b1ad450449f593be09146f848338642190435446b58d6a293c50c883314ae27d480f8ccd1ba229524fac6b5149e0e544fa8d6919d137463328a529ad3092446446b58d6a35a26cfc38d21dd35a6504837d138d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x462639b9187894e3a62351c6a30e4d461676085c12102006c0945183a1ba44cc34045818df6160486fc6850bd526fe1e483c721be192a008c011137e0de44de401187060042834c38b06fe2a9a034c06920d1069e0d081a703b61542748c4691d21022604482b119712c6e00d802b0255267e015802f1d6a2af4203496f80aa20e2499c933133e043c089896e933f267c0868b1aa303038404f517f8df6177a401c8030bbd45ee05580b5041545e61328f549b1703fc6c551778af616aa8a1c6571aa924368a1890ca2eb2ab41278f66a2ab0384714c04d01352e0612787251c522e041a5495792ae08247a850918dc6414483b86da9fa31c04136909116ee051c36c86d30d8a1b5c287851120c2128c0f08413018e2d34175807322aa0a1a3ebc7d71fa218d43178c749fa31f5c63f85c30fae3f427ddce7508623eea1f2c3e508c1361e32b82431b0d45ce32b916d86361aba8b5d0510695223644685da826f0fec09b51699192014c847516186622b7a0b4c70f02d21e34425515b8b7a104c30b515580a601240c3513b86623d527a1cfd51f520dd47a1513984822322768c331119246341e34ecd8746215a760c02d003a04a2088cec1021e04444f34ec1947e043458f4e019c023b4476082ad1d99436e86d91391dd2058c726513982ba055c7204d618d961b641b44d2b86360f1a2f4c07905a60ac42f4406780ce35825c6cd2b171943562619138a16314c45a04e2987ee0ffc2748e289f3f1c648bb83b29ecf196c2ba424d849a049c1a54f63868e0d3407e804d013615940954ead8cb609146a84c9185f232424c1c4711c1d23e647c898307260e544bf47a983661ea2700ce011f3e0ad47b34e0185720ac47b148c581b623126fcc5271e09329e2388ca69ac308645bf45738b2e15ca67bc2ab0605302e03480c70052105a1bbc6030d190bf61ea843e820f0ee43c04105820a041c09f4263a28a11742af8552827f183c30a86da801b03a417e400b85f210fc2528029018d00260e4805d06a600248a88377215e003413140098012002c09f4bcb80c6039c06341bf837e0b5c3b94b7f8fa2302a1f1c49f07c51ed606e848f0d3612f43da83028ae315c428a48878c02221a4cdc419084a3a4a293c5270a3e14ac292899a96db0d1c8478053025523f632b831916d9230e46188fc968b2dfc603838f17952ac65588b59072a2e5a558c39307222d12549c4ff09ee1b6a4c7c98f15122a541ca8ab0931f42c4549838f1551260e47c8983131d25f61e0829091f323e44be4b8d9ea2397c0ae8f1696af26cc5c646b596ae0e545ca46278c4e1ad25dac8e3134d2dbe81f8b549687053453bc7050a1d25764ae8a77138604444dc4a77821a043c53b495d92ba24fc089895890df21bc4bf838112c528ee23584671d59278e46188ef997223bc75349798e461b7437086c30b522d924bbc0550261253e028916483f307e42d54933929e28ec08889e291f325e44bd48e39ac225dc4f548db87220e4c5a148c78b22155406348ad96de2ed41c78bf0914b109420c8e968a8f11b42a38cf68a07140c45686530c46435428188ad114a236c4eb48bf898637e2452c8bd1159140e46386350a0622fc452838111f1229628188bf115a235c1c388a48a07238c456850306fa2292456c8ad126523b6136828e915b44ec70088ed115944ee31b88c69267231c31a86371265236e18c88da8907196424144d78982043c26b45038102021432b8502a04702040428502890715941fc84829deb005c0138ef49e07037478148ed86fa23b2442c885004a005c0954ef5863209522aac71b017202d404380830aa923be15a82b11de9227644e837f11dd399605b80b5075938d636686d70c2d21360408085109938c67a681591e3d24d61d183c6918f24d44634e018cb602040429022926b020404288810cb6408a492ce01124a38c41568e34924b0ac415a8e6491b7020404288da918f249449a8633127a22f446348d18d9a2342826c0ab002e0232806c0b7016a0eca463c8c711dd3c8614a8cb8981f303c7244e71898614b42884e6389ce101a719c7031c0709b430e86d706cd38067198e63057239c22acc4cb0ab12af632c8abc9bbb1b341a34ccb9046120262dc02f005a0cea627c26d063218f41444c4b8aca0fe46278b1c89a300b426889371e42154261bce010f89309631a912496e7196c5b94c1f859a2fbe071809a96db09041644b6b8b0e2002594c3f10f891dee8b9877a94b3039440347df884a10c43ef494984da191a466c6210c8d22f646b88808fbf1f7c70948b79a4e0c1a44bd13b0c31223e077813a88ff20442e5404380861b8436e888f112e11fc089882888ff225c37186dd08fe250244bc6dd0dc6148c088810f13d1223e02186e10dc6456c44783892019223e8ad86e10a562522157c2af14b11f7e704805722c907fe14283cc8087010c03987cb22ca1b8436f840707ae0f3c0ff86dd111e191c141827d050a17846bc8d931b7a37646ee821305aa12440c787df0819223e21c8de88f9710b46eb443585aa063a021ccaf03fe010c0a88439086a1b7c36e8de91bae191c3e58889884a37623e5c5e122ca180c304805100ae37b46c98cdb1af2341406588bc80871b7c3708033006e010c65a829f084232da35fc271050d0a860e4813883ff07fc15085a78402) (ReplayFast.packedGroup 6 0x44aa082c26f04f2012c8b283d504fa09d4031808d034a02ac05880af0166039482f84170c26183c133810912e6102c27c810488170e445a084fb0e4a1e9c2024109860244aa082c3d5082e0e4401884cf20be459428784e302121c6c08285528723101c201818d8cb21e9a084c3d50062133c82f850f082e184c27384e3081606340848fe9058e0e4422084d58bd60eda220ceff065e20ac49f4391858e0e341e286690722278c4c7440b87aa00c420b916508160e3489581051dd63acc79d8f310f523cd2205c3d50062105c8b28441080a102c3d34441a28a00c4240840b8e3a04141e688051e7909be025826f011a018c025826522ca0f541368cfd067200945b78279101a0c0479585af099e09f4835841717be1c141f4840b04ea095c0358dc1157e145c0be85370a6a234c59e84550bee434c22087e30e921fd442484d51c2a30fa26ac0f318aa13543598d768883110431b84b718cd17e61bd8bce8bef17dc8c6862f0dd211042fc87430fc117de6cf862d08821f8c3f087f50e8617dc2fc86630d6613546204d9f8dd2338c6ef8d9e84df0f54382804b22ca018c05580b3207e105c1b4826f0c1e42b47954eb780f201fc75b501986fe23c23cec7050a221e7436886d91e573cac82b5005917e13ba7d9c0e907860c9a431c86312ee15d2327c70b1086208462982ad0c9d315e3748c5695ff2bfc1c0910a93d30dfc1bd89e89e33191c1484e1d87122cb20ddc1bb03863c623a2c4a108b91bd604286f487231d141c88a1299230f1c1e681fd19211936233864c9b07406480e8d82908b338c4228e1c9edf40247d98649200931ce8ad904692e7018c023914a8ddf3fdc3778f8c92a704444a9811312e52a661bf838b153131168348a1106fa273a28ecc450a3a31ca646c1dd029d01f603e82d322a104f67f88f6f1fc204f47c44c85990a32328e0c3c716ba0f324dfc7c3074626fa1aac5630d5e12040718354a37f1b3436b861886ab12041aa847aa37b18a42d88716a3770ea434341db83b643b28acc6fd07aa313420b5129885644a48ac51b9898642c42988cdf117e0f5427551b78c7a31c2812c017204946d620b9030976b0c648504b238afe2d0a521c081058d238e4718bb51486043459151b38c6a2fd28adcbdf0f392e4e05b81470a6a266c5908cdf07aa2e4a881c0b7172740fc88147db80ae1f6a3a2c3910e89289603d8541092623623dfc0d905fe1efc0fa439187222e4c51251038e0a440c5b75157816e0eca5c9c39513dd2c862618b92934b17f4129497592ea455c087810d164125d64d28955022625d27f5c6351fd50e461c8838f13fd1436265850c9e9b07bc0f48a088a1b14342a848798996161c43c86fd120a143a78fcc0506f22f1a77fceff1e9a054c78f512f84f644868c882c6a2170e2450a498d936226340f689528a1b132c2868b88a1ff1e1414350f58996161c43c86fd0bbe35cc84fc1d91205424e5a286b8a10b30141c08b2c968b13f44828b8895632ac45a2501f972e0e145054fe98d9a1b1436986d9218d3f6e31a8a5e95f32be41bd8389141d31362c68c4c9f2f1b5c36686d30db2089c8c882f30c313d460d38556901f1b8440748bf823a048c01848a588462292268c6e1117d115e22b84d09e8b033c80f4e19819a3862226c49108993c9e32e8d409d631c048ad4e0b82fa1e826e8c5651f2d0ec687f83b08e6f1cdc8854d6582de3742192c535064933de18d8d6499bf14c489748598e0221625e6c65721252a6e2ae8a9a86231bf41884b6780f23ac24cdc4c32241245e321891692fb1c6436386cf04b61874252871b20ea43bc002430d8cae0c3229cc53917991f9e00c87e6921f1c6c66f4899866e382a1efc3d507be13c22b7c56f027122564be828e8f6b0f54392818700960394202905f0186082c1e382851e891eb6070891e8f4b130c87a909e8d97014c842449988e21e120f3c5630b5904f609e81e71db504f6109813d05c6109474184231fde11141428fc083cf084c09e84191fb642bc3de82e30456095c0f38fe908e21b2c7e0828701ba1a6c67b809c83cf084c09e87ad0bde10647ed8051113242bc3de873d0f4a0b8c24c806107a610943658e831f82037c0d280dd16ce1ed444a87ab03ce3d4244cc5ef0cc2095c205807900fe226476d8fe90c3618ec20c8fdb116701441eb84710809225641381731e0a3c9c02080ef0d491b2e21284231d060a147f745f1819e17c233cc6cb116507360e6872b0cf110a644a84291335225648788948d6f0fc428d86b69f8f04948584d599ab21c3a379c6f32111335e66b8d6e98a7314c3854fab894e1a3a649c41919253aee13683649cf7147c75d48e58ac223926d1cda30c7135fe29a8512992b35fc2e24c938b6218a42f948b58cb60c5445a4c899f563b7c1588fc6990b3214644866f191d3216332866b190932366468c950cc6324a718ce311cf5111610982b9019e00f422251b18e0214421b6c36d029d46be2df82a8a35b040c19d514fa29e1aba8d5c56509d5398e02a8e62a35313142968577105a23ec1eb850d920a14328d3c51101f240028d2c6530bb1468e7a48f1b02b239a28d0c287233f0bd4138519d868e1b343fb519b87463b428cbc9bf0bbd2a9e1bd8aa6a32b07f48c75193a0d2273a60dc3ef07da306a8c7c31f0799463659c837b17b5)) (q (ReplayFast.packedGroup 6 0x1c0c3118e0292bf363c2a941438c460c84476910d009209b438185030282050c489807508be0e7c4af80c69c070cc47014b2f8c6a2cba80ac63517f5401631a8c069c070d9c1b5906103ba443c7eb414384da1c0c281862306ce380c1b291bf094a050c33f80c7061201d44764fff8632275a7e8c6351fa13fde1c48a209fe71f0c25387b29fdb3e7c83b4feb8aee37227edc11f0c293efe7df89e106f6282a691c3811a45050619c81409fb309b442c4b0187022c027eacfd5172d2aae1be8aaa95970e2c5654fd19fa218dc52f4fd586f62c127e8c63706fe2f1a7dfc37f07122bca7d0c331211e3e8407c836a9f7b0e840634fa1987e232270ece1d14bd3dae2668c909e7b080c8c74f3b87e2317279ac3210d5920d60e98835040d3cc632a86ae9e570fa477fc52d16413bc618a8d6b1aad3b66332854a9dab158c67645df8dfa161c2ef4ecf8a5e40d2765c9ab058d3af6888864a9d6746546e04e9b89863242748cba309d924662c389189d0b0c2c740c317018d38ee05882f7011a0a2a3e4c5650dc21b6c3e484db08f5385605890329c1b02cc06182049c0f16340634df19be211a42338ed49be33f642358ed88fc71f8c233846b1c75160e2c185de9bdf1bf42c690de9bc714bc845483f851a20fc1444ddf851a0a24025883e97970a245e5828c9293252414846f596360d2a137c31104dd005600a86f484470054111479d802a1e726e0c01521c1367e00a8f2a9b1700548024d77802a46e25c9c01517251b2e00a86ca917f005445f4d6f802a440a6b1c015232d34ee00a914e861300541844b81802a2e0269cc01522d534d600a9174993b00546c5445f802a117a648c0151f41323e00a8fd0948b00545224c8b802a4242137c01504dd002e00a800a96ff00545bf4c89802a420a5b7c01516dd2d3600a8b4c955b005455648c7802a231a638c01522c5319e00a8ef098cb005486e4b5d802a2d72417c015105d217600a885c8d0300543404c63802a3b3a62ac0151d95314e00a90509883005481f4c3f802a3daa55ec015157924b600a892c895700542554c15802a30525ecc01519152f5600a8bd4935700544d54847802a211a189c015062508fe00a823e818f00540634ba3802a40525b8c65718e1246637e909310f115e62ad85788c6318c448c4915802a1bec2c08d389033197440c46b787e21adc35886b3122a171259ec5870f852b266f78d34958f148c48c4ac585520bcc178864a95870c54445817b079926fe00a89be94f71bfc8cd454b8eaa152c34f49e38216222a4e4c015226d267e1208315069a0a444c7c827079924666f78d6e91530054870831f238122962ae87e88af315e42d2482b802a3ef2405c5870a1d1f8e7488e388fc3093c32d90548f6b08041e447a5849e0b3a3a4d03d07991d067208e591c6e39f474080071d091cae32a8ad68d070d2c36c880a8c5b15745b8462b8c5618b233ac5770d7118b6374866318a5189632b8ad68a7716c431285c48a1327246f18a7a834713140d140318a6200c2277c37f1fb501960fe83cc80c732147ff4031824a018c65f803080c7018c0328186806304941a68ba30db213bc02b84ed066a1a0c366853b0a1200c41fb834d211e1b64366872500ae01a431686d7111619d439587410e8709dc46647418c2e467c3a0827f079a410c2884741a20a062a395c3c7050209fc3bf46758dae1b3433a872b050209fc139818b0c3a3ecc888472b8d9a1b641e387370a1519d606282ed192118ce1788fe88c5b2acc6ed81fd0a16211c6df44f589ea229474d4615802a00c22fbca9f0716282a2f6c125111514261998ba2888319641fc856519390f46331864c855b1bf48ac851085370eac899426fa306437448c4105820a184c13e8e0683f314d40fc42258e421a9a082c10504f209d43c290b70cba067e8c882c8820b099c135827900ea01cc309827d04ea018c20a82250062031c0829075033e16246504105a32201cc13a827d0c2609e4082822504ce0224776829b077a09bc31a82c70c6e2b3c7b68c8919720ab41e8426f84ea022413e8eed020a184c039827904ce089414d83bd058e09bc63f8ad1191232e434c83d18c923efa137c275011209f477681050c2601cc13c8267044a018c14d83bd006209bc7f58633058e2b741168f6c877b383463d8633191d0a6e1638063006203b47008fdd1dba3ea442f8fed1ee23fdc45483d1053509be08d90510691089604280870881088e0418d3a8213123c3a041058a6e19d2044c089020a09b4084411d89da1c7c09f410984f2022408283d5009609f413a8063082a1404084840b011a02bc3fd4105809645941ea827d04ea018c20b85090a0a02e406280b3011a05bc0a38271133e425c38f90b08113012c8b283d504fa09d4031826f04f2041408e846317be105c411880d20d602e406280c304e200ac1118225133e1e9426185311ae6143c1db86f70bee05e48bb808907f21f5c7a18ff31faa3fdc42f872b17b1022640e8785047a02241de8ac3158e2a2c54e8ac90bda2b121dec3bd19123194642862f18c502261e28df11ac6263c0448cb9055a3af22fbc53121621cec0c284fb0f6904760828279009609f413a8063082a04261ea83910c2a184c8b284c30a62102c08e8109212e00c476780850102110628182c71c02217c45541098146) (ReplayFast.packedGroup 6 0x275a134c6230d45083e31c8da307ea3b1c31186530d5e268431c80570e0a16dc64386df0a06112c62a820f06a907b60f0859080cb02fc329806504d220bc0a1870d107607b4586483b8c4602fc3298dfd0e0e140c28b8527217642d45d188330c291c363118dfd0a060cc412490290bb20d2c2dc872f21c907b638380bf105e01940a186230ca637f4281862f03da42ec85a8ba318821c3430a48338e0a433a386c6530e0e07b485d814b0e1a0e345aa41ed841214f40968933143a3bcc52881e903da26ba417c0bf028620bc31189d70ca60c6412282c923220a22417c5030c460cc4417470d8e1a15a45b18fff20d5112e3298d4910761762220cdb105950fe628186230bba17641ff8aac84d309a403280bf0ca6140c3118dfd218a0fe40a58615155a0fd46a443f9a18a188c3298dfd0dbe140c1af879d1a920f5422543138a06188c2ee83f5157909a613480650e0e02fc32985030c46145c29e90bb07f2159422087052232175c86880530cda16ec556872f0296356c2b4883306d20e34386831307023d82419c14b0e0a0da4419904b108d116e311917284d302fc134853121a909a605f8065028e194c36f85030c4609a41af8d4907ea0ff46fe844b0f390d7e2dc8c7284d302fc03281430e0e194c281862306be0fd41fe8c411bfa3d5430a826915be133c2258f9d16c9112e67d86a686bf051c3828065017e194c38386232232175c36a86d70b723d541b4827320d62d948c386ac862718bc60641438c4642f2033c0b30186082a032c707017e019431c8ec700ae16dc38186530dbe140c3118c8700ce050c1af90bb0986315422d8b4d22564184357808d04da2192033c6230e0616dc64380650c723b1c02b850307f20fd462081430a7a149c033912b08964184403406780ae16dc36f85030476367a032c6391d8e015c2db87030ca61b7c2818623190e0194033835f2176130c5a6912b07420c4c357435f8e061b7c20183d90a7a2164758841306be142a033cec70e06140c31c80570c462914139840880cb188c38185b7190e18e4763805707f20fd4032853d0a4e019c225912b215a201a033c5030c723b1c02b83f518821b7c2db86230e062fe461c8067204e0daa032c5031882051c56f8d6f074201922c1d08120550eae37f83ab0b051a8e35186551b320d52580cb011fa928765838a1c984f420461c4b97a2720042582c38512992bce1bf8a1a94170e245054aab86f62e5a54fc37d172d02fe31a80bf07020de4579913907062a7a05fc0bf172e0dec582913915552c1e1c48b068b4f156c39340bf9fa202fc28186231b9235941cf83a1064245cc79885a71566080c8c080c70d5e1ab43929189094212942d28a95211e379c27386350c5e37c46134de78662356c5b64dc99fa235946f38dc9017e1c1c3118321073e0e8c3828e030d26412c25284a71b1e0d847eb4e038c460c841cf83a30d26412c25284a70a7a3f5c1b085129bcf3f443118e030062379a701c7071fa23724701908f02360cc446491690dc6140c3118705227645841329099232a30fc64e884711aa3da2701cfd10c46379e8b98a949b933f443118f349b1f130c28a46898d12127c69d4d659bb63f42032c503062601940634d538c5a404c3444d3b898a15744864c878cfa105430b4559920a156254ac6350a11257e37086db0e3e13b2487c6e10e36131436d48f7808e13c2416c6e117462d323eac17506d50046008838507160dfc54a472f824e3f6a351c6550d4d183608f845e8ad7266c818435f8c2618348d8814d06be243c855436fa23613b205fcfd10c4609b40a180bf06420a2447681a194b20f3205fcfd1034202fc80e83791c0506860a1826d0c460cc46c7867b19ce1f5430d40bf9fa2050c311826d10b2140c05f851707021a8c2948523202a15ac4cd8b21080a19546f38d3b03cd02fe7e880bf236e195c53940bf9fa2050c19e862304da21643818381200a1b9c35181a1017e46fc30d84151e520dbc47d91b3190e35942b5436f9aa61a9a05fc38103423f440a186a3200a421c420901b0dce188c13688590e06140c330867d0e5e02fc1c6856920ee0dbc8d98c870ad61b84261899b0a5a2c846208c9111ee143a2b5c63517d10dbe33f867d0ab620b447d845d0b523cc41918222834340147e881430c461c0c1368707202a068480191bf0c361b547948dc90a7a14041b7838d0e1a15ac8d9855d1d52257a6e4c70304da3f4431181a1237e186c794841520061b542818b4312e70c2435646a38c6a26220d0d0151fa2050c843884120361b9c311826d10b21c1c330872f017e24441c685692366132c4b9853d0d4606824b9c4cb0cfa188c136885920ee140c5a183091b9225cc6204d658a5a3592819c99b0a5a40c62028b209e5315a42838f289acb09b4311861b082a400c36086d5214a216438185030a1e2d0c0a5830908be2a6c5a486cb1aca0a2a813c6d50a0a3e6a6e4c4cb1b921844755c7210d5d37de36584f08343130c370871b0d1218446ad903103412a6e02b8eaa92e719fc33e826d0a06188c1b2814d018e0c2403888ec8d47140c620862304da234419b86d70da61b843818a9b1bee15746cd813712e61a8c145414384da1c0c2818623028e3d545228b77028646fc039867b0cfe0a3481380530301407631a8b049c0718d45794d8f84da))) (q (q (ReplayFast.packedGroup 6 0xbbc47348018b1e2002145c6eb0dd22dea0cfc19f0515223600d823721e1110632b844119ed21965ad838513f10f061908291051e0f0417a83c68aa3132c5c48551120a366c289483ba13e07640998348905f2a145e947f38db20cd480047e183c2077428941cd8936073237ac3330de91a8e1be89d48c6f0e2c1bf8a708c5f0e246d9420f870e24fa0a1c1430fe61c1c3eb86a30c461f843f981430c6e18bc56a837d041d1fce0a186a30fe60194311882d91fa090418c90f28fe7188c0a187f30d4609248d286d721451fce31786351596296a353c44105911a8e0a186370c5e1a8c598837b041d1a8e3f981430c5e1a8c35342cb81c20b2a1aac73b1d8215aa188c65d11cd09a65a58b8a82870c44756831104d2050c2818355168e428c189c3f706661cba0a1c637028618e2188c1430c6e18d41898f1f028618dc31a8bc7028618dc31a862306210c4e0a186350625050e0a187f38cae188c6ce406d8c4a23f403680048f8f0eac16747a78afe23923d2c6e11d351dde0d2828a8e1b233c211842f1d1d0eae0d2829082870eac763824913ae050c1d54557898615742a88557121e162448143bd8e7615ac20991a687570eac54a82690062019431183211566376c0e983299e6a112c33d83b684d309a47568329077a18dc55c837d17610ca619483bd0c6e1c341bc838315491c36557837d173519fe13c898e865309a41de867f00ca0ca41248347066a188c77685b70a060d1c1a68ddd00aa04ac03487b51706185c187831f0e6e24541acd0d7076d0ca631b867f077a09a4032870d0492188c3d386591dda41f475a872507d21bac28f85b70a060d1c1a68ddd0db20ca408580550256136463180690fe6243430b88d10f8e095c11d838d10f60d6409a851484770f1c11d82790efd1c36547838b13f90636124818c8dab04b4753467f877a18dc31c43bd84d23ab41de44ef8ab63d421dec2691d8e09241b4c36906fa0dfc1bd89b886d30da4538838913790da61c5838713a90c464cf837b165909a613486350c6e0c4428f852518763ed4619431184d218dc31a862306220da470e899f1e3d0da63118b70862309a431b86350e0e140c18883bd159e0da462f8acf0e0237bc6b18bc71b82432414a831f1f4a0f345ae853c86d31c045e3837906d23012188c2690a06188c188867b19ce163c4b943699bde3aca134c6350c6e09a42778bc684d30da413486230dc6090447e8f97068d17761f58c2884d30da41348b2f0c6a18dc640845b1b1909a61b482690c6a177431b851f1875177631a845b0bba147c1c08b188bbb147c5f4426986d218d433f82690c6e4212134c63506d219fc13486230cae0c642ee83690c6a19fc555901c84d30194134467f88b617e631b8e1c8bbb29fc6c1436986d218d4032862306260ea46ed8ab30642074c2ebc3b7089702c41358fd687530ea484643138c6e0c4a1b4c0650c6e18d4311836906260f661d78ab303ee0edc33f8f3486d30da41d5c635211a18d41d4c383153d0da631b86351bb60c4e567837d178d0a6e31a8dc284d32b945ac423b82f60f22114c27506d5083e3178bce817f40ac0954065853602fc03287190dfe08ec11484c30dbe140c31185b7113230e4107423b853608ec05f8229845235a436a423b817e019438c86df0a06188c2db826d187221641258eed0722012c146422980ca1c6405f85030bf208a4261826907fe0fdc6208be1155a20cc2718b730bad08a605f85f900ca1bfc38c86df0a0609a411488570f9a3b342be83ab22b20ea46ad844b0d1a0c4c11d824b16fe13341ae8b6286270da46ad8623062617745b183d90e4a38342d445dd86c2377a225c5030c4617721b4c1471afd08a613480bf0bf20cf414d83690452091422542298e0e14f405f86230eee1c3485c805104511c3638680be845302fc311844b059a0b3c18582288eef0fd418985d9899e20ca1b4c0bf0bf2176412283688bb3051c14d8269017e17e419e80650a0617641fe83f516de0e8c50045d9817e019431185d90e1b196c22545d9828e1bfc38c86df0bb242e41ec90a900aa012c02883a30752060414890c7059a40ba189c65906250a6e03280bf0a06188c14d85dd86220c24204426984d202fc32d85d78bf20da631786a284d302fc31185dd0bae1b5c2dc85030496019437f814b06d20e8c1228a72841f083c7768fd904d1083e1fb820e8bf302fc03285030dfe3ab44df8a72886f15f42d440658bf2019405f8d69086e1b5631b86d486ab09241aa45f98c6e18bc03285f900ca10dc05f46d58c5e2cc2353ca7d06fa2bd2351c38706f62a8231cc63915020e2c4f34639870e3de2225c6370c5e1ddc59844378e0a1b7c28186230b6e09b470881c710b225f420a8c39086e092c225868e8497092c11d861488970bb47768a9b1c7510de311870504da071c20a8e1121de2dda1fcc65b0f490d5628186230bb62234191c5b90b761cba134c6df0a06188c2eb871d0e4a37da107c5b707fe20b2032c20f017e019432986230d5e1a9c0a1832304d2158406184a7086d09a631186530d4e373c329856106aa140c3118dfd1746050c85d867d04d10d5600c83ff06aa0fe2134c6df0a0616dc5a682691fd90d5631190bb0dbe140c2eb86d50d9e1b246fb4269898614b4591420f817e2ed405f865300ca083c134870d0286) (ReplayFast.packedGroup 6 0x7bc52a480991ce095e2da8c570cc618ac14985f505f60b1c12b8d6a849b334c3068f670dae0932250c4a1135a20245fd48a98cc6324a44fc7df184121fe36c89da86bf16dc1af46b78a361ada439c6c51f2d15ce246857283f315fc0fc47e185d63eca3efc6fd1899115e2af84568b3702cc2cd470380f63ada263c4c71ba117a638e8ad4888b0b5422240cf819e17a21bbc4a506ed06fe1988b6c81b303640df46e7838223122b9c1c10ae5002617080088d6710f43ef46858a6a333211dc23b209d19ee6608b808c1b330469a459b817231c2250ca1b129a07bc52743d9870a34744ef41c79fba10647f240eb81d6071c198826d1ea9071e4bf80eb006225cc65f86fb038e145c38084cd0826142c54d84a10fc242741be823b8a3e149455b41c781d625fc1ec8973197e1bec20987010062050c250868905661acc2fb863b168e071c6ba826b232a19ec86b83b704751286075897f12e632fc37d8413099a1c040188ead11162cbc2008ac30a2205bc21440eb92fe128484780eb0c7a0c84559882711d903ae25083310e0625fc136836b211e03e41b383a31ad203ac28b8685143a2a3c439852b10fd128607586850942402c1c5837d0a3e2812250c0eb0a2e25fc2e38cbf09921cec4cd8b21023e22a223ac7e706d503ae34280eb08ea17dc159868902861aca23ac63b0b6e09247978b47072b015441e42b3953228141be89c281d71a14344897f02861c04075833104da35a4464908f06ce17dc11583a318d21b9c44f83310e0209b41b3839f023e45a45468fa1152a272c22f841309ce45742508f6481d72834342868912fe050c65f8329143a03ac1158249048e17dc63486e70dd626f433082b30c1a314c43b82771d610ace4ff837f169d03ae342897f0652287465f8a0d09861c0434483b90dc6050c1a3834d19a61b4c36b83330e5e104c8d384e509ce2a247b285f7072a358c1d290f51bde275456b880109aa364463286170c4211d42b4831f04fa03ac0f282b306fe0e2c54e8a870dd6166a159ca8514fa0aca542c4b7138d0e56542837f07162a1c1ca8aa8950b12dc1574a0d89861a14344897f02861cec4ce8561133614b408f84eb07d222a46b488c90bee30dc37389cb113f406444f49cb951a2a3c31e8e2291531c048d3841315091a26344838b06fa2832344caa306fe272a342c97f07570c5444582410d0a2bd41d5883c8d0b0c545d382410dc622a434243ab9116049c18a8acb0d122bcc8c883aa92ff25fc5b2801116e309045d6851f10c12d96008897f02863ab41208bad16a621844fc86b3a24a1acc6da49858a3e14ac4c2497f92fe0042544c63b1dd925fe4a2897f10c2148c5b2497f96a63ab44fc897f227209040a1816b16ba12dc557901682d72514295838506f23d344f6870f0dd6212c61b878d07d20fb450a843110e2042c0b5497f951221845b28523128b25fc1c2837912892d964308ead13f2050c66b4a89a272090475687010e76130c4ce8cd3024e14b48d383af1642104c20a8405225619748118a8a92b7025c6c34947928e0e2c4ad49ef93de0e2c5444b3b96760dfc4f7497f928e0dfc4bf4b5d94320dfc5ca418d8c76063259fca151592218250acb3f171e0dfc50a4b539696287e5cc837f143d2abe31e8aae96970e141bc8a0c967f0e141bc8a02965f2e9c4458241062a08348c88633050e05e41e24b1984d60c2c14340958cba025467a4b078cba025c02a848495eb0134023912f050d2bce18a888b0482049c344912f21ee026a43bc7010dae21dc6294ae58cba09044458ba7066620f456fc09715ab0b3c1668acf86160aa2565c241041a4644344cba704820a1c0d2808d197a02c47f441339a76117406181330d112af663e8ed910912ae61f783ed13212abe32b83190f8d2aae0618d52875709041d58cbc8d0b0a447cb8785197919ee3428dc087b318f41908ddb0cf60f622ebcddb064218f42eb467b8cf61ab2194cddb1566074c190863d06512a9633d8f34934f147c29589a6915b0fbc1f68ba0872722b45a9839306f22cfa15bc6e312de0adc41c45f180f217c254fcfb905112a6e2c689b8952b45a413687031f42117c43bc4130c4121ce464822b06621c0c13683670dce0e340a18517151e14ac43b8b8710e52a3e464823922d2423c64e916906621c0c13683671f42117c2098cd50e6e34c2546c3310e0609b41b586e302963d3c61f47e18a6a32fc4b98b830f6a1bec5ee84130fc12a2e371806919212a1665f806910552a061238055069929fe6f789b894fb1a6c7dd4a738e5e30fc1a64a7188261fca4edc3330e5e04dc62949bd856612dc54545c78a4a14ac8a043958dd61c24421882118d216cc6a68fb7222a0e5478145af8b5e1b5c7ab85c68df7314c4de460d8df61c6426486e3068e0d2436d82470c19132636c84c9098e20aa317c62f13b5294651f838517d917de2fb837d212927e64fc901e948b435c7d58df2943b2874507837d139928761bf838b154922a632e88a893f30de457949d59ac60e9c39b8df2937f19946c149bd90ba00ac41549b98dfa3aca4d7c1250e75267e63c8c75190225f63378d8291531b8c1208315174e3e5c16445818df616044544973848e327a351c1790b5918de31b86a31371245618a8b82921b215c54687cc91cf35f41c48da48317062c07c8188919f)) (q (ReplayFast.packedGroup 6 0x46c30683f50df50946127865d0696094436b8e5684a3093c660834b1a721b5c12843f78abe21e21ecc06d024a0e0c1e8c3d1088627e21e8c8610aca3f1a1d4c53109590e0e1c18a0115d10496008806d024a0ea41e883f707b21bac0a1870b10860de429a84a11082406c424875510420e142a88577088e28d22bbcf25141d111e5378a4d088e3ab46688a668aa314d42a88a0e87ef0f4437583a902861c2c420901b1086208403681250a6a0f641c2838115fe351c7928b0d0af227742238ead19a2239a1eccbb507a31bac0a1870b108601b409283d1135e21844088dbb13f10f4637583a902861c2c421812507a220441ec43d1942e2bfc375870b108620445948d2287530ea403681250a6a1bac0a183f70942218450a851f0e12210c3fa84b107a11546127865b0f9a15f442b86610d3e0bec1fc82c90b5618cc8aa8b6887ef0fdc09284d700d912862ad85770aa10fde1d48aff07ee3f545da84b10ead0fde50b86eb02863cea1e8cbed17ca39ec5fb43a9824a3bfc1f4806d135e050c7e18fd50cb60fdc8d48461173e1e9c3e78004824b00441d4812516e201b21d4c125075214941e843a9824a14941d4438386f634ba092c011024a0e0c1bc8385141228542598bb5202d0e0e2f6812507060e041e88aff09662ed46a34125802201b43278651024a1bac0a187090942210a328caff095e0ea2327c011070617b6036814313f21bac2f68b3e87071bac0a18382824b049412644d789ae1b4c5d345f38d9a0bcc319864a8b0702ac05b832689af1b8c32b888b04820c645d38ca502420b3c0b5809a897f16cc2e284bf0e2512863fa824f1a220d341f4810b09b22182126c67b1982093c1268b691ebe0ffc62943838e12210c40888cf1601092e1258d50863b21fc1a4406d80da12844c5838512a101b603684a112f60e144a1406d894201b4462806d0942251a036c06d0e0e128418e8383070a20a21c1c06d130a0c7626b806d0a2e0e0c18e824f19821a0c126854b86260d1a18ec38309421bac0a1831d0e16210c4088eff07d21f14582431d870612843758143063914ee03487f2870712840368383070a14944a544d790de1286295806c87b33bfc1f487c51a450f461c28dac87532c0c50c439792d2146c4b5431d863a26221c1c525130d0c767958c5c83d307a40f742ff8a7a40020b5c65701620c747f482c880db01b40b589fa85273ab4122865b090505ae0368383028601b40b582ff12fe09041cb865b052621941c289fd108a36bc315429396b62d7c6718663108a2124149875519920b221cbc06d02d60bfc4bf8143072e2d645ad8b5f0b661ba46718663186e210c424854b104219741e88b5087070e0c4f743978e1e210c42488110e960e1443289f713fa1ba42da85f30a7505ae17f897f00da050c3278b3b0e1e05ac4218811070a27cc6dd89f682d701b417f8b3b12fe193c0a1838502d627da17fc06d127e215457142599f6e35344fa8e1680db01b45a5806d143d095e8408d728463160c095406d80220e5c036825704b20de41ec838505fe25fc37a8231137e284a17fc3850dd6092417f8a51096e28da12cc3d900da095c0a186eb072e1c24420901b10921d2c42187f507523444155897f02860fa437a84a104b10ea638488430fea0ea468883e90943278c26c43d980da196c12b9023049209341ff83f719a6314c415439784ae01b44bf864f0021095e4eb839702861bac38488490e96095c036411192a604444d14257848a3ab43f283850702239c12b89e6872f275c0a1806d048a3ab43f286eb0e1221243a588090ead09663758bf117da23cc47a8beb1f6e353470b839704b2430a1d4cbe7096e2fb2036c06d07b20ea2036c4d707b219444bf866b00da267c4df838514c101b6335865112fe0f6403684d302861c1c32384a10deb215c2be890d01862012250c53d041212847ad466b8ca2090432b831911fa01b426986f505e61aaa328c3d91a46135a2f9c663083217ca26bc06d02861bac1ec870910861fd45808a1b1312043c26c84d717ea0fac7938be288871bac61243d980da1bac0a18709108620446dd406d90c20f6400889f9028601b4375870902d7210c40887c507d23bfc0b5423194de25f4532406d82861bac38488490e9609044bf833d0886300c328852d133a01b4603825b180a19ac1188f7a8ca309045fd84b70fca3012221c1430e12210c40887c507d23bfc4108b5d1ffa28542b2865d096e405c47e82930ca2110c23d43d993ae285c0a1882d1a461bac384884310221f1444883e9070208ac77f83d9041226b4438809508621e8472f49ad9022233e7fe8afe877b1c04261852d077920b60a186eb0e12210c4088fd50f8a22441f4822b135a2abc4168aff0aca19744388095160e0234467458f8b1e381a4d6c8431022224411587c507d21c1c4d685650cba1f9432390d1038d26b64218811112208ac3f28aff105b210c4088ffd096230123f2c3190cae120a3abcff71611193e320882c88c7118c14342ff869a344408583e90ead0ba61748270846316d412c8c570cc618ac10a864f01ba0bfc3f28230929b0e141bc89ec87070e141c189ba927f0e041c289d2918b0e141c1893e84b316d4339825889070b2416784631ad50c8e58e84830646312a036c65706321b842b09065075e01b435541ef9442) (q (ReplayFast.packedGroup 6 0xd2436c86cd20cd027e130903d0a2500d6380845f0c41001e540806880071b8c1e683c70006001c41888c9211e45a4198913b028e0e7c0bd853b017209b413b8e52800f0f3400181fd00620f1c0e988bd04de0edc17c86ab0ca6100400183cd078e07f445e826f0c9e074c1db82f90d560bc4220809f05ea0b4441d803102a21a541dc8167006a05d408c84ed09f2366c42b80d711e61f3c24680071a6e3cda003cee70ace3c740038f0e82331c9408c81950e8104666cd84ec806b054421489ad030e141c6cd8119006a0b8a08cc1191c7a3a8474e8e931cb6001c721419b91ce12520b3c6ab03fa110404f8b670e4a22f413781510d2a0ee40bd8261085226b46cd81950cd6046406b830682330ac411d4003878e0f340e981e50d2a0ee4371880b20c6081c4d580ab055a145c29e84c300060d3c464908f22d20cc438289c917c2414c08584e711d6047c27285bd155a1fa41f285c107c2189472990c90b22188c13b8b63026a0464663842508623ec40cd8fc882331f8c2fb85af102e1d1c3c6884902ce266466c899680070ab429e84d3078e0f340e982070156418c40589ab077226bc4528a8109c6268c3128ad7069a0d244978a69107601a419483c11ca21a8400180350e060cf414e85d7084a04640e18f3e8e07109479140038e06000c7448e59129639d2001ce3f1c96303c7178e4700063922452c2ad0a7a130c1e6880b078e074c37183b70dfa229484b8329233d22961e3883b055a14f41e681d310160edc67486fd135e130c10380ab20c626ac34a83b90dc60a1c12390530cf6118427684f911aa0d1443fc741128e215e01a8fbb19060b5469f82e28acf10c479642ad878e0f340e982070156418c37182ad1192423c8b483310e0a2724475853b2076052c2618be10d960f8445290a68a771c141b582190f3a327413b88d5027e41aa156c3c7079a074c10380ab10160edc37e89af0ace2a04156853b06910ab637e90e70986047c8d38a8b0559159e1e383cd03a6202c1db89af024a1bf483189ab1376149c2b38ad710fe10a4350863d126200bc016801d233e04ac42b49bb898613ac2878725136321ec35549af84c2438c0a7430791ce0b54183874f087610b47278e95091a2b324d6c9ad087610b473b49ad9f9639e2230cd91005a11824d1c4e721cd262e2fe8a928b3b1c0483791a680433a9472280211cc1109e3bf881f083f262c21c887e883b107420f84270b390ac62168e731cee0ac471c4951934610c44a849a39d1610947fc499f880221fa4cac7871ed6185208cc0ef023204e24c9ca3b18b23c32010ce5d1d3e008472a4925924a10c42128fc91f6244c47bb498b90fe10b421d8e969313402c55d852112c1261e06187fa930b195435782fd0d5525fe3668877082621ec6c7497d89d61c942ba48b794b222da4bdd18f011925ae46483b692d30ba4148487f90fe10bc2188ea292a71a2463485f692a31064746494da2260f1a4a5c1c30211231638988c491eb23d44d884b1132522ee45d8e688baf109414e81551e45160655981fb1bb608e48cf85810bad251e7c184311cd1250e4d0917c927f202c1e2490da0c60f3233dcc530cf523d625784b7132923ce73784311f2905767c4815d1e35178e2f185e50bce3f9a2f1cf850bc63e3a473c43b085a39aa066d00f1c423b947e68f991eb60704246807905aa017c06648cfa02230bc2578c6e918b3f842128e82917710947c248b7904e0d3243fd007087a3a4a43cc055017d21d602a840690cb29645594857a1b619aa0bcc27f02f20f341e38075211e07dc65f86ad0d030be434083b685333d647a38ee305323a5a42ac347066612b2335c3210d2a0ee43354495892a39b2065c0cb01a63ae224ac4311f2503360668cf083772b6c212875d1fce3cfc7ef8d1303761252171c0d5060e349c03742e185b60b8c1708fae87f3196c1fc482d805a0074095482b907a0d32405c0b10182081a404c65907ea342a402c8430fea136415947fd8e0e03ac32343f9869a0484371825107f20b2404d80b1218d1fce54b837f13810d6617c83588f9f10c47624035806e00d475347cd851e1c368cf83c689eb1c3427a44ada3420f1a04cc4ad0dc60264095883d066a03fc84082810db61e9e1d883c68eef20d41e3459d883e16723abc757087a10bc73e47579d0e10c47ee469fa0b21a7a3aac285131e0d32328d171231e0262276c6511a9d0c7627383f3063913262b284c9235613b41f9811f10fe20aa389c43b084239fa222c4c9168e09242a584eb0e4a342a21ac213088a10d234fce87084a3f92341c3c91a0e0f1c074819c8b7b1b5c2de85bf0cf71cbc1a4410f821e0fbc6d58cdc8cd73fc47418fc11f123b6c17180d5116e2142328cd3d10e9193e06290c08c1b0d1c1a48053207117b6176868c82f305e445d454b8baa152a2bcca6b07162b622bbc24f0d11093668884e70499093e688824f072b0e541a645519a2e1a24256c3151116090457a883c89432ab46208be0888f204441087c50ffa3f8a1c1cc0908be2d32186c657063209b431e8777059d01b6036838282d705ac04d830c87a30bdc3254383929a2cea036c06d16a5049626586fd101501b6008812500da0f44128838287a3049403683d1070731dc1c143d9810a02041664383802201b4092838307b2094666082510242) (ReplayFast.packedGroup 6 0x31c1a683470b1a1f7c3fd88dc801b32fc37b856d195a059c0c6880b106a0f1c18f828117b20034103834d068e33cc0c3418d997e1bdc2b683cd07920c3c18f828117ba226c1a6834719e607840c3c6d9219a11f2075c63f009f013c89c804f0e0a0cc48b4908f1192000c371809f1ad203ac5598321101e40f481d88390a760dac014827720d61072075c09f009e29ec382833122d2423c46480030dc635a411c80eb1072309c0df91612276051c1d0883b04e606340408186831b1c146cf8c9d1b5224dc3a48f4a830f021c23e40eb813e013c6b486470fae232411c8a7b06622f846d482a70d12096c42f409f81d63112027c003013e061c32a804f130a0f341e381d3031a208c15686af00161aaa156c0e108f90a8e1be909c853b10a462241fd909a22020c3c04f031a21541248186831b000c02781fd013e104c0c6834d06920cd461f41fd810a020444088cb03f9063604f804f02371b8c08c8053068a08e44ca85fd0c1e0a3a08cc2910c120a1a027c09f009e000c0c68119069a0d244d08335000e11f41ee8c3e8233000c027809f031a046408d418d802e0204043888108fa330414f411b90460c54451811b0492091c14f847c8237208c1a3800708f9046604f84150e02013c00186e3031a0c3c18f8315018e228c08c834712de08e4123828107ca107a08cc003013e104c027800718a611f44b9853d20ea157c2c4850c813f000c0278cbf023619546a08ab30642376c0e9809f06921b64366833505fe046454d829c813f19544d8809e853b193c2c8411b809e32fc08d8003053a428c151429d866a1b3436c82ff12e61bec14e82490547191c34f429d90aa202418781218c8e116208dc0030236195455983211bb618f48db81d3051e0bd41db411b8e02013c00181210472091c08d83490db21b5c19a82ff14fe0a74468827304d6253214eca7f031a1c04140874306b20f1a08dc7010dc60d1464e8c91023614f48d341218e020d341a386d9066a0b8c17f8121053a2a6c156830f05463eac71a42ad850e0f1413590ea85470c3c13d8fab006907f60fe8880809f013c00185650e56130c01886e3197e132418e84ff0e7e047c15182ad0d960d1446a42ad868e0c8c19986470f9a0c3c22c42a3882611020fec65d1125013e00185650e5632fc264831d009e0a8c12481fc854732fc264831d064607f632384f4809f00c40018cbf09920c7439f811f024e159439584c30dc60cf4648844106660d1422b83ab01d60a9c02781fd04f613d20fec3b90ca224948c9404f8e0232fc2618031050e0ab401a830f1ac62912001c04f11920cc43828003195a1a5c68a80d38c1a3e9a001c04f000607f419887050dc623548b4908f119235a489c823901a633f45ef8025023e133c3f383e514ed07f60278705066245a400186e31ad2034c32381fd0062234c27a41fd809e35a400180d30c8e013c22f908e827b02ac05a820681a7232454680eb202224f2027c00301a604f40fe8b7509f2140437b856d0d2e32b437189170c7e0a0412082470802208c1e683c7009e418c20b802d11aa04ac84f874111ea34fc64141fd96ea13e437b856d0d2e32b41a6883d003a10fc2f581670c7e105a0b8cbdd079104f60698697122e0c1a069c00303fa32fc187831f062a114c0698171027a08e412382810546109c1f2c6e30a7a2a4c1f0885c85470d14629840f084e031c29e850103ee060209eccbf07720d341a386d90d9a0ccc151812110ba103c4dc813c854714f441e801d17be105c4c3850e82e307f465f80d302e208e4123867b07aa06ee140875682e3034c0fe8315063e32fc00183b9069a0d1c09386cd18a6103c6e0813d943a12dc25882af06fe2e92069c45303fa0c3c22280d308b209241f240d3888a114c0fe8315063e0c3c65f80030dc6188c140864704f60d341a3823f0d9a0cd419982a305fe048423083e918c632fc1a386cd066a0bfc1a6829d15363eac33b82e301a61c4c09e40d382a2042c28b81711ca212546428579198a187c7b98e8901a606ea24ac8051f9d11861a6823f068e1b3414e83330242217436b8f651a161c94230429d853a1452230ca9b093e3ccc2c488c688bf13d44d1877e888b07f42298003088a1a7a22cc347051a0ccc1384445898600c418f830f197e0a04323834d068e11142a581270d9a1b5c2728c531eca118422c8b45018e16246c74453800603ac46744418b7a134419a833314e50f9620084f4860f100427641fd800607f418383e5168e1004323875688532e144a943e590aa09242008647112a0a3c17a83c5207a107a183ccbf03fa0c1c1a68349168e091c2008c530653104c2764307997e1b8c1838053068a092411c8c9d1922046c29e85270b3a267a183c701068e0a4414386d90c120f34171d03d1fe90a760b8850a83fb000c01881fd069a2d1c11c890d02ea0d341238cbf0692314c20983350dae1b3411c8031053a09dc75884f51912155c1e3887b191a363a14ec34918a60cd436b86cd069a00c414e8c890aae0f1c156cc53066a32344bf429d882618b42298f6483fb00c400181fd06660d14143829d233e24fc138429d800607f40938cbf18a61b3408f84c30062104c80084e709d907f608f8127197e0d1c85187a5030f08e40bac6470f99000e659800282cf193c83183c880070c840014119813e))))) (q (q (q (ReplayFast.packedGroup 6 0x26ba0b8c71b0b4d01a6053856100222e9c44586d90d9a049c0b384eb00d2469a0b3c52d014f000c10480a70156403404a8121110a0cb405c80b5041216440b38e311a321cc447088df11e1059e434837f10cd0486196808101060eec47c832f10cd029e001806d00222e9c36680a702ce1fdc09041678022222c12080a7107a01345d386d30db21b340698ae5072a000c29e863f09da208c0b840a780222e9c36982410db21b3406980eb0666222c093872f02ce047c3fb8333014e1b3453841678022222c5d383330e5e049c36982410db21b3406980eb049a139c297816682e337c450a4167974e0ccc1208329014d048629383af1fa626cc4ab411f8dae1b64189897c823702c413840eb84821f9431e90e881a71b8c04a81a501ce02c402740cd996614f205fc0c1015e0c9a054c3270d7d00460018010814f191c4b4883e813f115c2af85550c2902666f88bab06fe28ca03ac523136900c628e89b6800f0fc4621400380ea001c0018f3d012a00c45c18535040209fc13c8285061e0d341a3875b197e1cb48bb857f17950256403808d008e0d3203ac6d300060d1c04a8348809f431c16340078006001c4648095211d001e0038ab30006209c45b834d050605e2003c04f000632fc8518249168e08fc36686d7104e01d40be816f0a22001c0ff85da80eb209c023897a809f013c0018315131e222a027c003009e09d413f80490456220485b82831a2e02641a486d90d9a314c42c87d7013e00c403a83c7014e001c207882318ca11f405f904101523fba05fcd170fae42dc411847d077202fc0c28517053902fe0a881770a0e0334054c23b0546233a053c3cd20864104288409f800609fc45b83cc8133000c027809584fe263a02fc8d50a21013e00186e3069a0d1c02386cd0dae013c6568697017d013e001834d104e0f34440804f068e000c1a6804718a60ccc36686d9216e039c13c8ed3011a2164018817d02de1f5c39685111fde2a6c3488007104611f4467842d1ede30d2027c755000500ce2ee8c3a804330cc1f58c22801b0fb41f78c188007008436983470482008436983470492008436983470692250c3d3800d00421b4c1a380031952013c38d90750d9e1b1c38c830f050235c418286170fad0086001802111920cc402f8b83078e0f341d082032272025404c89010066158430640998dc632943828331013206fc306802d099e0dac2b8827704da41aa04cc52d1dfe1f442b54095804235a401088c90e0a0cc4001805f012a0dac10c908f170645a4371826d0132309c0df40998dc63bfc08f8e710fa233f204ac3c7079a080c5c188c9066232a430683611dfe2f842e88fd70ffa311202fc0210e0a017c1e18ed080bf0084001805f012a14d464d40958e0a0cc4464860d04e60daa019c9010ca610242d1859f0d56002c2894021800600cc5c183cd03f626bc01081fd0dc6329404f82490472091c0538349193a160404a800317060f3410181fd04de0f1c327809904a6268c462409980062e0c1e682031fae3bfc0958099005a417c27640a7800600cc04f824704820f3410186e3004232946d88b8303f626bc0fe826f078e1a5465483b90db21b341a2909f18a616042b890c9076e1cec1ea8d9b05f2029c86d819b0cd6262442b82b0814f067443f40338642008601982410066000c440802117060f340fd89af014e0d2436c86cd066a0ccc2b88ca9049230fc2098174814f000c01088810066014c5c183cd03f626bc6548249047232740ba80958e020252010c881014e000c1a48f3d061e00cc19a8c3f01520f0c84f8249050209cc42c89a1077232a439d80210802158c21b85a90afe2f72010c7d7083e13d427c850110460eec0108431053102a636686d90f6a0f240fd80c7135e103c2b840a78066014c1a288810006092405383c300be02a415b84070dfa00b45ee81f9025502a60dd8032814f0a0418780031e7a092402987b5079207ec063857b11ca04ac01684070ead00ce001809f062a00ca04fccbf068e1b3436c834d079a21541308095823615c2019c003061e00cc1e180950a6a1a140c4814512d5025600180330786017c187834d068e1b5c36686e310f202542ba8725086e16a42bf896a812b000c654809f0241017e2968bbe80670c3c1a688a3068e0ccc76980031e7a32fc19a86cd0db232a42c9833d0f6a0f2413088eb03f615c406384151046103c0038cfb17be09c467e845914e611f40e280330c8e170c2bb825f198a3db402f8df10fe602547648f3905c23e8c0688a24812b0b6c11a80a9056a192476f400385de000a027c6d306920d1c02982410ca20c841d88dda801b001422483b104e6029a001c04f195a1bdc34b856d0006232419880d28007013c659804f0dee2dd4656800301d600345f9855f08aa24645a286b90b1202544058bd90eed02560b883cc801b013c48b804f0d2e03ac37b856d0c462dd428b8cad0006025400683e9072a08ac14083cd078e243440588350d1a17ac2b48167030e0acc34485f7096e17245de4187830e2f0a0b3c37d02ce0acc0c682ad096e2b02156c5c90ea615120c6ccad0aa1061e4c08bc11412043c5d7416786fe271a04ac819048219746ab80951ec5003602780eb16ea32b4001800d0d060e941d38167079a24344d5847d104613b20b3ccbf0dee15b4656831f0502) (ReplayFast.packedGroup 6 0x3faa079c19d024203cc3d986ff074609c4090893501e705c418a80f3002207f413980f3002214e41014171846a091c07985170242004414a829909861c140b882510aba0f1c1e683a120f23d2c0728361050d0a660088295048e04840b88256852b03cc0088b8303f9091e139865b059204841238a4884e703cc008823a84e30bb419091110c7609b45448b771bbd03ce0798315041d03de7a08fa501ee3f4a137c1330c5903ce09080f302e318ec88640f3802203cc85f817081e709bc07981210022095a137c121126a048448980f31706248c2ae825e84c3129c355425f898614c438281471e9509462618b4106de094208cc80b20c6046212bc73b1336130c29682519d8220cc0944247873e091a11ac65b05920b3c8c890fe81e7004407990a102e32be425b8af081e70484008814301e6194c32d83c7074618e411a863681e703cc09085750dae1b242dd817105924644127d07f06cd05c60b89181079905c6079857502421b7c2dd81710022093c84d82a70d9e04b439383cd0b463afc4ae89930fe5093e0a3853506bd09362ad867481e703cc32d824882e31b7c0b840f381e6174c5c18f3d057e0a42079c1211d9a00441f481430dbe20bc66c88430fea03cc31b4249859e1eb41e6424785523ad470f4241862a0c02079c62f07120e1c0b880f2847f0e241bd89ec81e703cc4e2423b8a3e18ba11cc0e7059d08d64f28389070e0f1c4e8838d1a9904ce760813282430674107865b1aae22d47568315024108c60088af8845f012c20141ff83fe148c317420f80220da2101c52b03ff07fc1c4820e83ff25641c5894083fb14940fdc77903f30e2c1c48a7883cf0e2c53a41df8ef621420ddc2d7077e1efa0cec011189101d628d8074831b027c71480b1055106260e5856e82571f44054412789be1b6a08fd0491356079a075c531169102a682982c2812b1c641138ac480e30e943434011802218fc0dd406380a22b52008c1bb195a004403188c90022018c03881bb0dee047c04a40718d2e06ea008c1bb0dee245c6a590351d9e14dc0c6801122720cc4038824704ee11d40954071919200460018bbb037640d429b8ecf031a20b448b80eb1a960044038865d090602a4142843f09d901c60dd90350a6e3b3c0c68b1b0e321bdc844891700061b8c0388230823f09dc68a40d3899635ca054cb1b0dfa000c0df88010c9620ac1d682eb008e0a1a053c27503120232008c00300222e5c03140998152386c277409580c60cc4306836a802300445d38333012a17cc47e409580222e9c19986d91116090489c86fd0e32000c37180950132029c81a8537037e08c40698287002e0c2c18b8ebd0b1e0eb46dc80c30bd9029e008800322721bd40ce9011014d026604c824e812b222c5d38241033a3b3c5d68127113a0254126811e80e3011c37e81bf00e20a1c401858d0bda30443254007800e30ba060c0c118f5025619883330c8e02520e2c4cf04ad06fe138919f07a106ee0ce8003023506760018011227201b20cdc615193a03e4287418d911600420c4d06106cd061e0718d2882f30f6c2e041758dd62b22034c06911b61ad20b5c4a70b49046e08d837906fe288a08dca11070a2e72075c4e701d5046634986aa81d720b443a40c197920a5456840a99c1e3684555892e812b02a441f811b012900ce60d8032814f304c1bc8bda80d32f14600838f16f1018e034801100c602664b9824104a2196c04f8ba706661b3436986d9159e0fe2031c0110482018c8ce80690a6e018e0088063174e1b4c76a8063002201a426b80630022222c085806904822eb400183af080203ac0368099014e191c3eb8c8504b64022053cba706661b3436986d9111609044b981510dc60cf42f080a702323dd2053c0c102d6029c027416b8e4a2c640be86a282330aac1858bef05523b847d6803d042a08bc3cf871522021d7c49488511f2209e474540c1859e029e3c2811912a1027e60f82c880c70044445806904822e9c19986cd0db225cc053809f00c60c6447e919105520a1c060817d02de3d2a031c011174e1b4c053800319da01a44b9865d20461bec1998241175a222c08583af01d601b4031816788ee2b52031c3330dae1b64120816702d6191c3eb806282d7197481186d70db209042098eb110ee0f9c239912e82cf197412d82f305920b3418584730d1e10441f340eb95622d5c1c980eb0c6a0fbc26c87f90ec21d1c42587090d621712053c069002209045d38333000625cc036816b119d026604c80a7187904863c2846281d72d5c28f839281530a44174828c813f027c22b802510b9029e1f583ef185502661f683ef183901c606080af015101a60018069012a01c404c8bbb105502660538069116e2efc034809500e2059c4158241002101a60348003016a02ac10283af02422214196808301322e3447c886910ce216c4364099814e01a400b802500060ebc05a80ab040a2edc0904069814e01a404c8011174e090444586d90d9a0cd441680eb0e5a15fc80084a317be2c64740811881d705d40ef85aa813301a400180a700222e9c120888b0db21b4c41e8395003a01340758e0d0b42168c4758ced0aa645140368ca9013103ae0538ca904820e545d386d3049e03ac28b8003075e029c76a8179128a25442808e3082f32ac45ab901710c218c450a417583a2)) (q (ReplayFast.packedGroup 6 0x11dc167432d862a0672191c65b0da21c6436386cf0da61c6c7568bb5048a44fc12d8323014600144c18241859e0a1417740a38da61b1c38c82411f3e0ebc051918a86532f441bd801116650c8e36f85750e3a1b6a18fcb5702662ac218ec17d025f139c097431389b6101a187c01b20e101d629e8df8806301d401841ef843a46b20f5c0e11b6107a60f781eb03d22ff2031c05700c508b6116830e83ef158c32a8f310d56188c0fb430f80222b9a183ce59084a3cfa180ced7084a38da10dc21b153d0bfe34e8adc85f341e41e642f381320a2a174c08d057e23da172c65b155a173c56f42b385660f22171c3c305970b2c353423b848a196c756823b15aa025c5568e570c290ab638282ac85c315846bb423b803200b40a584cf04762dba16dc3f507fa3102159d16f078d0ac64e7810d12c10ab619c90ca854705340ea8d6116c50a7676084c685330fbc5874295867203e412f428b93d22bec1c48a1084e720dc1c38aa684e341fc5bb426f98260e0459c4269844e027a12fc26d1b950966029825484af0cdc8bc4249a35e46447cd423f828e3d5433c872d225a2f7c2078c0a847735bc1d98f9d018646d211ac5651245085e13687050a6a051c5bb90210a1e2c8c2be9157191d07fe13b919119ed06360428a4280eb01d47164171872e148c2948b16826700446248635002204cc0b885650dc206341b4865d20ca09bc07541f78cc2111a0b8c17115ee08fc2218ce082e32bdc0b8844315d90636008818d041e31f442481330cba3b6457c865d06360a8a0c6c01115ed05c611f81f6826700440c6813302e106361388133828606341c4813283c720745154133831a0dfc04c822b02661bac570418d82860264115818d047e1bac099418d8286274c3758099045604ce385884310220fb42e540a1831a2b5204cc011189203cc0f380a1002204cc0388099232a0da418a8a49079a0e9c6f781e283ef2b841bf89d28267028407987070132083c8ca8315149204cc1d2865719ee22341544099802202640fb8af10a5207e6158827283ef050c008870f15ee210c2d988110e2e09c40b8c37b02e1079e0088fbe8143028400880f31f7d05d60fb825e8267191c18a829105121e1489040a181421494008809915e102860a180a104de028400880eb93d60dfc57e40a181320ee4099837b07120abc0508a03096608c2050c099077204cc1c482af070e3364420901b02ea0c8407589c10cae450c0508a28826700441388cd91086004414e40eb864205d404c83b902662acc0f38657179a09248aa80ea83cf00440f34133813207e467b8133179907e600880990772079e25781f882eb03cc0a18175055a02640a1817507720dec1c482af19c21adc50141758132004407981750022026414c4175964e12bc588412191f6208c0904099813223240ba891506d105060a0813082eb05d404c80f30e0e07fc0f38099119203cc28441e783ce026446480f30a5a0d520f3c1750132019446480f30e0e079c0ffc31514923cf40ff8949050d07fe18a8785011a0b1c00d907e82eb0264464817506d107ce190863d2219079e31781ff19ad05d6190865719ee292479e888d20fd0266008817505b603cc2fc809882eb18d404cc1750a7205d404c80f3077905d616d80f302ea2454008823b03cd078e60a8eca82eb00440798fbf03c60dec1c4823f04b233840ba8a0283c700441388273158e2bb204cc1e3041e245400880f3042e095c04c82690e16210c4108235071207cc52e8a5b145a3c5452341f3871209a43858843102221042b0851703e60acc44841f394c63cac0f94235842e095c134870b108620840798011041e245404c8af7046a2cac5888f15164908d612b801115ee085c16d82690e16210c4ce85b3046a3172134c99d1709095e0f1820f122a004412b825999c2148c158425784e6148c576421780220b6c07982690e16210c1708e1c83c7083c155801105b60ee4079825705161c24424874b1c3a085c1bd838914b628b452e866303c5085e38488490e962cac58889e115ee198c1bf81e38b6a211431584b50bea085c0f1425785b6083c12b82ab00221c3c42182e1133a1c3c424874b1086204400883b904b20e2414a42b3867e12fa14acb8515ee31744548ffd145d09665c2870f1082406c424874b108620844088af718ba292c5c282b31152230412c4235904209c414a823485c32044170838914ca46f451842e1966246f45894257802203cc7df80110e1e210c3fa82e107120dec670825714050b8657687f504ae09c20f3c6390c5e14243188d5903ce1a2c1c389d885b70c8416d863d041e195c5e68915034a067a16dc20f122a1f9216bc02d0bb10b0e38d90752166001438c84a303da1c7c33340a39f3e030c38c83af04da3a641ce80a2856f243c3e4411d8dc204720e6c2e503990ace58a91bd166907e60fc82ae84df0e241bd8a128267350c695906301c2305204cc561098a04cc04c826e85630e2468142ad86f6282a151ca6d0cc21d32050c0a112210a764088ffd15ed0a661388aed0d6e2bc214ac82115f21994326427392820dfc4b1427193b20dfc575425787e22d84564402185b23fea006c00d0041093662d8812848f1c1c60b4235a29a2cd20c6c04d0319080e26185311b1507f62b0892304ad05c61c48a0282431c142ad824d168a) (q (ReplayFast.packedGroup 6 0x3dfc7c78f4901ba123c16c869b0b3206f42f88ec3123e1194238875100fe3e1a098c0c91f12003c216843b1f0639a427084e902de0ba2097c0c9020f10847c440c989ce02be7c18093801e10c47058e6880d7364c6ca8726804701ac7a48151001e024c05780231cd21e1485b856320f60c541044023815e024c0358f4902a2003c06482070b46158c7c48e2900450326049806b1e9205446ca81d303a2032478d820902aa0f1c1608ef88193024c0a881a500d63d240e88f1b012605446ca8e6902ba055477c915522e23b54296812c815f02bc0498d931b2a22ec3c29037216d02be0498151034a024c0358f4902a2003c6c98d951cd202bc0648ef922aa45c432e812f02ba365c083412f809a05b40019072820f45c402691550352139483d89a1107903260648e68815f024c0358f491b2636540578ef9019305540b1803d1e3502be8aa80ad88ee11e2049c0931e3601ac7a480c9001e05440568f8301263c6c15f8e6902aa3be427380ae81933e240ae81571cd2209c77c409380d63d240e88151001e024c0a787fb00323be406485011f12058c0468e68819301ac7a481d102a2024c0a78019001e023445d409381263b0c0648ef9055a0d3c0358f4903a20544007820507720f0c7c0836d11d20cdc79b81b10f2a12a47be40c9855a01ac7a481d1012602b47c18151001e0154102812907860cc41b64093815a3e0c0a8800f1fae0afc73488bb050e10ec3ed8f8909ce3be40aa8092815b3b0c0688151001e11ac20c8431085e3e147348f8d050602341428f5d003a3dfc15c842b087e1db47c7874f05b2445a035c151001e01ac73480c91e36054c05640c980d639a40a8800f0192038e00782bf1f06038628080cf88323e12064cf8902c202b63d08ef880d70794035816523463e2428080ac815f004409640ad80d607940b28f8902be3be48d180f902a200440978cc68157119404c40938a023c6a047cf8700fe0362045c4251cd101a60088130807b14047c4402382c63be2007c0b31b2636540078f89087610b421084391cd23e0c7c28f8d01ce037c07283d505fa3dfc7618f491f1e1a6c2cc82d9007a3e2c01181c10f46022c282805d1e3500f60078f89087639a40738f7f08423e1421c8f8d085a3e0c17e8f8f05b2123c0728f490b32037c76180790d36032405785071e3601740ad81bd0ea206b440a84691df202b47c34023801e3e242168f83087639a402584211f0a0f540558c4101ca3d242cc80b308723e34129860705fa039c2d580e1078a3e043348068801f02cc6c98d95007a003c7c6843d085e39a47c180e701be03941ea84f91efe3b0c7a484170a0213dc7c5869d0b2e070478d805d01160b647c780230c21022e246807901921d4446c846508d214fc8168f8680470b4c4398f7c801f00f4059808b05fa180c28084f90476208c78d8f8b01ce037c0728df1004601747bf8ec31e92041c3b287ff0dce15cc1698729001e3df2045c03d019202cc0558d931b2a3e3c0458f8b01263e0c12983d5134a17844c586070a023c6c02e81cb011e033c7bf80e301d23b0c7a491a30b2e06b477c84e700aa40ac43b8976835b06cc429823281c302bc05880ab18821352067c05d1f163e3c06480af016202ac17d869b019e3b0c02880e118823d2426a83c51f0219a447f81cc819f3e3c34d8f8b0396017424780c900f207347c08633019e3df2047c48f0192039c06f80e51efe3b0c7a482d900f2457c047409381163e2c24780c9086239a407380df01ca3dfc7618f490d3611ac08385971479022e27c803d819222ec7c280e701be0394030848b0832108c7bf8ec31e923e0c7c68079011e1d94338803d1f1e0b648cc86e7065900f60738f7f00c2122c0728f4901be3b0c03c808f0eca03647c0876f0e7a1dc406481ad01163e2c01e8f87089a14fc43d87370b2644d201ec0e71efe03947a480df1d8601e406c8f811b2636541eb81f11efa00f4049408b81ce3dfc06f8ec301ca3d2404781ad0ede1cf424580c90b2e070425e8695011507c631983e3110e33e201ec03d00f202cc16987630dce3cdc7c5854f228906b6059846508d23e1c1eb845c811f012c083846508d23e1c1eb808f0806139c77c41078856024e1418f5c8117012c06f8ec300f203947a480e71efe122c03080c901163e1c1eb809302a205f40bb8ef91e3606cc077808f0ed21d943b5912701b21ce415d80bd1f0207c41a781071f15023e11e808f0baa3d72049c04b01be3b0c03c80e51e92039c7bf80c905063d7401e82b9035a1d94049891b08ca268c77c41ad87ae03246c98d9501b21dcc7c082d31efa1d1443e846f0c6618042fd863b056e20e2045c04b01be3b0c03c80e51e92039c7bf848b00c2032405980b11b26365423482831eba00f421582b90eca022c06c82d31f023df464c868d0c661ccc31d88870fa20c4a056c1ad1e6e03ec056432d837a3e2c172c4fd1e3508f62028e6308ca2ee477c423b9cd222ec21882531f0508366878d0d0e4d059e87e83c682371b7c32d8323048a046c88c823d02ce1c9a0f4c1e91319046e19682e5041a190c08d420d865a16ec122865b07b20834172823b00d90b962dd88b520fe2922106c65b048a0f6419685bb0d920b9456288b5041a01b413d82ac865b0914191865b0dbe3d9c196832e83bf05540ef432f8e4e) (ReplayFast.packedGroup 6 0x41fc1dc8f8106e20e6a03cc0211e9207540078078811f01a47c380211e9207541b9844d0a7e43b203cc20b0b42041a02ec0691f0e3e1478d803f00d60f4c248840d1176015477c80ef00c200847a4807f0046003c09c888f017a1fc415081b9069e3e2c79b8f810106211c2f18f8d05063d74020805d089e1fac38882151efa30544f8858b21d901760078083108e01a46c9805c80d7015477c80ef00d23e1c1e984910046003c6c987d90fba0dcc82d844f111e02f43f882a1069e3e2c79b8f810106211c02eccc50a9a27c439a8094807f11940348f8700423d2423484671d861eb47c14021807e3b0c0108f8300d6165c2b481e5001e01e402e805b00c23c6c7348f85034a0f540bb8f890b5610e47c6828505fa3dfc7c7869b124e24c4322863d0c820314061892b047e04cc490407980d6165c06d80691f0e124c0e0807f00aa3be40118079036a205203cc03f1d8600847c18051010201ac2b48055001e364c6ca82d101263c6c03c80a51f1e0b640478f7e80f300fc7618f851176108403c81a4814b0f5440682fd094a1c0430580c7113614042828c8b0db62d0c0a4840b043a0cea049c06b0b2e036c0e080551df2008c04991270f3602ea049c05504663be2047c03f1d8600847c180511b26365416f8f7d015a0af2010c03f1d8601ac2cb80db00d23e1c24981c100fe015477c802308ce10c473481a5085a10bc20c8f891f1a3e140bb82851e363dfc02e80ef00423e3c05787930f160b4439e913506ed01e60bb8f8880d701ac03c8f891f16079421d8e691f12015421081a5025e3e1203ccf8b00d23e1c03f80551df2008c27c8f8500c2124401f88bb0832108c76180791f063e340d28285050605dc7bf8f5d1e3603bc0478f810f823e3c16c801e811f036c0348f8700fe023c25b878f01b21ee203cc1bd05c901ae01f8ec280d3024c7c1806900d613e4067406b80d63d2406d80551df2008c7c581c10b2e02ec03c879680d7024c7c18069086239a40bf806a80f3024c7c18069223e10647c284f9015e3e2a035c06b034a3b0a035c0931f06033c06880690a023c6c27c8f8b093a024c7c180551df200ec0d88f3708d6123403c406980d23b0c01e878508e642dc32e806a81233e240078173011a012c064406980aa3be40db803a807f015477c81b3007500f60348f888077024401d80551df200f40778f1b05063e3400780a5100d00ee01d8f8d0122015477c803d01de3c6c01f8ddf014b05dc21c8f88807702447ae80551df200f40788f37010603bc78d803f01a200ec011800f050a0afc7bf817702e60ae40d78f891e921db42cc87990f521d3c05281c11f020c0c7c5884701c1024673480551df200fc068803b004601bc3af8671188e03fc7c3403d807e04047c48091084200f47c2409182023e2401f80d100aa3be401d80231f0e11a404887690ede1dd439e8117087639a421084390a323e147c69045050a0bf47bf80e18d363e3a01fc0551df200ec0118f83086200fc73487690eea10b42178f891f1a0384141811506823d72070c0551df203bc0708f1a825f141c0c2410181a2015477c803b001e04040978f8508323e0c24b82bf01263d240bb8f871e3611a4119891d012104be06880551df200ec01184f90a023e2c78d80af01de1e0c338877d007e024408b8f8308ca134c025881e820339a42188f8301a222ec01e84f91f0e3e2c6238769224e02be02a8ef90046140405740ff807a22ea049c03d07ae3e1402a8ef9001e108445d8f890096126424b82bf0a62100c7618f4902ee11945dc8f1b0ed2449c119403d87ae0154411803d09f2151c0498f89168239a402584070c76022e21c8f8c807b3e2c07f83d7093a0404816853f0a92015477c8023001e123401e8f1b031212e42578079011500f602a8501007a2d041174101904612741eb808700aa1194237846d08e23b0c068848d00f23c6c280803d02022d04025824b080d01e603c80551df2008c00780ef03961e4c09c82d10f06088c3388bb91e9103fe1eb849d1941024e27c8092815f441c78d408f80aa3be4011800f0f520efc0dd8ec303ea0aac653808f0f2d01560578f8300aa03f62168f8881f3004409440c988363e0a057c12f1f0a0154083409388763e22034c43b1cd101560348d931b2a02bc06480931f06015427383d502620a7c87280fd0ac619640ab8cca819301a4296800f1c1639a406484311f050326064800f1c52119402680af07aa04c4203802b01f203ec78d8f3702aa03fc1c840c980d2003c71485632246364c6ca82c4815f003c70588ba807b39a421d803d117501a60648069015d03267c48069085a3e0a045c91f1d8501a60458055019201a2045c12f1f0a041c0648077025e3e140ad853d02fa022a0adc00f1b26365429b86f70f4240ac2e685d1051904be02a80c91b26365414f83d5080611940978f37026200ac07e80f91e3605540abc5b70f0d05561ea80231046105c5ef880d1f0e03142438f8b0fe215043c1837308a20aa466240ff81f23c6c0e180ff01fa0f540118d931b2a17343d187912056121c2518f871f1613fc2a087f11f121e2c2ca893a826300444bb412f8192015414f808301f62ab402a829f07aa100c32c801110c503260648f89025e3e140988f1b00ba003c216843908763e0c7c68e6905060a1417e88271eba)))) (q (q (ReplayFast.packedGroup 6 0x9b401ac0190cba195c03784c3004a1c7437080631812161401a804d0112186c86c87a109e900d6031806f0032197426180250e3a1b846048585009a221c2768047209a0a5401a40898032197403784c3004a1c743708c090b0a013438291bb09da011c04681a5062e013a031c06f004a006438e8be100224612026c6e109861c14012806f00321c745f0804d11aa425c09f85c0809b130c382802500de006438e865d17c21c9437088d50b0a13ac28090f88033013400c80a1011200e400080bb017a00945f0806f0b82105426186e107b2185407d870500c6130c2b291ab08f613e413140bd811200940508be100321b842df8d1b18e502ee04487050142130c3708d1b0a21006601280a101121c143708d1b00bd00061ec806f004a1c1426184e70a2229dc1ea856909462f7c20280190e321c6c161907700020b2417881ed03c2047a00cc4c30dc200641c140a180720bba031c0630141014e02987d681130224026c01b009a2b5204bc099161502260a580f880df0c8c5b9806f07fe34844cd8de30aca0244467406f8cb609141ec802506462f842dc85bb0942052c5aa806f0aca41fc04f406f86462dca033c0190251018e00d826880a7195c18c8039033d00960128ba906623122012c337004a018c261865d012e04dc0298ad480c70cdc012806700ae018c297833105e5019e012899b066e018c29783310a62130c033806f09e1019e39280bb0411018e00e801709860dbc392806304062d2433680a0804b0ce419b833101121854012873b05c23b02012c3370112009403387251aee0822033c02501121b4c18882091c2a019c55f8fe917b20b2a012c0890da60c444e480251aaa05d405dc80b1fd20b8c52440258112272419b83390c2a0cc436984c30e4a35dc49681a70252418c01283df014a065449c4089810a02248bd88b50da60c44044917b1bc600a419884c306ae1014278810b11ae021c0408315031a37c411589091216241c1a188b8811300a436983110e763bfc2b08b730b0901be02982f28073069411c808c804b05341ae82b280330064008812d09ce13a414a8250803300ac012802d117e41f403b80190dbe196401c8d5105ae35ec0be8c391cce173421e8f7080330ce400c8025005602ec7aa827505dd00e611580390672052c5aa82ad005a00646b7802b004a1c1488e819b0946442404481e10316031c07482908073052c115802b004a00b445f815101f603b41a78e6302f605f483e86df05de119461c85cd052200e47268e5f1cb204ec3c186711c3202f471b403988ca03ec0a580ed069e00e406480cb00de1d743af911f0ce204ec78b8f111c323aba064c22b05de1b7c61c85cd052202f623b8b73114502ee36f82db0ba2367a05cc5870ab243ea041c503010202140418f431976228204ec3a31c6500f613c827d079a1ab41e381d305ee039401e8361209a211c06384a50a2500f613e80bb007a09e41e680e5078e0bd40e986ad0cfa4134063403d817619fc008827516ea00f413e809d1512333c0458f051e0210cc784409d809602f201ec2750176034404c8279002219fc13e8267019e027401e83c700460f3201ec27501763544133827d0cfe09e40088b7507723cf405c82f9011600f47848efd1dee0ae417f40b984f209d411080db0116032428180b881b733fc680872681a309d413c80110cfe02ec13e8267019e0f34072865f057e3bb2067c0cf052606345ba8da70f0a1c941e383cd058e02e407281d3182a022c89e8efd02d63c2c34c8af8819f0a4c0c68b751e12369c0458725017103267008edd1f8a3ea4635896115060b4c08687ae817702ec00d80bd84f203d41e640bb84f21c3205cc4f300963a4205bc62915a102be032870a815b00440fc40a792da0fb41f78ab9144e043458740a583a60a8a024c049014d017e266805e812714840874091848a046c079408f80222bc2045c975026625b2022c045152101fe3e18c4880d701ac295882880f326a42908c3080d725542908a4080d30c0418381b10ecd017605b80b90d2501562f186ee808b08b45be403f87120aba01ec9750da900ee0a78103038900de32a86aa805f00bc00e82548047074c89e40218ac6026200ac0b105da225a007c0551df2003c7348037002a008c06b8021001e00f2010c4f91f161f4c057400f80763e240458015007e00847a4800f009602340b98f1b00aa3be407780691f0e122403f802305fa0a0c1428f8f1eba3dfc16c80dd0d361e4c3f681cb03923df47c58f810946305201fcf8301fa00ee0108f4900d2015477c8023001e05fc24b9041034a00647618df108fa004401d89670362044c79b8991039e068c1e582e8802b00847a480151f0a22ec0b980e30121005601f80691f0e3e1402e878306e6113429f80151f16150479b80211e92073c87640159f0a01a47c383d309223c6c01f806b081a01743c18373089e16d4226853f0f12064c2f088bb00423d2400781d5011e00547be807923123e0402281db1e6d011616e83b90cc217840108f4900d23e1c02a8ef90046070c2a183750732065c1cd86f106a23b0c394881b008a33bc22d825a811f3e140348f8707a6124478d803f00d6103402e878306e6113c3c481931176015477c80ef00c201fc7c785e3198a19cc3378f8d05063d7402086a50422023c79b81c300f2) (ReplayFast.packedGroup 6 0x13c439289c9023100be320863d005600f4311802f05de309c474880b00020a94831832109c6094c05289ab109e078c04c8069007100f61908251169213ec3928119204a272201dc037005a18f40fe8022806f0544659802d0c4618f400d8ab30056008c0178641064200dc77e8075007a00ec28b806b21b6048448280791dd606445e48bb301262f5a01dce4101aa016c0a88075069e0bbc1dc8f050b46168425d8f07184e23a4775803b1dd214043b3403d9c82035402d815100ea0d3c0f282ef077214ac78285a30b4212ec7838c2711d23bac0b4803b80f612340e587b10212449c785807d04ba3bea01bc01b005a18f4320862319660c840a88975126625c44b686e90a561c24421881111221f1411580a7050e07dc8c881ff0a7a41744ae402f8dc233fc6ed838d074625d449989711aba238a011c151196600b400d802b0c82008c370808b19fd008e659802d0c82054400d802b0c7a0c84011873b0116359c3b3840104a6129401b402382a200b400d8ab3005618f432083211016008c86d81d100762532011c151156632cc016801b0a7a130c831864105de18f41908ddb101e20d437e8023007a00bc0f1893109d900f61439097095900ae177863d0c8200ac01e8dda80931b8429e85271bc100f6190830f025a12b483f880f00320962015c03d0056376a01ec6e1025900ae1d182ef0c7a1904190803d00921c9c32b82590056087c10e8be118590126392812d0d56412c17c403d85de18f43208321050e0d8c1ad803d230a049c096403d86420a1c1ad83630c7a1904096826505de00f426186db02f213aa01ec2ef09ba461436d401b956605440d2832101ca0afc00d907b1ea5006e016828302a206945e680e5011a006c15382bf104e32cc3208321013200e401e8a83156a2b4415883ed1e0100f665c88ef021a2cda01cca6b139e3c845084035873e3ef2016c151005a00d41908039034207ca01cc02d154a0c840a8844b129900d60168321051e23b41358aa5129900b619086ad005a0f048a980350d26129434f4035a2e60c841d18083139100b68b9802d19660c841dc8151034a00e44328151034a45cc0168cb306420ee48508289007a00d40a180b7197218a4060403582a23f1476e8fa919763d143dd86711ee200d4568842b035e2a0c232810d07da3c244d18fdc80730ca40a18fc51dba3ea465d82d31e8a2a8456987bd0f760a5c8578671031e003c13a80359ee202ac215402d8442086a011c71900460c4404c82450002008c012c13303cd008e008828a8033195c18d82cb1a8500160998fbe80030064002800100de009438284c30dc2008c0168be120a602a40958da907c23bfc1048011230a0a74278862d0e4a13b413f8807034a0a0c1148275016202cc0eb86af1be21a344618055145d00b6382871900920bba011c019000a000c0fe802d1752292401182ee805b0014000806f004a1c1426186e117c204ac8c28001098613c4438872500590066000824300320c440028035052a03e201ac4c3004a1b8400c8c0900de10145a484c3004a1b8400c8c0900de1014136800504be0ab428087a5209a13b2016cba9062a07ac0b3401980020014261871f1bea006401a8029005a0bbc141827518cd00d63678705009a41dc01c80351ce10136059880705dd00e638d86cf0e321c1483b81ed1b1e00d61b082ef0506187200cc71f0002009438284c30826105400c803909d500660028019209a0bba00cc011000241dc38d8719004a1c1400c81ed006a00e6280822905dd00d626180010e3e37d436780250e0a257c11b819a8033130c000871f1bea0014033873a800b01bc0128cdf0a622afc25180050826006438e87190e3641dc0f6914703c240cc5c9811e8033337c26186e1027e3d52002cabf19be128c3708923082e1c7c0cc4001803200040028531028e009438284c30dc22d2427581230e4a1c7c1ec809f00be089c45f40198002001455f8cdf094614c40a3806f004a130c40e8e1b204a0f546bb88bf0c2a2f7c392811d00a2012c3db82cf17aa060a000c0050a62337c0a380250e0a130c32e83a9104a08d41fd83f3000204141b540058986006401a8039000a13c4392826d1de10016002803504da377a01ccde3004a00641a580390cba025a01cc0190072378c012834b10e2025a01cc03500321cec6f180390aca026418688ce807300143e386e1007206944354039800a00d403786e10e4e0b34173871b0bd2092440e90750901001601a801900de130c01c871d0e3e13c4120804d0e3222cc0028f9f0146313c86b404d8e3a0c5416781a505dd00e601a801900de009438284c30dc2302401c87250cba13c42028051009a0c54524839f009d013600c80250696378c04b4039806a009400c834b1bc60f6401c82c9062a025c0128be10bfe1c1426186e110e204dc15684aa807300d40128be10bfe130c3708899004a1c141274035804a00640378de30e0a130c37080350c8e195c18c82c9059e069417780950e0a130c3708be1044e170400e84c7030e026a01ac039062200642618039026e01bc6f18053006900e601280190696378c01c865722da025a01cc0190e76378c04c88ce806b130c38e871f060a13c40258038803301bc6f180250e0a130c37080190e3a195c5f0804d006a425c03186470fae17043e881c680c7)) (q (ReplayFast.packedGroup 6 0x1c36f86dd1bd2191c13e82830bc2180c0078d791bb20b5421a82130916108420c8cdb006e37846eb81a5092e05dc6af81bd1a3d007600380090e463aac013802b1bb210fc27c801d208216a2015c009000e009c6de80dd0d2a164c39186df0dc21c84030848b0832375c20084970096101c23285a91abe0f5c25e84810fde1f0401c8dd2804f00247558de1004a10846ec402585fa1f2a003c025195e001c00486df0dc22224218802b1b8e3814200894f07aa141c2328ce510ea31b46968d09004e3612015c4f9000d009e15c81de800f32bc00480071d561c84355802700760094218802b05fa2222015ce050a0200aa01dc05905fa10c4692402b9bfe109465a4027804e10c465740278012001c39086ab1d5604d402c82fd1bad009621d8cae800f32bc2128431000e1acc6eb86e10fb63762003c00700120a1a003c007001200ac36f86dd1e31001e0158009004a36f413b8de90286086434e8007004e452401d40078dba1b7c63f87230dc21c843718a2b12ca375c242800680771b8c36e826e804f1b740264025843209dc01580090d7a1b7452981bf233e1f340368027004900ae015803b0c1237a201dc889195d00ae004802b087a32aa015c43d0dbe1b8434e842f084632d465b8401129e0a7c3098465192e015c6618ca305b244a2013c6bd0dba06fc642402596ae37ea004c6bd0d8a009c02183670076010c01286c10d7a0024657802b050a1872004c02700120f0c01d8147007a357c6f08165015900f600483c3004e00ec28084fd12f100ee02180270d7a1b141b54027808a00f40128045002a0544013803a808b009436086bd04f20a1430e8de9002a1b7c3708073053e00a62178dd6802b1c8c36f86dd0dc21c84371812d00a500263718fff001205440128015050a09ec013c2810bc232bc0078d7901ae109456d8dd90eba180c8808d051bd900260128015050a09ec01380450bc21c8c36e8049195e003c06b8425087600a46ec8de11ba6180c2808ded1a3e123c0044015804e00942c180bf002a0c9c073803a802b1b0435e80c5002900a605f82eb0fc210dc1da4027808a009439186dd004e399401481d303c2013c2d48048809f009401380451cca00a40f081dd00b2104c02887230dbe1b8439083251bd2015406d842f009d01560f081d903a61b7c36e8de51abe35142cb81ab14ae18d45274051804e00940228e65005207840ee81d3050a01443718d1f195e357c0ac886e80a31b7c3708145030201642098caf0862013e43a8dd680530c2c7428def0769009e1858317004a009c8bf858f0a0600a41408de8804f011436f86dd004d0116022814d018602d401287230d7a1b1436e86e10d8609b47aa8dc517aa078428785a90a79011601286c5008a03a41368f5504090116362802504da3d5439186dd0dc2011429e85a909fa097a022c7230b5a1b7402440258dbe1b7401286470089013612d8c851bd9011e3eb8de8808b37a401286df0dba1f5a012c6df0dc60c6402a8045010a02042818ef5008e36246db8ceb004a0ad402e88ab1162229c3378e2a808b0154022804d0612166c0288058809b011402a804d01ce010c36e804f1bd2376400785e702860ca202ac28500990116026828506321b7c3718321008a0a6c6f440538116036a022c043009a014c13f832101861b7419483190e461b7c36e8d79001e37a42f385e51bb237b4022802b1a3e0d4c6e9878117aa37946af85a90b2e18a4630402b8dc21d6c280802a80a71af4362906c80a31294112404f8a023752026c7230dbe1b843908caf086210946eb8dd90802208c4a78480808f0c6436f86dd0dc6140c77a88af1b11010e13c803d84f600ee657843d1bd100a639083d90b05009e18f8dd2802706f40094025833a0016002801f8122083a00bc0ef003d00160028011002e04cc284401793921ecc1d18ff3004a00ec0088027002e00a4040808704aa0264041847d080e159444986550bd90096012803b0f860e8c75d8507013900ee01d83b9007a01c40218025069e0e8c3e187b30c0a0d948a484fd03ae3b3400782a50b8e03da021c025007a0e8c3d9860516ed00f63838647064224d4012400580224524002403b8b0e1f0c09980111f7e00ec36f8b3d16d6177c1d38043007a157c48c85b721e9010e37e87590172240c44f80d2807b1bf436f80110e3209343a2403b8dbe004459e8b6b024a161c2ac83f701e628e40f780d28063084c01b4021804200c44ce806518fa0044000882e806300840008031002207ea018c0650a4a1c3a010c0650e1e00c40108011048d00c6018857d002201fa018c021015e1ba40328c7d007630341c0803080770084032870f18fa00f410b89a6806301940088e26804302bc37480210062051c021804700220e8c75d89c900760e1c4534047804200f2021c02100ca1c3c63e870722922e42018c02100ca1c3c63e8707006200440b883872292189a010c06518fa3b3438789a700ca1c3c28b80af0dca08040a38c511936011c010913b0281008664d85ad04ea008201ec0650e1e31f45ff403b80ca389438740238d821b7c46640138046004a01cc02301b1007e011801e806f008c3d5402b80563782017c3ed053100b629990348057010c67f40238022220a00dc02302a232cc016801b156600dc01d813d098600ac31e8321005e) (q (ReplayFast.packedGroup 5 0x2e29b800280131bdc0014001800204440054001800600540028007001a00040078b750a2e0044009812d019a345c32180190222005c51f8a5f14ca27f4537838707de1bb42d8832b139a340478086bb080213040044019800e000400783b9096e00fa00bc389001d005600186f9002a12dc11840098012206200ac007011d00060008231096e000c016808e802732b4001400f800600445ba8533011e12dc0028cad0dee3c4c2b690890c7e2cb43118b1f16620fbc2d88c9500062dd428b8011000a044426c400d8c7e000a005c011041207a40968eee800b004434b8004800f32a4001c0110009000637980110002003c001801311ae0c6c32b8a49175246540e980070d021aaa003d1951492235c18d8657006a098432b88d7028e095c3828a49232a2ea40e99173063600344ad86ab001607fc00389390fa9003600680188027006c056400180022c2a007c00104e500161458001803e00447df8133000a00041074005826600844218065000a004404c822b08fe00bc1bd88ac800b003c6588004801f00141c481330042210c10788111b76003c0008a04801f0dec002400da322095c1384005802231240088af70266083c0088065004221240068af9000a197455e80ea801b197418a80111b7e19843a68af6800f001c3ce40098abe0044004837b1b010026503838915dd001e0038421085a37640138dd6800f003400380090e42004c00a86a9050637840bb827d1bda003c280801d0bde376200ac013000e1b7c36e80150c8e09f414185e1003a05dc6f040158026003436f86dd1bc214046f580468027378400a8013001a37ac00487210d52001c39186df0dba1b8437187d71c5634cc6e68e1305b2123c20c8e0900ee125c18e8d6d041a054c00b4013802a003400487210d560034009401589f2003400380090dbe1b7439086ab002a191c13e82830bc200340048d791bda347c6f28dbd001e0b6424d81cb01ba00c200ec007001206946bc8dbd001e10d466d4015801a001c36086bd00b200742098619020a09b400a401d804e003400487210d561c8c36f86dd0dc21f5c4118e2b1b9a382423d869b0065004e00386bd0dba09f4011400d803a001c39186df0dba1b843908049005237a40098dd905fa180c0128dd71046378427c847b02fe379400685971abd004e36e804902a2001c03084211bc205dc68f80130832375a009c0070e461b7c37087210096100420383cf07ae120406f8e0b050609f424b80db1af2003c6af8041042603bc00940298052108c6ec40298052009e00386df0dc2459a00ec0070dbe1b8400e842f0846375c8b38dd8803b00246de80dd003a) (ReplayFast.packedGroup 1 0xe023c0038009000612dc0068011000a002c0004003a112000a006cb750005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34800 : (runProg 6 (evenMask 217) (s34800,get4 s34800 0) p34800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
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
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h64 h78 h84 h92 h93 h100 h104 h107 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s34800 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,Z7799,(R u1 Z5 1)⟩,⟨Z803,(R (R Z4966 u78 78) u93 93),Z803,Z803⟩,⟨(R Z1759 u100 100),Z5637,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2644,Z6604,Z2644,Z2644⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4056 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1009 84),Z5205,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1974 u104 104),Z5861,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2859,(R (R Z6842 u28 28) u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z424 65),Z4468,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1204 u20 20),Z5342,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u107 Z2224 107),(R (R Z6132 u28 28) u92 92),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7129 u28 28) u92 92),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4819 u93 93),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5499 u117 117),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2435,Z6376,Z2435,Z2435⟩,⟨Z3422,(R (R Z7588 u28 28) u92 92),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z4988 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 (R u36 Z1823 36) 40),Z5731,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨Z2665,Z6692,Z2665,Z2665⟩⟩,⟨⟨(R Z298 u78 78),(R Z4200 u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1070 u93 93),(R Z5230 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2019 71),Z5972,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2905,Z6878,Z2905,Z2905⟩⟩,⟨⟨Z480,Z4649,Z480,Z480⟩,⟨(R u84 Z1226 84),Z5380,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u36 Z2257 36),(R (R Z6196 u28 28) u92 92),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u126 Z3204 126),(R (R Z7249 u28 28) u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4864 u117 117),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1585,(R Z5532 u93 93),Z1585,Z1585⟩,⟨Z2487,Z6440,Z2487,Z2487⟩,⟨Z3489,(R (R Z7645 u28 28) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z901 84),(R Z5019 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1842 36),(R Z5784 u117 117),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u84 Z2705 84),(R (R Z6738 u28 28) u92 92),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u71 Z330 71),Z4293,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1114,Z5289,Z1114,Z1114⟩,⟨(R u57 Z2089 57),Z6024,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2951 121),Z6957,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z522,(R Z4735 u78 78),Z522,Z522⟩,⟨(R u30 Z1305 30),(R Z5423 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2310,Z6248,Z2310,Z2310⟩,⟨Z3318,(R (R Z7358 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z714 7),(R Z4926 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5566 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2556 u117 117),Z6500,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3550,(R (R Z7693 u28 28) u92 92),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3915,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u20 20),(R Z5046 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1922 u117 117),Z5841,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2825,Z6791,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),(R Z4396 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1146 7),(R Z5313 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,Z6076,Z2171,Z2171⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7001,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z559,Z4782,Z559,Z559⟩,⟨Z1384,Z5441,Z1384,Z1384⟩,⟨(R u126 Z2386 126),(R (R Z6312 u28 28) u92 92),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3353,Z7508,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z751 71),(R Z4946 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z5601,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,(R (R Z6554 u28 28) u92 92),Z2613,Z2613⟩,⟨Z3652,(R (R Z7750 u28 28) u92 92),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,Z7817,(R u1 Z12 1)⟩,⟨(R Z807 u78 78),(R (R Z4972 u78 78) u93 93),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1764 u100 100),(R Z5643 u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2649,Z6622,Z2649,Z2649⟩⟩,⟨⟨Z247,(R (R Z4067 u78 78) u93 93),Z247,Z247⟩,⟨(R (R u84 Z1018 84) u92 92),Z5209,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5866,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R Z2872 u117 117),(R (R Z6847 u28 28) u92 92),(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨Z436,Z4544,Z436,Z436⟩,⟨(R Z1208 u20 20),Z5349,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u107 Z2235 107),Z6154,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7135 u28 28) u92 92),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z597 u92 92),Z4832,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5505 u117 117),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u107 Z2440 107),Z6394,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3428,(R (R Z7593 u28 28) u92 92),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3821,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R Z5004 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1827 36),Z5740,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2669 36),Z6708,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4237 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5234 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2024 u104 104),Z5984,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2926 u128 128),Z6892,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R Z487 u78 78),Z4662,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1235,Z5401,Z1235,Z1235⟩,⟨Z2261,Z6208,Z2261,Z2261⟩,⟨Z3211,(R (R Z7254 u28 28) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R Z651 u93 93),Z4881,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1597,(R (R Z5538 u93 93) u117 117),Z1597,Z1597⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z6456 u28 28) u92 92),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3503,(R (R Z7650 u28 28) u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z905 84),(R Z5031 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1885,Z5820,Z1885,Z1885⟩,⟨Z2735,Z6752,Z2735,Z2735⟩⟩,⟨⟨Z334,Z4319,Z334,Z334⟩,⟨(R Z1124 u94 94),Z5297,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2119 121),Z6036,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2955 121),(R (R Z6972 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4741 u78 78),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5427 u93 93) u117 117),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2330,Z6260,Z2330,Z2330⟩,⟨Z3322,(R (R Z7413 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z722 7),(R Z4931 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5575 u93 93),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6520,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3575,Z7705,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3996 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z948 84),(R (R Z5051 u78 78) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 Z1928 40),Z5846,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2829,(R (R Z6808 u28 28) u92 92),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4405 u93 93) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R Z5327 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2180,Z6092,Z2180,Z2180⟩,⟨(R u57 Z3020 57),(R (R Z7043 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4789,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1390 u92 92),Z5463,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2401,Z6328,Z2401,Z2401⟩,⟨Z3375,(R (R Z7522 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z770,(R Z4950 u78 78),Z770,Z770⟩,⟨Z1712,Z5611,Z1712,Z1712⟩,⟨Z2625,(R (R Z6562 u28 28) u92 92),Z2625,Z2625⟩,⟨Z3663,(R (R Z7755 u28 28) u92 92),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R (R Z4977 u78 78) u93 93),Z811,Z811⟩,⟨Z1803,(R Z5649 u117 117),Z1803,Z1803⟩,⟨Z2656,Z6644,Z2656,Z2656⟩⟩,⟨⟨Z269,(R Z4084 u78 78),Z269,Z269⟩,⟨(R (R u84 Z1022 84) u92 92),Z5220,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u7 Z1990 7),(R Z5870 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2876,Z6857,Z2876,Z2876⟩⟩,⟨⟨Z456,Z4578,Z456,Z456⟩,⟨(R u84 Z1215 84),Z5367,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2239 107),Z6168,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3119 u92 92) u128 128),(R (R Z7178 u28 28) u92 92),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z609,Z4849,Z609,Z609⟩,⟨Z1557,(R Z5511 u93 93),Z1557,Z1557⟩,⟨Z2451,Z6408,Z2451,Z2451⟩,⟨Z3443,Z7597,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z886 u20 20),(R Z5009 u78 78),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z5766,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨Z2677,Z6717,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z321 71),Z4252,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1079,Z5246,Z1079,Z1079⟩,⟨(R u40 (R u36 Z2042 36) 40),(R (R Z5992 u28 28) u92 92),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R u57 Z2939 57),Z6920,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z491 u78 78),Z4682,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 Z1265 121),Z5409,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2272 107),Z6224,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7297 u28 28) u92 92),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z657,Z4886,Z657,Z657⟩,⟨(R Z1602 u93 93),(R Z5548 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u57 Z2509 57),Z6472,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,Z7660,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z909,(R Z5037 u78 78),Z909,Z909⟩,⟨Z1895,(R Z5828 u117 117),Z1895,Z1895⟩,⟨(R (R Z2744 u54 54) u61 61),Z6757,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4342,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1129,Z5301,Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z6044,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2959 121),Z6990,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z546,(R (R Z4747 u78 78) u117 117),Z546,Z546⟩,⟨Z1353,Z5432,Z1353,Z1353⟩,⟨Z2342,Z6284,Z2342,Z2342⟩,⟨Z3328,(R (R Z7449 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z736 71),(R Z4936 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R Z5579 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,Z6532,Z2596,Z2596⟩,⟨Z3611,(R (R Z7735 u28 28) u92 92),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4026,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z969,(R Z5194 u93 93),Z969,Z969⟩,⟨Z1957,Z5851,Z1957,Z1957⟩,⟨Z2837,Z6818,Z2837,Z2837⟩⟩,⟨⟨(R u1 Z392 1),(R Z4420 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),(R Z5333 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2187,Z6104,Z2187,Z2187⟩,⟨(R u57 Z3033 57),Z7073,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z576,(R Z4795 u117 117),Z576,Z576⟩,⟨(R u30 Z1450 30),Z5481,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2425,Z6348,Z2425,Z2425⟩,⟨Z3382,(R (R Z7529 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z779,(R Z4955 u78 78),Z779,Z779⟩,⟨Z1729,Z5616,Z1729,Z1729⟩,⟨Z2633,Z6576,Z2633,Z2633⟩,⟨Z3696,(R (R Z7765 u28 28) u92 92),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z4984 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z5710,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2661,Z6660,Z2661,Z2661⟩⟩,⟨⟨(R Z294 u78 78),(R Z4103 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1044,(R Z5225 u93 93),Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z5956,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2885,Z6865,Z2885,Z2885⟩⟩,⟨⟨Z464,Z4632,Z464,Z464⟩,⟨(R u84 Z1221 84),Z5376,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u36 Z2253 36),Z6184,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7195,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z621,Z4858,Z621,Z621⟩,⟨Z1574,(R (R Z5517 u93 93) u117 117),Z1574,Z1574⟩,⟨(R u40 Z2472 40),Z6420,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3470,Z7628,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z892 84),(R Z5015 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u40 (R u36 Z1835 36) 40),Z5773,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨Z2693,Z6723,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z326 71),Z4272,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1088,Z5274,Z1088,Z1088⟩,⟨(R u40 (R u36 Z2048 36) 40),Z6004,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u57 Z2946 57),(R (R Z6936 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4709 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1277 121),Z5415,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2281,Z6234,Z2281,Z2281⟩,⟨(R Z3258 u128 128),(R (R Z7333 u28 28) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z705,(R Z4921 u78 78),Z705,Z705⟩,⟨Z1606,(R Z5561 u93 93),Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z6488,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3545,(R (R Z7688 u28 28) u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,⟨Z935,(R Z5041 u78 78),Z935,Z935⟩,⟨Z1908,(R Z5832 u117 117),Z1908,Z1908⟩,⟨(R u126 Z2815 126),(R (R Z6769 u28 28) u92 92),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4371 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R Z5308 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6060,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),(R (R Z6995 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z551,Z4768,Z551,Z551⟩,⟨Z1367,Z5437,Z1367,Z1367⟩,⟨Z2347,Z6300,Z2347,Z2347⟩,⟨Z3339,Z7466,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z745 71),(R Z4941 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R (R Z5583 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2608,(R (R Z6542 u28 28) u92 92),Z2608,Z2608⟩,⟨Z3644,(R (R Z7742 u28 28) u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4038,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1002 84),Z5201,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1969,(R Z5857 u117 117),Z1969,Z1969⟩,⟨Z2850,Z6835,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z415 65),Z4448,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R Z5337 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2220 107),Z6120,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z3048 121),(R (R Z7097 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z583,(R Z4799 u93 93),Z583,Z583⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5493,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2430,(R (R Z6362 u28 28) u92 92),Z2430,Z2430⟩,⟨Z3388,Z7548,Z3388,Z3388⟩⟩,⟨⟨Z791,(R Z4961 u78 78),Z791,Z791⟩,⟨Z1755,Z5631,Z1755,Z1755⟩,⟨Z2637,Z6596,Z2637,Z2637⟩,⟨Z3712,Z7769,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,Z7801,(R u1 Z6 1)⟩,⟨Z804,(R (R Z4968 u78 78) u93 93),Z804,Z804⟩,⟨(R Z1760 u100 100),Z5638,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2645,Z6606,Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4059 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1012 84),Z5206,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1975,(R Z5863 u117 117),Z1975,Z1975⟩,⟨Z2860,(R (R Z6844 u28 28) u92 92),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z427 65),Z4524,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),Z5345,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2225 107),Z6136,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z3059 121),(R (R Z7130 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z594,(R Z4825 u93 93),Z594,Z594⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5500,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2437,Z6380,Z2437,Z2437⟩,⟨Z3424,(R (R Z7589 u28 28) u92 92),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3805,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R Z4989 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 (R u36 Z1824 36) 40),Z5732,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨Z2666,Z6696,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z304 7),Z4224,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1072 u117 117),(R (R Z5231 u93 93) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2021 71),Z5974,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2908,Z6879,Z2908,Z2908⟩⟩,⟨⟨Z481,Z4650,Z481,Z481⟩,⟨(R u84 Z1227 84),Z5381,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2258,Z6200,Z2258,Z2258⟩,⟨(R u126 Z3205 126),(R (R Z7250 u28 28) u92 92),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z647 u78 78),Z4865,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1586,(R Z5534 u93 93),Z1586,Z1586⟩,⟨Z2493,Z6444,Z2493,Z2493⟩,⟨Z3498,(R (R Z7646 u28 28) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z902 84),(R Z5020 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1871,Z5786,Z1871,Z1871⟩,⟨(R u84 Z2707 84),Z6744,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z331 71),Z4308,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1118,Z5293,Z1118,Z1118⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6026,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2952 121),(R (R Z6961 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z525,(R Z4736 u78 78),Z525,Z525⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5424 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2313,Z6252,Z2313,Z2313⟩,⟨Z3319,(R (R Z7360 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),(R Z4927 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1640,(R (R Z5568 u93 93) u117 117),Z1640,Z1640⟩,⟨Z2560,Z6508,Z2560,Z2560⟩,⟨Z3564,(R (R Z7694 u28 28) u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3931,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R (R Z5047 u78 78) u117 117),Z943,Z943⟩,⟨(R Z1923 u117 117),(R Z5843 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2826,Z6794,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z363 71),(R Z4400 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1148 7),Z5314,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2173,Z6080,Z2173,Z2173⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7014,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z561,(R Z4785 u93 93),Z561,Z561⟩,⟨Z1385,Z5456,Z1385,Z1385⟩,⟨(R u126 Z2388 126),Z6316,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3357,Z7510,Z3357,Z3357⟩⟩,⟨⟨Z754,(R Z4947 u78 78),Z754,Z754⟩,⟨(R u65 Z1703 65),Z5602,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,(R (R Z6556 u28 28) u92 92),Z2619,Z2619⟩,⟨Z3653,(R (R Z7751 u28 28) u92 92),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3762,Z7827,(R u1 Z13 1)⟩,⟨(R Z808 u78 78),(R (R Z4973 u78 78) u93 93),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1765,Z5644,Z1765,Z1765⟩,⟨Z2651,Z6628,Z2651,Z2651⟩⟩,⟨⟨Z259,(R (R Z4068 u78 78) u93 93),Z259,Z259⟩,⟨(R u84 Z1019 84),Z5215,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5867,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R Z2873 u117 117),Z6848,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨Z440,Z4548,Z440,Z440⟩,⟨(R u84 Z1209 84),Z5350,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2236 107),Z6160,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7136 u28 28) u92 92),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z598 u92 92),(R Z4834 u117 117),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5507,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2441,Z6396,Z2441,Z2441⟩,⟨Z3430,(R (R Z7594 u28 28) u92 92),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,(R Z5005 u78 78),Z864,Z864⟩,⟨(R u36 Z1828 36),Z5741,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2671,Z6710,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z318 71),(R Z4240 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1076,Z5241,Z1076,Z1076⟩,⟨(R u40 (R u36 Z2035 36) 40),Z5986,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6893,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R Z488 u78 78),Z4665,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u57 Z1239 57),Z5403,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2262 36),Z6212,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3231,Z7262,Z3231,Z3231⟩⟩,⟨⟨Z653,Z4882,Z653,Z653⟩,⟨Z1598,(R Z5540 u93 93),Z1598,Z1598⟩,⟨(R (R Z2505 u104 104) u128 128),Z6460,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3505,(R (R Z7651 u28 28) u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z906 84),(R (R Z5032 u78 78) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1888,Z5821,Z1888,Z1888⟩,⟨Z2738,Z6753,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z335 7),Z4320,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1126 u94 94),Z5298,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6038,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2956 121),Z6978,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4744 u78 78),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1339 u94 94),(R Z5428 u93 93),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2332,Z6264,Z2332,Z2332⟩,⟨Z3323,(R (R Z7434 u28 28) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4933 u78 78) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5576 u93 93),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6524,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3579,Z7708,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,⟨(R u84 Z950 84),(R (R Z5052 u78 78) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 Z1937 40),(R Z5847 u117 117),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2830,Z6810,Z2830,Z2830⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4408 u93 93) u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1163 71),(R Z5329 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2183,Z6094,Z2183,Z2183⟩,⟨(R u57 Z3022 57),(R (R Z7058 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4792,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1391 u92 92),Z5466,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2404,Z6340,Z2404,Z2404⟩,⟨Z3376,(R (R Z7524 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z771,(R Z4951 u78 78),Z771,Z771⟩,⟨(R u36 Z1723 36),Z5612,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2626,(R (R Z6564 u28 28) u92 92),Z2626,Z2626⟩,⟨Z3665,(R (R Z7756 u28 28) u92 92),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3778,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R (R Z4978 u78 78) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1805 107),Z5650,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2658,Z6646,Z2658,Z2658⟩⟩,⟨⟨Z270,(R Z4092 u78 78),Z270,Z270⟩,⟨Z1023,Z5221,Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z5871 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2877 u117 117),Z6859,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z459,Z4622,Z459,Z459⟩,⟨Z1217,Z5370,Z1217,Z1217⟩,⟨(R u107 Z2240 107),Z6172,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7179,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z615,Z4852,Z615,Z615⟩,⟨Z1560,(R Z5513 u93 93),Z1560,Z1560⟩,⟨Z2454,(R (R Z6410 u28 28) u92 92),Z2454,Z2454⟩,⟨Z3445,Z7608,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z35,Z3828,Z35,Z35⟩,⟨(R Z887 u20 20),(R Z5010 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1832 36),Z5768,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u36 Z2678 36),Z6719,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u71 Z322 71),Z4256,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u30 Z1081 30),Z5261,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u40 Z2044 40),Z5996,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u57 Z2940 57),(R (R Z6922 u28 28) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z492 u78 78),Z4684,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u121 Z1270 121),Z5410,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2274 107),Z6226,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3255,Z7298,Z3255,Z3255⟩⟩,⟨⟨Z663,Z4887,Z663,Z663⟩,⟨(R Z1603 u93 93),(R Z5549 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u57 Z2512 57),Z6480,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3521,Z7665,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z910,(R (R Z5038 u78 78) u117 117),Z910,Z910⟩,⟨Z1897,Z5829,Z1897,Z1897⟩,⟨(R u126 Z2809 126),Z6758,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4356 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1132 7),(R Z5303 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z6048,Z2136,Z2136⟩,⟨(R u121 Z2960 121),(R (R Z6992 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z547,(R Z4748 u78 78),Z547,Z547⟩,⟨Z1358,Z5433,Z1358,Z1358⟩,⟨Z2344,Z6288,Z2344,Z2344⟩,⟨Z3333,(R (R Z7450 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z739 71),(R Z4937 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R Z5580 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2598,(R (R Z6534 u28 28) u92 92),Z2598,Z2598⟩,⟨Z3613,(R (R Z7737 u28 28) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4028,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z997 84),Z5195,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1959,Z5852,Z1959,Z1959⟩,⟨Z2838,Z6821,Z2838,Z2838⟩⟩,⟨⟨(R u1 Z398 1),Z4429,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),(R Z5334 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2188,Z6108,Z2188,Z2188⟩,⟨(R u121 Z3045 121),Z7078,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z577,Z4796,Z577,Z577⟩,⟨(R u30 Z1455 30),Z5483,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2426 u43 43),Z6352,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3384,(R (R Z7530 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨Z780,(R Z4956 u78 78),Z780,Z780⟩,⟨Z1743,Z5625,Z1743,Z1743⟩,⟨Z2634,Z6580,Z2634,Z2634⟩,⟨Z3707,(R (R Z7766 u28 28) u92 92),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z4985 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1820 36),Z5714,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2662,Z6664,Z2662,Z2662⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4108 u78 78) u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1046,(R Z5227 u93 93),Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z5960,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u40 Z2888 40),Z6867,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z469,(R Z4636 u117 117),Z469,Z469⟩,⟨Z1223,Z5377,Z1223,Z1223⟩,⟨Z2254,Z6188,Z2254,Z2254⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7217 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z623,Z4861,Z623,Z623⟩,⟨Z1577,(R Z5518 u93 93),Z1577,Z1577⟩,⟨(R (R Z2477 u46 46) u64 64),Z6424,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3471,(R (R Z7633 u28 28) u92 92),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z894 84),(R Z5016 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u40 (R u36 Z1836 36) 40),Z5776,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u84 Z2696 84),Z6725,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z327 71),Z4284,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1103,Z5275,Z1103,Z1103⟩,⟨(R u40 (R u36 Z2049 36) 40),Z6008,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6937,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z517 u43 43),Z4722,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1282 u93 93),(R Z5418 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2284,Z6236,Z2284,Z2284⟩,⟨(R Z3259 u128 128),(R (R Z7343 u28 28) u92 92),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4922 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u30 Z1608 30),(R (R Z5562 u93 93) u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 Z2542 121),Z6492,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3546,(R (R Z7689 u28 28) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3883,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),(R Z5042 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1919,(R Z5833 u117 117),Z1919,Z1919⟩,⟨(R u126 Z2816 126),Z6775,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4372 u93 93),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u7 Z1141 7),(R Z5309 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,(R (R Z6062 u28 28) u92 92),Z2164,Z2164⟩,⟨(R u121 Z2964 121),(R (R Z6997 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z553,Z4771,Z553,Z553⟩,⟨Z1378,Z5438,Z1378,Z1378⟩,⟨(R u126 Z2377 126),Z6304,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,Z7484,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z746 71),(R Z4942 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z5584 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2610,(R (R Z6544 u28 28) u92 92),Z2610,Z2610⟩,⟨Z3645,(R (R Z7744 u28 28) u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4042,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1003 84),Z5202,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1971 u104 104),(R Z5858 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2856,(R (R Z6839 u28 28) u92 92),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z418 65),(R Z4453 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R Z5338 u93 93),Z1182,Z1182⟩,⟨(R u107 Z2221 107),Z6124,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 Z3055 121),(R (R Z7108 u28 28) u92 92),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z585,Z4800,Z585,Z585⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5494,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u107 Z2432 107),(R (R Z6364 u28 28) u92 92),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3390,Z7563,Z3390,Z3390⟩⟩,⟨⟨Z794,(R (R Z4962 u78 78) u117 117),Z794,Z794⟩,⟨Z1756,Z5632,Z1756,Z1756⟩,⟨Z2640,Z6598,Z2640,Z2640⟩,⟨Z3713,Z7778,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,Z7806,(R u1 Z7 1)⟩,⟨(R Z805 u78 78),(R (R Z4969 u78 78) u93 93),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R Z1761 u100 100),Z5640,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2646,Z6614,Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4060 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1015 84),Z5207,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1976 u104 104),(R Z5864 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2868,(R (R Z6845 u28 28) u92 92),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z430 65),Z4528,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1206,Z5346,Z1206,Z1206⟩,⟨(R u107 Z2230 107),Z6144,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7133 u28 28) u92 92),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z595 u92 92),Z4828,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5502,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u107 Z2438 107),Z6386,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3425,(R (R Z7590 u28 28) u92 92),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R Z4990 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z5736,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨Z2667,Z6700,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z314 7),Z4232,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5232 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2022 71),Z5976,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2911,Z6881,Z2911,Z2911⟩⟩,⟨⟨Z482,Z4654,Z482,Z482⟩,⟨Z1228,Z5391,Z1228,Z1228⟩,⟨(R u36 Z2259 36),Z6202,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u126 Z3207 126),(R (R Z7251 u28 28) u92 92),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4866,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1588,(R Z5535 u93 93),Z1588,Z1588⟩,⟨(R (R Z2501 u104 104) u128 128),Z6448,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3500,(R (R Z7648 u28 28) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z903 84),(R Z5029 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1876,Z5788,Z1876,Z1876⟩,⟨(R u84 Z2710 84),Z6746,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4313 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1121,Z5295,Z1121,Z1121⟩,⟨(R u121 Z2115 121),Z6028,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2953 121),Z6963,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4737 u78 78) u93 93),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1322,(R Z5425 u93 93),Z1322,Z1322⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6254 u28 28) u92 92),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3320,Z7367,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z719 7),(R Z4929 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5571 u93 93),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6512,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3568,(R (R Z7695 u28 28) u92 92),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3947,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z945 84),(R Z5048 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1924,Z5844,Z1924,Z1924⟩,⟨Z2827,Z6795,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z365 71),(R Z4403 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),Z5321,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2175,Z6086,Z2175,Z2175⟩,⟨Z3018,Z7032,Z3018,Z3018⟩⟩,⟨⟨Z564,Z4786,Z564,Z564⟩,⟨(R Z1388 u92 92),Z5459,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2391 126),Z6320,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3372,Z7518,Z3372,Z3372⟩⟩,⟨⟨Z758,(R (R Z4948 u78 78) u117 117),Z758,Z758⟩,⟨(R u65 Z1704 65),Z5605,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R (R Z6558 u28 28) u92 92),Z2620,Z2620⟩,⟨Z3656,(R (R Z7752 u28 28) u92 92),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,Z7828,(R u1 Z15 1)⟩,⟨Z809,(R (R (R Z4975 u78 78) u93 93) u117 117),Z809,Z809⟩,⟨(R Z1791 u43 43),Z5646,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2652,Z6632,Z2652,Z2652⟩⟩,⟨⟨Z267,(R Z4072 u78 78),Z267,Z267⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5218 u117 117),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5868,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R Z2874 u117 117),Z6849,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z452,Z4560,Z452,Z452⟩,⟨Z1212,Z5351,Z1212,Z1212⟩,⟨(R u107 Z2237 107),Z6162,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7146,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z599,Z4835,Z599,Z599⟩,⟨Z1553,Z5508,Z1553,Z1553⟩,⟨(R u107 Z2444 107),Z6400,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3437,(R (R Z7595 u28 28) u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R Z5006 u78 78),Z882,Z882⟩,⟨(R u40 (R u36 Z1829 36) 40),Z5746,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u36 Z2672 36),Z6712,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 Z319 71),Z4244,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,(R Z5243 u117 117),Z1077,Z1077⟩,⟨(R u40 (R u36 Z2036 36) 40),Z5988,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R (R Z2929 u104 104) u128 128),Z6895,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R Z489 u78 78),Z4666,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u57 Z1242 57),Z5405,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2269 107),Z6218,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7266,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z654,Z4883,Z654,Z654⟩,⟨(R Z1600 u93 93),(R Z5541 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6464,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3506,Z7652,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z907,(R Z5035 u78 78),Z907,Z907⟩,⟨Z1893,Z5822,Z1893,Z1893⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6754 u28 28) u92 92),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4328,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1127 u94 94),(R Z5299 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6040,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2957 121),Z6980,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4745 u78 78),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5429 u93 93),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2334,Z6268,Z2334,Z2334⟩,⟨Z3325,(R (R Z7444 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z725 7),(R Z4934 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5577 u93 93) u117 117),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2589,Z6526,Z2589,Z2589⟩,⟨Z3609,Z7728,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4020,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u84 Z952 84),(R (R Z5053 u78 78) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1955,(R Z5848 u117 117),Z1955,Z1955⟩,⟨Z2833,Z6814,Z2833,Z2833⟩⟩,⟨⟨Z387,(R Z4412 u93 93),Z387,Z387⟩,⟨(R u71 Z1165 71),(R Z5330 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2185,Z6096,Z2185,Z2185⟩,⟨(R u57 Z3029 57),Z7059,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z573,Z4793,Z573,Z573⟩,⟨(R Z1392 u92 92),Z5471,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2415,Z6342,Z2415,Z2415⟩,⟨Z3378,(R (R Z7525 u28 28) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z774,(R (R Z4952 u78 78) u93 93),Z774,Z774⟩,⟨(R u36 Z1724 36),Z5614,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2631,(R (R Z6566 u28 28) u92 92),Z2631,Z2631⟩,⟨Z3670,(R (R Z7757 u28 28) u92 92),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3780,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z4980 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1808 107),Z5651,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2659,Z6648,Z2659,Z2659⟩⟩,⟨⟨Z289,(R Z4094 u78 78),Z289,Z289⟩,⟨Z1032,(R Z5222 u93 93),Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z5872,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2878,Z6860,Z2878,Z2878⟩⟩,⟨⟨Z461,Z4624,Z461,Z461⟩,⟨(R u84 Z1219 84),Z5372,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2241 107),Z6176,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3121 u92 92),Z7185,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z618,Z4856,Z618,Z618⟩,⟨Z1566,(R Z5514 u93 93),Z1566,Z1566⟩,⟨(R u40 Z2459 40),(R (R Z6412 u28 28) u92 92),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3447,Z7609,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z888 u20 20),(R Z5011 u78 78),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z1833 36),(R Z5770 u117 117),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u36 Z2680 36),Z6720,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4259 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1082,Z5266,Z1082,Z1082⟩,⟨(R u40 Z2046 40),Z5998,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u57 Z2941 57),Z6923,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z493,Z4688,Z493,Z493⟩,⟨(R u121 Z1271 121),Z5411,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2275 107),Z6228,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3256,(R (R Z7310 u28 28) u92 92),Z3256,Z3256⟩⟩,⟨⟨(R u30 Z664 30),Z4888,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1604,(R Z5550 u93 93),Z1604,Z1604⟩,⟨(R u57 Z2518 57),Z6484,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3522,Z7669,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z915,(R Z5039 u78 78),Z915,Z915⟩,⟨Z1899,Z5830,Z1899,Z1899⟩,⟨(R u126 Z2812 126),Z6762,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4367,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1135 7),Z5304,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6052,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),(R (R Z6993 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z548,(R Z4749 u78 78),Z548,Z548⟩,⟨Z1361,Z5435,Z1361,Z1361⟩,⟨Z2345,Z6292,Z2345,Z2345⟩,⟨Z3335,Z7457,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4938 u78 78) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R (R Z5581 u93 93) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,(R (R Z6536 u28 28) u92 92),Z2602,Z2602⟩,⟨Z3616,(R (R Z7739 u28 28) u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4030,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z999 84),Z5197,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1960,Z5854,Z1960,Z1960⟩,⟨Z2839,(R (R Z6829 u28 28) u92 92),Z2839,Z2839⟩⟩,⟨⟨(R u1 Z404 1),Z4431,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1172 71),(R Z5335 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2216 107),Z6112,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z3046 121),Z7084,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z579,Z4797,Z579,Z579⟩,⟨Z1461,Z5487,Z1461,Z1461⟩,⟨(R Z2427 u43 43),Z6356,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3385,Z7531,Z3385,Z3385⟩⟩,⟨⟨Z783,(R Z4959 u78 78),Z783,Z783⟩,⟨Z1744,Z5626,Z1744,Z1744⟩,⟨Z2635,Z6588,Z2635,Z2635⟩,⟨Z3708,(R (R Z7767 u28 28) u92 92),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z4986 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1821 36),Z5715,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2663,Z6668,Z2663,Z2663⟩⟩,⟨⟨Z296,(R Z4116 u78 78),Z296,Z296⟩,⟨Z1047,(R Z5228 u93 93),Z1047,Z1047⟩,⟨(R u71 Z2016 71),Z5964,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u40 Z2897 40),Z6870,(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨Z470,Z4646,Z470,Z470⟩,⟨Z1224,(R Z5378 u117 117),Z1224,Z1224⟩,⟨Z2255,Z6192,Z2255,Z2255⟩,⟨(R u126 Z3197 126),Z7219,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z625,Z4862,Z625,Z625⟩,⟨Z1578,(R Z5519 u93 93),Z1578,Z1578⟩,⟨Z2481,Z6428,Z2481,Z2481⟩,⟨Z3472,Z7639,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,(R (R Z5017 u78 78) u117 117),Z897,Z897⟩,⟨(R u40 (R u36 Z1837 36) 40),Z5777,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R u84 Z2699 84),Z6727,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u71 Z328 71),Z4286,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,Z5287,Z1105,Z1105⟩,⟨(R u40 Z2054 40),Z6016,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u121 Z2949 121),(R (R Z6949 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4724,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1288,(R Z5420 u93 93),Z1288,Z1288⟩,⟨(R Z2294 u100 100),Z6240,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R Z3260 u128 128),(R (R Z7353 u28 28) u92 92),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4923 u78 78) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u30 Z1609 30),(R Z5563 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u121 Z2547 121),(R (R Z6494 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3547,(R (R Z7690 u28 28) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3884,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5043 u78 78) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1920 u117 117),(R Z5834 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2818 126),Z6777,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4380 u93 93),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u7 Z1143 7),Z5310,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,(R (R Z6064 u28 28) u92 92),Z2166,Z2166⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6999 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z555,Z4774,Z555,Z555⟩,⟨Z1379,(R Z5439 u117 117),Z1379,Z1379⟩,⟨(R u126 Z2380 126),Z6308,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3351,(R (R Z7491 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z748 71),(R Z4944 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z5585 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,(R (R Z6546 u28 28) u92 92),Z2611,Z2611⟩,⟨Z3647,(R (R Z7746 u28 28) u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4046,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1006 84),Z5203,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1972 u104 104),(R Z5859 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2857,(R (R Z6840 u28 28) u92 92),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z421 65),Z4464,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1197,(R Z5339 u93 93),Z1197,Z1197⟩,⟨(R u107 Z2222 107),Z6128,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z7118 u28 28) u92 92),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z587,Z4812,Z587,Z587⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5497,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u107 Z2433 107),Z6368,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3413,(R (R Z7568 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨Z801,(R Z4963 u78 78),Z801,Z801⟩,⟨Z1757,Z5635,Z1757,Z1757⟩,⟨Z2642,Z6600,Z2642,Z2642⟩,⟨Z3737,Z7791,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3757,Z7813,(R u1 Z10 1)⟩,⟨(R Z806 u78 78),(R (R Z4971 u78 78) u93 93),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1762 u100 100),Z5642,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2647,Z6620,Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4064 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5208 u93 93),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1977,(R Z5865 u117 117),Z1977,Z1977⟩,⟨Z2869,(R (R Z6846 u28 28) u92 92),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z431 65),Z4532,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1207 u20 20),Z5347,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2233 107),Z6148,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3071,(R (R Z7134 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R Z596 u92 92),Z4831,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5503 u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u107 Z2439 107),Z6392,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3427,(R (R Z7591 u28 28) u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3818,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z5002 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1826 36),Z5738,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2668,Z6704,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z316 7),Z4236,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5233 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),Z5980,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2925 u104 104) u128 128),(R (R Z6891 u28 28) u92 92),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨Z486,Z4661,Z486,Z486⟩,⟨Z1232,Z5397,Z1232,Z1232⟩,⟨(R u36 Z2260 36),Z6204,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z7253 u28 28) u92 92),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4867,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1589,(R Z5537 u93 93),Z1589,Z1589⟩,⟨(R Z2503 u128 128),Z6452,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3501,(R (R Z7649 u28 28) u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z904 84),(R Z5030 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1879,(R Z5819 u117 117),Z1879,Z1879⟩,⟨(R Z2713 u100 100),Z6748,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4316 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1123 u94 94),Z5296,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2117 121),Z6032,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2954 121),Z6965,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4738 u78 78),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5426 u93 93),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2323,(R (R Z6256 u28 28) u92 92),Z2323,Z2323⟩,⟨Z3321,Z7375,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z720 7),(R Z4930 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5574 u93 93),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6518,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3572,(R (R Z7696 u28 28) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3976 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),(R Z5050 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u40 Z1925 40),Z5845,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2828,(R (R Z6796 u28 28) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z366 71),(R Z4404 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),Z5325,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2177,Z6088,Z2177,Z2177⟩,⟨(R u57 Z3019 57),Z7040,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z568,Z4788,Z568,Z568⟩,⟨(R Z1389 u92 92),(R Z5460 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2396 u78 78),Z6324,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3373,Z7520,Z3373,Z3373⟩⟩,⟨⟨Z768,(R Z4949 u78 78),Z768,Z768⟩,⟨Z1706,Z5610,Z1706,Z1706⟩,⟨Z2623,(R (R Z6560 u28 28) u92 92),Z2623,Z2623⟩,⟨Z3661,(R (R Z7753 u28 28) u92 92),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,Z7849,(R u1 Z16 1)⟩,⟨(R Z810 u78 78),(R (R Z4976 u78 78) u93 93),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u107 Z1802 107),(R Z5647 u117 117),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2655,Z6640,Z2655,Z2655⟩⟩,⟨⟨Z268,(R Z4080 u78 78),Z268,Z268⟩,⟨(R (R u84 Z1021 84) u92 92),Z5219,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5869 u117 117),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R Z2875 u117 117),Z6856,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨Z453,Z4562,Z453,Z453⟩,⟨(R u84 Z1213 84),Z5363,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2238 107),Z6164,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7175,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z606,Z4837,Z606,Z606⟩,⟨Z1554,(R Z5510 u93 93),Z1554,Z1554⟩,⟨(R u107 Z2446 107),Z6404,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3441,(R (R Z7596 u28 28) u92 92),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3826,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z885 u20 20),(R Z5007 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u40 (R u36 Z1830 36) 40),Z5750,(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u36 Z2674 36),Z6714,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 Z320 71),Z4248,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 Z1078 30),Z5244,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u40 (R u36 Z2041 36) 40),(R (R Z5990 u28 28) u92 92),(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨(R (R Z2930 u104 104) u128 128),(R (R Z6907 u28 28) u92 92),(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨Z490,Z4670,Z490,Z490⟩,⟨(R u57 Z1248 57),Z5407,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2271 107),Z6220,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7274,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z655 30),Z4884,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1601 u93 93),(R Z5544 u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2507,Z6468,Z2507,Z2507⟩,⟨Z3517,Z7659,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z908,(R Z5036 u78 78),Z908,Z908⟩,⟨Z1894,(R Z5824 u117 117),Z1894,Z1894⟩,⟨(R (R Z2741 u54 54) u61 61),Z6756,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4340,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1128 u94 94),Z5300,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6042,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2958 121),Z6988,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z540,(R Z4746 u78 78),Z540,Z540⟩,⟨Z1341,(R Z5430 u93 93),Z1341,Z1341⟩,⟨Z2336,Z6272,Z2336,Z2336⟩,⟨Z3326,(R (R Z7446 u28 28) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z733 71),(R Z4935 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,(R Z5578 u93 93),Z1659,Z1659⟩,⟨Z2590,Z6528,Z2590,Z2590⟩,⟨Z3610,(R (R Z7734 u28 28) u92 92),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4022,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z958,(R Z5055 u78 78),Z958,Z958⟩,⟨Z1956,Z5850,Z1956,Z1956⟩,⟨Z2836,Z6815,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z389 1),(R Z4416 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),(R Z5332 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2186,Z6100,Z2186,Z2186⟩,⟨(R u57 Z3031 57),(R (R Z7072 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z574,Z4794,Z574,Z574⟩,⟨Z1393,Z5472,Z1393,Z1393⟩,⟨(R Z2423 u43 43),Z6344,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3380,(R (R Z7527 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z777,(R Z4953 u78 78),Z777,Z777⟩,⟨(R u36 Z1726 36),Z5615,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2632,(R (R Z6568 u28 28) u92 92),Z2632,Z2632⟩,⟨Z3689,(R (R Z7764 u28 28) u92 92),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3782,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z4981 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1814 u100 100),Z5652,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2660,Z6652,Z2660,Z2660⟩⟩,⟨⟨Z292,(R Z4096 u78 78),Z292,Z292⟩,⟨Z1041,(R Z5224 u93 93),Z1041,Z1041⟩,⟨(R u7 Z1995 7),Z5954,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u40 Z2884 40),Z6861,(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨Z462,Z4630,Z462,Z462⟩,⟨(R u84 Z1220 84),Z5375,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2242,Z6180,Z2242,Z2242⟩,⟨(R (R Z3123 u92 92) u128 128),(R (R Z7192 u28 28) u92 92),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z620,Z4857,Z620,Z620⟩,⟨Z1572,(R Z5515 u93 93),Z1572,Z1572⟩,⟨(R u40 Z2463 40),Z6416,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3469,Z7614,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z891 84),(R Z5014 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1834 36),Z5772,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2683 36),(R (R Z6721 u28 28) u92 92),(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4260 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u30 Z1087 30),Z5270,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u40 (R u36 Z2047 36) 40),Z6002,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u57 Z2945 57),Z6926,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z514,(R Z4693 u117 117),Z514,Z514⟩,⟨(R u121 Z1276 121),(R Z5413 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2278 107),Z6232,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3257,(R (R Z7322 u28 28) u92 92),Z3257,Z3257⟩⟩,⟨⟨(R u30 Z669 30),Z4903,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1605 u93 93),(R Z5559 u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u121 Z2535 121),Z6486,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,Z7672,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,(R Z5040 u78 78),Z917,Z917⟩,⟨Z1902,Z5831,Z1902,Z1902⟩,⟨(R u126 Z2813 126),Z6763,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4368,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u7 Z1137 7),(R Z5307 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6056,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),(R (R Z6994 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z550,(R Z4750 u78 78),Z550,Z550⟩,⟨(R Z1364 u28 28),Z5436,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2346,Z6296,Z2346,Z2346⟩,⟨Z3337,Z7458,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z742 71),(R Z4939 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R (R Z5582 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,(R (R Z6538 u28 28) u92 92),Z2607,Z2607⟩,⟨Z3642,(R (R Z7741 u28 28) u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4036 u117 117),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1000 84),Z5198,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1968,Z5855,Z1968,Z1968⟩,⟨Z2848,Z6831,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z405 1),Z4442,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1174 71),(R (R Z5336 u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2217 107),Z6116,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7085 u28 28) u92 92),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z581,Z4798,Z581,Z581⟩,⟨Z1464,Z5492,Z1464,Z1464⟩,⟨(R u107 Z2428 107),Z6360,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3386,Z7539,Z3386,Z3386⟩⟩,⟨⟨Z790,(R Z4960 u78 78),Z790,Z790⟩,⟨Z1746,Z5629,Z1746,Z1746⟩,⟨Z2636,Z6592,Z2636,Z2636⟩,⟨Z3710,(R (R Z7768 u28 28) u92 92),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R (R Z4987 u78 78) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1822 36),Z5730,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2664,Z6672,Z2664,Z2664⟩⟩,⟨⟨(R Z297 u78 78),(R Z4120 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1049,(R Z5229 u93 93),Z1049,Z1049⟩,⟨(R u71 Z2018 71),Z5968,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6872,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z476,Z4648,Z476,Z476⟩,⟨(R u84 Z1225 84),Z5379,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u36 Z2256 36),(R (R Z6194 u28 28) u92 92),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u126 Z3198 126),(R (R Z7248 u28 28) u92 92),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z638,Z4863,Z638,Z638⟩,⟨Z1584,(R Z5520 u93 93),Z1584,Z1584⟩,⟨Z2484,Z6436,Z2484,Z2484⟩,⟨Z3488,Z7641,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z899,(R Z5018 u78 78),Z899,Z899⟩,⟨(R u36 Z1838 36),Z5781,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u84 Z2701 84),Z6731,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z329 71),Z4292,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1108,(R Z5288 u117 117),Z1108,Z1108⟩,⟨Z2083,Z6020,Z2083,Z2083⟩,⟨(R u121 Z2950 121),Z6955,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4734 u78 78),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u30 Z1293 30),(R Z5421 u93 93),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2295,Z6244,Z2295,Z2295⟩,⟨(R Z3261 u128 128),(R (R Z7355 u28 28) u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4924 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,(R Z5565 u93 93),Z1614,Z1614⟩,⟨(R u121 Z2548 121),(R (R Z6496 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3548,(R (R Z7691 u28 28) u92 92),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3895,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z941 u20 20),(R Z5044 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1921 u117 117),Z5836,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2821 u117 117),(R (R Z6783 u28 28) u92 92),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4392 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),Z5311,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2169,Z6068,Z2169,Z2169⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7000 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z557,Z4777,Z557,Z557⟩,⟨Z1381,Z5440,Z1381,Z1381⟩,⟨(R u126 Z2382 126),(R (R Z6310 u28 28) u92 92),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3352,(R (R Z7502 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z749 71),(R Z4945 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R Z5586 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2612,(R (R Z6548 u28 28) u92 92),Z2612,Z2612⟩,⟨Z3649,(R (R Z7748 u28 28) u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4048,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5204 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1973 u104 104),Z5860,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2858,(R (R Z6841 u28 28) u92 92),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z422 65),Z4467,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),Z5341,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2223 107),(R (R Z6130 u28 28) u92 92),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z3057 121),(R (R Z7128 u28 28) u92 92),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z590,(R Z4813 u93 93),Z590,Z590⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5498,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u107 Z2434 107),Z6372,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3415,(R (R Z7578 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨Z802,(R Z4965 u78 78),Z802,Z802⟩,⟨Z1758,Z5636,Z1758,Z1758⟩,⟨Z2643,Z6602,Z2643,Z2643⟩,⟨Z3750,Z7796,Z3750,Z3750⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34800 ok34800)
