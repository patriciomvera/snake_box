import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s39538 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 1071964475265761348) (lf 57349)) (node (lf 2617548835) (lf 1080947480969297944) (lf 2617548835) (lf 2617548835)) (node (lf 114362968260804) (lf 8412724220483030745172) (lf 114362968260804) (lf 114362968260804)) (node (lf 69826572574827) (lf 101166882062348) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 221195) (lf 954846692946640920) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 116553870163996) (lf 16040468655) (lf 16040468655)) (node (lf 12544308436063486623764) (lf 9371999951612480929882) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023635) (lf 909808494495481876) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 126450682773515) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 9150503894947532996662) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701911) (lf 114361021456464) (lf 69825498701911) (lf 69825498701911)) (node (lf 3350935) (lf 792723704705744922) (lf 3350935) (lf 3350935))) (node (node (lf 6789122479188201341064) (lf 1080987064931844192) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 125907840311429) (lf 1080981565829988410) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108474425509) (lf 936845488643768328) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424567) (lf 855780697230000164) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597573) (lf 3506539) (lf 909834889216999492) (lf 1597573)) (node (lf 827429) (lf 9371900836136794882072) (lf 827429) (lf 827429)) (node (lf 14027448523) (lf 9150639019429028773972) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735783) (lf 5903633724897170210836) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 139275) (lf 1143997877296545816) (lf 139275) (lf 139275)) (node (lf 1499315) (lf 1117009263874179100) (lf 1499315) (lf 1499315)) (node (lf 122609976631495) (lf 8855473108646722584676) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523800631) (lf 8191075027137100775446) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108257235091) (lf 1035940071326973963) (lf 117108257235091) (lf 117108257235091)) (node (lf 140200551833775) (lf 8855401025763917086774) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862815) (lf 792710509358055432) (lf 140202833862815) (lf 140202833862815)) (node (lf 3211535) (lf 828752502127362080) (lf 3211535) (lf 3211535))) (node (node (lf 119857170497674) (lf 1117019160754192486) (lf 119857170497674) (lf 119857170497674)) (node (lf 15637995717) (lf 1053967664244621370) (lf 15637995717) (lf 15637995717)) (node (lf 128108608643271) (lf 936823495189987336) (lf 128108608643271) (lf 128108608643271)) (node (lf 3547567) (lf 855780697364217894) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 936853182003937342) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 8486511163792654336024) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123709085573325) (lf 9150593984532266614870) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372026984762097385646) (lf 1044919785877618708) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1302663) (lf 136348502523932) (lf 1302663) (lf 1302663)) (node (lf 34638307680295) (lf 1080987063388209180) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769431) (lf 9372063014101892137072) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988264583256) (lf 891809493309505558) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 100615985504407) (lf 1080980467862077524) (lf 100615985504407) (lf 100615985504407)) (node (lf 5570617411) (lf 8486529194683838267446) (lf 5570617411) (lf 5570617411)) (node (lf 53332690018337) (lf 7010438362724686807048) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162395) (lf 891809493980594208) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 1144050654123114616) (lf 6375596059) (lf 6375596059)) (node (lf 50033081294923) (lf 8043744298613848326220) (lf 50033081294923) (lf 50033081294923)) (node (lf 8781695141208057757862) (lf 7453151215494289850380) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391821) (lf 7305766428382346068006) (lf 3391821) (lf 3391821)))) (node (node (node (lf 188423) (lf 3359103) (lf 1071984268219891786) (lf 188423)) (node (lf 2885984269) (lf 9150666008041444212760) (lf 2885984269) (lf 2885984269)) (node (lf 5839167571) (lf 8412724223781565628506) (lf 5839167571) (lf 5839167571)) (node (lf 132506722107568) (lf 792727002838024212) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 11879456909) (lf 1053942377691824182) (lf 11879456909) (lf 11879456909)) (node (lf 100617327796375) (lf 954863182198292534) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844703002650) (lf 96767761670176) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 69826438225983) (lf 1044946174291296278) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48930482233367) (lf 1144031962157006934) (lf 48930482233367) (lf 48930482233367)) (node (lf 11953940561512599404548) (lf 1053954470104891450) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15504023779) (lf 792723703497785352) (lf 15504023779) (lf 15504023779)) (node (lf 3309863) (lf 1044939577892519968) (lf 3309863) (lf 3309863))) (node (node (lf 2214846493) (lf 7896026202248525037592) (lf 2214846493) (lf 2214846493)) (node (lf 8634058124478226456714) (lf 9150666036628746534988) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030076604459) (lf 6051252709085342334988) (lf 61030076604459) (lf 61030076604459)) (node (lf 3277145) (lf 127555698245674) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155655) (lf 3424613) (lf 1071965574777389126) (lf 155655)) (node (lf 11476967587) (lf 8412634115505134338072) (lf 11476967587) (lf 11476967587)) (node (lf 114362968211596) (lf 9150593983432754987092) (lf 114362968211596) (lf 114362968211596)) (node (lf 62129856897071) (lf 127555161128972) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1269899) (lf 981868290979348504) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 128649974464540) (lf 12819226791) (lf 12819226791)) (node (lf 14295908548) (lf 8486529217773582450784) (lf 14295908548) (lf 14295908548)) (node (lf 1728691) (lf 8781587009179482718228) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 128652189450298) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 8265096208204882935862) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 105784551419033653416149022) (lf 104465953677374) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3547567) (lf 828755800259641370) (lf 3547567) (lf 3547567))) (node (node (lf 828750302635278472) (lf 1144037459110920203) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12027664488512300269574) (lf 1026940568519524410) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 127558718603428) (lf 1071953477465128968) (lf 127558718603428) (lf 127558718603428)) (node (lf 3440955) (lf 936845490522816548) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1204363) (lf 3309935) (lf 936859785516154954) (lf 1204363)) (node (lf 1368103) (lf 8486466127796380549144) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 9372062998708729348180) (lf 13893198023) (lf 13893198023)) (node (lf 140203907735727) (lf 7010438369321756573716) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 385055) (lf 100064886702108) (lf 385055) (lf 385055)) (node (lf 12282388627) (lf 1035945568885194780) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 9150639028225121796196) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114800375) (lf 1044925283570057238) (lf 17114800375) (lf 17114800375))) (node (node (lf 14295441557) (lf 1144026463994478603) (lf 14295441557) (lf 14295441557)) (node (lf 139650796011678) (lf 8412697182392592056374) (lf 139650796011678) (lf 139650796011678)) (node (lf 140202699612367) (lf 5903624711100845686792) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326223) (lf 792724804620042272) (lf 3326223) (lf 3326223))) (node (node (lf 15944730714125) (lf 1080992562758418538) (lf 15944730714125) (lf 15944730714125)) (node (lf 15637995657) (lf 1117019159478976570) (lf 15637995657) (lf 15637995657)) (node (lf 131407277777063) (lf 1071984263790706696) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260741) (lf 96768164036646) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630814725) (lf 3473785) (lf 127556100227134) (lf 4630814725)) (node (lf 162730271342600) (lf 9371954879332323426328) (lf 162730271342600) (lf 162730271342600)) (node (lf 15101206733) (lf 9150611998930776129622) (lf 15101206733) (lf 15101206733)) (node (lf 24696987758) (lf 792721505279803412) (lf 24696987758) (lf 24696987758))) (node (node (lf 1695903) (lf 100064886734902) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 1117018059967332380) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287332377) (lf 720652914045222924) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905775456441) (lf 127555161210902) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 118209782145171) (lf 1144030862645379156) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161584323) (lf 9371972910223507357750) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315872) (lf 1044917586049024008) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375389) (lf 999895885037682720) (lf 3375389) (lf 3375389))) (node (node (lf 10805829787) (lf 954846689523630104) (lf 10805829787) (lf 10805829787)) (node (lf 99740291233317385788735498) (lf 9150566957436944203852) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789404901) (lf 1044916486805815308) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211601) (lf 1044949473899970598) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1237127) (lf 3473791) (lf 127558247759960) (lf 1237127)) (node (lf 164929563033612) (lf 918834384642424860) (lf 164929563033612) (lf 164929563033612)) (node (lf 14698586323) (lf 9150593986731289870426) (lf 14698586323) (lf 14698586323)) (node (lf 958515) (lf 882802293920530452) (lf 958515) (lf 958515))) (node (node (lf 14026940553) (lf 1144014369970962486) (lf 14026940553) (lf 14026940553)) (node (lf 135801968320663) (lf 1026920777309962294) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245066955) (lf 101166076616740) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204310388959) (lf 127553415872534) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 48929945329673) (lf 1035947767908483083) (lf 48929945329673) (lf 48929945329673)) (node (lf 15369543875) (lf 981901273039798330) (lf 15369543875) (lf 15369543875)) (node (lf 15772475619) (lf 828753600028393480) (lf 15772475619) (lf 15772475619)) (node (lf 3457321) (lf 7674737335355692335136) (lf 3457321) (lf 3457321))) (node (node (lf 6509830173) (lf 8633895965198249279512) (lf 6509830173) (lf 6509830173)) (node (lf 44535388921925) (lf 8412679184486756958292) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355992207350703931434) (lf 828750301761896460) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3473755) (lf 104465954111550) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286739) (lf 3359079) (lf 127557308907600) (lf 286739)) (node (lf 12013854883) (lf 7896161310237346398232) (lf 12013854883) (lf 12013854883)) (node (lf 6376005711) (lf 8855464092651374805076) (lf 6376005711) (lf 6376005711)) (node (lf 61030076833839) (lf 936849886958714892) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5167521805) (lf 1026904287253135384) (lf 5167521805) (lf 5167521805)) (node (lf 11879694480) (lf 963882476215304220) (lf 11879694480) (lf 11879694480)) (node (lf 14295793812) (lf 9371972933313251541088) (lf 14295793812) (lf 14295793812)) (node (lf 958549) (lf 1071984264596013076) (lf 958549) (lf 958549))) (node (node (lf 46731190509587) (lf 136347495383051) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228341807) (lf 8855392018564662329398) (lf 4228341807) (lf 4228341807)) (node (lf 123710025195735) (lf 15570763899) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227913) (lf 882802294323183642) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 1144039658134208523) (lf 50031738724379) (lf 50031738724379)) (node (lf 98531217821735768159698950) (lf 1117012562409111610) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 999900281473581064) (lf 1892455) (lf 1892455)) (node (lf 3277119) (lf 127555698196516) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597587) (lf 3457393) (lf 15570763864) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 9371909843336049639448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714439) (lf 8634058128869695373398) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485263) (lf 8781325800401094754324) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187979) (lf 116557561364508) (lf 1187979) (lf 1187979)) (node (lf 1466533) (lf 1026940568519524380) (lf 1466533) (lf 1466533)) (node (lf 999917328870719638) (lf 9372063007504822370404) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114783975) (lf 747680007421476886) (lf 17114783975) (lf 17114783975))) (node (node (lf 47832447000599) (lf 1008922871206674439) (lf 47832447000599) (lf 47832447000599)) (node (lf 21475344416) (lf 9150566945342316298294) (lf 21475344416) (lf 21475344416)) (node (lf 9371954918371161194702) (lf 7231790284410349322248) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3277077) (lf 7674593220167616217120) (lf 3277077) (lf 3277077))) (node (node (lf 1279039888305586188) (lf 1144042956669141003) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15638077577) (lf 1144042956669141050) (lf 15638077577) (lf 15638077577)) (node (lf 131407143526567) (lf 6051198665889813790732) (lf 131407143526567) (lf 131407143526567)) (node (lf 3227975) (lf 882806693175001126) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 1044946177512521798) (lf 13221568645)) (node (lf 7181131819) (lf 9150611964845915668504) (lf 7181131819) (lf 7181131819)) (node (lf 123709085556881) (lf 9150621006130030886998) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074449) (lf 720657310145576980) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1140957193) (lf 981884783385329718) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 1117019159478976540) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691792317210438565912) (lf 96766419443724) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 136905708339384) (lf 999900282413105174) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 7896026202252887867526) (lf 1008923973335646294) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15235342531) (lf 9371981917422762115126) (lf 15235342531) (lf 15235342531)) (node (lf 15101313184) (lf 792721504474497032) (lf 15101313184) (lf 15101313184)) (node (lf 3522845) (lf 891813892027105312) (lf 3522845) (lf 3522845))) (node (node (lf 10671579287) (lf 1035911484024258584) (lf 10671579287) (lf 10671579287)) (node (lf 120410282221763) (lf 9150593979034708475980) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175145191) (lf 6125012663782550487052) (lf 16175145191) (lf 16175145191)) (node (lf 3391829) (lf 1071984265803972646) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1140924421) (lf 83571943637016) (lf 1140924421) (lf 1140924421)) (node (lf 4228243499) (lf 1008906378532012060) (lf 4228243499) (lf 4228243499)) (node (lf 14430134467) (lf 9150612001129799385178) (lf 14430134467) (lf 14430134467)) (node (lf 974899) (lf 855785094202769428) (lf 974899) (lf 974899))) (node (node (lf 7674638256168252833928) (lf 116557561364538) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076626847213796245654) (lf 1116992771199549494) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122060489244874) (lf 101166210834470) (lf 122060489244874) (lf 122060489244874)) (node (lf 140204243271870) (lf 6125039693076896153626) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 101715094462613) (lf 1144034160575987723) (lf 101715094462613) (lf 101715094462613)) (node (lf 14295867589) (lf 1053958868151468090) (lf 14295867589) (lf 14295867589)) (node (lf 15772442787) (lf 8191102041038283653128) (lf 15772442787) (lf 15772442787)) (node (lf 3309867) (lf 127554086961184) (lf 3309867) (lf 3309867))) (node (node (lf 123705863905425) (lf 918817891968040984) (lf 123705863905425) (lf 123705863905425)) (node (lf 1495239061920104516) (lf 9150548947436481200212) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 129207851638955) (lf 792723703766220812) (lf 129207851638955) (lf 129207851638955)) (node (lf 3244383) (lf 15570763952) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 130857454403694) (lf 1106053)) (node (lf 8338730055520019054755) (lf 8486457120597125791768) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731147) (lf 8855473099850629562452) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090855) (lf 7674737324360576057356) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 79174300680324) (lf 1080947482513244184) (lf 79174300680324) (lf 79174300680324)) (node (lf 131953275027600) (lf 1008922871206674460) (lf 131953275027600) (lf 131953275027600)) (node (lf 48934106488855) (lf 9150639026026098540640) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 828750302432985110) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980732527781374738436) (lf 954875280248963148) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8523341871) (lf 8265105215404137693238) (lf 8523341871) (lf 8523341871)) (node (lf 123710025162959) (lf 5460866824533992112136) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195149) (lf 127555698114586) (lf 3195149) (lf 3195149))) (node (node (lf 120407194820755) (lf 1053968765970890854) (lf 120407194820755) (lf 120407194820755)) (node (lf 15503909063) (lf 1053965465221333050) (lf 15503909063) (lf 15503909063)) (node (lf 13208400242012121219110) (lf 7674701293364533772296) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440961) (lf 1071984265669754916) (lf 3440961) (lf 3440961)))) (node (node (node (lf 872488965) (lf 3359091) (lf 1044942878440718398) (lf 872488965)) (node (lf 819750800901554310) (lf 8855419023669752184856) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12396644407632502292496) (lf 8412724221582542372950) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9372026984762366017742) (lf 828747003763834900) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1695889) (lf 126452897726492) (lf 1695889) (lf 1695889)) (node (lf 12416491669) (lf 1144034160575987740) (lf 12416491669) (lf 12416491669)) (node (lf 9076798001593970114710) (lf 9372026979807314968678) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 765694405930991638) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517546408279848181766) (lf 1035944471588290644) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 2621472) (lf 8634085132875273601078) (lf 2621472) (lf 2621472)) (node (lf 9371954918370892693662) (lf 6051207670890045292552) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3227927) (lf 828755800662294560) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 1144046255204073483) (lf 4228128799) (lf 4228128799)) (node (lf 127556637982856) (lf 8412670172889455689804) (lf 127556637982856) (lf 127556637982856)) (node (lf 131407143297191) (lf 828743704692031500) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162443) (lf 101166210547750) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 1044957172628963398) (lf 11074183301)) (node (lf 1053937981793255562) (lf 9150620972045170425880) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16174948497) (lf 9371999949413457674326) (lf 16174948497) (lf 16174948497)) (node (lf 132507124957392) (lf 1044925283435839508) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 5435957257) (lf 1008906381418037302) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 1117024657037197340) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 81372115566612) (lf 1794139) (lf 1794139)) (node (lf 1007707) (lf 8191210135125922136086) (lf 1007707) (lf 1007707))) (node (node (lf 18143619768341) (lf 1035945568885194763) (lf 18143619768341) (lf 18143619768341)) (node (lf 1613893) (lf 9150666024534118629430) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 7674566185375712411656) (lf 1859683) (lf 1859683)) (node (lf 3277089) (lf 127555698163744) (lf 3277089) (lf 3277089))) (node (node (lf 14966579351) (lf 1143997876691763224) (lf 14966579351) (lf 14966579351)) (node (lf 129207314800843) (lf 9371972922318135263308) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712016101) (lf 7010456379322219577356) (lf 16712016101) (lf 16712016101)) (node (lf 3424599) (lf 96768432472106) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10268844169) (lf 819738704393715736) (lf 10268844169) (lf 10268844169)) (node (lf 7449600047) (lf 1080963973643681820) (lf 7449600047) (lf 7449600047)) (node (lf 8043744303020015894674) (lf 9150621008329054142554) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811059) (lf 1044939577087213588) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 123154631229498) (lf 1812127763) (lf 1812127763)) (node (lf 16711622839) (lf 8265060179407863906358) (lf 16711622839) (lf 16711622839)) (node (lf 999919527894007962) (lf 107763951689796) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195139) (lf 7010483408616565243930) (lf 3195139) (lf 3195139))) (node (node (lf 88520954912905) (lf 1035951068658057312) (lf 88520954912905) (lf 88520954912905)) (node (lf 14295801989) (lf 1008923970718318650) (lf 14295801989) (lf 14295801989)) (node (lf 1603345245797105700) (lf 855780695350951944) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3457325) (lf 828753601907441700) (lf 3457325) (lf 3457325))) (node (node (lf 123156108132496) (lf 1008889885857628184) (lf 123156108132496) (lf 123156108132496)) (node (lf 114912724082885) (lf 8634058127770183745620) (lf 114912724082885) (lf 114912724082885)) (node (lf 129207784521898) (lf 7453232280287582666764) (lf 129207784521898) (lf 129207784521898)) (node (lf 3375457) (lf 909831590145245246) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 108863463030854) (lf 90117)) (node (lf 2885984291) (lf 1116976278525132824) (lf 2885984291) (lf 2885984291)) (node (lf 936861435992506508) (lf 8486511196778003169364) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856929871) (lf 855780695619387404) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 352267) (lf 954846693215076376) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 119852807700508) (lf 11745452199) (lf 11745452199)) (node (lf 12544308434414017740820) (lf 9150666044325327929434) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023603) (lf 936830092259754004) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 126453166161978) (lf 10403111059) (lf 10403111059)) (node (lf 32439015923739) (lf 9371864823832450269238) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451415) (lf 11812118616) (lf 69825364451415) (lf 69825364451415)) (node (lf 3449251) (lf 828752501724708890) (lf 3449251) (lf 3449251))) (node (node (lf 720660063086346376) (lf 1117015861950873696) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 125908377182341) (lf 1117010363385823290) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 96766150770696) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522871) (lf 882802294994272292) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204359) (lf 3539307) (lf 936856486981271620) (lf 1204359)) (node (lf 15369281699) (lf 8043744270026546003992) (lf 15369281699) (lf 15369281699)) (node (lf 14027448519) (lf 9371999948313946046548) (lf 14027448519) (lf 14027448519)) (node (lf 132507192058063) (lf 6124994653782087483412) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 253969) (lf 1143997876691730443) (lf 253969) (lf 253969)) (node (lf 1466531) (lf 1144030862041055260) (lf 1466531) (lf 1466531)) (node (lf 122609976631447) (lf 9150621013826612281444) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798679) (lf 1044923084546768918) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295408787) (lf 1035940073810214988) (lf 14295408787) (lf 14295408787)) (node (lf 140200551833759) (lf 9150548930943806783542) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610245099727) (lf 630578720528236552) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244303) (lf 738678305724858400) (lf 3244303) (lf 3244303))) (node (node (lf 981871590588432522) (lf 1144040758250029158) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13356277897) (lf 1117018059967332410) (lf 13356277897) (lf 13356277897)) (node (lf 128108608643239) (lf 8191291192222633558024) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178821) (lf 882802295128490022) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 8191291221909447508030) (lf 2483134469)) (node (lf 2617548809) (lf 8634085116382599184408) (lf 2617548809) (lf 2617548809)) (node (lf 132505178595533) (lf 9371954913417183887446) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372022478413690945710) (lf 6051252713483388846100) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1433735) (lf 136348770959388) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 1117015860944044060) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348761) (lf 630578722877046792) (lf 53332287348761) (lf 53332287348761)) (node (lf 206716307161204) (lf 936845489583292438) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 118208171548823) (lf 1080980468130512980) (lf 118208171548823) (lf 118208171548823)) (node (lf 6644359235) (lf 8634103147273783115830) (lf 6644359235) (lf 6644359235)) (node (lf 53332689952801) (lf 7674521149379438624776) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195163) (lf 909823892490108960) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 819738698689249304) (lf 4228112407) (lf 4228112407)) (node (lf 58829979623499) (lf 8265105227498765598796) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076843046387410583718) (lf 7674512144379207122956) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457357) (lf 8191210143922015158310) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 3383707) (lf 999913472794493008) (lf 319495)) (node (lf 164929563033612) (lf 9372026936926361485336) (lf 164929563033612) (lf 164929563033612)) (node (lf 6107603027) (lf 8486511200076538052698) (lf 6107603027) (lf 6107603027)) (node (lf 974965) (lf 765693306419363860) (lf 974965) (lf 974965))) (node (node (lf 14026940557) (lf 1080963975187660854) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 963870381587251254) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765696389844702937114) (lf 101165808132128) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544902529118) (lf 8191291199919214952470) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 48929945346057) (lf 1144031961552699403) (lf 48929945346057) (lf 48929945346057)) (node (lf 11953940565910645915652) (lf 1117004865827602490) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772459235) (lf 738665111585325064) (lf 15772459235) (lf 15772459235)) (node (lf 3375401) (lf 7674728328156437577760) (lf 3375401) (lf 3375401))) (node (node (lf 2214830105) (lf 8264961083723387158552) (lf 2214830105) (lf 2214830105)) (node (lf 8634058123378647646346) (lf 9372062994310682837068) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13355992209000575549514) (lf 6125039685380314759180) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3342681) (lf 1044943976610185258) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 155659) (lf 3457381) (lf 111062486286410) (lf 155659)) (node (lf 12013838499) (lf 8486421091800106762264) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 9371954912317672259668) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 855785093665898508) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1400971) (lf 1008889888475185176) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 136347495383068) (lf 16040452263) (lf 16040452263)) (node (lf 14295908500) (lf 8634103170363527299168) (lf 14295908500) (lf 14295908500)) (node (lf 135255098540210) (lf 127553281654804) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14161240211) (lf 131948912001035) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 8412670160794827784246) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105785658228184424664121374) (lf 108864000188486) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3383707) (lf 1044928582373425178) (lf 3383707) (lf 3383707))) (node (node (lf 828750302635262088) (lf 1035953267681312868) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12027736546106338197510) (lf 1035947767908483130) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1044961022799544484) (lf 855785093397463048) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3473723) (lf 96768029818916) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335435) (lf 3342703) (lf 127556906319946) (lf 1335435)) (node (lf 3691372583) (lf 8634040080386325397528) (lf 3691372583) (lf 3691372583)) (node (lf 14966972619) (lf 8265123247394833252438) (lf 14966972619) (lf 14966972619)) (node (lf 140203773485287) (lf 7453160227091591118868) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 647199) (lf 3892543499) (lf 647199) (lf 647199)) (node (lf 1515699) (lf 1080981565829988380) (lf 1515699) (lf 1515699)) (node (lf 135804653068439) (lf 9371999957110039068772) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130791) (lf 792724803948953622) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408773) (lf 963886877550231636) (lf 14295408773) (lf 14295408773)) (node (lf 139650795946142) (lf 8486484158687564480566) (lf 139650795946142) (lf 139650795946142)) (node (lf 140202699612319) (lf 792714907404632072) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178773) (lf 828753601639006240) (lf 3178773) (lf 3178773))) (node (node (lf 18143888187405) (lf 1117021359509012586) (lf 18143888187405) (lf 18143888187405)) (node (lf 15638077637) (lf 1144040757645852730) (lf 15638077637) (lf 15638077637)) (node (lf 135805324288199) (lf 5534689831825006821388) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342661) (lf 127555161341990) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 1044957172092092478) (lf 9463472261)) (node (lf 19864535048) (lf 8486529178191163850776) (lf 19864535048) (lf 19864535048)) (node (lf 16174948557) (lf 9371972927815693402198) (lf 16174948557) (lf 16174948557)) (node (lf 202317723713616) (lf 828750302298767380) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1695919) (lf 954863185621057590) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578646) (lf 1144039658134208540) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426865689) (lf 720652914447876108) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712122600) (lf 1071953478404653078) (lf 16712122600) (lf 16712122600))) (node (node (lf 118209782210711) (lf 1144030862041055243) (lf 118209782210711) (lf 118209782210711)) (node (lf 15235326147) (lf 8634112154473037873206) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401054597152) (lf 5903651732698609958920) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391773) (lf 127555161292832) (lf 3391773) (lf 3391773))) (node (node (lf 10805829783) (lf 963853888912588824) (lf 10805829783) (lf 10805829783)) (node (lf 113813212455107) (lf 9371927886321861476428) (lf 113813212455107) (lf 113813212455107)) (node (lf 136904835916005) (lf 8781316788803793485836) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244369) (lf 999890383050309670) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 3506559) (lf 1071984269562069086) (lf 1368199)) (node (lf 20132954124) (lf 954863182198259740) (lf 20132954124) (lf 20132954124)) (node (lf 14295916739) (lf 9371954915616207143002) (lf 14295916739) (lf 14295916739)) (node (lf 1007735) (lf 936845489449074708) (lf 1007735) (lf 1007735))) (node (node (lf 11879587985) (lf 1144014369366392843) (lf 11879587985) (lf 11879587985)) (node (lf 7010591510958326464662) (lf 1035927976698921014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066907) (lf 90168208588836) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204310257855) (lf 1071939182068957206) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 48930482233353) (lf 1117012563415990362) (lf 48930482233353) (lf 48930482233353)) (node (lf 117111747289283) (lf 1008922871206674490) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 7010510420318724866056) (lf 15504007363) (lf 15504007363)) (node (lf 3522857) (lf 1044943975939096608) (lf 3522857) (lf 3522857))) (node (node (lf 6509830169) (lf 8855256894083166552088) (lf 6509830169) (lf 6509830169)) (node (lf 44535388921869) (lf 8486466160781729382484) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962059) (lf 7010483400919983849484) (lf 131407411962059) (lf 131407411962059)) (node (lf 3490139) (lf 108864000622662) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548883) (lf 3408231) (lf 122057602613336) (lf 548883)) (node (lf 15235080355) (lf 8043735262827291246616) (lf 15235080355) (lf 15235080355)) (node (lf 7449747535) (lf 9150611997831264501844) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 101164465717260) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5167620109) (lf 1035911486239457304) (lf 5167620109) (lf 5167620109)) (node (lf 16107577518) (lf 1053954470104891420) (lf 16107577518) (lf 16107577518)) (node (lf 1761367) (lf 8855473106447699329120) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 6051252714582900473878) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 136348770959418) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341883) (lf 9150539923744552026166) (lf 8523341883) (lf 8523341883)) (node (lf 123710025195727) (lf 130854232744046) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260681) (lf 96767358730266) (lf 3260681) (lf 3260681))) (node (node (lf 85231410240267290920763402) (lf 1144039659006836836) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14430036163) (lf 1144034160575987770) (lf 14430036163) (lf 14430036163)) (node (lf 61029808365607) (lf 127555697967112) (lf 61029808365607) (lf 61029808365607)) (node (lf 3350935) (lf 1044946175230820388) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3482023) (lf 127558248497246) (lf 1597603)) (node (lf 100617059360931) (lf 8265123213309972791320) (lf 100617059360931) (lf 100617059360931)) (node (lf 16040845519) (lf 8855419057754612645974) (lf 16040845519) (lf 16040845519)) (node (lf 140203773485231) (lf 6051225691885624573972) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1187975) (lf 119856096296988) (lf 1187975) (lf 1187975)) (node (lf 12013838485) (lf 1035947767908483100) (lf 12013838485) (lf 12013838485)) (node (lf 1108007568553951382) (lf 9150639029324633423974) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114783959) (lf 8191102048734865047574) (lf 17114783959) (lf 17114783959))) (node (node (lf 84022336846697872777953286) (lf 1008922873824018516) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 2621502) (lf 9371927874227233570870) (lf 2621502) (lf 2621502)) (node (lf 8265145767599913156766) (lf 666607517547266056) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326229) (lf 747685504979615776) (lf 3326229) (lf 3326229))) (node (node (lf 1302559) (lf 1117024658043895920) (lf 1302559) (lf 1302559)) (node (lf 127557309087940) (lf 1117024657037197370) (lf 127557309087940) (lf 127557309087940)) (node (lf 127008828350631) (lf 6124985642184786214924) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260743) (lf 891813892429758502) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 8191291226307494019142) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 9371972893730832941080) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132505178579089) (lf 9371981935014948159574) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192074417) (lf 8191075026037589147668) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214731789) (lf 981884783653765174) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957911) (lf 1144040757645852700) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900403601495457816) (lf 96766419492876) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 16712007864) (lf 127555698081814) (lf 16712007864) (lf 16712007864))) (node (node (lf 7896026205551489900678) (lf 1008923970718318603) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 14161633475) (lf 8855491097756464660534) (lf 14161633475) (lf 14161633475)) (node (lf 123709957996704) (lf 828750301493461000) (lf 123709957996704) (lf 123709957996704)) (node (lf 3178785) (lf 909828290536620064) (lf 3178785) (lf 3178785))) (node (node (lf 12819095707) (lf 1053925882802176024) (lf 12819095707) (lf 12819095707)) (node (lf 129206375243971) (lf 8486529206778466173004) (lf 129206375243971) (lf 129206375243971)) (node (lf 16712016103) (lf 6272586616372495335436) (lf 16712016103) (lf 16712016103)) (node (lf 3424597) (lf 101166882308138) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1677860873) (lf 83572212072472) (lf 1677860873) (lf 1677860873)) (node (lf 7449468971) (lf 1026920777309929500) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 9371972930014716657754) (lf 14430134419) (lf 14430134419)) (node (lf 1007715) (lf 101165002588180) (lf 1007715) (lf 1007715))) (node (node (lf 1204243) (lf 117656804573242) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 1144014369366425654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489244826) (lf 12349472885) (lf 122060489244826) (lf 122060489244826)) (node (lf 140204243140798) (lf 6272613645666841002010) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 88520954929289) (lf 1144034161448697946) (lf 88520954929289) (lf 88520954929289)) (node (lf 15369609413) (lf 1117009263874179130) (lf 15369609413) (lf 15369609413)) (node (lf 8634112179769926238370) (lf 792727002032717832) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375405) (lf 1044957170078826528) (lf 3375405) (lf 3375405))) (node (node (lf 88521290481808) (lf 954846689523875864) (lf 88521290481808) (lf 88521290481808)) (node (lf 1495239061920104460) (lf 9371909876321398472788) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 130857656139978) (lf 1044925282898968588) (lf 130857656139978) (lf 130857656139978)) (node (lf 3277151) (lf 130854233178222) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 891817192172601406) (lf 1138821)) (node (lf 1351717) (lf 8634031073187070640152) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 9150621005030519259220) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735787) (lf 1044943974596919308) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 918813498284261508) (lf 1080947482781679640) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16107577488) (lf 1035944469373550620) (lf 16107577488) (lf 16107577488)) (node (lf 52232641372183) (lf 9371999954911015813216) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147447) (lf 7010483406417541988374) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981044251920580612) (lf 954875280517398604) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823216705591) (lf 8412679167994082541622) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862871) (lf 5682227753418909384712) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244301) (lf 1044943975536443418) (lf 3244301) (lf 3244301))) (node (node (lf 86871821664394) (lf 1080990363466727526) (lf 86871821664394) (lf 86871821664394)) (node (lf 127008023044291) (lf 1080987063388209210) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400238163494748198) (lf 855758701897170952) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473729) (lf 828755801064947750) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409359877) (lf 3424627) (lf 891817185730150462) (lf 1409359877)) (node (lf 1035923583015338118) (lf 9150566928849641881624) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396716465226540220432) (lf 8486511197877514797142) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 9372026984762366017710) (lf 7010456383720266088468) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1302667) (lf 126450682527755) (lf 1302667) (lf 1302667)) (node (lf 1351829) (lf 1026943867054456860) (lf 1351829) (lf 1351829)) (node (lf 53332287348821) (lf 9372063008604333998182) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 101166882144278) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279781031942) (lf 1035944469373550603) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4765294659) (lf 8855446061760190873654) (lf 4765294659) (lf 4765294659)) (node (lf 9371950412022486253726) (lf 6124994647185017716744) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3277079) (lf 765699903489130528) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 1144050653250650119) (lf 6375612447) (lf 6375612447)) (node (lf 127557309087880) (lf 8486457149184428113996) (lf 127557309087880) (lf 127557309087880)) (node (lf 135805189808295) (lf 7010429357724455305228) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195211) (lf 999900283486847014) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221666949) (lf 3473789) (lf 1071984267951456326) (lf 13221666949)) (node (lf 128654538793098) (lf 9371981900930087698456) (lf 128654538793098) (lf 128654538793098)) (node (lf 132506252353681) (lf 9150666042126304673878) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124957360) (lf 792724803814735892) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 5436088337) (lf 1026920779659116598) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669479) (lf 1144046255204073500) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909840411) (lf 720658411603361814) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007675) (lf 1044939577221431318) (lf 1007675) (lf 1007675))) (node (node (lf 13745439023113) (lf 1080981567642140758) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042086981) (lf 9372026953419035902006) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 720650713075810312) (lf 6913040483) (lf 6913040483)) (node (lf 3162407) (lf 7674701306558673305632) (lf 3162407) (lf 3162407))) (node (node (lf 14966841503) (lf 819738698957897752) (lf 14966841503) (lf 14966841503)) (node (lf 129207314768067) (lf 9150621000632472748108) (lf 129207314768067) (lf 129207314768067)) (node (lf 16712081641) (lf 7305604284502109274124) (lf 16712081641) (lf 16712081641)) (node (lf 3490135) (lf 127555161374762) (lf 3490135) (lf 3490135)))) (node (node (node (lf 684626317392527492) (lf 83571943882776) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879702699) (lf 1116992771199516700) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 9371981937213971415130) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 8781505944386189901844) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 125353386082362) (lf 10134659219) (lf 10134659219)) (node (lf 136901614297241) (lf 8412634131997808754742) (lf 136901614297241) (lf 136901614297241)) (node (lf 1826911) (lf 108863463268422) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 7305631313796454940698) (lf 3227907) (lf 3227907))) (node (node (lf 101715631349909) (lf 1035951066443415563) (lf 101715631349909) (lf 101715631349909)) (node (lf 15369543813) (lf 1026938369496236090) (lf 15369543813) (lf 15369543813)) (node (lf 13134604253569890156580) (lf 882802293115224072) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3522861) (lf 7010510435711887654948) (lf 3522861) (lf 3522861))) (node (node (lf 1008894837821472912) (lf 1026904284635545624) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114912724082829) (lf 8855419056655101018196) (lf 114912724082829) (lf 114912724082829)) (node (lf 1071985919098699946) (lf 747674509863337996) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3408225) (lf 999903582692819006) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3375461) (lf 999907980739330118) (lf 155653)) (node (lf 2886000675) (lf 1143997876692008984) (lf 2886000675) (lf 2886000675)) (node (lf 114362968260748) (lf 8634085149367948017748) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129856929839) (lf 882802293383659532) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 614411) (lf 963853892201398296) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 123151745237020) (lf 12819226795) (lf 12819226795)) (node (lf 12544308436063486509076) (lf 9372026973210245202010) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1859795) (lf 8191291198819703324692) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 128651921014842) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 7896161326730020814902) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364418591) (lf 11812167768) (lf 69825364418591) (lf 69825364418591)) (node (lf 3482023) (lf 828753601236353050) (lf 3482023) (lf 3482023))) (node (node (lf 828750302635278484) (lf 1117015862219309152) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8412670172895966150788) (lf 1144031961552699450) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474179749) (lf 999895883427069960) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359035) (lf 891809494249029668) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335431) (lf 3162479) (lf 999907981276201030) (lf 1335431)) (node (lf 15369281669) (lf 8265105198911463276568) (lf 15369281669) (lf 15369281669)) (node (lf 14966989007) (lf 9150666041026793046100) (lf 14966989007) (lf 14966989007)) (node (lf 132507192058031) (lf 6272568606372032331796) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 385041) (lf 100064618266652) (lf 385041) (lf 385041)) (node (lf 1466515) (lf 1008923970718318620) (lf 1466515) (lf 1466515)) (node (lf 118211661586583) (lf 9371981942711529554020) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 792723704437309462) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268876933) (lf 1117004866834595916) (lf 10268876933) (lf 10268876933)) (node (lf 105015575691422) (lf 9371909859828724056118) (lf 105015575691422) (lf 105015575691422)) (node (lf 140202699612375) (lf 5534689829625983565832) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260687) (lf 8191093047033168429088) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236565) (lf 1144040757645852683) (lf 18143888236565) (lf 18143888236565)) (node (lf 15638077639) (lf 1144039658134208570) (lf 15638077639) (lf 15638077639)) (node (lf 135805726957799) (lf 999873890375893000) (lf 135805726957799) (lf 135805726957799)) (node (lf 3195205) (lf 891809494383247398) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 1044949475510583358) (lf 4630618117)) (node (lf 19864535076) (lf 8855446045267516456984) (lf 19864535076) (lf 19864535076)) (node (lf 15101206735) (lf 8486529212276024311894) (lf 15101206735) (lf 15101206735)) (node (lf 1974385) (lf 6125039689778361270292) (lf 1974385) (lf 1974385))) (node (node (lf 1695879) (lf 139647037456412) (lf 1695879) (lf 1695879)) (node (lf 65425170161703) (lf 1144037459110920220) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426882073) (lf 96766151057416) (lf 66526426882073) (lf 66526426882073)) (node (lf 1693419988264583256) (lf 96767090294806) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 118209782161559) (lf 1117009264881107028) (lf 118209782161559) (lf 118209782161559)) (node (lf 13356277955) (lf 8855464076158700388406) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 675614716802023432) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244315) (lf 936845490254381088) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 83566776254488) (lf 6375596055) (lf 6375596055)) (node (lf 99739700883462732043010058) (lf 9150548943038434689100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266164902) (lf 666609716570521612) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490125) (lf 1044939578295173158) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 3408255) (lf 127557308186704) (lf 581639)) (node (lf 20133003300) (lf 9372062965723380514840) (lf 20133003300) (lf 20133003300)) (node (lf 6107619411) (lf 8634085152666482901082) (lf 6107619411) (lf 6107619411)) (node (lf 958563) (lf 101166882127892) (lf 958563) (lf 958563))) (node (node (lf 10805715081) (lf 1116992772206690358) (lf 10805715081) (lf 10805715081)) (node (lf 135802505322663) (lf 981884780365168694) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765696388194831515674) (lf 127554087198752) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 14093884496544902529086) (lf 1044949472826228758) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18143619751945) (lf 1144031962425442390) (lf 18143619751945) (lf 18143619751945)) (node (lf 13758931139) (lf 1144026463994478650) (lf 13758931139) (lf 13758931139)) (node (lf 15369789635) (lf 1044925282630533128) (lf 15369789635) (lf 15369789635)) (node (lf 3408169) (lf 882793493800976416) (lf 3408169) (lf 3408169))) (node (node (lf 53328528777241) (lf 8412535036313332006936) (lf 53328528777241) (lf 53328528777241)) (node (lf 8634058124478159274122) (lf 8043744303011894837332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13355992209000575549482) (lf 6272613637970259607564) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3359067) (lf 1044946175633473578) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286731) (lf 3506533) (lf 127556906254410) (lf 286731)) (node (lf 15235063971) (lf 8855355973274968883224) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 8486529211176512684116) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574767) (lf 882806691430170636) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1663115) (lf 1008889888743620632) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 139646432919580) (lf 16040583343) (lf 16040583343)) (node (lf 117112082825364) (lf 8855464099248444571744) (lf 117112082825364) (lf 117112082825364)) (node (lf 991349) (lf 1071938082557329428) (lf 991349) (lf 991349))) (node (node (lf 7748434236364146507923) (lf 131950724382778) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564735) (lf 8486457137089800208438) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424395685918) (lf 12348989528) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3178761) (lf 101166882177050) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 1117018060974129252) (lf 1269787) (lf 1269787)) (node (lf 12027736550504384708614) (lf 1053962166686400570) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 125909249589412) (lf 891813890416492552) (lf 125909249589412) (lf 125909249589412)) (node (lf 3506491) (lf 127555161325604) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3408241) (lf 127557308973136) (lf 1597579)) (node (lf 6912598055) (lf 8855401009271242670104) (lf 6912598055) (lf 6912598055)) (node (lf 16040714443) (lf 8412697199984778100822) (lf 16040714443) (lf 16040714443)) (node (lf 131407411994831) (lf 675621313871790100) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647215) (lf 9328607260) (lf 647215) (lf 647215)) (node (lf 12416606373) (lf 1117010363385823260) (lf 12416606373) (lf 12416606373)) (node (lf 135804116066455) (lf 9150666049822886068324) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130775) (lf 828753600967917590) (lf 16712130775) (lf 16712130775))) (node (node (lf 954846693886673028) (lf 963886877818667092) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1144019320927797406) (lf 8634058111277509328950) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699579599) (lf 828743704423596040) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195157) (lf 7231871362397781671968) (lf 3195157) (lf 3195157))) (node (node (lf 1279039888305635348) (lf 1117021359777448042) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14027366537) (lf 1080992560946430010) (lf 14027366537) (lf 14027366537)) (node (lf 128108608413863) (lf 5682263784414951669772) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162439) (lf 1071953479478394918) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 8191291225207982391364) (lf 10000343173)) (node (lf 19864518664) (lf 8634103130781108699160) (lf 19864518664) (lf 19864518664)) (node (lf 14027432081) (lf 8634112172065223917654) (lf 14027432081) (lf 14027432081)) (node (lf 202317723713616) (lf 7010483405318030360596) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 7600842271574581133446) (lf 954863185889493046) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512784544503480342) (lf 1053968763756265500) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526963769369) (lf 738667312957390860) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905708339384) (lf 855785094336987158) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 6715326495144419672198) (lf 981902375571374166) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 13624729795) (lf 8855473083357955145782) (lf 13624729795) (lf 13624729795)) (node (lf 123710025113761) (lf 7010456377123196321800) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440925) (lf 1071953479075741728) (lf 3440925) (lf 3440925))) (node (node (lf 12819112095) (lf 1008889885857382424) (lf 12819112095) (lf 12819112095)) (node (lf 120410416455883) (lf 8412724216084984234060) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638257893) (lf 792716007184711692) (lf 15638257893) (lf 15638257893)) (node (lf 3260753) (lf 127554489614374) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 963870381587218460) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 8486529214475047567450) (lf 14295916691) (lf 14295916691)) (node (lf 974947) (lf 96766956077076) (lf 974947) (lf 974947))) (node (node (lf 14027071633) (lf 1144014370239397942) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651925158) (lf 1053942375476838454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245001371) (lf 96768164323366) (lf 122610245001371) (lf 122610245001371)) (node (lf 140203773386943) (lf 1044957169407737878) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88520954929301) (lf 1117012563684425818) (lf 88520954929301) (lf 88520954929301)) (node (lf 125907840311491) (lf 1026937269984591930) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 7674593206973476683784) (lf 15504007331) (lf 15504007331)) (node (lf 3195179) (lf 936836689329520672) (lf 3195179) (lf 3195179))) (node (node (lf 87046200935750735069642768) (lf 9150404799263056248856) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 42336231399437) (lf 8634040113371674230868) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962027) (lf 7305631306099873546252) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539291) (lf 111063023878218) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548899) (lf 3424615) (lf 15570698328) (lf 548899)) (node (lf 12013887651) (lf 8265096191712208519192) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 9371972926716181774420) (lf 5302214727) (lf 5302214727)) (node (lf 110620845065368920025317422) (lf 127555697999884) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81000833945388945089052676) (lf 1053925884748972056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131953275027600) (lf 1117004865827602460) (lf 131953275027600) (lf 131953275027600)) (node (lf 52232775721031) (lf 9150621011627589025888) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523817079) (lf 6125039690877872898070) (lf 8523817079) (lf 8523817079))) (node (node (lf 46731190509573) (lf 139647037456442) (lf 46731190509573) (lf 46731190509573)) (node (lf 4228309039) (lf 9371900852629469298742) (lf 4228309039) (lf 4228309039)) (node (lf 140202833862875) (lf 108859906261062) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326217) (lf 127555161243674) (lf 3326217) (lf 3326217))) (node (node (lf 85232590831888008332066826) (lf 1053968765702455398) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15503777987) (lf 1026943867054456890) (lf 15503777987) (lf 15503777987)) (node (lf 65428391780423) (lf 7231979435594699227144) (lf 65428391780423) (lf 65428391780423)) (node (lf 3375425) (lf 1044949473765752868) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 130857454469230) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 8412697165899917639704) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712209) (lf 9150566962934502342742) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 6125012668180596998164) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1302673) (lf 123154631229468) (lf 1302673) (lf 1302673)) (node (lf 1515685) (lf 1080983764853276700) (lf 1515685) (lf 1515685)) (node (lf 1108003719927611542) (lf 9371999958209550696550) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17114783927) (lf 1044926383081701398) (lf 17114783927) (lf 17114783927))) (node (node (lf 84023517438318590189256710) (lf 1008922871206674443) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 21475344416) (lf 8412724203990356328502) (lf 21475344416) (lf 21475344416)) (node (lf 9371954918371161194654) (lf 1044916486537379848) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3162391) (lf 1044926383752790048) (lf 3162391) (lf 3162391))) (node (node (lf 2214846491) (lf 1117024658312331376) (lf 2214846491) (lf 2214846491)) (node (lf 114362498449544) (lf 1144046255204073530) (lf 114362498449544) (lf 114362498449544)) (node (lf 135805726941383) (lf 6272559594774731063308) (lf 135805726941383) (lf 135805726941383)) (node (lf 3293511) (lf 909828290939273254) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 1044949476047454278) (lf 11074117765)) (node (lf 129204361715875) (lf 8634112137980363456536) (lf 129204361715875) (lf 129204361715875)) (node (lf 16175079633) (lf 8855491115348650704982) (lf 16175079633) (lf 16175079633)) (node (lf 132507191877809) (lf 1044923084412551188) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5435957261) (lf 1008906381149601846) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 1080992560946429980) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691900407449987498008) (lf 101164466003980) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1040507) (lf 7305766419586253045782) (lf 1040507) (lf 1040507))) (node (node (lf 7896026205551422750854) (lf 1008923973604081750) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15235375299) (lf 9150639002936354357302) (lf 15235375299) (lf 15235375299)) (node (lf 123709957996704) (lf 7010483398720960593928) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211553) (lf 101165807894560) (lf 3211553) (lf 3211553))) (node (node (lf 14966579355) (lf 1080947480969052184) (lf 14966579355) (lf 14966579355)) (node (lf 129207314784459) (lf 8855464088253328293964) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803301) (lf 792718206208000012) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490133) (lf 855780697632653354) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9739988966106397196292) (lf 819738704125280280) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228243495) (lf 1035927976698888220) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 8634112174264247173210) (lf 14698569923) (lf 14698569923)) (node (lf 1007699) (lf 127555698065428) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 119856096297018) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 7822338321638029361206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489179290) (lf 12349472891) (lf 122060489179290) (lf 122060489179290)) (node (lf 140203706269886) (lf 792721505682456602) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 101715631349911) (lf 1026943869403299936) (lf 101715631349911) (lf 101715631349911)) (node (lf 13758931077) (lf 1144030862041055290) (lf 13758931077) (lf 13758931077)) (node (lf 1876069) (lf 765686709349597192) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 1071984265401319456) (lf 3391789) (lf 3391789))) (node (node (lf 1008894837821472912) (lf 963853888912834584) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1495237412451287052) (lf 8412697198885266473044) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 130857656139946) (lf 792724803277864972) (lf 130857656139946) (lf 130857656139946)) (node (lf 3318163) (lf 882809992380973118) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 104465953390654) (lf 1204357)) (node (lf 6778298403) (lf 8855392002071987912728) (lf 6778298403) (lf 6778298403)) (node (lf 7449731143) (lf 9371981933915436531796) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090831) (lf 936825694213242892) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 112159850864778) (lf 1116976279532273688) (lf 112159850864778) (lf 112159850864778)) (node (lf 1466419) (lf 1053958868151468060) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 9150666047623862812768) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800679) (lf 7674566193072293806102) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981046451145187332) (lf 1008918476045942860) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 69823216672815) (lf 8486466144289054965814) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025162911) (lf 5903588682303826657288) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326221) (lf 127553684307994) (lf 3326221) (lf 3326221))) (node (node (lf 981871590588432522) (lf 1117019160485757030) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8486466157489704943750) (lf 1117015860944044090) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400242012120989734) (lf 8191210127429340741640) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3506497) (lf 765703202024013862) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483101701) (lf 3539315) (lf 8191246185913173721150) (lf 2483101701)) (node (lf 1035927981061849222) (lf 9371927857734559154200) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396716473473078771728) (lf 8634085150467459645526) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8855513644349823500462) (lf 7305604288900155785236) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1433739) (lf 126453166161948) (lf 1433739) (lf 1433739)) (node (lf 101167016476820) (lf 1035951066443415580) (lf 101167016476820) (lf 101167016476820)) (node (lf 66526426882133) (lf 9150666053121420951658) (lf 66526426882133) (lf 66526426882133)) (node (lf 9372063017957162926262) (lf 855780696290476054) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 100615582834835) (lf 1053958870097805396) (lf 100615582834835) (lf 100615582834835)) (node (lf 5033730115) (lf 9150593966940080570422) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 792716006916276232) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 101166882226208) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 1144050653854679160) (lf 2080595991) (lf 2080595991)) (node (lf 127557309071496) (lf 9150539935839179931724) (lf 127557309071496) (lf 127557309071496)) (node (lf 9076870068535266394310) (lf 7231790286609372577804) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244363) (lf 127555698212902) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221798021) (lf 3506557) (lf 1044949476315889738) (lf 13221798021)) (node (lf 128654337392778) (lf 9150638986443679940632) (lf 128654337392778) (lf 128654337392778)) (node (lf 8855446076609906966672) (lf 9372026971011221946454) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367650955440) (lf 828753600833699860) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 9731940489) (lf 1035927978913873974) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669463) (lf 1144050653250650140) (lf 135802102669463) (lf 135802102669463)) (node (lf 50033349713947) (lf 96767090581526) (lf 50033349713947) (lf 50033349713947)) (node (lf 25502367860) (lf 1044943975268007958) (lf 25502367860) (lf 25502367860))) (node (node (lf 48929945346069) (lf 1117010364392734806) (lf 48929945346069) (lf 48929945346069)) (node (lf 11953940565911115702338) (lf 9372062982216054931510) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7181475939) (lf 8191075019440519381000) (lf 7181475939) (lf 7181475939)) (node (lf 3227943) (lf 855771896036704288) (lf 3227943) (lf 3227943))) (node (node (lf 8191210140627843104918) (lf 7527091320773662916632) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8043708269824413548682) (lf 9371981929517390020684) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117024664621465828) (lf 693631314334793740) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178841) (lf 909828291207708714) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1138699) (lf 83572212318232) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 1144014369366392860) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 8855491117547673960538) (lf 48933972254741) (lf 48933972254741)) (node (lf 111830139851395718072385586) (lf 1044943975133790228) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 125351036928011) (lf 10403094675) (lf 10403094675)) (node (lf 16711622809) (lf 8486421108292781178934) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034775) (lf 108863463317574) (lf 53332690034775) (lf 53332690034775)) (node (lf 3318163) (lf 720660608680460314) (lf 3318163) (lf 3318163))) (node (node (lf 101715094446217) (lf 1053965467167572064) (lf 101715094446217) (lf 101715094446217)) (node (lf 125908377247941) (lf 1035945568885194810) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603345245796859940) (lf 891809492369981448) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3359031) (lf 747687704002871332) (lf 3359031) (lf 3359031))) (node (node (lf 123156108083344) (lf 1035911484024504344) (lf 123156108083344) (lf 123156108083344)) (node (lf 112713566560397) (lf 9150566961834990714964) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 828755799320117260) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 127556100948030) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 127556637818950) (lf 548869)) (node (lf 11208532131) (lf 8265060162915189489688) (lf 11208532131) (lf 11208532131)) (node (lf 112713499443340) (lf 8855446078252865290324) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826572574823) (lf 96766419206156) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1155211) (lf 981868290710913048) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 125351036928028) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 9372063002007264231514) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 1044949472692011028) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 128649974464523) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 8043735279319965663286) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105785658228184424664186958) (lf 15570698363) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3514795) (lf 792727003240677402) (lf 3514795) (lf 3514795))) (node (node (lf 828746454143238280) (lf 1144037459715145824) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1630279) (lf 1008926169741606970) (lf 1630279) (lf 1630279)) (node (lf 127558718603460) (lf 127555161096200) (lf 127558718603460) (lf 127558718603460)) (node (lf 3391803) (lf 909823892758544420) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 3285391) (lf 127556637884486) (lf 1597575)) (node (lf 125355399856260) (lf 8412679151501408124952) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040730831) (lf 9372026969911710318676) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735759) (lf 828744804740546580) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 647185) (lf 100059182235659) (lf 647185) (lf 647185)) (node (lf 12282388643) (lf 1026938369496236060) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068487) (lf 8855491123045232099428) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 738672808166719510) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108257235077) (lf 1117004867103031372) (lf 117108257235077) (lf 117108257235077)) (node (lf 139650796011694) (lf 8265123229802647207990) (lf 139650796011694) (lf 139650796011694)) (node (lf 122610245099679) (lf 5682263782215928414216) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293455) (lf 1044925284241145888) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236557) (lf 1144040758518464614) (lf 18143888236557) (lf 18143888236557)) (node (lf 14027382921) (lf 1053968763756265530) (lf 14027382921) (lf 14027382921)) (node (lf 131407277777095) (lf 127552476348424) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227973) (lf 909823892892762150) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 999903577189843006) (lf 4630683653)) (node (lf 162730271342600) (lf 9150593950447406153752) (lf 162730271342600) (lf 162730271342600)) (node (lf 16174948559) (lf 8855464093750886432854) (lf 16174948559) (lf 16174948559)) (node (lf 202317723713616) (lf 6272613642368306118676) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1433759) (lf 100064618299446) (lf 1433759) (lf 1433759)) (node (lf 11437260579116744491030) (lf 1053967664244621340) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526963769429) (lf 666609718516678668) (lf 66526963769429) (lf 66526963769429)) (node (lf 206716307144792) (lf 999895884366594070) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 118208171532435) (lf 1117009265149542484) (lf 118208171532435) (lf 118208171532435)) (node (lf 13624713411) (lf 9150611981338590085174) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315920) (lf 8191029983444245594120) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277083) (lf 96767761383456) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 918817891967795224) (lf 6375858207) (lf 6375858207)) (node (lf 99740291179273090748661770) (lf 9371909871923351961676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870067985174806694) (lf 8191020978444014092300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178833) (lf 1044946175365038118) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122439) (lf 3441023) (lf 1071984268622544976) (lf 1122439)) (node (lf 20133003276) (lf 100059450884124) (lf 20133003276) (lf 20133003276)) (node (lf 14430150867) (lf 8855446081551400173658) (lf 14430150867) (lf 14430150867)) (node (lf 958547) (lf 855780696156258324) (lf 958547) (lf 958547))) (node (node (lf 11879456905) (lf 1116992772475125814) (lf 11879456905) (lf 11879456905)) (node (lf 135802505322647) (lf 1008906378532044854) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825607806998102042) (lf 96768030105636) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902398014) (lf 999881586957287446) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 48930482233365) (lf 1008926172627337306) (lf 48930482233365) (lf 48930482233365)) (node (lf 14295802051) (lf 963886874261880890) (lf 14295802051) (lf 14295802051)) (node (lf 15369789603) (lf 792724803009429512) (lf 15369789603) (lf 15369789603)) (node (lf 3424553) (lf 8191237162221244547104) (lf 3424553) (lf 3424553))) (node (node (lf 2214830097) (lf 8486322012608304431128) (lf 2214830097) (lf 2214830097)) (node (lf 1679437) (lf 8265105231896812109908) (lf 1679437) (lf 1679437)) (node (lf 13355992209000575352874) (lf 792721504742932492) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3391835) (lf 127554758049834) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3539301) (lf 114361021169744) (lf 548875)) (node (lf 11476983971) (lf 9150503878454858579992) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 8634103163766457532500) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324327) (lf 909828289194442764) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1155085) (lf 1026904286984699928) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 954875276826345500) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 117112082825364) (lf 9150612004428334268512) (lf 117112082825364) (lf 117112082825364)) (node (lf 958565) (lf 1044957169273520148) (lf 958565) (lf 958565))) (node (node (lf 1220629) (lf 136348502523962) (lf 1220629) (lf 1220629)) (node (lf 4228341815) (lf 8634031089679745056822) (lf 4228341815) (lf 4228341815)) (node (lf 105785658223678075989245982) (lf 12349038680) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211529) (lf 855780696558911514) (lf 3211529) (lf 3211529))) (node (node (lf 50029859676187) (lf 1117018061242564708) (lf 50029859676187) (lf 50029859676187)) (node (lf 12027736550504854511622) (lf 1080983764853276730) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 127558718357668) (lf 101164197281800) (lf 127558718357668) (lf 127558718357668)) (node (lf 3522875) (lf 101166076330020) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3441009) (lf 122058139484248) (lf 1335443)) (node (lf 6912663591) (lf 9150548914451132366872) (lf 6912663591) (lf 6912663591)) (node (lf 14966972615) (lf 8486484176279750525014) (lf 14966972615) (lf 14966972615)) (node (lf 131407411994799) (lf 1044917586854330388) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 81605370723245044590002182) (lf 116557292929052) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416606357) (lf 1144031961552699420) (lf 12416606357) (lf 12416606357)) (node (lf 1108007568553951430) (lf 9372026978707803340900) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130743) (lf 7010510428015306260502) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 981901276328181844) (lf 1237015) (lf 1237015)) (node (lf 1144019320927797406) (lf 8855419040162426601526) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699579551) (lf 7010429355525432049672) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227925) (lf 7305658338692754096160) (lf 3227925) (lf 3227925))) (node (node (lf 1279039888305635340) (lf 1144042957273284714) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15637979273) (lf 1117021358502264890) (lf 15637979273) (lf 15637979273)) (node (lf 131407143526599) (lf 5903624713299868942348) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211591) (lf 855785095410728998) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 999906875724726340) (lf 11074084997)) (node (lf 1400875) (lf 8855464059666025971736) (lf 1400875) (lf 1400875)) (node (lf 132506252353741) (lf 8855473100950141190230) (lf 132506252353741) (lf 132506252353741)) (node (lf 24696987728) (lf 7674566191972782178324) (lf 24696987728) (lf 24696987728))) (node (node (lf 1187857) (lf 963870384875814966) (lf 1187857) (lf 1187857)) (node (lf 105015777091763) (lf 1080990361923141660) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691900407449987498068) (lf 747674512212148236) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16712122552) (lf 101165136805910) (lf 16712122552) (lf 16712122552))) (node (node (lf 7895918115861830975622) (lf 981902375839809622) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 14161600707) (lf 9150620988537844842550) (lf 14161600707) (lf 14161600707)) (node (lf 15101313232) (lf 6125039683181291503624) (lf 15101313232) (lf 15101313232)) (node (lf 3490077) (lf 855785095008075808) (lf 3490077) (lf 3490077))) (node (node (lf 14966595743) (lf 1026904284635299864) (lf 14966595743) (lf 14966595743)) (node (lf 129206509478091) (lf 8486511192379956658252) (lf 129206509478091) (lf 129206509478091)) (node (lf 136905372803303) (lf 6051225687487578062860) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342673) (lf 1044957170481479718) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122313) (lf 9328607239) (lf 1122313) (lf 1122313)) (node (lf 3154468903) (lf 981884780365135900) (lf 3154468903) (lf 3154468903)) (node (lf 14698602707) (lf 8855464095949909688410) (lf 14698602707) (lf 14698602707)) (node (lf 974931) (lf 127555161194516) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 116557292929082) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925142) (lf 1080963973643714614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 101166210785318) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204243271902) (lf 6051252716781923729434) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 84122774184073) (lf 1144034161180262490) (lf 84122774184073) (lf 84122774184073)) (node (lf 125908377182403) (lf 1035944469373550650) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442819) (lf 747672310840082440) (lf 15772442819) (lf 15772442819)) (node (lf 3260715) (lf 999887084515426336) (lf 3260715) (lf 3260715))) (node (node (lf 123705863954585) (lf 9371765728147973521432) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535388872717) (lf 8855401042256591503444) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411765419) (lf 720652912099065868) (lf 131407411765419) (lf 131407411765419)) (node (lf 3162463) (lf 12349472856) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 130853695766616) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 8412670144302153367576) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 8634112170965712289876) (lf 6375989323) (lf 6375989323)) (node (lf 110621361574202983892762670) (lf 1044939576550342668) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 112709673787525) (lf 1053925885017407512) (lf 112709673787525) (lf 112709673787525)) (node (lf 131953275027600) (lf 963886874261880860) (lf 131953275027600) (lf 131953275027600)) (node (lf 52232775720983) (lf 9371981940512506298464) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147495) (lf 792721505414021142) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182728842672787832836) (lf 139647305891898) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8523341879) (lf 8043744286519220420662) (lf 8523341879) (lf 8523341879)) (node (lf 123710025195679) (lf 111058929516618) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178765) (lf 855785094605422618) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897410068490) (lf 1053968763756265483) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14430101703) (lf 1035951066443415610) (lf 14430101703) (lf 14430101703)) (node (lf 61029808136231) (lf 7305766411889671651336) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408193) (lf 127554355396644) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 3539313) (lf 8191237178713918963774) (lf 1089541)) (node (lf 127005875364007) (lf 8634058094784834912280) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192781) (lf 9371927891819419615318) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452463) (lf 6272586620770541846548) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1433745) (lf 125353386082332) (lf 1433745) (lf 1433745)) (node (lf 1515669) (lf 1117012562409111580) (lf 1515669) (lf 1515669)) (node (lf 1108007568553853078) (lf 9150666050922397696102) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577781975) (lf 792727002972241942) (lf 16577781975) (lf 16577781975))) (node (node (lf 84023517546404981246148614) (lf 1008922874092453972) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 21475344416) (lf 8486511180285328752694) (lf 21475344416) (lf 21475344416)) (node (lf 9371954918371161129118) (lf 5903633718300100444168) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211543) (lf 792727003643330592) (lf 3211543) (lf 3211543))) (node (node (lf 2214846487) (lf 1144046255808168048) (lf 2214846487) (lf 2214846487)) (node (lf 1044949476048404616) (lf 1144050653250650170) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 135805726941351) (lf 792714907673067532) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342663) (lf 936849888703545382) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 127556637098054) (lf 13221601413)) (node (lf 95668988559498) (lf 8855473066865280729112) (lf 95668988559498) (lf 95668988559498)) (node (lf 15101206673) (lf 9150639020528540401750) (lf 15101206673) (lf 15101206673)) (node (lf 132506789224625) (lf 792723704303091732) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214731785) (lf 1008906378532012043) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091735) (lf 1117021358502264860) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900407449987481624) (lf 127552745070604) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 1007723) (lf 855766398478565398) (lf 1007723) (lf 1007723))) (node (node (lf 1253401) (lf 1035945571099918422) (lf 1253401) (lf 1253401)) (node (lf 8338874188302428700867) (lf 9371999931821271629878) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101198496) (lf 7231844327605877866504) (lf 15101198496) (lf 15101198496)) (node (lf 3244321) (lf 999900283084193824) (lf 3244321) (lf 3244321))) (node (node (lf 12819095703) (lf 1116976278524887064) (lf 12819095703) (lf 12819095703)) (node (lf 129206509461699) (lf 9150611993433217990732) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175145189) (lf 828747003226963980) (lf 16175145189) (lf 16175145189)) (node (lf 3539285) (lf 882802295396925482) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10268778629) (lf 819738698689216523) (lf 10268778629) (lf 10268778629)) (node (lf 7449468967) (lf 1053942375476805660) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 8855473103149164445786) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 855765298966937620) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 123154362794042) (lf 1812111379) (lf 1812111379)) (node (lf 12416639129) (lf 7896125297933001785398) (lf 12416639129) (lf 12416639129)) (node (lf 120410617757850) (lf 104465416757310) (lf 120410617757850) (lf 120410617757850)) (node (lf 1148553160883421374) (lf 828750302701420570) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 101715094462601) (lf 1026943869671735392) (lf 101715094462601) (lf 101715094462601)) (node (lf 15369674949) (lf 981902372551442490) (lf 15369674949) (lf 15369674949)) (node (lf 1603345245797105732) (lf 101166882029576) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3440941) (lf 792724804888477732) (lf 3440941) (lf 3440941))) (node (node (lf 123156108132504) (lf 981868287690752024) (lf 123156108132504) (lf 123156108132504)) (node (lf 1495239061920055308) (lf 8486484175180238897236) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 130857655943338) (lf 828753600296828940) (lf 130857655943338) (lf 130857655943338)) (node (lf 3342687) (lf 891817191635730494) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 127556101013566) (lf 1335429)) (node (lf 6778298403) (lf 9150539907251877609496) (lf 6778298403) (lf 6778298403)) (node (lf 7449862223) (lf 8855491114249139077204) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090799) (lf 1071984264059142156) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112159649513604) (lf 1116976279800709144) (lf 112159649513604) (lf 112159649513604)) (node (lf 3959873587) (lf 1080980466318344220) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 9372063005305799114848) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800663) (lf 720658409657204758) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268876947) (lf 1035940073541779532) (lf 10268876947) (lf 10268876947)) (node (lf 96114251522628260181950494) (lf 8634040096878999814198) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862863) (lf 6272523563778688778248) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162383) (lf 792723705108398112) (lf 3162383) (lf 3162383))) (node (node (lf 119857371897994) (lf 1117019159478976523) (lf 119857371897994) (lf 119857371897994)) (node (lf 14027382981) (lf 1144037459110920250) (lf 14027382981) (lf 14027382981)) (node (lf 131407277777123) (lf 1044939576281907208) (lf 131407277777123) (lf 131407277777123)) (node (lf 3522881) (lf 101166882275366) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 1044943977952362558) (lf 4630585349)) (node (lf 1035927981531652230) (lf 8412724187497681911832) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448525) (lf 8855446079352376918102) (lf 14027448525) (lf 14027448525)) (node (lf 9372026984762365821102) (lf 693635712381304852) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1695883) (lf 131950724382748) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 1053965465221333020) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 9372063010803357253738) (lf 48934106603545) (lf 48934106603545)) (node (lf 2039929) (lf 882802294054748182) (lf 2039929) (lf 2039929))) (node (node (lf 118207768879251) (lf 1053958870366240852) (lf 118207768879251) (lf 118207768879251)) (node (lf 5033746499) (lf 9371954895824997842998) (lf 5033746499) (lf 5033746499)) (node (lf 53332690018385) (lf 828744803935240200) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326231) (lf 882802294725836832) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 1144050653250650123) (lf 4228112411) (lf 4228112411)) (node (lf 1663051) (lf 9371900864724097204300) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 7305577262904345001996) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342667) (lf 1071957877524906022) (lf 3342667) (lf 3342667)))) (node (node (node (lf 73735) (lf 3539325) (lf 127556905533514) (lf 73735)) (node (lf 1053937981793255562) (lf 9371999915328597213208) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 9372062999808240975958) (lf 1728595) (lf 1728595)) (node (lf 132507124760752) (lf 1044926382947483668) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 10805715085) (lf 1053942377423388726) (lf 10805715085) (lf 10805715085)) (node (lf 105015642841239) (lf 918834384642457654) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696389844703002698) (lf 96767761621024) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2089087) (lf 909809594007109654) (lf 2089087) (lf 2089087))) (node (node (lf 18143619768329) (lf 1117010364661170262) (lf 18143619768329) (lf 18143619768329)) (node (lf 11953868503918561476612) (lf 981896874993221690) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7181492323) (lf 1044923083607244808) (lf 7181492323) (lf 7181492323)) (node (lf 3260711) (lf 8191210140623480274976) (lf 3260711) (lf 3260711))) (node (node (lf 1318945) (lf 7822239225953552613400) (lf 1318945) (lf 1318945)) (node (lf 8634004080183119200394) (lf 9150639015030982262860) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 1044919785340747788) (lf 1925227) (lf 1925227)) (node (lf 3227993) (lf 999900283755282474) (lf 3227993) (lf 3227993)))) (node (node (node (lf 106507) (lf 918817896196046872) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 112155286781980) (lf 12819243183) (lf 12819243183)) (node (lf 12544308436063486623812) (lf 9150639022727563657306) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023651) (lf 7674755343157132083220) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 126452897726522) (lf 12013707411) (lf 12013707411)) (node (lf 136351858475160) (lf 8633995060882726027318) (lf 136351858475160) (lf 136351858475160)) (node (lf 69825498701915) (lf 114361021407312) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326211) (lf 1044923084815204378) (lf 3326211) (lf 3326211))) (node (node (lf 101715631349897) (lf 1053965467436007520) (lf 101715631349897) (lf 101715631349897)) (node (lf 117111747289221) (lf 1053959967663112250) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474425541) (lf 909823890879496200) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408183) (lf 101166882258980) (lf 3408183) (lf 3408183))) (node (node (lf 1335331) (lf 1053925882802421784) (lf 1335331) (lf 1335331)) (node (lf 114912724033677) (lf 9371927890719907987540) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929895) (lf 7453250294686092181516) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473761) (lf 936856486444400708) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p39538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x73c29d47478e8e094a8e6c46f09ed45ee30d86f48e8f45ec3a347bf8f261efa86ac04f21a901ee026807aa397112c2004741909e1d028e4c0f502b204ca8e3c0310709471604481d52371470e0e580cca383081c11351bf873212d23b6c76d04a5424604590908e4b2bbc1898b5a89bb137441c40af8e4a02ba8dec04f215146ee0778423019946e607784250199299e18b8a66a36b46d40a651b782e601a40a791b5803a459a03dc16f00f51cc64138730a367020c8ad51b18f5a1c328d7c05f010a1c048d44837906e1e843cf8338a35b1ebc3ddc8510f75450e045827b01990f8604683e08f6303ac0fa450f8dc2143a391c0af228604d238fc0af0e3e1c8c427883f0e1a1ec403a800707110f9604683e4a35701ac13e80cca353103402f833f0715469e02f838a8e531ca405751a585720bba8d1c05f02be04d28d0c7110f95467e38f80aea33b0bdc177519b80be00fc03a51998a8610f28cbc64505311e464138790a32b195c14a47718fea1dc212fc08b04bd464e14086428f4f20fc3d351918ca642828c7c0fb22bd1ede3c987b6a31b194c14c47218e4202ba8c5c2810cb1462601d805f01ae069403a81178e5a045a8c3d175067144ee103913aa30b1c4438d518388ca13f4270518189fa3242890c06b224145fe1228769109145b6346916ca1f743ec3b3517d86260cca3c3c8570f0d45ee413876ea2f31f3c3c9871ca2ef03841485155810e03848aa5175908a1e628b9c6c322e31b74421885710a91da64198768a24f02bc89380748d8b1a3423184cb0d891c1e38387d4a24309f4890516fa1b615228b6c6950d85445643287e790ae1f9a3c2c78510c64452422c84710891c9e39380ae8fb71f6c401886a8fa3215c3e8516b86661c2e38587848dcf1a7c28086e6a2d3037c89f486190c62184887472d8e5a2144387516781ca05cc03d5165884e03328b1c4330a6d458606e914ea24b02d405d9124a2bf01a40eb82d7029944ce0bf80e503e51db605791330ed94576102859704611d7641f875c8e2320fc388515b80c202bc8a1813aa127218c3c2471990a21c6241cc67d0dba424c41c51598dce455e36e909310c1455602a8098a2a721443b65151836a069c05780950e3e213c38b514f810e012c04c47018f6e02bc3808728a29b1c8c057514b867602bc1c58723229320fc3d847618ec21fd43da5147867e126c1c85145811a10840665141a28202ba39cc83f0e71450e39c883f0e45450639290cb026544fe04391248e6b213c39a513d815e449e893870ca2770a2403582d5047144e64138746a26f06f4099475b909e1d6a89ac06700f51d0e428874284bf082412f47ad909e1eb2899c8510e411d4e3a981ec833f02240cf5131816a0a423afc0fb02991cee39d88270ebd44be39a884f0e1944b63aa912b90a21cb2894c08b2251430604690c08dfb1bf43b0481b90ae206a894c28504b5068e04481030345449e427871ea24b014c04c432f816a02dc197512380d60a24890c2070471447e0358289040e08ea418c6490e0b1c14418511d8d2a1b9483ed07d0d81446e1bb8488a0ff02240d143298d2a41fa193c329018e0c9a88cc6210de11e0e1b884888e131c243c142118422084c34551178ba61b2a362c4810faa1b14383c707109544563ca8334a22705141785111832206b2887c69521f943c687887848e0721143818799066544360658538a2171abc17c86cea2131e7419a470b8e161e52883c6a10dcd441619a82cb22071e543bec8630ef944062ed8658a1ff1f4442b87faa1fb1b5437350fb8e061e6287cc131059520ee41d867c8e9b1d343e9c8470fa543de35486f0a1eb1fac401878c8fcb218c3f250f38fca43c64318840a1df173c36550ed81d60a42875c5db0d9543a638187810595439e34590e5805e00c42b950e3850a095a870c28304b1437e1ea8400a1bb1b042a390db908a211c3fe50d98412095a86bc4a90942043286ac06701ce01ea25bc34d096d434e0468429069a0f92868c42f03b212a429950cf817203240fa50c9a162432425a4001800e0014000840f09320e2409a90cd8f66432e413873a8b5716842d5868aa193073c85886b30a6d431e05f80c500694316347857d21871b74404884710b1082e105820d0d15430621583e4a17f01b436586ab0d5a0e7285ec0e5039605cc0f950bb8cb2198414090b98866033285bc10108f142d633f8685096542ce21290b1839e14ca857c6ab0da142b6159868aa15703940e5817303e942a6072806702fe01ea3f7c84f0fdd429e0b680fb025907f605980c103f107de0fe80b503ed429635486cea147031c0fc50a181d60a6284fc4390f5a213c3e3509d8502190225bc08d08520f72258c4b70d0212c229ac08d068e4272298c535019214c284ec3f908420f7284dc6dd0666215442b8796a13308941118034a12f1b641e1909589be1b743f2909390c6214a848c28704b5423e1078256a11b1a3436185792117210c403c857100d422613290878dba1de4419885aa10b1a2434081d103a60bba841c6d907861392840c44508ae033283fc6c30dca41f6420907b90c6218283cc2fb0d9d0676085819ca0ef41dc60384bd187d41de26084c717dd41d6346869b0d8941ce235846d006941c636d829f061e0c12837c6d909fa119426f506d845e0912360c68d0d81) (ReplayFast.packedGroup 6 0x240295ac7c30fd14aae042808325554ace040807f256307a40d747898f124abe42286c0a55b0204041830aa55715742f452a9885a18f2953c46309c94a9635986f6a547021c06f80cca543015c04d431f86020c7a94fc3e107ca0d1c20451f781da47da94ec7190f5d2156030849b10aa433409d47178e6a1c5a94dc5690be54a6601f838b252f46c403a529584fe4652949c04b01354a461408655084e18f2947c1d10206066a275c4eb03394a362b4863ea51704240cd528988de1444278528783160532942c0fd250707240cd52818336067c08584f0a4ff06dc07a8499026a134c3f1873ea42b03ac90a527d839607ea93dc0ef053147662b891d8a4f30a049375277806203fc080839d0b6b16bc2da868a9dbf07349394e818ae61a2a715ce2b02b605a476f4e2b9c56058c740527582ae49ce07581f2a4e3031c0f9526f8caa0a62936c6b50ddd49ae28d854ea4d303ac0f980c705210d461a8834f0d151db6041827106021db2933c4670911499631386eea4c7118c26f5131818e44c2930c0e7052146560779194a4bf10bc1ce525d8822200a92dc0e1227d496603481d70199495e01c8074a4ab1acc28d86f2a4a700e41f7925180ea46168c28094a42b072c90a524f800a01d2926c1d90299492e8818332a49318c4377524782ee457c922c01d22691d4e39a8752a487158c2c3524183ae09fc903523f8c3617da904c04d241148f6140918ca38701a48e1523b84fe43b291cc273229948de3868074a46b00f403a523383b60c92918c27f03b646e2917c1db217148b6320863f0ad217e2915c4670f0548a62a28438a44f0cec1c4461d8c3a0332912c27f0521488e07d8154a3bf075c03491dea44307b404a87190ea9005600a838a85cf0b9c16f868aa1730a3485c521f8ac617e290ec72f0e35486e1f78094a43315140f652178b4e0e7290ac17503e5484e1058226a423126c09d520f8f1e19f2906c28d0c81482e23e8118a41305f489a520785ae0c928fdd1fb064948163768326a4070d141ce5201892616441ce51ff809e44d28fec327064a1acc8fdc28d0ddd47e619d838aa3ef15340fc51f588460e728f9c6b30ddd47c607d814ca3df1e7c36e51ed88aa19828cfc0e5233d47ae2258660a3d31f1c21c51e7a18615ea8e4c71100e946ee3f284de87ff038c1ff809aa35f1b748d3c79f06690d2e1a583490d15468e0e08802a33f07340f951998d66462628d86eea2bb03948acc17922a3013489a42f383520bca8a3c15f226d1d1e071809885e703dc3a342eb85d61a0c17947618ec20e2a88ec0df03e5441e36a915890c7034c8a8485f882a46ba3a3c2710e8d217606c843890b710448cc450f883e143a42bc06522b9215620b914690a303dc8c443298daa0ca2427c1b72391211e03691ba907f06dc8d1483b881e469a419c6d5223920ae36a910680eb017c03a45e78dae179a2f4c6d70bd1179636b85e48bc71b5c2f144e78db2139a271c6d909c5137e36c84de8af71a3c2bd4195810206520cbc081032d0e36032838c871701941c543c7810a0f1a1c4c06507110e460328390871f01941c7423180c608c209dc061027504d60308134826f018409b413980c204e2099c06102650f1604283c4812b01fc04a4829886e0fc2242c6910909120e348848289031a4424042538106094a1e4c08507911b0e34686c28dc71b5437143058db60c12272c6d909c9138636c84e086171b6c18543098db60c22183c6db060d1b1e34686c688ff1a4423f46e58daa1b922bec68f0af915de34785768af31a3c2bc407b80d201ea413c8471075205642388148fb3211c3ec4781908e1e023b3c8470ecd20264238808904b215c42a47c190ae1f023bac8570ee91d2e42b874a8df720fc37d47df907e1f7a397c83f0e5d200e427919e8f73213c41247a1909e1ee23cfc7a10f3d1e3e3d0878e8ef71e843bd476b8f421daa3a8c7a10ea1200640188008fd7200c3f547d590061f523e2c8030f891d3e401874e903f20cc40f48179066205a3e1c8330f85202e419880a9033218c40c481190c620423c9c79310551fde3c987f68fc71e4c3f147cf8f261f3a3d5c7930f551fd63fa88288fe7209c3f947e1904e1f823acc8270eb11be642886f88f4b21443d246dd90be1b7242cc85d0db9215642a86dc90a7214c36e483d90b61b7237fc8590db919f641e867c802f1bfc00b46fb8df6005a37cc6f9002d44de07c8061226d064e0da8192a3cb03740259134a3071b648c146e78daa1b9a8b3c06722cd44ce0e69132a3c71aac88b51e18d5a1b3a870c08b21c1438e04590e2a1b3022c86c43dd811a0f7204fc087013d08e6035823887bf02341ef43e3811a0f8a120c06b048108f6035823c847701ac11d423f80d608fa12bc08b04ad0966045825884b7022c12d508f8116423a12ec08b04b90536034814c82a701a40a9415580d2055204dc08701350276043809c82a301a40a8414f80d2053a0cec0890339066e044819a834302240d0518f82e2463a877c6ab21dd477e1469164a3bb05ac0f651db80d2072c0ba814c8ebf072c034816d0ebd064e04080f7034a064a8ecc56f00691de64198778a3af072c0f94099810e02628eac6ad0d9546d603481cb02e646d23a3c083037e0c043a38192a167153485951d380aa474604380df01310e76036839ca39f)) (q (ReplayFast.packedGroup 6 0x22b41658903060e23b63c3877e919302ec0148155031e4b7c43780bd010e0224192937311520644464925511da0c4c71d8dd903563be48ed8f16919302ec05881f9119143a687488669c17382c77c48c9915223240c88087011238fc77e81ab1bb9063e05d80bd064a063a46cc7d5109641d2466c51b0aa1063e05d8029029a04a405d802902aa24740c7875f021e1a3443786db26e622a4466819108c621643a787eb035a13840f484fb0aa223629b9c68d0db604bc14f869b061e43a437f418f8ebe00a405d814d02e20554469818f1165441627f84e0923b023404491cc92372474263891a92cf24bc26389669193233426388d8915b1a6c14f830f22091c1e383848090df22b4464886ea6e302f40588294a6df1c1441e52bba5761bfa9b6d2fd08fd23e634686c1108623c640388250ce615e2464c029017605340b881751192055405e80870056022417e891304720c9447881e911f2495448b83171206382e71d81ab1bb1240e0d281a71b7523c6043808911e223e492a8917062e382a478c69b010e240c4788e511ea306a46f748f18d1a131c47892f711ea3bfe36c9172920702f405880891de208bc77a8eff120639c62e882989c1737ac77c81a91c9921be4648029017605340aa80bd064a023404380891c164db40c7886f08de13e418b8525122d382e46480bb0052055405e83250162021c044875f03f2495448b83171e2e382c0d48e70831f021c9b6886f061e063c47a486f9c16069c7a7418fa6da063c4378493011a021c03e8315062e245c92a88f903d237a47a981a909b6392c7ab816f0952354c7a880d1067e10543808388a6db022477b8f1703d20c3c18b88f924aa245a9b5c283041e08ea9b4c27d26c94d9e128885321260c1210ac215042e1a2a9b2c20704754d8e29c80b508b94d8620c833f0b2e0e429afc597071d4d7607c8722a6b722ec1f25359810a105c401504f82c604e27b3c53f0a193d967b2853f0a8a3d9a7b2d04f0a863d929abc69d0dc94d560759353839a03329a8c65705254d3e075934d839e03329a5c27b21b14d26018932120e604b29a3c0e523fd21864308840a68b15f4845d08b0d854d0e1c98034a67701a499d51898aba15ea775c3eb07d236f2731ce6305fd3ae63248e8d8e0a2122731c6ad231138c62ad855f168538ae94b83889c4b38ac712815b02d23bac2f08eb89c4b398c0b18e250bc238c2731ce630bc23a329a0cdc502c636aa88ad11509c14cfe26a933d8fc61c5200bc7bf002d4cee03684b0859b03b406f8dc2858f0b1c33882cca67300e41f58094a31307341929189016e07ea99bc28906494cd64008858a417011c90553338bea434a998c28904714cbe23e84d0a65711f49958074a65b042483f8525064d4cae3968118a65307341925327816e0c92391c0610e454c9602e8034a3130c94193828d23114c8e28d8326a64315ac98fc6b90d154c760e8810302a90a6e0e9828506490a4e14d80b705254c6e3038648a63308bc7d753178ab615e298ac4610976120295bc5010dce4ace2a4897b900221aa490c6af0baa1b3245dc46f09e5138e30086e487e7138c3e2874f11760204042807f035e077c959897b0aae10d422483f3124126961b8849089c7138c4d286d510b21e3404080830cd24ada989c3770bb212243428586a62311a43c1530f88d21222986c28721b14c2e15b86cea613202440e53078d5a4bea982c83d26071c1432753018d964bfe33f8588a5fb1f5442c52fb85fa1b3a97cc4ff0a914bde234848aa5eb1f4440385770cee11fa979c469091d0c261898308a5e3175c2c352ef828a4bb635d84b8a5d71aec17752e986ee4b9e233848ca5cb0ddc24852e388aa155a970c83d103e17a296fc46709154b761be8490a5b70a8415e52d986fa163296bc0fd03354b562278556a5a71aec0a282eea5a313ec27952cf8ac617ca966c3d509e14b2e3a78858a59302d40cd52c78ace00d295dc7d309014ab634a86c0933f1e943e447fd8ff61ff43e88845090219bc3604997886e0fca4b4c5670aca00d24acc46909e1138e27187e90ef201fc0418266927718a406649018d321b04411d1750669139e227854e89c74aec4bd84e709c61f0622a854e89cf020404284fb0a2a146c4b4895908ca139a2f3c28d0c79138e95d897b09c625a428a87c112761a442f38921257625ec41186db1201208e040808500fe21643a787c507e610d445d855303be06ba3c4c4bd2571179e3e0893b257625ec28a92c709e2179c37786930d661aa44ac899f097a1e2495645e7a57625ec28a92c709e20f544cb83cd010a020c2fe863d0bce0a3441186f30f1e1aa4956899ea58f4aec4bd85150d021bcc377828d258e0f541e6863ca58f4aec4bd8515258b13d434086f303a64a023e0d2bb12f6145423484f1258a1a4c354899f0d86210c3c387c1258e2484956c68d07aa265c36b92ad103e20f2956c085010617a433c92ad12014b1e042807f07e610d42a752c5a57625ec28a846909e613c437986ef03a60a34216863d0bd64a2c34544e3a57625ec0408085254e138c272893b09f6117c23289590d6612bc2a792c3873e1222960d0930e914aee95d8900a57f1b7433586c0a57b158c2c452bb8102020c95d866906161e34959c74f25654aee36d86dd0ea24ace95988baa57345c436052b78616) (q (ReplayFast.packedGroup 6 0x19c6c08ee31ada46546b34ee385f23b8a749c0c5018201b40348539280a14da6acc88b018202cc0fd806b05f235649f48f329ab3030c0598d5d21de0a642e990149a87030405981fb1da201a403382f91a8635bc6ac8d451b42356c9f882c31b36360c94a8da69ab3030405981fb1a8635bc0348d5902be05941218e2d057240926accd6f00d23a7c0ad8e510572090c8124d4380d601a46a1816302d205ac7108e950572090c7494d43818601a40338d5902c2350c6a491951a79356606180671ab2357c8ca8d50a0a70c3417a502580d2019c7538d6302be3c8a809c1691cad3ac669e815d1a5536066c280c5018603040598067200a14cc23490eb0f060a6422e8d809adf01ac03480671ade3ac40af8f32a00b01b4034846709693b8e2e98d5d1ae2132449cc939045e232a6c2c0c501821ab4a004d479a8e418c0619069232a404a6a3c0691a8e36147714da38f4a0d7a6c2c06901863bb48ca8ec69ae3235411789789abb4fac43a4d4780da351c24c905300da030c82c91952009351e034806d09623b4406180c112a236146b88da31aba221417d832d1a8e233a6aec0c10166019c0ab81eb03f63572759c5c3251a17126d1c06900da12c46c2896112a23b4406180c11b463acc44282fb065a233c18b8ed89d670304059806902ae07ac0fd8ea09b4701a403684b11da2254406080b305fa07ec44281eb02c63dba6b8c06900da12c44b080c3018201ac0338fcb1ae23acc0b1888505f60cb446783171f8536163548d850d961bbc06180b3231a01a403684b11da2404c763816305fa22126c2c6a90d961bcc0338da3252a3612768d40300d201b4258806b205e40947688fbb09321b3c35586af12ae08bc467540588de12d2a01c0c501821b3c8f094018d5214e29ffcd8f02c234fa9fec1591a7d4fee9fd815f02ca389a9fdce4b02b63a62835c2310e7604ea6a3c06900ce351c1618d9c9f9f3f3c82c859720d54fe606180c100d601a419582eaa7ef0c5c41593f5866621b63cf886ca7e70c4c43d53f183d623529f7c0671abd4fb6036806b0c4217129f5c22f11254fa60f48870a7cf0c3487b53e5861e21ea937c0c3016649ba9f1c2431efd4f86035806905420bc29efc5610b854f7600c8025044d4f6e38987b30712001c03a53d98bde17c42de53d7a2060cd29eac6850d1208629e9caa709822aea9e8c021004e00b401993cfa0e612322fdc5690bf54f361fe93cb868e0f729e4c6b50de14f1e1088238a78b136c0cb53c3837a03e409d53c188e24efe1aa868aa77b05b40a7536784de08c263ec107094a055256ac1c302752b3e41186c695571a6c55592552332146c1468acf121a2bbc191854f26764202567c69715aa2b3c55592550d2e2b549b38c77061a19c4335868d277d2b56555925523324ef49b3830d0ce219ac346862b18fa2b549dfc191060e1e3c36e53bd95563be692a830d1df14d9e555869308de146c9b388baa77310b42f5835507bd4d9e28d92c3a51e12ca5c0c51b0a9e119c96184ae95571a5c34c8693189e2aac61985150de61bbc186862b1702315477cc6710cd61a349b34aab8d2e1a6462786710d2619bc33693b917022aac37785fd0c563be29ddc83d103e178a555c30d09f62aac183878d8f1a1fac27053b98d3219b434986710d2e313c37885fd0c563be45c047e9903e1fa277ccc551df22aae0c88aaaa76f053c17a53b580d608ec01580cca767210c4038576a76318849d7c6b10ddd4eb634b86c0a757119c9d4c6bb0d1547d61dc91f507794e9e2ae8576a61b158c90f930d0be54e961ea8406a71b15849c647c38f8a20321fbc093107a1f0c1fb53a38d7612ba9d0c4ff09bd4e7e1b4837b0069471e00e91c6a73b0884135539b862e0cd29ccc057013d4e5e407876b04894e567cd8fb50bc23efa9c9c809105d4e4675d8f9f05863fa248bc6d50dae245c4818908a71f044c459538d8b9a161a41cc6a50abe20e288cc6b122314e2e18686f0a71308842be53878ab61a3c41c5385a66a1522781cdd704c23c0a9c1c4490aad4dee046808726f54e063ea847ea0df0f0c837537f8bfa1b929bec6190cb538e67258e39034e36e29bdc44908094de63fe8548a37f1adc8df53779c86069c6d853758d1a0c6c1944e0384c2380a9b9c08d010e113c20253078d1a45ca723c55d0af1382e04680890a2a13d26f2c08b1c1637940d381a91c8d37967058087011636d40d28de49bab021c0448191012637528abc3c309bd43e6231848090df0234044886e9e2f1a9c87c48b388c212fc24048a98aba09441e185e890df11a427b418fa2ae063c4378029017605340aa80bd064a22a478b88b305fa230a8e6c59f0d153c5e8f088c3053e02340448f170f1e0c1c0c891cd12d93c5e044886d260e25b40c88f16a60f0234044846f123a13e44e084fb105522a601480bb029a055445488e723c222ce0ba81711165455e0c7886f005202ec0a68155260e0c3c4734ef984a20c2c2f2878b903e1e2a779c831107938ee41e8e37901615da705c087011602246e98ef3035638da6f5d1570dc9376641e87050c952476046808908de149427c4903811a022c91f48c98db64d9a459c087011222b64598e0a831f02ec0148155123a063c46488ac9167240c72681a91bd522b643788b311a61a6c14f812f017a02ec0438325061e) (ReplayFast.packedGroup 6 0x4f041f241b1a59606c2a57c55b1c754bf697e8482a95b20b43234c1f8d3a181c3714c17982e307aa55c6ad095d305e3038c16a95318043078c18a94f07a456b53a188c64e82a52d0b70d15528e239868aa94311cc0a492eca93f13fc94e549da2ea1b0a362c1130d89526e2638484a8af515c0c45499a62e2e5aa4bc0c703f5436e86d86c6a92b17fc60e486190c21b02907c55f241d209e413881d0bd1524e1898ba2a923174c2df548f8892153aa46c3730b19522e2268375081152264119074a90f112c2eb8373076d52163039356a5c30724066504d904a210c8b64f658dae4b827b1c8430d8106b60f481ac9d0b1aa43794a1189822842729c1c903f1393e727853f0a8a3d9423e8e529c9f393c82685411ec5393e23e8e850a82393aa41c4c125714a1e0ec9286a4ff059c93f476d837e1db2a2fc04728bd1c0620d8700a7b703649ed4e039c063e028eec0d723b94d8e21293629ecf10447b3532d83b64cb242ac1c510a90c7e138831ea4ef10c493b485f81b2217aa40c0eb03f142e604390b88df3018c37c53c583824f129afc41d26bd486e06a921aa6ab09fc9aa525381aa494a42dc0db10b5143e0e3850e90af09cc42b485182ca2142194c68d065150f602e943ca8631034a18542f83aa50baa3fc1d51dcd502e020940aa3230a048c853bd83964ef25c0c6b3170151f618b882aa3ef073c8fb524781ce491a427c061109d51ee14290d8922f1b6c48b44eb83aa13aa847c283211d51e61f083df08d20d1c247547781960f7a33bc67709c951d62198287019935fe7c382431afd51ce21b8546a8e32114361546f8b961b2aa36c207047151ae8438266a8d34e8c3af54678eea099aa32c221262d518e13e823ea8c3201c3b2545f88fa046a38fc71f0006003c715545d840e08f2a2dc64f1d1a1b1aa2cc68905e10e3619d838ca8af054c911818aa8ab038c04e5453885a0a1c2f7863ca6cf08149b354518d6611bc29284aea89f149445d4f51a05640d42f08fe09dfb0d6c8c44ddd9bba3d4477e544d8d461a6434f8cba941b293c506835b1439512e07780eb0aa9512635c85610b79511e0738298a88b306c1ad8bdaa8874e4c32450b980ce037485c54418a8a10f2949c0dd252550fe02680fb02de04b2a1ec58528770824113543988d213caa1bc1d525ad50d6345834b286715b401a507d8d2a41f2a18c33d07d20f12870c20f21c1481e0e98285240d5036a068fa4a4db0cac9368324a85f10ac2768536a85b040c8af472d8ade0f4c2f9463b870a11ec03a872d023918e631c80cb0c7550ae30386e510ce1e0440a82c90cf21662a14c27d0475509e02b8098933f0fbc02280d5081e0cec4cf92270f5e45243d287cb06be132421c499f87de011406a84bf09860d7c4cf8438a84b12fc26184c518111c060408065092a07043809226a7671a5c2ad93b30d85508ea118933098224aaa11c4c7097a2542a10c88b00da01a425d84c7110a227425884fb1a75507e15a858ca83b118c23f507da0fa1b8aa0dc7030d8d4cd699a854aa8331364299541788f21a2a6eec1ab034a3772a0ad33b12a1504e19c854b0f3b20043ce54118d021a2417a540f838a126c09a540d84863e12a05c1ab28151be604182050df1502e0698094a8131a042454d918082034c6c854078d0a123aa02ce8d0c8d500e2b08586a803212436353f18a121fdc39f53ef84a241c29f6c73f0fee14329f5c6990d814d7606180c106494a76430916ca5331aa4365528d818602cc14c521d8bde0962831c7b32292432c8a6800b026940be2b08588a04b1a1433f84b4a00b030c05982909f9707a44604efb8ac21632773c4ed20fd218e04088629bdb156c2bb45c58d6e40122e0c5c50cfe17026c8c1ab1b21376e6ed8efb035237b26edc1ab034a376a771c6950dc53b461ea85f29b4b1ac49f64d4b867e0f12693c1bd26b9347635990049a37346c6948d19034e349a68dcd1b1a3a06a46a54d1b8356069468d4d91812a487408c4d858dda0bd26c0c6a90d99353e01f807506c21e943874d43a53a025269dcea10182350c05981fb1a9e34ec6c08d850d96030c05980690bb6174c14c8d911d8a057c7a34d918166030c14c806b1aba3ea26c0cea10182350c05981fb1a9e34ec03580691dce3f2c7b7815f20d2174c6ae4d4f9a76030c05980671b4a361436585db0532360a6a1cd431a9d35b6230847e9a9f34ec17e902e9a870bf4a014d3b80d2019c69d82fd03fa062269dcd3b1a9e350c750843500da019c6b68d9102c636046ae4ea18d5e0be49f04d91818202cc0fd80c300d23a8474b8d8521d60a626b6c54502d6222a6a7cd3b1a8610d406080b300da01a40338d6d05fa0be40fd8d4f1a6e15146b88d818ba60eea6b6c067280636426a7cd3b1a860304059806703f6353c44585451aa60be46ae85d327dd353e06080b303f6350c21a80c300da019c0b083bb0bb60a646a84d3b9a8610d406080b300da01ac03480671ada0bf40fd83bb0bb636047688d3b02c2353a768c06b00d2058c0b58e949b0302cc0618299018207ec035888b0a8a3ca26b6c06b28063eea6acc33b2531350e76882fd1a85351e1218d829a87030405981fb1a8e36143658ed10186350c6ac90eb0bb2174c14c8899111e224c327882d100e4c5c121888b00d64fa47944d599ab2361436580c300d6)))) (q (q (ReplayFast.packedGroup 6 0xf7ab28c019004e019c03683850771593e13d8294ac9b10d4b25c1df0aad592621783baac8f591c25e84cb14552f962628a1c9427284c2628be4a53f309453084bf18b50f2e202929f07964302b23cbed098a286ab22c4632b49590e35b85beac834c740c1563f896a4934257563d8d2a1a6c5ad563b8d021222b1cd15d076958de34e8c50ac6b15742f1563388aa0eeab18c4550ba257eab17c27f065958b635c85beac571b5436b8c22ac530c5c199562786b24ecab12c51b2761588e1869254ac430884af4561f8d5e43aaad2d5a510a558763bd8264893f1a7c24f86e2ac37576c135561990da1b92b0bc7bb0f91585605c853aac27118c2328bf0ac23114422080ccac1f28fc2628c388fd31fa4841560b8982582ab06c3590771582e2668a26ab5313045f454838d1a520aa67d5a9299d559636b9564a86715aca1951cb86e2472ab04c4bd1885581eaa68034ac0b131452456018d3658023edc69f026251f424fc7db093d580e33d84e0ac031574a9548618d2a2182a00d4010af14abe37392af10cd563e27d958eabff1a6434d8b16abd71744af555fd82ae0bfaafdc399076557e63ba8796abef45e421c55f58c424ec432d92310cb150064059400abe714b437755f1905a192277ec68f0dae3bf2af7c4cb097a2892353c6a10d4e310a95ac80f0ed641b21f8d2b507e146ee8dd8804aa3f0c5c300951eabdb02bc3f98508abd70e642e055e9a886391a9f3c80f100e1e7c416833327ce192288ac69f08ca140c88a90fcabcf1a3c84d55e590124c5aaf1c5d323a94ace95990fc8b9f1abc17c85ceabc31ab48755335886e4cd2aefc55d0bc9577636b90c3274d576e3bd880e906f20dc3275461a8c20932aecc64f2b7a0ccaaebc55f0d4a17fcaeac22f0b310f3629483cd09e9574e2968397096157462158532ab9f10b49df83e4889b10fc22655cd8fd2178aae5c03308f157262418f65274d3bf677e86fe890b043c24255c786a20e72ae2c68f29c550761ad941d1eca15f2ae1c35b2a6d570605c8538ab7f176494c55bd8e0a1e6aaddc4fb2a2156e62389098ab6f17648ea55b58d621bc2ad9c0ed03f656c6064845ca7cf17f49f355af88e25372746ce8d0c9d56b60ac8548ab5707acaaa55a988560f82ad3c4710d1556963f284e0906b200441a55a3a73e161aad0c2fb0da1567e2ff8ff2ab3b086c135559b904a219437155998daa1b5c65f559788560f7aacac6d71049564e42488170b31151e21a84fb0a8d56462b09584ab1f17f4377558d8c4e111c32c558b851608e2ac4c3990775561e2b0858aab0b0e64a7647898d321e22ac1c4fb0de556061cc85c2aaff07ac19c557d8db21b5c632536d8cde4db298fc561263d555e36b9556a20b118c882557b8db21b5c5fc55798d361a5c5865577a1a612baabacc0b099a2882a15c6a1285555ce2298404aae31a5434d869716a155be2af85ff0bc955b623394dca08702e42994f5b9eb6410c2a28f5e9eb7150429f8f5aa0833d748208543208d533e86983e1299e12e2ab5c6d90dae2cb295fc84d257d5356a6a8406aad31a6434d8b18aacf032c299512d823244b40f6556590a61f948415563868e0f7aab0c6810d95557e9fa86e4aabb3ae48b6555ba98e0c5c9fa55598c02178c33686e4aaaf1b5436c8c80aaab20943cb8338aaa70d542c355518d6250d2aa7c34707c5534627f94d0aa9b1ae4aa5c56d0d15552628184ff1881551e3428681046a171a95cc68d257155162818c38aa87024c95855418ac217242c34bdd8d2a1a5c5ee553f8d6e1a2a884c74f221154f6234805d00b2123aa9dc317213554e638186c2a117422c9d35537a74e4e069c0880caa6b118c2308c34a9e753cc1f0553386b64db2a98c8090f3154be307869d0dc554b61ad92f4aa5708848465529898e2cd2a93c4550cb954962ed86d2aa47140437155218ab61a5c84652c78b1e16241c092c6a317462c330551fa7ea531a8c9d1930cc1547635c82f0a6db1a449b6551b889e154a2e7c5cf0d9954662278658aa2f1adc1cc84aeaa2b112c2e88658a203112c880551383c60ce2a88c6a90ddd543e34b86c2aa1b53cc1ef550b80aa027a9dfc353277d542625e84c7187153ce06580b929e5541e0778290aa0b115432c4efd90123bf2a79c29129e5540e2ac868aaa03421c13443f5812621643e283f4a9ff175c2c454fd80aa026aa7dc1e9235d53e62e885c0a9ef15842e48588a9eb07a4a6554f3884210b432f54f188420f7aa77cc8f09763122a76c6b70b7953ae1a6842907bd53a61d9805107752c1e583831717fd539e25e8aa4a9cb12f461e54e38dae1574a70d0c30af1537e146865ea7771b5c2ae93baa8d351a425854dd8d661a2aa6dc1e903c628faa6cc6b70b8d535e27e938492f725ec2a354d587ca108420454d383d2274a879d0f309c953462808c2ca55f1a5495750f5a1ea0c2aa67c0c90299520e34c9482a99b074c195479d8f3a0ce2226c44d0199532e8c386c0a993051425854c78d420c5c37254c586aa0f92a61c6b7095d530635885610b8d52ee2418f658faa203233bc42d050e52ea333c6770cca199c2f487e909c919de4298f650fca19daa5fc6b10b8d52f61aa83470b0d52ee12c803307c952e62398034a96f0dcc9c654b583a2068a826c6d5209952ce42186c2a963209442186c6a783) (q (ReplayFast.packedGroup 6 0x35c42fe855b0b32204c40394649fef26044bc8d890bfa1a5c75cceb90d8520c641888689d7b501c2c64d899302030c05982991b123af47fb89869d7b01ac03685c10ba6260c8b688412aba41ec300897d1d7a15a446a86b90b8d3fde035806d1b125304a5f856912fa25d42e089810ba6260c7d68ff72e2e23527d6c685018a02cc036806900ce4094a1189510f061a6422e908b06b20ed26c4c9810166030c14c80c5018201b4035806912f25c647d68d71045a50544c185dd0d2e1b0c4248841109a1c1483d879f200636244c386b506660c3437b82f50d1212d4a11853306ee4c3a6c4c06d00d2019c60f8607290a40247658d890c9a070c24d841b02c65992a0ac06d00d234ec27d9511130e181c8048ecb093650527d6c979130202cc061829900d63eb430389872e36260cadd8d3aae3725e44c080b301860a640358fad0bfe25f4303898700da3e942ca80691d565c6406280270d7e5c6c2ee86c309324b3c2b1884912a21da499d8525048a0f7410d948cae3725e405980c3053201ac7d4900380da5c6c8015127807e449ab8dc597202d5c66036806b2032401c2cb8faa9fef1b1c420907b0166030c14c85750d7e01ac15f960112fa3af46b885dd1f553af615f80c3018201b403580690ad25364a5f8951130e0cb418b947d1fee126c75e571780da01ac03486b92e2e171c34382f5061a506ab8bc5fd2e0f3ae4363570586ee4e32b65c5b92ce54f6e20793da863f06fc18f53ad82b24eb233bc5ef0ced42e60ed90b8ad931b54b64546f8daa5b2a9dec0fb277941e63579078a69300cc9a4463b807618ea41cc6d71071137636c84dca39305748e4545b8d1e4e128a0c0612281418e0309062a027090c80954058d5651ba9d6c1b72d4d38ae0af93db219620fc00980051c55445e347882491e31a3c47844e189c25c12470c1e30e99237e35486ef051a3a12270c8e1088a1384b8b919889c31154a2d8b53163e10d4b8385fd222e2d5426284e1169650149d644e18c6e138447088df210214842a8571788ae115492a851b23be0a3425883990c79445e22a8b53088a10d435491172b7e2d0ca2d868f0c7a0a3437985152ad64c12a2dd45b21ee544428a956b061a56fcaf38b42ae1f1e4c30b545b96a610d45aa9199163e5c1c262945aae0f5c3c4f4970705fa2d52b8ac6b10c6e1bc2b83d7052e0e495458f845516a61a6421a8e8d9d1a1b0ab83c4e10aa20c34b838b550d1a1454ab5909aae0f5c1cb87d70508aa5c3ab89d3b10c4244642e492310cb55c46afa9118ae1f42945aa84e12e1e20bc42286c30d32233458f570fae0a10d43278b52ae1b1aa497d57058aae1386b8284e126515c2e0e691fa89c3146c58f8515165a119427d81df14ee0ce43cb87e709c25c260c88aecae0f0bf44f453298dde1bcc1469328ae0b1ac45a586a916aa077c8c3950eae07208c361493b8c4e24ea3a6c463022612043a69110ae030a049a756ff8a2a154ab7ec1e90a91464e8c986589b1f39cc6c7815b1d9d5bee05b80b90c7d5be606380c90c7d5bde2fa908f0b8d5bd6043808d080d5bce044808d09ed5bc60a49024addf052417856edacea528ab75c13d05e15ba61878332adcf1a04341810cadcb15941b78586adc71a1c33f82eeadc31d0c38756378d2a58dab6fc5b70d155b7627d8550adb70c4c4ed56d98d72170ab6bc46908da41faa4bc0b7292d59c60e4907eaa935524b388c68ab4f159ca7f544d8d76569a511d44d14455b561039112ada70a8499056d18c3e5adc32f56cf84a20992b66c51111754ff67c88e1504c23f829fdd3fb1aa64ff469656cb8db61b5c5d856c98db21b6c5c956c786de4f42b62c6190be95b0e33890fcad8359dc32e4d45811a35127eccfd91c0e09847c556bf86260c1ab5ed67527515aee05880bd05215ae613d825aa75311bc9d456ad81965ab2b5bc27b050217d2b5ac56329ee18649a585f4ad6709ec12b56b183a2053ab57c05d0b0d4df62e4937cad5b02e4148521b808a486a716c1d1020605326a2c3470069218e1f588629a6735147288d3302be38b2b55c22f18055aa609a800b10055a9e07a81349d3f08bc1634d45ad4a35140b28e9ead4b05640ad8d5aad470a1412c56a186a60f72b4fc2f105da075c0a7569dad2256e6a5195b8ac2b02d4b0a569b8bfa17d2b1bd44d2c6d5a660a2911325d65a5e144823a9a4f126c6934b5d976e0c3c5ae54b18d1a52c2b4ac31306695a4e2b192cf0bf20824b3e569185424ea2b47c13f03054f8e9f18e76ad1b1ae4b3a868aad1759ec345568990321792b43c31316e55a161789683820e1a2ab40c0b7016a0caab3fd67505d9528e35d94a2acfb17e430f8256acf70a8c1528034aceb0a9cb3a43ff80ae0ffab3cc1d9031159de05b80b90c8559d61548034ace70a2c11d4fe79fce41241808f1cace3140461a566f8d7611cc154868aacdb05040c151138d76444ab35c68905d959a6189831715c52cc65c8907116614f8e9f18ed6860b0c4c1825667861e28129f1c15b1b3535de7cf93e31aed599606c871f80ca1c7ab31c31706262bc207fc0ff02021a2a2e5c5cb0d56170ab30c1cf0a71597e0e6832a976b2d6c1878bb4acbb041425a565b840a1db2b2cc3132909595e67f930494471a5c6294a13942612f42658a22acab0064013806700da0e141da565388ea) (ReplayFast.packedGroup 6 0x5eca446cd81111a560451f86b1044227e4a4893ff148552462b485f52eaa5242bd9c6db2135360644682ff1b0157a6b2e963e911b560451f8221111a2914ac08a3f1b021ac417c8a472f66157472395e9211a203c2fe86990ed6289412282290732171c81282d70de15ece4468a452b0228fc35885910dbe290c2b4862b2f66203c405876b1092091436182290d32171c1cc8a24af6715f42bc866d0d8621243b48705049a0914324864f01b2466c13b84130e1a1ee430b55db93f208849ffc2511c8e576c1324d81a7fe291c2e98d80af63088472357af85124f1abd5c323029d5ea61a984e907c94ffebd48a432f56278c9ff89f8af5b03fc01a53ff8db615a435882a10d1618ac94d9581147e1a3c37886ef064613ecbcc84e9146614cc9d589cd27fe2852bd5d7a9148618ac2b485f50d36093c36188430f0e41c44fc57a9ab0228fca71c68f0442538abd3c4350c9d5e96234848b2f4713dca1b84f0af430ccc9c5c5fd27154bd697a8f62af3f18ac2de571180a6027a446c813111a1744b885581ab7e291c409888d2e261734bcf82ff0526341c98386992b022892bcfc5cd10262234b89979d85263fc2b21c37d09115606409888d2e2629142b086b1205e086cb2185fd0c9220bc3b3824504525602b21d02f0ac2161c02e9643289208d41a296edadda00d2b89c6210b925c4c32c570188665c02bcdc6b30a5e1bcabccc43308564a6abcbc6b10c5616fabcac46f2d415e4e6c38fab04863e32776c1bd03823bb2bc8c4672f1f1aec0a284b49dc713fc771512d81ea06dc89651bb88c615741ad8577078646eabc4d2df00b612228abc46522ad5dde34d86c28c7f10cc31f56c58ad25b126ebd7892eee375abc6c65328a55e2e30c929aaf1306ac6eb4dd1835606946e8578798a2296425f8c1aacd71a04b354f0b810602047855331840e0b8c998578589324eb2bc1c1b901b61ca2bc0c6390c7a10cc379577f850e0962bbec6a5045e25d28b5d071061e45aabbdc86d27355de62a780ed0aa1418634888249f8f3f1c828859720c138d671a8db29c7f371471f81a71ca138d671a81a71c89375e6f481a51bad5dde0d48ef6a7ff0644b22463f851a18fa753d3ff02d6057c7674d639ac605ac0af8ec49ac7358c69e4d399a7205ac7534d6382c2360a69ccd6302c234e2bbac23f04760b6c108577381f204d2bb8c21504ad5dbe21584ed27955db621593caaed73a3c24d8e7caed30854871576789321342bb2c33f082a0e2abb1c10702a95d862109562aebf0a7c183575d83aa066abadc1d902a53866209841d1c315d661d68556a0373ecc161901a8f571eac38e5219957a07ac4e8504181b648627adcf5b20815d5e538822f15795d56107828304715d4ea36804f016e44d2ba8d71d047e041c063814cad63040cb58574f81ca07eaba6c429069a0e729fad3f529092b160f581e9139527664ec8ac503c629224ecc1eb03d227622c5d72d09ee13cc2c5974b868e565aba4c41f0c2d5d1e1ea84f6ae8b1454279574382e25d0607d8150ae7f0a2c11f573d83ae054ab9dc14503115ce627e8548ae6f103421d57358d5a1b42957c4c1255d5cce17c86af0d995cc62b0969d29ed5b5617b82a12daa5a6247cc68f11f219b433594e0ae5f04a4246572d8d0a13cc27b83552b2d5cae35986ef0a4a5ca621583dcae4f2e5418d8b34ae4b0c3411482ec902f205c434572388e612d2826c68d20994ac6300955c8e930a7c958830f0e92424c1835577a18255dab90c05d1a895a6617b9698ae3f165c81350e98d4243a4415571d842208f2b70c03b01ee069406b81952dc201d2b8dc1c5092e5a9ab8cc41b244d5c5e2078499244d59960728556ab77105419f8388a4a30fb4928421784b6095c10b85f2ab0715040dd91dcaa57040ca3f532b80764caa908c1c52421530619d94b388fa0d7a38bd40b0e2e213aa11cf491e82126c74b54158ac617d2a03c61b0cb54dd630d85f49d4f057c7535183861a560a801c31106653fde38980749f831a7c87486e6930335b44c0854a9f5b01b403484b1119d231e18988c692c31aec35a89609d5f0efc2f94d898bde0f7a6b8c6db0dae24124c3c1912305260e9d9888e893b118424e498186b225f621a83b492f32284280888492a30ddc97848d582b605646af488b80d601a4343867f05e1204e44589831d42204c44589830bb61b2c46a88131116260caf089511a76030c060806d00d601a435486ab130e0cb46b883171f82126c75747078e0e1b024bac29f061e0b22445c88b12f2204c4be85d712ea156c34b952a92fb222c4bc869729661a3406180b3052224ce68388249117222c40948f78fa235b2445c06d00d617442e08da50bfa261c194830d111623549ba88f6911701b403580690d725b6434382f49027222c4098d89018a030c036806b1266260c35585c30ad24a6431f49339266235480189809267222c4c08ff712ea204c6c485fd00da01ac75096d9130615a44be8fad2e0d222e4098d890bfa26042d285d31306501c46a93e105ee222cb8384c5099625442e28932a80f260440985d31306400e6c485fd0d363ae27fbc8130b9a204c2e589830ac236242fe898100da01ac2e186b12aba261a2e5c56100da01ac2e548139b12031406186411fee260c40995bf12e9204e4bc8ff71306362475088d50d4a))) (q (ReplayFast.packedGroup 6 0x39c066586d9b5e59fc0ab805f00de033c0c582d905ae36cc6dd82750372200c001983b0c8a0a4ac35c0ef1b8603ac6d780cf017202d46de8eeb23361c3438a87a10f9e50c421c84d90a7a150c2998dc6b0cb066c6d65861810609c48a6567facfe61ac0ba8db8acff59fcc328dc2acff05dc0a28069081e10342098dbf1b82372c046834d2e9a618435c85b900ee59fac35c1450816062c16e82d330ca370c6e4840f082636fc6e585a72b8d6196c32986981de36dac32c14100d261946df9867874a3722c32c40b082a10746e08dcb011a0334c31c2811b6d618604684110826371c6e58079245d5cde1218db905b236ca992c34b264950b66db80db067e103403380e7075e3baca168dc72e6e06e40db81b51b7636ac6d680891b8a48bc9148dcb0f964524add838b0926165c98e82e31b655cde1d78dbd01ce036c19f8065081a0214c30838b22921f2c8a6973704da465ac30c3af1dd6039c6e280db067e0194206808524521f243e387bb10060f1c1368611231a372abd7c1d9029d50b61d78eeb01b610342a184390f964524add8edf892a37123dad8611b5636dca1683af1b7a1074bd792270f6a1bf407290d5226a36c400f8edf04fa08ec2e890a09dbf36cc13b8597040208c41618edf1b7561860b981cb24e636dac2fc6e11ecd5ebe24997611b56072c8db576189323712a16c17f1b714a5e16c8db8a48f10acbd4521582820bba903c2d51b71476e15f8db5053636b28e6c3f92ec146d6a168db898fb041cb46485782aa31f408285b48df34dac6da4071836601c46d791db02ea040c0a98dad037e398c6dd4071836a06ec0dc8dad1b8e36ec98e84a3095601c4bd78db280e34c7425492071b6a36fc71681771a32124c0ab8071240a372a038c07126be001c94b4071883a165c041827700d2018c1c582430f5e1ed48a487b71b6e36c437e871510ae0afc038914d236a055c0ba8d5900ea36bc6de8037036a06ec0dc8dad1b8e36ec0448103263a12ac251820b265a0d2c01a407181ae01c46d786f901e6476a8dace2d1b5a06d470cd2151b5d1d866e483af1b7a0ea41d88dbf1c32165c19d8761075e36f4041827700c6165c42b841d06760afc8da8daf1b72491c6dd83b1071626a46e145a58b4a4732c2ec0cd12764994212865e971b1b5c5c64f258a8a14fc792585b9e3e15147c4585980b204b271cc4cb099a30026ebcdd71c71615e1898b6cb0ab2eac1878b50b0a72d241878ba4b0a30c5c1898ae8b04f0c5cc1344a78942129c1085667acce5b6eb6d89eeacc73d546a981631d312d76b318b5cb09f41d45a44e2182c605a40b58e20b09b3a941308dccb09712b434558498d7612ca5c6c6d90db62e3273fd8491cfe0fb46e1584987de0fa46e0584799321324610584582be04e2b65c4312d9616e4019839ca88b51146515843836e126409c5441881e5102c04c0833011610628f9264b07f01741c2583d8f921eec1e3573787d25cdac1dc0d9087a468403a5179a2f210eac1cc72320c660de0098388b06b3e447de82431b2560ce0f78554b06307bc2a8582f86260c5c573582d84fa0a42c15cb15061e2dd25c2cb85061e2c92c14d6b70c3e196aad0c6af2b411e760f5879d0a91609e1898aeab04b0ad495e580d86265eca491d80d1245602e2b086210d62602c2de553f88ce54fac11c39f0b0d6086346909ab03f1e7c8be581d86e6163a6f2c21b12ab0bdc96d4937853e0c3c46449098db61b5c484490d921a12f42638954921b24b426089368903118425e8480917f22fc4868de4a1e341d487890709bff09446e9c08d010e022c04480931bfe374c1e1819112116036225980c9c7f0234043844b080937766ee8e3eb0370df4b7a581986ee499a47ac6d90db623d2c0bc89f130a21bc4a384c9017602c4014801b03f607ac0968e510226230ac0ac2511225604e09492e4b0230d64933580f82524b7aae6c63d0ddd137e1e195cd09bd6036046808706e6100ac05d541073e1962c04c2712281601e1308e56b00b1884a8245fb811a022c2fd5689ad9e0944b448772a6ef09448b5522da12641c27a7d22d0bed3bd67a7815f1d993bbe0f18e439c92379c0d48ef49c674ddc7194de19bc23bbc0d48e42b0071b6c0f49554b0030dccb7a4de3ac6607e26b9c1a91bc534866b98d2104c23582bffc0d507d610eabfec08d011617e2bfdc1a703d95fe68a4838a93531edcbc1490d9352094448657f7817a02ec192579f8d6215a4bcf57f5817a02ec19557f388960dcc2eb84090b1e45548f5554b8d62552abf8c03108ea5d7627b975d09e15fbe045808d243d5fb629291f2ac330c4cb0c9694afd71a3477957e986b64e9abf3c28d0be94836216920cafcb14442a757e381ea04dabf0c7ad0fb922364468a40a36346c4add57dfa2ea543abeec7ad0f455f6e207909f2b75350e06a95bb07d6350abecc1c32d4d5f5e06c919aafab07bcbe9c51d0aa15c0e34d9702afa314b493257cf88b65eeabe6cc03099a2862be5c4c709962902be4c4c709962912be3d72719215f1621883baaf875c0432c57c18996289abdfc4590cc15ef622b97bb83e2155aa60c047298153661cc94d8af7315a42fa55d58d4a5752bdbd73f28c6196a490c2f912415ed62b495db8c5617d2ac0c0fd28fd52460ed8532911b560451f888d0c56576c5214d81861e) (q (ReplayFast.packedGroup 6 0x8c0149893019e627406684271b85143e0818dad2e6e36cc01180293126372c3b780cf313a03346e18423084a10846df8dc71b82136c76f850e8feb177c12c8db48a1f4d84c47850e8edf372c0818dad037e5cdc6d9806301025b2cbcc841f015e45343f991490ede124c3fa935f1b7d1fd624981031b5a06fc0118029312612a46e38dc50dc2143c7b384d909b6370c6e0844d096d1dbe0818dad01025b2c0df97371b66018c20f87290f7e1c9c3fa90d71b8e1dbc2cb8dbf1b925d341d28dc10742370c26d94311b791dbe37096cb2e92177c3b750d7883e00c492f8dbf1b725cdc6d9859700c6040c6d680812d9606fc8a687112292435cbad815702ee627c68c50d7ae6e36cc2cb8063020636b404096cb037e1c9c37e82bf26ce08c46da82011b624d2c6db441f820a040c20f841d0832371c6df8dc121ae5d32bcccdcb2e6e36cc0318103004600a4c4998a30d6e1ac43b797990816107c2098dc71b86420429c57998bbe16446e58dad037e0204b658727015e1fd489c86170dc2371cbcc81bf01e6624c29d84d90626065a3b7c1031b5a06fcb9b8db300c60204b6580f3006200bc12c8db5040a0c043b782530bc23704c4880af2272065c6db84d92d5a0f92c51cdcb020636b40df830d2e6e36cc0318081020e0414b6580f300620074017868b0ad2158412c8db5040a0c043b782530bc23704c4880af2272065c11384d91b6243041108dc70dee1b845d258918062008c01498930816104c1ef844d1b851dbe04096cb01e61dbc8a991390e42065c20e841909b236fc8698dc0ae6f4a5cb9b45bb8b6616ec345583d805e08eab9bc02f04715b2eb65826d005e08e4b6597371b9609e490357f982764334add5737ad9609b4017973704755b7e2d896dead9736cc13a8dbb04de36d401790e2a6b71bbc33f85f2a66710b42f5935aa36b071c03882d71b75449e68c853f082262746e483a11b7a466c2d0870d0e2a1fbc3e7850910ba13641f384b68b4301b429f989d038a07040dd81c71b5636b46d78dbb011216848cd87150f9e62cc2148953a6aa36da2d0c1572369129e02f806d0a7e1044c4e9893229a200c38887c723362174c59815726820f9c046834d085212dc26c95ed09260e7425381530b42007423b968c894f017c29f989d31264534af68711092e466c6d58157029d09ce4a984a71b8e084c6e2853f1b96083c6da82730106104cc4e83a1075236f468c805f22964ccc2378211095a36ac9a081c5224d452e20984351b8239fcc5985e1067a60f24a9c033073a5d34c41840b085e37046e58dc712a636cc1078db50bc237241d483a11b8a34646de8eeb0a7e0cf4c1e885c92a710bc6e3840b1b920ea41d08dc51a3236f4775853f067a21743e482430f7636c41e382090bc236d20ffc5fd03fe00bcc4985910ada254c15f82a72a9a1ae411a84a50b7e36cc0a783a904ee08c40ab8d190eb61c341d28dc3313a628a4a9c02f31260e640aa48478bba3722380c413083a10646e18dbf1b82023442346f983860184c4e815f12a6386438687110f5a1cd4c2281330926002c00987011b965b2c6df840f107661842c886f89c33627403a495383860184c4e8003000e001401e81331b621cfc39c93690f6e164441d8dbf0b72372c380c41304f245321c5c0631b6a020c38688031b72068e6dd81c31b5606e470c40498a8606ec6df840f034616442cb8db326d237146d898910092181c42d41a38a8606ec0ef84fb1b7e0cec207989d086a624c1c587b322921fcc3e5885b1b9237142aa84953122142430684d922961c044a98dad034612c24becdbd1b7e0cec2078065011a6274c49842b316a372cc5b8daf12fa019c073986f2356450c13f8db31b6a36ec2cb81b92ff26182c5bc4350f6a0ed2c5ac42b086a624c140986f076962cec4e84351b8239fc2068438a2cb0a048b258b1b0c236d2c57c0d7315b05ac03a58ab8bfa0e1c9a885c0a297627403287b5075e36bc6de81bb2295418e8318388b1531bf49b358a7a33636f2c52c4971b89628e8cd83a11b79627606c80db313962866de83a11b91627e03a80070715487690e8dc0b13b36bc3da8d18a40f481c6dd589b8b5a08eac46c41b311962669a58db4b12f1cfc3db838eb12b05846e25893816a031c1488db6b1231254b8c850d311f1fcc3d9588d89360e3ac45c00f1b6a0e442c8936ab1130afc11c58878b5a3722c34d8691b855ea62fa97a8b10b5d846d5588388620e72c40c1d702a961fe13c8db71b9603bc21391aab0fb036cc2194410f9e1cfac16c0e7305961e611c802f02a11bee07591c2840701ac170868b0696041c83984788093012419d80db081e01943e587cf22925c5c913838b1b56124c24a85911b8e4dac0ec8db50106080c13986fb0e5203ccc3c8154a3230cfc1c547b59b920ea46df87b51b9646446db518d851a4632835c301032d00460e18061058600348a6915b0eba0044118400d80160034835587b84da09f413f8db31b76081416182310e764f0ac3cc1b7037236ac1718dbaae6f16a46e45683820a5a0a42bc0e71a3203bc6e180b5081a103c20884131b8236fc6e38dcb09525d34b9b8856a25f44bcc2258778952371ac33d8671b8561d61d48dc8ad531f2c3e387392d5161ce0468dc11b920ec46e183a9285a36fac38c5910c82194c6e4586f80ce) (ReplayFast.packedGroup 6 0x1edc081915b010602140078db51b820e442c890e1048217c4172868a820700bc0cb40a1801a36cc01780a1020636dc13e81978c2a164411d41039b76040c0018dbf01e601cc6d580a124221cfc3db8739001a36cc0e2849b002a36b408480612d9600bc8ad9861001e36d41c882830b2208c41208dcb05de4bac35a86e112c5040e0018dbf01e601cc6d580a124221cfc3db8739001a36cc0e2849b00c25b2c081915b30c2622a081c0151b5a042c6db827d2eea164430a40a1801a040c6d9400d80e636ac00682c3014236ea006cdb7000636fc2878dcb0b2e065c0398dab038a126cb6580f30c2a00348ad40a1814236bc6db80031b7e143c6e58597032e13ec00a8dad00e636acb6580f3004600a4c4982bf1b720a6c1968db52a22020c20f80cf313a035c0668dc31a32111ca23441f838a126cafe8722814336dc0018dbf0a1e372c2cb819700e636ac0e2849b2d96624c25680a1001a004415f841e895b36dc0018dbf0a1e372c2cb819700e636acc4985ed095a18520cbc0031b7e01cc6d580f304f609fc6da8dbb0586065c90845ed800636fc6db80731b56071424d96cb01e6624c93a87228a1f36dc0398dab038a000c6df849b2d9603ccc4982810ede08c48ad84ad857e143a118c02f0106021490e8db4802b36dc00a8dcb0bda36cc0398dab037a02040018dbf2d9603cc011802931260a043b78231019a61bc07580ef1a3236bc6e1815f081e349c8a08dc7057e12b2118c0151b9601cc6d581bd0102000c6df80612d96102c21684330e5237046e387b7067e126c1c440159b6e00540018dbf0bda36cc2cb80731b5609ec6da976130f500560018dbf0bda36cc2cb80731b56624c00a82310c2a143e161841f864a36ea118c0731b5617b46d98231058636ec00a850e8463000c20f8dbe802b000c6df841d0bda36cc2cb80731b5606f404080612d960afc30a87270e521bf43db8015046118560018dbf00e636ac07980230052624c067989d019a370c21284211b8e21546e045ed805e17b4a148db68bdb37242f6989d1b8636dc13e91948bdb37242d48103000636fc6e5841f883a01cc6d58081037a03ccb65976122b5040e0818db6800701cc6d58003083e36cc1618dbb057e624c26e83248a1f624c19244dd84fe36da20fd887083d12b616192051b75116e0398dab004600a4c49845a883f107cc33445ba46203bc6dd91ab058636ca20fc4ad00e636ac0118029083e06dc0e1845a883f00c4256839d00e661d468c9341313a124c6d580f3026a432c389841e895b01cc6d596cb01e6102c21784290846371c6e08dc3038a0214c4e84ad0e4602be0578daa895b01cc6d5842f314a371a001c0731b565b2c0798003081610bc21484231b8e37046e181c5010a6274c52915a883f466cc504003b0ea346420f90cb0e2612b46db80a7000512b60398dc907424d04c53441f883e02ac0018db6883f01cc6d580f3026602be05793411a3102be3da98951b5d000e0398dab00c25b2c0798031000609f413f827b1b6636ec6da81c3010602bc26e914c832f1cec9b3400380e636acb6580f3004600a4c4980cd30de033c0758d191b5e057c0db81332282432c0018ff6820709f40179888815f1ce43ae813b24024d9a039c0af00e6618c6e54073895a02bc0818dad0102041c08296cb1b6e09f40cb80731b92107c2d58dbe883f36cc031841d0e426274c558dc280e7065c0578db704fa36cc03181031b5a09fc6dd827b1b6a0c0425680812d96107c390850f1b7e165c3b08db91a32035c0398daf02ea27f2287c0af1b6e09f46d98063095a040c6d680812d96065c20f872109bb6274c334197820636b40578db704fe36ec13d8db5060209f46d98205095a032cb6580f30062454c3a18253032e177c2f084d907ca3702256c0af0196040c6d68023005206d40df845b9b5e254c6dd431f85ae36e2057c0af1b7636e49208db6858b0b5c03842c1a32e1852057d7371b66018c0818dad01025b2c079802f037e143c3b780af22720b042058431086610b43948dbf1b8e37043df84db278a0cfc18087f507910b062878107020a0b042d28dc8858300a40119893019a02bc89c850f0ede040c6d681bf2e6e36cc083810501e600c4017845b095a0b046e090d704b243046da84d920d50b06018850f095a3b7c6df876f020636b404096cb037e5cdc6d98063020a041c01480233126033422d87290f7e02bc3c8913901e600bc663833f0bda09643218db50dbe1ba4180831f0d16065c16282c10ab213722f6c0633126177c1e484d926661a2c2f68f66a6671ba4255853a895b143c3b781031b5a0204b6581bf2e6e36cc0318031020a041c01480233126033422d87290f7e02bc89c80f3005e371c9998dc109b64f141808db504b217b42ef868b07920cfc6df84ad31054cce6d690d709e60f9286bc0630bbe17bc7b3d65b1b69116e22d8dc70836105c6df8dc131064cccc25445bb1263b7c6df840f1b86116c20a8dc088b73d9c229845b2b2e4ee430d868b095614e276fc4a9310502be287876f020636b40df97371b66018c0408107020a5b2c0578edf1b8e435c207840d1b7e370425485b52e99435e28781031b5a06fc04096cb2e6e36cc031876f015e00a401198931dbe371c6e191b91b6d3d9e31e86410bd61ba43454edf8822106cc338dbe8edf))))) (q (q (q (ReplayFast.packedGroup 6 0x1c615f80371b5636ec0e18205019e012468c805f00e202be1218db11b92002c40191410e1a493a005c205006e36ac06780491a32020c0058db5026650f48658dbd0e26466a038c0af006f08140248d191b6e03ac6d7803702d6371201bc1a31b6601c401b8103040a36dc0758daf019e012468c805f048636c46dc82d71b7606e413a88030106626201bc2051b6e03bc6e18037081e1044c3b8dbe83ff150c28641a3a52e01c66db8037040a012468c80711b66090435b81a280e308146db80eb1b5e00dc0388dbf0952371c0dd80ef1b8610446e2854500923464a258103019e017c0ff8399166e0fcc115880283ff08146db80eb1b5e03bc6e1803700e236fc6e284a91b8e040c24980cf0092346402f91271b8208b400a407182061eb41028db701d636bc0778dc3006e124c06780491a32000c207935f2b760e3c6e58dc10b223724bc68db504de1c7c0dd80710505068e08187ad040a36dc01b8493016e012468c8241224216446d893c7094a36fc42b838e8207371401b8205009234646db81a31b66090435b870d01d636bc06780b30162000c0b58103233636c46de9121040e0b8499241a38e1a08146db80eb1b5e03bc6e180370926033c0248d19048637246d88db91b8a05ac8cd8dbd287a36d41d0826f1b7e103c38f82c5034500de6db80033126055401b831f1b7500de10280eb1b5e00dc6df8003312605540a7967f02ae0afc06780b9016e012468c805f037207fc6d982431b62094c2c885971b963724329987104e636f4c35919b1b821c44a2998b084e7161442382fb2149094e10280cf009234641218db101d636bc0dc805f1ab236f46e4943d0a1e36d20ffc00331264a5c0aa4037840a61a4001989302aa053c10280b9009200dc6e58db701d6062c16e82d32b8e169c6e440379b6e012468c8dc50006624c0a7815702aa081406780b9016602c40758daf0316151416e82d330da571c1a8870d03fe00d401b8074840b012468c8db71b9210ec26e8dc3040a36cc13e85ad04e5081626e8dc31b6e10ec036989308160814209840d1b963704140808d019908166db8dc9040a48f46e542059b6e0e2c13d8db504de13746e1989d0092346402f85a1010645343ae9367057e1ca43fb840b087601b40019893040a370404680cd04fe36ec1618dab02aa124c2548dc530be371a102cdb7071609ec6da826f09ba370cc4e80491a32017c2d08083229a1d749b387270ee21ca43c982050582178413f861704a60c6c6dd45a19b7217b46db440b84f636d413780491a3236e426e8dc3313a36dc21d838b00be032c205842f085210c46e38dc11b960b048da81c51b550b062f080830e521e4c160427b84f636da26ec4dd1b6d10ee21d84dda6a2372221dd6ad1b7e0e2c6e480491a32624c6e1989d081e13746e091a922921f2c2f88db5011646ac6d985a10c8a10ec775943d048636c22f8c4dd1b8236fc6e196ad1b92624c2f88db304fa39c49da45f18716012468c826f10be36e42f6d22503451686c49928d2285143ec30875d26cd1376b569893011a46ac6d980491a3236e412182b51b61129e1188dae84f709ec148438b9b9248f46e584dd1b66165c6df84dd1b66372491e8dcb04ee624c03683a50742370c6de850f22860e2c6da8dc70106129a1c5d89300da450c6da80491a3200fc6e1989d1b8a13746d9859108261684046974d019a12a413f9341071601d22d0cdc3082662740248d193126370473f914b067a178429e8545078e36bc3de81fb0e22055c8cd450f885e10a46e38dc1010a129e1d08dbd1b8a012468c85a1094d13762c8989304fa5ab49da44ad842208ea024c0491b91107e0289134809301246db400f881e06dc0b08499083e003cc1c441f82c2107a024c7b51b5e61cc25680491b9512b61d88dc30f6a36bcc49987508b636fca168dc080930ebc6de83b11b861ed46d783a91b7e0124a168dc712fa370222dc42d050261ba20fc1b70932418a1c8c40f23f109ce1c884311b9209ccc4d43918482624c9da42e5b12610bc6db827d276a0906120946285074a1c6e3424181d636bc0778dc3046336e415f82d905aa36ac37c8dba832f0b541924103807a62bc6d780a181d636da039c1c33071008e2b1858c802b06ec9ac401181de4592006c00d24de36da006c00d312636dc14091b8801b02346e08dc9082a0e946df40038062000c6df80151b5a0424085800d0816107420d8415081e372c6e38dc11b8613b41f283dd0bd61a2c3748449285d00360068dc70022028408180151b5a000c6df80731b565b2c079801d004600a4c498db7238a370c0cb8daf036e38ac68c986f01ce10ac89a8dc102ae02143914197802200346e380231b6e00a4b56934e8023040c0cb8db3000636fc0398dab2d9609041188dcb0b2e004426e8dba8483032c08181971b6600346e380031b7e01cc6d580f3014662746e18db708b60a0413d813b1b9636d439e8597315108c608181971b6601cc6d596cb01e60a341438dbb1b6a070c16191b2832f065c13e8db6832f040c0018dbf00e636ac079802f307a16441c787b3219608e415f8ad5240d040e0018dbf00e66212050c0230052624c067989d019a10946e1400d805e00346d980a1051262240068db301420a240398dab038a000c6df849b002a36b408581092d9603cc01792110e7e) (ReplayFast.packedGroup 6 0x32405a865708b9284e0e6932703f1284605880bb03f125f6128956e92a71bfc3398576929f0d6cae4494d85425b4cb03492fa5964442469c0fd2ce1217e06f885780a6026a42ac47708ea4262423c61b10771acc37847f5861e1e1483847bfaa92327a396c03304ae0974143872c8f7b0f5491f47b5898e4ae23c9cf1f1aa2090c7944791805e007411347718c0e510ca32476fac3615e23b0c53103b64462323c4370c8d1d767e88f99048636a23a3c61b0de11cf6bc596c5096e4f6230fd17f0d85187630f861c8da3176497f86d08e770d6c2bb47278d0a08941c1858c8e430dfc24746f98ce64232287c2a105ee049415e43f18d360fc428786fd164e1be49e4471f85420bdc96946f98dfa1be45c3470183c646ba37ec50f07e2466434c86930de22ddc37cc30d0c2f1a34bd9450f87e21a5463586950a1e31cc34b8c7b0d362ccc34c8c370cda185451e82210af25004407879f0ed60ce40b5824c8c2b102c11b85f185420bdc96997d5065517b602c804f030d143e34a869718f61a6461b86930b9a15841cc85bc88170a8417b911287e31a541f8840b18d512961cc93de88171a6c34a8b33054225cc34b8c7b0d3230dc4b78693094a321430c8c8108160bdc51e85ed17fe132c3638843100e143c63993a706b20d6c5e58399089617441d9450f85425cc2205c6950d2e31ec34d8b33054225cc34c8c3712de1a4c205850f17fe17b623392df2f121224091943488170a840a2840b222607c411a85b1030a513408f85ec8a1f1a543498699186e1a6c599869718f6129464286250c460a8451e84cb0a1e5a044b9896f245e496417885a18b7212c2287c2a105da16a481844a58d361a5459982a112e61a5c63d8699186e25bc2fe84a50ad25134a5193ab17fe168428782a1028a102c88981f1046a06142f6c1250069143e34a869b16660a8434c8c370d2e31ec2b493ab0a1e2ffa2d0c69b0d2a2ccc17b850f947a132cb8344a58c8a1a6c34a8b33054225cc34b8c7b0d3230dc4b785fd2df65be42058a3d094a192441788450d8e132c5ff850d856e4b7a252c6950d3230dc34b8c7b073228f44b9896f094a0a2c2d4908129d244d4ac444a58d2a1a4c4b78699186e1a6c599869718f625cc1cc82ed245e12bc34284670b862ffc8c6850e88170a840a282f722264b4c2dc922f09610fc620584a50c420fc42868c650bfa19b4324882d103617941288b868b171024202834707c9143631a86370d361a4c28688d311a257fc28d9255073212c425781d724b211cc84084dd0299143631b86350c42143428d8b8124aa0e64a5084b1028a457cbbc9259053224bc444850f89963fba286c5fd0c6e18d434c894d129e143437683232ef20332286c6930de61484b838699129a253c84080cd0aae07c49518a130d3230c4335868d2e0a0f2c6168bc11bb24eec1f495dc89bb07c42aa4337866e129eade8648894b102c34b8c6318ea1a5c34c8c2f1df22e2a21dc1132575102e34c86970cd61a343158c63185e4954203c30d21350fc65558c6685cb509417284cb099a2f9a1c5d7cb2f990c7e046842b269900de01b8e0885cb50941728c4085f7112420442e5a84a13245f842cd859a291c50f84bb145d0b760ea95d085a7363c1698e2702d234fa169c16302ba34b2166c2cd2bde2852166c4c714210b16340868905dd0b06b3985f4851b031c11d41b19992332c0d842838ab6191c9c9857684f70f0c1f8915684ef6104be780cc84e73a9cb31425381265402120c377091a1a1497842318bfa5052116c72f023108ae95e858a840b11841ad847e83470eb486a8660832f0f542fc410383c63d0c7a685e11e6d038e04c80b701c6437c12c40af88021d1c20340ad8db21a44b2240ab8d0e19fc17640a18bfe157cb444071851a4d4a024c0fd20fd00f6b6d83172ccd00de7ed82611f19003606d925c801718e4320842d0bf1001e1e7929a8007000c0038db304ee36dc6e58dc90ca60a4a003c0071b5e000c05682050162012468c9893001636ecc3f8db71b8608c401e400781420812001cdb700e2000c0038dbf006e36ac10280b9016e012468c989301de03ac3808dc31b5e372c208840d001a057c6e38dc11b660d349028dbb058637242d38653073a42746e2818324aa15144f140718006001c6df80ab006e36ac10280cf0172012468c82bf00e2104c2068dcb1b820d346db80eb1b5e057c6e485a707420e746de8493225e466a038d869040900360038dbf0092346420884131b8e372c2dc82e4800f103c20e841b1b86372c0068dc68007001c6d980030017081405b9893032e36e2003c003006e36ac10280cf0092346402f82431b6e37246d880ef01d6370c6d7815f036e002c401914d0e1a45248cd80711b7a001c0029141045e20ec1d08dbe801700dc6d5820501d636bc0db80491a32057c041808123b6002a038c205019e012403a8d18800700dc6d58205019e012468c805f1b76070c6db80eb1b5e057c0018db3058602ba001cdb7000636ec01ec0491a3244846d8803d040a00dc6d580eb1b5e057c0778dc30386033c02f97551b6a61843888e18800736ec0388db3020602046d680033126066a081c2bf006e36ac0e18205019e012468c805f229a1ce408180371b5608140248d190006624c1668daf228e6192081cdb7040a012468c80eb094d)) (q (ReplayFast.packedGroup 6 0x551464850df8bb64a622a3d0df0a8e4b328cfc067009a5eb2899c0510709144e23784b286570634899919f02e60cac14485132bfe1a14343867f2e8a0bc419355ff831a0cac14297e68a2703940e681f8865703940e681f901ca07340338513019a382c195451387b2144aafed5fd2bfe27b425e89e0abff12fc2658b22abfb277c58284c5162557d62348477025957bec0380028a27144c27a55ed89520ed2835d0cd24e93bd68358ef4a35b352c8d695ba8edf08843b755dd892a125c76a5427880a509c20045e388ca06442f155d5886a5bfaae8c45525c63d9c2a755c98d6a145437952d9ac861a1496c4e599cb20cd23a6c3b1081107960f2874c8f0b06443c2474d89921d32adec1912895492e187924b2ef923b6a2588ed2ef956e634795dcab4b07540cf52bb88c6064436d80ad257615044974785861e1e14a2555a3886e193a888c5d1258144268849110aa9b59d401a85712755513e2e6902e92df153c2ab84fb2a99245621683dc919b1acc28d86f32e1623323f6c7ed0fd61e3c435944e918b24544748949118a25bc187878caa9b077c889552f821e4b7a714cd2f02c638a2a91ce2102ce34960b08d24a9bf0cac13f94dea2eb0cd48ba916caa0f0d6c5d155018d0e1a140a4810ca9a703a489a41758aa205d40e594588f1b0644231878ca90b52143ab478d8f1a5d7a6c7c1911b1d528e25b96a109695286162828924e1299ea218a66a6474c8c8fe548b8102136c20b95eca90b1ce493a515b8832456aa2cd77903e61542a29c1df2db9513eb6196bea8970c3cbaf544386260c3c53e5357a0f64d5aa20ce5511aa3a8a873d28b21ce066aa1ec6870552568aa1acc9d09923092a16cc95193254bc64f53a58b1a008cb9652edb0ae30522d7c6bb08de1494bf6944f0de64e94190832309e210b49478355277217ac0cd92ed005e16bc2b997f30c7943a627d812f21d1509609f9024a827144427352c388de1494a2786b3258550062dd82f0a4831bcc0e98c2e84eb09d41388f9a957f490455f81e314854fc652281e913a94f1634184b4a7770e7c8124861862621829d2c46f0a4a513c35986f329ba4e8e0e9928aa7276144c29537f831a4b429b0c61b2fd92c9634d8695164909ee21b827aa6bf1a6434a8c36824f552464341218242049c01a5281836a4a0289cc0ed227136ce0da8db282e303ec0b8400f81b6003a9acc16130854d4e0db9844a69b036ca2053498d3e548a9a1c5c930154d062e4980487a30f44bf852c1a58244626a5c4151a95137622b84dca66f103c91346fd8a7a1bf25f3c2e317cd4cce02791c088b7023422d527981de49e231fc6ed0c7d4cae2b49796a4af034492b532782ba5c6a985c4952e314c0e36f963694471afc51152ff8d665f4297ac4672f114bae0169348a5a70a84adc47898d221e22333c6d90ccd4b2e1549684a57f1a3495f52c19b4a57d294dc15d2d49288e34a8a22854f0a9caa64097812e522a94bd3f12d4d4a1e06f92a085bb13b416e528181a65fea93ac1bd2ee549c63409458a4df112492ec3730801493e144823ea25f156c25e912ea48307aca6952318db646ba90ec35b098e4bd26e1d1751b8548460f49412a40f1494a2894eb12b148162ad8dbd1eca1cea900c30f1e2d39460898e5085931e0416451ab8a0246aa8fdc68f2aa947e6849975ea3df175cbdf516fa2de4faa8edc52924c944be8978d6ca38b1de413551b587320ed28d9c3bd24060eea8d5c1e9222546a6a3295310671466e0f584c90a91465e11a8218a31f19e41644869a8fa4c0c4344f17853e3c5a8c6c691257521b634f831322fa21b487e5165aec6488c245515383225692242c359090910ee348843aa2970e6435b8467095d451e0898706a2831e7cb145139884e01c2897cf650aed449e2eb8660a2275deca3e50d78ba642ba84ec4692a7a484a843c557075a060a835d06b196e183c65e506b8c02181c6594ef5997633042ff8cbe9b173bd46c55063a50213d2829c093210e09aa820c62b25353fde35a82ed2f560bc27e8c37325e13e661ea97a308ee04b402d805327493e565f984cb14613e4e2fc85f3050e19027b3d7c30cc13d3625a80fb2c7d205e3039485102e1662256c2ef05e20a242564f379e563ab40af8d689df33e6c1808fae9dd706440f1830f22224b04baf4edf8d024c2a75bd28f05dd336e0988cda8bc70f0c3f485e29d4f0644baf4e7f85425a72738c5fd2fd9396688182c89c5733848f74e2783d220da70cc7650f2e0914199822920a537ce2928dcb88de4b326e4c82f1b8f2054aea47ab808a0d7c3d580949b8b1564336937f0be9065e0cb86852e8d370e26692ac9b83541c32c4dbf89824faa6dec4bb04091b9e18986e68e2f39647938df31d523e4c7ca83eb0e2d36ee2078e2a9b7306dc0f64db782ce41026dac167241536ce0b296e09b631a1c15482a72b4519f62ad86a30cf9038e2b1819700464e94104805501c536be2d4973e9b5b1ac428f8dab8c6a1bba6d4d849274605249a14d8fa21e21946acc7870fce580c1834d3fb09a3ada696c01f005e04b2693c2892465346605b9270998f037c04e4c678db62092632c5d72579318e20d8541092a0e24bf084d0985f47ec37940a78f5e1c3c1c480a700e92f9e0eb933682e35d0c0b8918f2f3605325e0c42107b92c9e07b932a95ab) (q (ReplayFast.packedGroup 6 0xb32138c2710936125c81d4271a07a12648234247801e013c18f8247152209c4103804f00ce517411d813d044e02f44b485869523091c18f89a928ba081cb4b800f009e089c547c2f72dc6161a4d4c00f009e09c23b1c47d18c516deb4b82e1ace64f22123c2070b6e08ec0658247018e51743b186b50d760b84a1483b10a7a14e47638ec30a7e3b123b1c2e1040e16dcb4b945d063e0ba6150919c85c3091c10385b70476032c06380bd2ce65a5ca2e9429063e0ec4007804f043608a4033916702de59fc17482e1027a05141138969006a176442793d104061bdc7ad8fef1c9e2a3cb438c28848f081c2db823b0196031c05e96732d2e4daca2e831f0762013c10d822900de019c11385d9282a16044d4916705d20b840a2884f0406155437b82470ec641ec54787bf28592a3e511861e93530c7c2db945d13522a3c0ef954e951f16dc10394291d7646f474b436388fa011c1b149a9840e16dca14831f02de05f475d45b7809e16da427c68b0c4711dc311463fa37e11c4a5c462388ea00d22f7cb59061e2eca1a9c3532da516de2e691c0863f013c89a80b726ca003c138d38d2381003e1d7800e847301040d58d4284071bc429d413b951e2a543c48a90826f06f4b44400f875a003c09b8ee5075a59fc8164137809e470411c828b28da081cb3985b10b6e60b4007804f00ce0da409b808b287a4e7cb37961b04063b2209bc37706d208e4c16813b0746003c09b831f1d92013c058913500520a2ca3682072ce616448b393312cfe051417096df08f213647f08f4b201a3ff406d8271010e01f4044840f00ca46443d791490f7645346a583eb1c2e06fc6ef431f86d208e4145946d040e59cc2d8982d001e013c033939f18fa3b2211cd82d001e013c103806704725a1411d80bd016e44d4113939f027a3b2211cd82d02760e8c00781371fe251742c88207047209b4891840f00ca46f4b3f8ea31dc23b6c04289a9232104ee103804f02760c7cbaa82390196470416dc34705b50c7e1a38207009e5a149b5823b0196089c16dc373282a0f7a09dc347009e019c1038d45011a0a2ca3696752c0e0dcc8e041379dba59fc813400f85760e8c1d68207001e04dc89082392ea6448ca2e828b02ae04ec7b591bd204d04ee2c8813b05b60c7c24c8e6f2fb23d848de901e863f3dc48de903085b7103c39f87b7202a12641c7413b9d0e4194822906709325f6420e9896826f0aec1d183ad009e081c03382bf026e3a1c832905502ba1264bf182270e7e0da41b987b72b7641740468d45287a4384b039449282a51dc11d4137857e0e8c103804f00ce04eca14936b04765a5cb3980bd016e032c89a8157044e0da41b99415273e0f7c079900705b604dc09984990386412216dc73f0f6e405424c95bb201904ee00780670b2208dc09d840f05b61cfc3db905f311a0e3c24c8f7120d2039418f42dbad0a16c415f800f0576013c103806705b6188c9a38157044e18fcbf184990bde3c7231fc5ef1c81188e72a8f7101ea057424c813685b744dc9e1815709324d1c7b8413bad0a16c411b8591057e003c15d83a3009e081c0338f6b20ae39f407291bd02ba089c1b4837305b617bc78d863f037a44dc39f87cf0f6e414420685f901ea415c0ae80670276125c311463f811a10b41ee943d2c3504ee07a905702ba019c2fc90510276188e82c84330c46073c9518fe301aa386a311d0b90c7e386c32297fe8277057409d45ef86d202249cf810b2d190b6e1b9836902ba1ae4097808b1b1250f49cf968d20a20bbc085840d245e3c6c7769059092e04ee26d853f252d003e15d83a3075a013c03381b705b6404415f800f26d61644b4285b10276213c39f87390f6e1d5c2f790571b6e06acb4e45ef8b22022c207905f311a0e3c1a385ef09325a34923906882773a2c73e840f26b21264c4b400f875a0e8c16d9011057e077c09782bb040e013c00793650b225a1409d90d502ae089c0c2836906e644eca2386450c465ad41ef8ddb1d1661f473e4ddb81b606dc07a90cc8277003c9b283ad07460b6c80896850b621ae42c882bf036e077c09782bb009e081c033933306e60a84949954f226a02c4b6f9325021603ccb0385f92d4a449c31f813b0e7e1ce43db875720be415c73e8ddb1b6d04ee0db884f2ed604eab52c0db036e39bc0ac90cd909e43347f1554f85ee06127f1d05f1fc640fc828840d3011417e207905e801f0eb41d1826d04fa003a808c207224208e4136800e85b70eb416d912120210b6e1d683a320aa419424c82bb1d0e5e1439f87b72b7641740ef812f009e019c16d90d520210b6e1038d450552089c0c2858306e60b6c87096070d16505423b954ead3b458470d505f871e464424c905e801f401c808800f20295a16b429332ad131264bfc5685a8920e8c9c6567f82ee0b64ba94f759eea3dac2cb8f3482eb05d425956718aae073c2a75667890e42da26fc55f0bfe137ab1cd2e308aa58e289cc6f30aa244e42a756638d5e1b3ab2dc0c907b9591636a86db176d41de83b8c9d18b612ec6125637a11e44a41764be5897a2f92b0dc06b006a08ec11c8477263d581e2169673279611dcb6f53d98b9a51226c4c42d1b114386baa936b0d724f64870560388ee0432a3ac08b28e9468e04091a2abff125c93a5443881a036c00a91e894cf299ca218a8caa8b) (ReplayFast.packedGroup 6 0x1b40338925290e08bc4c680c3018201ac9ee890f064a08841878f7a90470ed41ac938883fb11ec1f3870303fa204c34885c5065a01a403388230306043c15c82fd112a22dc4ce84c7114922de2e894f72ca122560368067118222e444a85d12c19229683a884d0f3e212c400884303d25654b7e939b291213ec18688a51b4a45ec4ca48a580da01ac4d789a30c3253e2381c4550e05208e2e2832d05fa1a941f3847b00da01ac03480670e06115440981fd0306043c15c8823077259442c48359204a22544ae8fcb097608bc7994895898e2364a4d482388aa07f4409806b00ce175c32b879303d23f2c90e88b68e0701b403383bb0bae59522e2c32d1046171427d8fad0e061afc44a45c58e061714467888b11ca225644a88e30d321b0c42487052f4e211434c868d1dca23a436a86fe912b2394036806708aa0eec1da85d70ba20d6446d93b311b9222e17e832c8ffb0314061806d00d21b7c30386411d951716381832d092617144748823118e4a72381c70300d2019c0c1810f0ffa232c443c06700d221d609481828ffb1ff4409832d09764c543ea884b27d6208a3fec703102601a40338fad09f6060c69d810f11ca04a446584c70ffa5bf4452470390260cb40ef817b0e06233c7d692df09f6232c69d88e5098e436c2a44703865a05ec0ef88130e06208e17e88e48e0701b40338dbf0982210c42587d110025ce446892f71302232a2e2c901119d0cb64cd8ecd0e06208c44e88810d1a17144428699065a4c3c77f8886865b266c7668823113a1c0c44085c5110a1a641ac8377111e4ecc449832d1d0e422c44a432d9d9a208c4cd889d0e0622042e2888511420cb49fc88748b8b499c2e2981906b2260c4494823911638cc09488231c821c0c4958ee111e5208e719882302521c0c76e88cb26ba26dc18788ee90471c0c4118949065a4fe44654ee58d1a153c28a8eff11a13a6636c91709c831c0c4cd8945104704a471947039d9a266c036806900ce1c0c44e88231c8238cc0c4810f03be3a64231846112d6257428884b09d333a6419a4e378ab638da74cc06d00ce1e5c3cd87d10e0a120c1ac83b5086a115432789b29c83266c3818ecd113a222e0fe8ee4904701ac034830d05d62394187890e8e073b3403580691046222c381830d05d64f9443a47039026258444284bd0e064faa4b0d33b0a3613ec94e88a09117208c409847b1c66043c44588f3097a4fac42187d1090123ce0338069031201b44b08e41096223cc7d64e419c82233c479c30f11e5390627d830d03be495428888c52226231a4b0c1df066a1e6442286c322ea5c0c7208fad0a3623a2480c51b1f59222e03380690312077c03582eb27c20c34445917512c1222e25e890090473b344118e9903be3b94034806b05d60c3444592712d224f8444286b5255e228274cc823098e4f8434994ca9047131c77388231d323904a654e99898e01b403484b11c6613ec087937890473b9c263853d1d9a0304059806b00d207ec43a8e991e5641d416188229dcf3b340ef81e910e23b96034806703113b560dd81ec865b030c06082bf062e0cb44db4d8b861e362a766c157018202cc0f9806900ce09ca750c4991f7126de03489b71d9a126480e499b9d42266a4dbc06d00d601a476a499ba14a030c36985db01660a64060806b00d20cb477286d30ba6176c06180c1065a266c062864101660a644db88dd0c0e3fca4dbc6d30bb6030c060832d01660a6418b8fe8933701ac47189b713360c5c98c4ee5a72223a2765cecb2012126480b4ed5a0363b52759c0c5018601b403586ab1d653b86034806b24e201b4977851b27f13b7635a93e09d8f115432f4e8b80da019c26383bb08aa204a744c55b2b2536962e88da49d0f01b403585690c5652fa73eced10d0a4b3273dc2711dad399e09492f69cab11a41b8848e9c9f1a3ca574e418d321a6c4674e3380ce01a40c34e1b8be617e414397709c2f159c10385889bc30c8cbcd4ddfa74e4c24b1a4dcf9b9e38ca2f0c5e11fd9376e04492e09b9f37840d581a51b9d350e3bd96ce994f31c427f8c8e951f161c11349a981fa3b9a2bac4e908565a82124c5432885003e15d800e848f064488a41c39e9638240d38f1480e710741c7400f935251740278207047602dc89a9697048e04bc00786b505d1003e10389a928ba013c11d80b7226a089c2ba8157057e5a5ca1482470492329c6a18499083a003c19d92270f5e1ecc3d290cb06c604e40e18e66801f26a40278207047602dc89a8a8f0762329c6a1841d048e092424c815704da5a5ca14800f22c238147ff8ff500fe03540394d43935251740278207047602dc89a9429151e0ea417b8fea994f092410389a92ce65174027823b016e44d4113857502ae0afcb4b9429048e003c54783b10752402424c8d43194e40026a1d7e30272070c73d4ca786761cdc39f87a50f6e0d8cb8b8e88951f081c4d4945d009e08ec05b9135044e5a5c123812f001e2a3a63ec6bb096a4094344831e849309244d4945d009e081c11d80b72daa44d2124c20713525174027823b016e44d41139697048e04bc0078a8f040e26a4b39936b009e089ca0a9429043608a403785d90bae0924b39901684933bd451186c110921da41244bd5994e311c637915717a92c96347869118252a4634c8b24863f5134b7642cd85ca)))) (q (q (ReplayFast.packedGroup 6 0x1c1e36c90948d9307240f9461786d612222e5c2352c59171607d814e865b5a0c0a742cf86760d7a061c66b0cea1c1a060c461231902ce34493c480d708bca15406988c610ea033ce5b1a56090c72b40279afe3e9a00cc019004e0cb406080b300d2019c03580c3057207cc69940c380d6009c0608067059e030c6c142cf804e030416780c3a4e6030a035c027018202cc0f98019065a01a4033806b0572548c2e2406b81860064035806900ce07ee6b187928187030c971928c8187006401380c1016601ac033881303f607ac2e585c5018640143c945cb8032204c0f580c1004e02cc0fd806900ce356c6998d6f0186090c79142cf803201ac16781631f16090c7d442cf80d601a475282c384863aaa08ed4090d95030e15c832c80db3d2c0d58e08804b4f9ca324019859e0c341618027023a223c19680c3016601b4035806900ce00640128291044e0884bc98f8b1d4a3e147bb86c90ba612646ae888505ea1a2425a42cf8586009c08e888f065a030c059806b00d2019c00c80250522089c11097931eee3e0436485d31126357498b82cf100e3862161c027113a0b0c450916d109a1e7c199802705864fcc45042c3865a009c17f82a1113a01ac03486b505ea0c3416188850d3254e2161c32d004e0bfc035806905421ad417a830d113a34744408961102650849f48ace823b009c16188a1065a0474adf82ff0d6601ac03482a105ea0c3401382c3114256fc43d86171139047601382c311420cb406180c10b9613ec08e889d1d0a0be4192411d823a009c44282c31142204c196806b00d21afc6df82ff109a0a8435a879f05ea0c3419945cb823a009c44288131a7622746df84c110962004b7e88708587047440980270dbe0b0c44e85cb110a25e4260886110f5172e1968027023a1b7c16182ff0d763a4c99d42c3902634ec27d933b12f1047601380c30166047444c8299058622842e5802705862284196811d113201b444e82ff2aba17f430393d911250b0e013832d05864b94440869100d601a4adf82ff05421ad443d82f50db6101a161c027065a047406180b3053201ac034806705862284adf889d05fe0abc15c86b52f260bd42e6830d11261ff6bef83328587009c08e8899018602cc14c82c30b97172c2ec91d511261ff444242c3804e0cb408e8899018602cc14c806b00ce227434a82b90d865e4c42085cd20f6224c3fe82c3183d21d62ff86489047103c1c4470389b20f7230fc4d90329171603480671c4234dc0ae8d288587221427d933a83fb1774bc9411d80da019c2eb9632818b1a5c0624027865a0bdc01340c58bfe3ae2048c6d90dfd009e19685c503fa009c10d8703018a1a3434d82b901224b94036806b1282187c75c89390bfa17342e040918166030c148815700da01ac03480670032521c2eb82411232026c7048e6f00820244049811d0e621c4c03a8d3d198a0b0c6b34703a7ba009a138c2711db11216260916e804f1c0c06180b30532208c061870301660a64242802703fa1714196806b0b9a221c44589390d3633b4983482380d6019cbc945c386b24c3a242c0c30e0602cc14c802703fa17140358067018a1a3435f869b0d86210c44395952f26413449e85dd1d0e2522062c02703fa0cb4034806710ea222a013c7030b8a0cb406280c3018202cc036806b004e00940ef817b03f2229497b89a509164b9424883dd08be1a043428485112a170c1d5854f04ae13ec2fc8d71104623044b5898d121e1a3c8a94823ae060c3c482960111f512162e281df090a0cb4411832d02f622942e2870325be0cb417e88c6890b1a6c24248a583fa171419681df06721e64422977711170bf44a2470383fa1714196888b118a251438181df02f622e42eb85d111491c0e457869b0e06204c0f484848e074e0c38148c59116171406280c3018202cc0348067004e009409488b925be4bdc12089a503060c9412b85d107ba077c0fc84550916153c3408685040617e42fe88a5118225ac4ae8925131a267448789ab0ab6178a452c69b0d865c0c421830f100e23fca3288fa912b174c94c8eb283fb17140fe869b11491216a4e833883fb07f42e2832d090a0bf444a40a3814601d244ac0c1016623140ef81f9112a231e4ae80c3016601b40358069053208bc7558fa509323ea2462c8c1065a030c059806d00d601a40338299045e3ca47558fa51ace07a40f3818302ae0ae47d48f7709324cfc91a448583fa171444589b3133a0cb406180b300d6019c14c848505725e4c2e6898d118a1e5c41683330c920c3418b85fd2b6a26f2462c06b00ce41844788ced04863312242c0c301660a64242888b0d22030403480670306077c0fc83390f2e22544ae88c519ba2092462c1df06721e5c06180b3053201b424c8cfd1049225603680690962146c27d91131379208e17e899c890b1a44946806b00d23ea46828ec505870b0c84d41fd80da019c0fe888b112a12144ce89250ba2112c1dd44858b8a07f444a847b090a131c25e8e8b1026174422a870309ce255c4b784fb119a1444462448580da019c83a8843100e1f4424285d70ba2262c48f844b104512160368067117212141dc48b9818202cc036806900ce231a44ac5c511722252463cde3030522e635288a580d2019c361884d0f3e22940c188b783be0ce2452c2b70659225644581fd0b8a) (q (ReplayFast.packedGroup 6 0x3b3413b535db106497c377436d86da161a90ac32324294d668719355a82a487c9a7c63107b944ee89d93dea67703fc0965333820e0bba998cf1d0a3e36c2992d86f23654c661bb858ea6131ad47b186f105160bd2977c3210c524f22975d7c9180e133450e400b80165052970c2b900310a5606380b505294b4e065839ca52f19fc3438685095a03ec0a780c703ae4a5a966c14923714b1e05b80cb08b94ad617b902112d5154e7078552a55f4eec32e52a3ad5a464a160d36b05814a764b48586a52f159c11d80aaa51b2d9c2608b6aa4931ae431282370b7d48be1d1800f27bd487660584c117e52a66a738a98a3f30dcc921844b303a52dc112840901324554b6051d9a432078c0f48a40a3a3089428751758d0e19fc8ba51b992d615944de49a38b1e0db44d1517585e245d4177519d8ace04828c8c27d2ee9460e2298443019945d670b9696a2e302e406481f8a2df439407f4ecd8d6a0c8c766516796f613144fd503ba0765f045f45147a7324a4c1de5145a28a2fac2628a18a28b132c25e8a28a2871184a99513b801e0ee2811d2f720464c3a89cca3f098e285a897c6db270a460c8d7512d806600841135123aa8a318288ad4390856444e23497a283bb052c0ee5107816a570287ac3230642428a870c2b705e1436e234868aa19b40f424750bb8322559285cc379077a013424650a3888e116406648f791ee219284cd5a9180142563c88478a11747941db508188ea11dc1ef928309e926560108994a07b04ac81e437f86fe122c244836b02410dfe235895d02420dfc24850758ada1a142b58121091541ce34284a10b793e567ca84bd098a2882834d06918861334518506989825812832c3670069417e8e09006a0bb36b47658f1ca0b303f40d050578db6445a828c14918f9411628d8db0a07b048c01a443b88c210ea78ecf6712c23c7228bc5570aa2145c4b0503b898a12f450b50298d0a16fa811c3670241408615496eaa03b08d4b6c501b8c6a033280bc6231299404636a8deaa01b1b5ca7d500981f60bc2803d2cb2d3d40161cc9790a0034cac7ffd08f2f693fae07e812c87ef10dc1fb4fe38996451a7e5c15922593eb68d79453220d144e288851290570f6c2f9431b863641ec8498fad10553f060988fc09f5b13ecbaf8fa5831a50e276bced71b36057c7ae4f8184a213927bdc21504b93dde0f481b1812606c271dc68f1c753b9e9d88ee722313dae2998c2e904f094441347e9832211943f444e5878611940c890f509c93d9e2909830928b13044a247e98fd222a2440c74711021bba7b2cd3f02c634827b1d7810de13ca640288192bbd3c76bdd80cc9e37078caaa4f1792ba122a6f2c1291bc936c66d886ee9dff1ac46b7868a9ddb04a44aa4ee783b6559c1924ee5816e428a770c6f5039a49b276ec6b10c561bda708c1cb02a5383e05c80c903e514b629680cc9c1b384470783eb07d23832707d02107de383a708ce1120520fb48114ecd8a421bca6d5c6b30a5a36aa765c3212e293ae618781eb27ae3c5a759d09122521bda749c32d05e93a2e064863c9d0f1a649834e7f81c20272720c55b1c67024c3b74e1984424ad4a324e0983c646a26f1c2212839006600c93ce9bbf0064a3a4ddb8032376a63ec01918f9213e00c884e8c4700643114db1803244e218fc019063d18fe00c863e9b530064aa64121803204826d2c0192ba135fe00c8f669ae300646d84855803221526b7c0192865358e00c8da89abb0064b45494d8032253213bc01904ed187600c861c9ab700648a24d4580324c926a1c0192e41004600c801080e300640384d3b80326172695c0192d1925a600c89689a3b0064b89493b803224ea67ec0192e01337600c8d44998b00649694c1f80325af24dec0191cfd26de00c967a93670064b0849af803259d2226c019089926ae00c955093470064963499d80324e7a4cdc0192285265600c92ea931b00649a7498b80324d524c1c0192545260600c922e92f300648dc496f803242ea4b5c0192131033600c80cc92c300648404035803200d24aec01920e5255e0f48338929315bcad7494589fa45ba4a0c3390c9e077caea493d8a2a5d14b2984f48f7b186c1ea87bd1da2085c33f8939850a1d1a495c6b51115249630d917b0dde1a0433f86b509e60a6c9ba491f86b644ba2f5c61b0a2a22142f5917b0d021ad49ba829b2e89246616b973c921f0d6c90e866d0cde4e042bb4905aa5a3d8a480c19111d923feb5d865a91f708249ba48f38d061a1c151874721c64dd2477c2592efe0a1437848e9a84e23a404c40df889e139c2ab83cb01be4744a1388e980424302472c5692ded238e18794fa91bb0c3c84d48db832247e246cc779101609942bc824f0ab217d2468c69b260d233ea3282211a86203a41cc29f107122064408285042e22bcbb44881a47e22049ba48cb8786377a463c67f0e8d23162309536918300bcae548b9af3e12dc82048af8d025a842ba9248914b18cc12b48a18d2e4c1a44ec35b1c9d2266029848e912b027c9cc80550045152e0f4854a8bd71454342867f09e217ac44248938d16223e00c91d89117006428a8e0b22722212443c1f12dfd221628a86ee840b1cec7b28204894f129c19c48818ade5ca243dc24f046121c631593ae90c314542a84835849e099a2a5c54b106a193a409c5250965) (ReplayFast.packedGroup 6 0x4c124a0c69b0d86211454496070d1a2e6437f904d0db62ec434d868d0d86211437f86db109a1e7c4248705175a25045c64b99ac0e1a6c36188450d1a1bfc82686db176202449f28a89237624ba544d6070d361b0c426879f15125ba45cc4a898d361b0c426879f12ae1a6c361884d0f3e2a229f2d6070d361b0c426879f27ca5ba45d04a89add22a229f2c69b0d86210c11088f0a6ff2c5c048481388de1acc40952e786ee3af2474d2d5089e504c27381f111d20f2a96ec5cd28d9481e28893e4a377146c8dd8455306546ee359851b185d326ea7594c2919746ecac788ca964304a496e4b1782522692563cc15097a312a54ec29b0de929561be8a4d8446089400c4a37a96e0dcc937844905f65d344d1d1610769254e1d5854e835b5bf49bf81ac916f22dc97145c38b860ebc248492f88aa175c8f6918b22625aecb56986f052243b48d984dd0a2e4d04b0a4879ae9a0ed22e1c48b0316061c23681ef02a90db61b6896b13450246aef8879012227a426284cb163e2c3c93393e130320d645a593b31685024643c95df0d3624bc361884d0f3e02442e18a1b098e290c4a9962914bd254e44b90448b87024443c892f0d361b0c4218807108a1a342e198191499024634d8879125e1b0c4218807108a577c34696470b8629341bb930f012228da2e1c09112a6170c51b492f90f2577c26584cd125e295454e8c0503c65c0c186831724aa308a52ac92f2bbe133443c8b1724ce0d645c0869b0d8621343cf93e1303229549d98ac72a6632aa58bc69b0d8621343cf8abf273648ac64d92072afa2342497d5df098a21e4af48b7e90f3577c35f9607125e2c5cafe940910f2413482289ee962f581c49786d716422c5c983869713ce0ddc9734b21ac0e24bc4f28b172c021a5c4f392e706b256e258bd607125e278434c9600925f581caef86bf099624bcafe8a6b2812078c36b868d209a46bcb118b14925f577cb038b21303213143468a6d03c64b941bb810f261e2c5c4978ae29643577c26684c52c0e2c84b048b810d1a4f84ab886c32b2a210a590c4c514da078ca1c86d70d1a4c1c8d7939f15220c34ada91190bfa58845905609966a2c649f092672c4e2cdaac5c3712b15581e34d9600ac0b175cc0e56018dae4c1a4e5c9cd0982272aaf4c69b0d8621043be829f061e0b2c0b09702abbf5754aef89e90d8e21343cf951314ed577eaea869b0d8221343cf95df06660c3c4ff55df8d361b04426879f2baa0ccc18795131511575636b94b0aba30a4c7f755cb8ac254fa560c1e3158157065208437141556be5dc843718010dbe1b789b6ab531a04379559395320ce2566c22f1e5529565668a552a6632d2ac8d0e529b945be8b7812ca7a31a0c9e851dfa3be02fc2f3452d8a5e14b2ac5c44909121004923854e958307ac560525181a24942390c6890e4141ce35b9072a08b1acc822490f898e243a37cc66b0df107fe20881feaacf10acbd4522981b648a26ddc0d71b754e463419390aacb1734ac853198bae4c62252c5cd0949408e43790228b9715b42e55551889e10221a4c3492ccd553e13f90a086db15941b64b258d1a2c92aa6c6db22a5254e3478952925f1b6c497554580c25aa2928c04524a133163428cc4a39300ec8e4467d8d1e19f2593c169164d00360dd800c83ff06ec0ff5145a28a5e1a914c40f245154de1509698a9b70c34ada4a99a9b6273c0f58aba938729c40f589c2952f2a6426384c1152d2d9e5b384bd099627d25b3c9f3098a2d9aa99c1e32735445688983df01924b5c88a552d971a52c233ac67529614e4634493912e89548e1a5950980b60e12a7cd49b0911539e2b595aea48311a428a92412e89534e426879f10921c14bd086488e430a8c81e8721136d53462ab82cc9fc7145499496fe8ceb1b6c33586750dae2a245b88fe313fd52e6a5893070d321a6cab484cd13c1526e1bc8367207a3c5aa44c68d0dfe4c1c404866d0d321a6c2bb8b1aa90f1224a438490a5cf0e6435b84671e9a4b9aa43c46b207951dea6983b2a8eb582cb07449d870e1272a36c4a52b165642a29c46b12d5477e28d85e723be154aa26c1512e8211b4245544780620f7aa21c46f0a22545a5f2cbe517de132c5165409a812131c26689dea43b510c90e8b08a887131c2608b04a87b2cec2638b10a3bf11148ef85e6a8732c6c26289e496432c8426289ea8bcf49542f39198a3bf115c1cc92550a3646648ef84b0a8671a6434d8b1aa85b1a6434d8b20a857294c18b89e4a8530dc42045123a9a2448a8f9c52f23e5508634d86971681487625e8b189de3487426396089c6b609cc2a4dd187863f1a27cc4770a56066427c4d739c6a37446b98ef0a83b4ae4337869b0d2e55e4a0e8afca133542484c541daa662d029cfc697273d50264f184cb16114fe64ce92f0a7e730542658a52a7d730742658a5aa7d330742638c96a2732cdc2638b0c9c7338e489c53e588de22ec278928f29d612c29f0c6b70732119c7a692dea7bf0c3c5b250298b8253ac81453dd806211c4b1f53d18d1257a29e7cb3f098e2c520ebc1db03ae12c2814c4f10d0240a2312c6250b814f160f49230894b1adc2525147a8aa451a413c29f104d4e7e34c869b1639139614f84e4a72314549c84aab955658f29c8d3a30de54e1633a847e9f030a7c7c0538181f65eba9bcd2ef0d6a))) (q (ReplayFast.packedGroup 6 0x1a34a69c8450dfe534c5c752a9ab923b3428a888706424aa4831487990f2100257ec68d11a21bfc98388090cda1a5cabc857706b62bf2946d39110c2222c15e921d8d024a14ba24d0f8122343c6f98b8b16ef52c45bb930697171b6436d8a832fbe2e2a687d39f1a1e4ae490e967b170d44e63468824832f512c0cb90709a1f1b6c6878b87a51a12f42638b7895071b6c36c8a8312ae2e1a5bbc6970d3644e22a5c6d90db62e3c5af8a8316ee2e1c26084370a955a16b7e8a86a9734e7c361884d0f3e52e436c86db13ee55fc5c348818c361acc9b08880ad071b6ca0e567f8c362202b3ec69b2cf70c3ca9c5495b05e5252b3aca51168e2e8c75c8c48ab0b18642b49584832f093c0c68196acdf078c0f58ac2acd31154b0d53b387164ecc71c5667911e436ab2ac44b28513dc62b182191ee12bbe189831715dd52ee1ad94bb0e75594e3619651a22e210a034d43900d138ae7158338876f016c1db563f94a2304c6248ac92c7b12fc21d563598422dcc9f78b12a8d7024ca354e9b9d3605ac0b08d409d3735540b18e9aac6715a42fa908f0b7d4a7e5f2929eac5b00bcbae55df8386275a717ca51182631c45d188e1159134d6aef89d691ab38bc46a8d349cef059473b4e379a8a0af260bc83d1c6e305ab13c1cb22c9588e22b8556ac3759c40f98556ac2b04acaf954578ab255f21c1d67928ad0dbe1c1836e95bf0c5c1898adeab7309445d14c2398462d8aa54c351218e571a7acd0311eb20584769544193c2277c4f389dd13ca48144f14c2396024fbc5ef4c17ab7232ca2decc2104a22dca2b5cc232952305a1abc56b06ae16f2396c56f0e5a5102a4acb9f061e2cfa320c0b7017219025c2d66917090b2635086e50592219a611cc27292a308ab08c1f10311566e36a959aac1f3024612843717791d260c88748ac1b30943008c28ac1760ac189831715c155ae33f956aa28730845ef914318ad58262fc82870be5581e468921cac03008c66e8e1aabfb1a3c3488a16abe72574a7c55e98ab655f2aefc1e9148d563eac78a94abab0244ab4558f96c62c047758bc8aafb1a3ca70556bacfa17caab4ca5d13ae28bc51d8a0314a21fa45075549aa6a4632a41c6310de928ae52194831455550e1ed9112aa67571c1da55298d6618c4af954cf967a2b0c3c6c78d18d129b65368c12a9871b6436d8b9097131b6436d8b88971f1b6436d8b8ea91332f4ae28cac929f246c263897f129e25daa36c4c7182946068c08c72921b24344a389850976257a2f1caa117fa2dcc5de85e317e1220e26684c7110551061e985f8a87b132c524543ba62e2942a1cca591836132464a5435a86a2982034cad114b2306c0348c78a85b364c7ac815f1da5504e36d8ba48f7f2b646128c83176629840f28c9c824f55243df812709fa317a5e1c4c5099a2f0a08dc0f502355026a67803107c54f966ef92cea40f34cc903511d8d1e44729e7c09304d54e2e6b98d1a9c5f51040b2815f1c5d01b60368e6ea6ff4f2c7c953358ad254fa970c1cf22c54a5e2b09296821b246408648d591aa3522903cddd13ad461e2b3858c9ae7373c1218d72a23b08848294dafaeaa36bca0a4f9d817a4d921abc68106ad3df67dc81631d593dc60118cdd243d3ba6a1d8dc89bf71a448294287850e095a6e4c5f50bee02344474dbf845e35ca6bacf711b4e057c7744d479f52351c7c54d2380b64cea64dcc9b0486348c1308d7499373df46fd82611f392ec635e8d5c97333de46fb82611f3517867e985e11fe52d5e018802102592cb6348933495ef032c1014003807600e40014aed884a1542555c223044a4b8253bd73d2eb61bca536cac917462d1c3c68c70928b0a0431e46479b92191a289c6bb028a144a4a0c45525c659c4939492f8892139c96a85d11afd0f2e96a844f0796243eb38911c911b312c2628a52910b3b3435a8515110a418c21683df127a00c40cd48878d6a22123c4cecd1b5a3b2c4d9888701990f2e22783cb09cd1d4635a86f28e97223452440918f12250404884e116ae45b4426879f22fa2bb20d6d1870d8d02464a08789167202440d68b170e9506b64a0878914ee2ce40488751035a1d2e58784c7125e52c20d6c12925d22c7c0f484c1128a36fc5968843109611a43a58801035a043c97247518f12250457f8a77167202443468b43121e2c3c09492f72ad62cb436e87512e12550a497c6db15d923a6ab893068f1323a4536892f0f121b5c3469595260e20b45558af72ae255942fe8ef295ef2eb48cc4a918a224a242378c9a91d302445368789125e250434691bb11d2565490388430dae1a34361904d2ae21bf45818a7d2a820f0c1ac83f4925f29b436b868d125e4c1c3498a911556426c9c58ef2925f0244536892f0f1111468b4809908a2155a3c4ca6d12821e2446694e3209a2d223c4caf70dae2504a718b1b0f122c2a57bc091025212441ac980f0dae5222536ca6d12821b5c0488af716425754a5b88a122712bde4a086d717322bdca584b99a6fe29b653686d7173257544a0868d107a1c1490e9307209a1a5c9e7913926865594a1e8bad8bfa19225ccca6d12821b5c048812925d209045cc4a6d92821b5ca588a6d15ef538c5d64a6d8dae4c1c048980f0d3219b44a08b1b15ee38cc5364badaa522c2a5ccc68d0dfe211436186992ad250b457b8a89886e) (q (ReplayFast.packedGroup 6 0x4d3abc3cc0906b62f427a9c3c31ea5515e15e868b0436515abc0d2552d9a074c99147f58c5620aa3c4cac92b72323c5d187f5168d0d3e70588870f1218ac44242e78ad218ac17394bf069e11e2777ca5d1dde2b5abafd7032e3355540ef93829dd75c0cb6144e1975e138452e8ad71dd631faac7d58f141d5c56bb0909aae0f5c6450756f98d6256d469385beadd310d42fe8dd8ad3b11a472a886f2a9640f2aded70313da5be434796c2aa932afc2ff91d88feb07a43fa49f78db21b6c4fb553593661012a25cb732dd22c4a9f7cb73162616f48b5478ba7de1e2cbaf5315a986552290ac6b524294aee5ab8d2d2d3948b6592970316e62c4c2de922ca41f530c5928ba31946304c5a393ef195254d4352829f241d261ea6186ff0dba261c42c4a6d98e2312453684fd191d316e4618947122625b495d8984986b530c41e86dd10161e3c8a24bf192be251c48680c096b3505c2c64197964a20f44058b590dba1e3c0cb931715a22d3c64a830f2789065e5a38197126d2d665d493171745261e3e987eb0f1e2d644c38aa1155a4c545614987930e2fc495d819128962cf25f8cc35262a31a24c3cbf117fa261c6044b5996e62e0c98a8b9c8cfb530c65b8c5b176630946568b592652118433e532995b22ecc2f78b591d4e320a8a2d76b228a4c5c5644a6daec229b28a2d76b262e2e8c5a395bd18e10776066852d06460772470cb2529865c848619329262e2ea45688c1b18f2451447055e5964a530c71780692bca1bfa717ca512e0e38ba2a9c3e52182154a4dbc9a506e2114417d43818d0e26dc1c0858cadef2b5c5d78c7f1842238452e4939ae0224e4b604e51a332495428d8629064a0734a8d4a61859a5bdc530966f1ca25c6ab61d5552136214cb61877d2e295dfe481857111495deeb8196e2aef3222c28a88610d0251640e484f2ac9359248d941efaf7a07ba60bc68f182d479e34791e6a927524c6584efdae06214c8a1909318463bf4b1a4f8197522b446288c79169e3e045ed56c18c365b043a34a87972a07a4543577397522e0c5b18ba3173a48145b94dbd98a2306c5ed8dbd19295dae5d48ad118f256f45a748dba9862e8c5648b4718e25d8446d8852aec32e8c1878b46aebf32a46568ca32b7255ba333cbd719522e8c5648c712b7206441e18666926f32a45d18937168d56e6adc8ca8a7df4fbc5a3575397ae32a45d18ac9168e31c47c08c48a7df32a49f78ba28bc7306c2af85e2947745c451d574798a2306c25d8c948e932f5c5d18ac9168e323c63880930e915ce62fc85f30c664362889d115277e444a7bbc1f71eed1dfe0fb9703021e5c443bf8f76ae6f1ad417797af0de55cc64d688c31226249c6ff896c8eff1dfcb3a4a7f94d20c3c53f4f6b816a02e47b5522da45a214a9a7cdc9269e17e2b90cc4914a238bc25f8c1287ef33948628bd7191e32b41fb8ac894b312441d595f30162586a44eca0f14b2227450f5591adc61a3cb8554d783ee2b2454c8e42a87711ccac85329a87629628c4cbbd01262a8214bc0b1017a0a5c0814a6196262fc45b98eb9181119f614f878f0cf9291e2bd91890ab632ca51dd0b1265128be5308a0f14b228bc51d8a4714ba119427e84dea10359bc5568ac3156e130ca6b41b1ab1e07dcb8d966f036124f62f588610a2a383c840893d09e2511ea239282ae3729ec5568a8b1d722b0ab8ccbd116c62c0475c8bc4ae2b078cb8a4e8b82a61bd40638e8a9eef283c4eb8f77148d1dfe3479555222e078c3bf971594f62ab49008a8aae2732f45f08b5918b62b646418f8117655c2e54c878499cb07dc3478a9919c95c263409744ae0f304c2648c8eae071b6c36b8bae9c5759bc715515fa49a457ab80d09122521bc2b7ccac903c61e166388ac917461e145a356f7948e275cb6194fa93db280c4f6937714b9040e05e80bf1186227c4d6863d020547f62f392550a3603248fe56ed973a0c3c59e56e3adc6426a66dc1f70d1e312454c8a5119b62d1ab75c25721c6031c06586332dd55b8eb719554add7080c37b56e3acde5b0ab3ad675191d4d6e010867f2d7a5b849ad85f52cb61bd2b70c021003e18cc318825707ba17e2b6ec2850bea17dc2b783dcadb711cc251915fa2be1bcab65c19f03a607543794a9d953a13cab2dd0e3050a0c94019965aad87280c18789ec915b2b642f788ac87af0f5c31885f2ad8348cc37750f18d0a5bcc4b44a8194d643c4540556d86de55b2a0bc34b282d386e34486831c360d1c9c883dd2eda032461756bd8dd25ca42f9548387ba5db4a4156a99256037ab52c45524d55a762b994a4ad335fd4055482b9b92022c447882b006925de30d89772cfe197c33f96b326e9110e30d844f08865a249ba867f0e8e52443775689a1b2438c063956b8a6645ea4bbd67f178255aa47acb8d2185224634688f50dfe20242bb8891099a25da44dc95b098a226aaa1d5432079145e416887483df03340f7851697cb0a8408f9689057920c635f8f9516ce2f948a296590c0e20c26b1c6b511160b34292846f123a358ab46cecd0a365162abcc6b5071655e4a87568b8d6a222c2d782ccad1304f4810800f030d22964478035277e17cc45285f886d70dac9df80aeaccf21bcb3348f991f22e24a58567b8cda55f2a69d4d30d8d16662ad8598ac5b10cc7c95609ac5a5822ae4c6c72af3) (ReplayFast.packedGroup 6 0x37c1f2813b0886231c048833112032c94314d20f0abe13942ae822127fe38cc5b1433187ca04ec22188c701225cc424586810d0a124449c8db126624b8ca4d862903be1bc41868d270432086c1988797100e1e1c8a248c79206186c480844f0cbe5ab49c18f1d2476231cb5b49018c3659fc33f84552da2197cbde8290888704ecbf984428f1f2a2c53d937715ad191e59e8901192913963c78bae8887191c09d8443012253cc12082b52b4e08f46b98a071bf21a443c7980304a231a459e8c4109ca2f4254ac0911bf21e3cb6782510ee61f948498c2320e22cc459e906f16451e3e72a8b548887110c6324647946e191a351ce55175d191e09d878f0c8e5cc4709455fa9862adc54a8aad15162b4453d8ad72c260f0c351855e9cab31fc4808cb29bf32ea45788b9116c62ebc11783c301263e9c73f8df89c2711542eb8661231656348989324971f175c6d2478f8122186c2b18647089e5b4432f90ed25a9191e30d92cf282a158cb2d917b2eda507a09dc647171e04ec3968709134a2c94536873b844230d2384d4c30e921a3c36e95550e121e3c0f4976b15165df453d413b971e191c2ee83e51bea04ec59294c32e3104ee1f28b8f0c8e17746fa8b2511b6530c1499555107a1b740ef880b0f3e1e3ca25976b228e156c7b3873b033e070c09d4df589161a042488f67185e459428f908702fe47dc8d94b8fa73e2e3c5c59306971f4e7c6fa8b8f260d37d6361884d0f3e21243828b89867259343274b69a73e2d7e361930710861b6433986db1712201c5b4873b16bd346e68d8d7395422a2c53d86911b01346ea618a070d22261c41e955503564712686d39f14c1322e1bb972e987b2a8425d8aac94c31b0c426879f15064c1a323c2b50c8d28ee11780931be9281e5fe8b13183624045b9482b95421a44844464787ca20ac3238a0706e6163433f85651ed628eca6a809922c200740c181553102031c7b14a079056191c0488b8d2e264b9c9f786910dba55543c7976b115a17fc77948ada94e3262323c2932fde008c95e83ab075e36bc972837306d222549aa8a07298629840788183251e1ba454e92cf0bfa18cc3189259115a3bcc34886650c8e2ef254ed65b29052986a6181df22e23b948588ee10bfa5554348866518122ef461286479626191c60d4a0785264e7c361884d0f3e0ce40ef8183251e351c9c58a9693db0a4c6a3482b946e20ac04892e527de1a445c695550dba214c0ef878f0fca308cbde8f670aa202740cf84fb138627b40bb81551a3600bc11e8d7293db155c84381830762163a4e1cab715ae455c556482b80464af41d597bd146e0da42a7967126aa5ca49f243e5940e0f9417f82bd043627b454e81f710561e440a889c3012259d4b818cdb187a39545304c3d81224bdc1668efc9387517430d87bd2a1630aca9e82cd138530ae3c88ee890570af454e81f704460894b6382cd1a1a5a4c30d892510565d6c16e9602953b145454e8791127a113ca8d8fe316f34a0cb844a9dafe624f24f6c2ff057a281c1f289ed0bba5de46728a9d01225dea54ec791153a0f54bae86852e712a7697b8b7893db0bfc15e8a0707ca2a740fb96c7059a2de45e180911d163b3c4f68e7302b23d525e1c3d526192de6166945d2a16270e0fb8e131f7239cc7aa81ab138608bc90c4a9d940e5de41f24a43953a5052519c4590765281e044801b010e02c405d818f03e644d417f93fb1bae21ca413d6cf1515178e2f18c208abf157c41349f981262f6a454ca431c8e201440c8b7913f2281c4548a3296f32f0c2628b79115230aa521cc3d098a290a3f4cc41173a31a464c8ac30fd22f42630cbcd1872322c6308b9523962aea745d73d2eb63a2a050cc9501422e728e5c19108ca420a396d4c3188231a42328b3d192a2e7464786a5053e4e1a374cb3d192a36fc56143e585fe0af437481f707ca0b3439688fb1a1b0244b818d0d14c123ee30d84430f2244b447d844b14ab197c8aa934b081201746e444438c36088c2b1941508860f5cb44472d85260b3417f8fee8cef47943a64627a6aa5ca4a3d86770de90f9617f935b0e5a5b0cb638791034257548e58a550c4e0f92aeac09103ee542caea8dd72e355b1e111822506ee0062b61d35b0c3623ec52ad6550896455432f48fbacfe25dc33f88fa8e5b4d6c0fb82ff14aa1cb40489703145e59bc67196e2a6b75b1c8964a55843629542ee8ce5297230d2396c2ff0e5a422e2ee979c8e5b088c112930d26aa0064a3d94828dd30bfc15e86e9225a5b1c77586e905fe0af4896803102a2159401080330e5a0f5c452930d27965d3492192f126b6422c1d89788a6b70a4c17f94c326b333ccb61508b8d260bfc16989f7260d1ba6374908b1dd702449f786911dd5422e374809125ca56f2374c2ff057a1ba42b18571044e013c02e80551c6e55444bb4e378bba47d2374ce3705fe0af4374908b044e1e4402e805508f21a2c17d935aa1170bfc15e8e370dd2422a221c97708864dd4b6890d8a1174c34ba6908b26b25e261da9665acca586a9acc4491781422e1b9935929051ba600f802f0412088c23c934f26ea17e42fa868b0bba5d34374978905f6112484557898a6a153a71bc2ff057a5e24342867f0ac615c424787911c6d5e2617f82bd2f124b94113978d80ba1242bc4c2ff057a007c0178209136e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x422c5ab810f2e2225dc2704a078bba3fc24fcc13b025626dc41b813b021e5c4447684e12cfe240c30d84f90d0219fcb0a85f5091200cc54e48ed8abe231e2ee88372f39157e51b813b11da04a441b88c7030213967058861251a4a1442a974483030244b819731127a1a442af84e50302384cb894181830220f249eca071541231e41b813b118e0aec94648ed827623b415d92d9120a3baa49bc053081124161b9802291db20dc09d810f2e2223b4480893d09c30244ac794f309c224dca3196b9120a09444becdf9151524166fe89051fb924de7f68e01120b0f0c227490185260244b81935891f70aec01148edaef2231e09d82bb0ac6008c95e83490d160da41d596bd0a9d20de15b813a90570884a3a481f9e4e3aa40af8d648a5739cc295476997522a2c7208b628c4f323c0f48ac887cb08841f28a46889f2adc0498bc887cb5194a2241efa2ba588c89a41979206186c27c888f0bea5d34b2d917b08aa5db41da4183ae263e042ff8649105a20bc40d881512fa575c57841818e0a060432482510bfe2ea20c0c779103e099cab789f882770f9409d82bd030607bc2278b25032e0604048896e8bd70244482452b964a0244767893683031e4430d88fb124a30ac295804f02aa060477291f721da197a0cbcb25043617742f58d0f186a34440cb45eb8bba5174a858443273e152e6889306889f422c4d28e670e9109869cf854b260d07be0f797f302760af40c181ef089e3ba4a2e821b07ca17ac15e8ee9044a088c2eb876904c2189c8f781851422394c4764769811a54340188f6a8c4f44c4b5d90631bde06122f5c09129e62a546b9444f848207be0c1813b057a086c1f281ef1642113c68d8bc30526170e6b9854999e62f12227c091178634320f7c13b03060af4a2e83e52a1607bc73383d70887110c6b98293106d110e1498a3b1ae50f5e9cf8293066333d498341ef82760af40c1821b25ca07bc0488d1a83df060c09d82bd25ca542c149930d0c4e00c49df81a10d2629840f7418382760af41f281830f22422c198844f07ae3f8c5bc96fe87af231c06f433182760af40c1908b225a1e4419885150bd65434962975c86630f9409d81832116231c04897311b4a170c4804183830628dc1eb833101225cc45c743d79c162e3a198c903171d060e09d82bd07ca28dc0c192e50662382c28a885509e213cc98e81850a9e4a0c01894f086630244a8582931ece067c0f7cf0d1cca38040d48d7283075fbc986818303de28dc97294c3261a5fbc2b1821b0c4e5ef41eb8f67019a18cca0a824f105642243488a0683df28dc9cf930d0436189c0188f6702aa061c03786c310921da412641838a2a21541ec8a430c6607ba09dc3e502760cc422181830a921ef40488e6714ff2c944b7c937120b1e3c374c90503d2600c8d48ba88a93060c1f2813b0662399c5928549012248b449b82211dfa1e3c5928091126e1ba4482cb9d1d163262374c1e9097646a4628454987ca04ec19884430306399c481861b09f225bc1ec83db1e463cec15a892509f614ac16e8549120a3d5454b8c3d0dd124160bb807900ee580c0668dc904aa00d22a4c61b1e7637746b9861b273e1b044218a8521ba10d432f8549049e4dd433f874704fe5b022a4c6c1109620042a48a810d8221343cf833314fe2414543916b14e52a1655d905715093d569c584ed12493cee73f94550cbd3c8e11e975504264dd24b7c61b14263b94876917b23ee197a27cc61b247e17cc33f89388307110cbf9818284c34a3c27b84f50a565d8a0c1c4431eaa3ba43c784431dd2060ca868565068e507a0c1c3e502760cc422192f71dd2098448682b50bae569ca7f858f0d0a5cb44ce84f1263a13e46f7818300f20eb44b74defa3ee35fa130c3e502760cc42218f551dd20ad413048ed844a088cb018f6a84c3569c11e825d1f4e4a4c0bf8ddd031a23b40f48f3b1e4609846f74fa79a8e44c4a408e7f2c8237727b5c96927f123b659e8c9511da2e727aac0911dd3186c2b194151b7a175cc144dbda1b2569c12b444387ca04ec1988443126736f42ee829312664bdc5928d072e2a08840cb4dbd9266399c59297730db61bfcb8a88090fa651946de49338bba4e7c36188430d1a0a4c499444387ca04ec19884430122399c770d3ef0d2235cc5e2c0912e0655540f496ed2135110e09d844301c70dcc071444387ca04ec19888951cce110c6b98293178a517441b8a3b947630942f78bb3193a1a449e24a3b947607a490883392c1e10dc3cb869118ce2d8a5e2c293257a3b846d78837a0ee28ec0f488372c1e10dc25d8bc494772cf464a8a3b17a13b8695e8daf14d9110ec1283e502760cc49cf8e67052636bc361884508860ad4536c023075e351a221c68d170e1b6c37f43318662115428a854e86631454198948f0bba4bdc28a888b10c23d9c340817f20c65d14ba69283238e0ee2198c515066228dc28a888b10c23d9c2a7868120c61114a23974486630ad495e8953004504ee09d844306621d247398091134a29b4767c091044235ccae284e49d1732544678c8e9ce7186c225865f2d5a44c4299917b04fe49b272ac61b280e1964b56913101de4894ab54749964602445c687490d1e1fa436e878f16631e7c4ab4b238c3659fc33f93750be6596c8bd842b2e5214cc01980c704ad0cc609d83e5118e) (ReplayFast.packedGroup 6 0xa4c770878f301e0bfc2a447098f121e2c09d87091be622b44478d72915b1e243c5813b0e1237cca61980f05665642384c7890f1604ec3848d732586223e0c1893d298620de0f486912aa91c263c4878b02764b0c159870903051e2e09d92c30f122e2c09d878b05662dda3c5d3070cda191ca1042b388ce158cbf7956d29ba008c15992de8f13233409d47698ed232a23bfca8b173a2e8c3b6c1e923f51da60cb91428b8323745aa443b98262b24624843b14a113867f782ad1a8d04ee09d86b109c24ec488c862112725fdc0ed8d272d8a3474192827f0ed23b9c2e895150cba16fc2e094eb074e1a14bc987912eb91da688c93b103b60c9413f873b8c4214862e8952689c31384290873b1dc21484270813b0e761ac42b4862b1ffe40042e385cd072a0e8459287691da21db45d98ad90bde4f1464e476d85261db436d8cf916e6541c5b1476d964a20f4b8a93051016583c9c4835b16c6237458047698ad21ac4aed96eb04aa5dc401784788e770a4c39d87498db62e1c682473bac0e52c2396d4b1257e1e7c541452189c204ec358888b0a420a4c04893ef0d221c84a6d85fd01221ac4b8096cb0d465c0c7794721ae06426a351cbb315b232f4641825103223c1a270c4e1027644649d881db064a032c13f86a30a66399c17f85d11fe11a8e09d84e12762446469397f70c421ac435190750dd717442df46a389c204ec9d8911903b60c9405b96688abb1574323c2212af9138637586470d461c8473384e086df21bc2b0836f21b51c8637586470d465c0c27081290e421e24347885321264ca44d287e91512308a390d81309c30a4cb8182ff09c11bae09d86b10c8e36b435186eb0e4204a47b39165091612446178685210e07c439695b52df2349c1d085c68e5b17f431b80cd136a26b4b10898e8e434904ade46eb8276158437593af0b9a5be2375c13b0d6249046d686470d4618dc3758b2102523d9c2489165210e07c4b9880cc8dd7191c17f89008d47191c048467d88564102323c13b0d62191c49c96c48c8f04ec31586b10ad23ffc2e3900105260e841d4930f2bb65bac104849102520bfc6bb452190e2148431595b5064a0a14bdc45c3983630942ff85e289f32dc45d08b61174e247c5bf43d797062ebc5d18b9d16e62d8c23084bb2b850abe6108bdf1932065c65e88ad165906064e584cd030109864b08556843f53bc60940ada9862a2c5c88b8317462e745b984fd09764c54a2d81a50159060e5ce8c690c8e2b0a0c0c4c5154904ee09d81810306087c13080910d120abc1e896f30e423b82157c0910f121a3c39d4261843e060c09d939101be087c0c0809103061e2c347975e843f04ec0c088f30556422a0c1c18102761a0c10f82610122060c1eb91db14fe024415286892eba51e41578129111d0f5e0c1821f03021d220c1c21f04c20244b8181810f12060c3478c1710a60d648498c2306b658d49798e670efd098610f8181027623cc14985dd04c23fc4157893305fd098610f813b11e6060413087090e59087e0c0813b2722087c04897530c520f2e11093ff0ed10ac6b888036843f087c0c0813b11e6422a10fc181027623cc2ee829305464e4434196eb0bbe0a940d086892e3a0abc15682ff1bea2c945b494c30cfa236c84d95551de63e349828fab1fb63c5406d8413043e018c3b641818276060415886872919060609d82b1030204ec1e583d701223b821ebc0910d0e16341b7886f2e61060e04881830c510f2e15282a30d0e1a0c344802306f658020c0c181056204ea0c0c13b07ae4e441e5818087af1a1c70d802287970a8c34483cb01225cc4a7c43cbafde0dbc01141b1a9ca30120cbcc57193212ec61040c38db61b5c0618b708277065c41b813b021e06c41e583d7164a170c27c86a30f7a25ba351c3cb07ae04ec0878837032e06c42e184f9164a25bc30d8b25111e049408f8c2b1b92093c49c89250dd61a8cbb08d0921351a8e1108ce9211117ae6048aa130062dca27cc0910f7a024427c974d1e46186c2f59099170e1b6c57e45eba83a5a0c6898cf11a16165c0618b6e8b87231c1ebc3cb0362065c41b813b07ae3ba4bf98091021e223c092811f2e062fc44b494ff0887088c7b543d787ae110c0718ee088870f5cb8882930886170c295c23d1b5e385a1e5c1b1032e20dc09d81292e820f2c29586a319b659d444787bd0bd5223e0fb810f2e225c1c7bb971b2cde024c6f446a3827620dc0cb81b1079614ac094939f0d86210c42688070f3e0ce454c946523b114ae437812b024625a44a843cb8526281c149812907960244b8184e199e65b8a1e5c86f2a86088c1bb80228363065c1e584e1036214ac3a441b187965fcc0d8462981222d543518ad68abf158c7e841b1832e0f2c09d8b2303620244b988125023e25a415d94fe89c30f2c0cb8837027604a40d882bb089659548f2925b0cbe5cfc6bb41b1821e5c44591809103623dda1e5c3cb032e04ec08784e1130e1a4449e44e1832e34321e5c197106e04ec094974103ee0f2c2ee8ce51eb227dca5c96e2879704ec41b8377025223ec48041978276065c430921d1115065e09d83cb023e04a4092855f11da1154971854f22ba147c0cb937301be3c7444796d0832f2c940cb80910c510f2e2af8837211613841e584550c36250432f44e1906e157c4fc813b1a5a)) (q (ReplayFast.packedGroup 6 0x405244ec13b0d6a227248fc05102760a8435a868b1256122c48f820b126744b4113983f0ae6013c4bb8e36923f04ec766892b00a20a8435a868b0e2e4b6ca2c88bb12024bbcb3f88c721ca053c76397751b0924062ee8293006d154e224840105f6154c4c196fe91f72e3459294b129c25c8244ec9771139238635a8b8d164a5724b9096f721865ec244ecb252b92530cb9088e1113a20943c787972a2523ce05a904291df04ec96d82d5279123b6963927a91935b7cb39405182760a8435a868b263e159c2db813b05421ad43458565263e01442c08583044a1ac68fa85e3a26a02e407488c880a3178c245871700a2163c2eb88e680a3122c2f1871711ce1ac402883ad226a039c89346b182761c5c150931f0d6a1a2c2f1848b0afe239c09d92ef2f2644c4b5d96ad0d61239e16682931a8e23768f28fd88bc704ec15086b50d16159c98f848b0bc6236eb3988cbad2e1bc22f1c13b0d6a0a842b285e30b02160c11291f5226a02e422b88c9ab8e0eca2f1c13b1d9a51642f192ef0bae47b4463d6bb24e625e42ab48bb998e51542ab45e382764b6c14985e30b1e5e4c447c05121525d622f1c5651256158c76694592182497c5c6857f2f1249bc21a83b113da4a7caec830d260a4f2434686910bfa178a13dc27b1951043637896cb02191c5e38b884782761ad4b804717a11e04ec35a82a110721a1438b820921b2438c0638e928e2f04ec41c888f0e2e11a4b458847052621c4456c5dd202921c643884e92081211e97787bd124a186c2ba82168e2f04ec41c86b52dd600bc0198479092222b438b8e550c365464b3f4717a11e04ec15088390d0a1ad4b758033005e11e424888ad2656095400f96cb01160afc4d29147115e085c45d81f719ca211c0fe913501d202d419682f50e2e0c3441588c5a986426a45dc6b51d9a36c41968d84915b04ec35a88ad0c560e8447248ad82761ad42ee89a52cfd223e09d88390d0a423c2c4888f08d23ba4b45829314d9223e342813b0d6a0a84b75802f25ca2d62423cce50526027c39694c32bbe59bc721908090731ad4bb497710c664f2241bc4a107691e3e1108ac88f1350346be4785964a1e143c441fd852607f23c6cb2521351e263c48c8e8f1757140cb478995924034654478591e21e5c199477f8c4e508c62447098ca203c449d465f8c36428c32f46b18bae428c8d9467d97ae31c41e18ca88ccb1d9c83646318ad218ac99585ab297d18a613295f9066517ee348960f19fd17be08f8125006909ee6248c71191e13f413d45e59e52391a13dcbd7189232b4638827b191d170603c80cc8b7b082c7404017867e005c6a544df8c6618c406644639812323c64c8c412f0e2312227ca5d17be30846548c7f308e378a1f2c81b104a1a443328c210b7a17921c0cc8317922ff41c08c6886072ff46128c1b177a137c61042a38d6218ac43886f10cfa5242142c3d716c62dcc5c88ba3175e1acc1ad88ca8307157464c413b82761acc0c185250de630bc0e988ba83070a8c14281832686170404893b109f604ec8dd9119301e2c941868b8d245a0c0ca7d8b3d0f1a2e720c1c2a302760a148dd85c101222e340c1980f127a1a443148837156e2a2c5688a7b08c620e21f0d0c307c90c0e048878e850b04ec961813b05460f84b1287891a3a17bc88c93b10a5e0c9414296c501222e34592830d09f61acc3c2922d0606533a1f0c5ef054604ec35985c1012224f41f08e5103ee060c227830381220bfcb65893906061e3a227c2ff14062a2c3bf81e9022608f46968e4a87c317040488b8d05fe0a8c09d86b32d964bfc1f0844f03ee060c38489390bf5113e2e0813b05464bfc1f0809105fe1acc8cc92550a364c8cb9f80b50f160244b658939013a18a41288fdd1e1237f47ef84db089d1e2e5b18ba915e22e445d7822f07863ed22e0c2a302761accb6088470c36170413f844b0cbd17be151813b17021e2496185ee8f13006c05880bb017a063c4818a11226a024417f83251226239c6c5889e8bdf0a8c09d86b32d962e042f793b122323474297830d05fe0c9414296c5171a0244b85868f0f0a17eca718c988f0b2a2ca7d8b9c8bdf04ec91585ee860707dc0f48ef71e72338c0c883010606232463f477f97522bc454581e9159917be09d8b8108ce1accb8e82a30b8250242f74215842a23ba384cb6315162e445d781e91ea517be0488183171a0bfcb6589390bde17ee3c781f703d23bdc79c8ce3060253ea2f7c09112f91706359967e8a932f445de84c9141d0e6e6108bdf07031a4454442a3827615241c082a307360244b8185ef15b232b434794fb119a32721c0c3810bf60a8c09d854907365c0c3c4877f24562c942e088dd0aba2d1a1c0c2a30bf604ec2a4839b2e060e043bf8709164a1bfc2e0880911ba2c045a397e916251c2609d85490bf60a8c1c0839b25861c2434786270f091c26b81877f08ce1bfc2e088db10124e9c1ac972f27c10e068cc8b812f0217f43158b25171a3bca151c5fb0702152409d87091dc21584a9f82a325b91c2609d925517020c34b81909b0d224fba1c0c5490ac204ec359862b1ffe505496783810b8d17ee2a4813b01220e6e2b4862b1ffe53621c0c70907020a148f9832487030e6c31585fb0ad21acc76e84a129ba357411283808e130e6c315972a8a9304ec38491fd0122) (q (ReplayFast.packedGroup 6 0x84393809f08d211b40d0846b0276046c0fb8717021a5ed434286b505264b9c4b580b101765cc489a832d07ee06042e681c287ef37746998872823704ec38b8021021a5ed434286b512563b349a08b8d065a0a4c972944f0436046c2e683f7271a48bc23182b505a5118e50f89d71bf6283a1fbd64716ce09447ed411baa16086c38b810d2f6a04ec149892b171a1ad4b65811b2dee39b46818e071e261b740d4877b104d046e38b810d2f6a04ec495952c821b04ec086888f02360084342871712764dd416683f72e06118c59288250bd61e5c3fd8333061a1d4427d96fd2336275a1fbd4b10db61b5c27c411b8276008434286b505420fdc97788af023522a65c6947511521334ae28a2a82370084342871707ee4dd4234846d0342223c08681f709224e6408d85e32ad2199c3f482210986373c55645e39056373c0c0411b89224e6444780210d0a1c5c1fb937508d211b40d0810d03ee377408d8f972a5a1e3a08dc46902760a8424893990d0a4dd408d82fb06f208644ae43f7804211a4235888f0276043435a82a105261774480821b202a178c1ac83f68bc747d402785e287ef2504a6183f6928351d45c590c49203223c2ee82930e2e12449cc8036911f043409d80210d0a1ad4150888f21b60b34480894110aa245ca58981692832404010868529fd240608680210d0a04ec15086b5111e436c166890110aa605cbf78674920304ec14980210d0a0a8435a888f21b6043438b92db0b1216341d7893d05b20b5498486f30aea487a447c0210d0a04ec35a82a1111e4bbca7f88afa6ca227615a9006911f1c5c01089d125ca043414982cd03ee54b4517966f1e8d046e47786531fb10436010868502761ad4150892b113a6104ae3811b111e043422a9788911f227409d86b500421a14766832d29fe088c4c3889d00421a1415a94fe8cfb175c8f6411b827624ac01086b5113a6104b5082a125de1c5c3428ecd065a22bc22f846d1176516424884fb06b2240408d821b26ca5a7c17a92e31282223c18686ed03be19f45199569148625dc2be8805101e1f943bd89c301264e72521cca917ae2b24adc8e250126347a519cb8d146615f48d3880e9467459c743868d154e454c616467d9c0e2b3c33e89770afa20143f28093138519f633e900a8237124409d8ecd28b222ec23d86b505422274c2095c725de1c5c0108685065a24acb65853d057e4b6c463888f1d8e1bb417a93b5019e3f6469f8d211eca000c03a870d0e1e1c4c39a912b0fc244dcbb3811b1c792406010868512a2227609d892b004228cc44e8901147744b484a490194661c5c45d8900915f24ac34288af0bf1227609d86b500421a14766832d0e2e0a8423694590aea17e4984889d02763b34a2c86b500421a1419682a10e2e15d42fc93090dda124451992db11de223c0fe4a3382761ad401086851d9a0cb4495871705424b944e88a07a6120c344fccb8d2136608434885c38b8630824e8c8af243d272e3159414913b447c44e49b584460ad44c3c6850542401ca50823a92fb0a4c0fb872d0cce55a43478e2a92ef2f6c5ef88cf16c52386a7d908085f72e34a589730821b471ca0b40518bea5b849a740218276014417d82a12a960084113805d056a2382010c13b05420becaa5802109161c5c1ba810d11ce237631095148aa7237449e410d82760a8417d954b06ea4b6c99086b50d1615a4010892b01be0a4c086979323ca223ca6a437582760a8446488ee821b04ec49582a10d6a1a2c17d8569004236b47658ecd25b64c842d2810d0892154cb0d8375016226aa17dc02100a204ec15086b50d1625dc105912d044e15cc027805500ba0bec3de8e3692ef0084028813b091623ec166893925de25dc4bc926123d624e24bcd1e5075e1d324bbc13b05421ad434580510042122c39d88fb059a24e43de90e525de07dc49e91310522439c0a780e11a6637744b7c9d3139e274446789c4927b0b346a347bd8f7a39ca47dc13b0e2e24ac76694590a3e23ec97780df26e6231c32f48fb8bba0a4c224803722c246ca39dc13b0d6a0844b3988ee8043014409d82a10d6a1a2c01085690e76122c990821b0ab21e4447d972d2eba066c06483de91c30a84aa58227009e1e447fb88e117ce5cda47dcb8d11f655f481d963e91c30a8435a868b056a0bc4a0085a307711cee09d82a100421ad434580510e2e122c39d88e125de4ec488c8323123e5bcc888491f91e614cc14880bf1a752386166856905262384b968fd9013e027400e92c88e7704ec24582a10d6a1a2c010856900a23b347659459118e1cec48cc92b171a2c94470929f21362094186879727920ce4b74964a8043014409d86b50042082c245813b0d6a0a848968791044e60fc0278e3725de4d9444ec2b52d3d008609d82a10d6a1a2c028848b113a246448f857300420d4449e94770771247e44e813b0d6a0a8434580510916246448f893b003e00cc49e958d23ea571c5199134927b014448f813b09160a8435a868b113a246404f92db12764bbcbba82cd0e2e24f489a80e71fb124f609d86b50542351c8ca96ad2a6524661a58385003e15ca44ec13b00a2247c96d848b12764bbc16681f705421ad434587170ae215bc44e96f30e8e186c91f91db124a0c3419189191e7613b432f8ddd30de34cca0d89d692770b3449cc5dd0526) (ReplayFast.packedGroup 6 0x4ec01080ad1a5a16dc010971102760a4c0568d2d0d6a0a8408d801d020203ec17a830d2ed209a44fc8d631fb109a609d86b50042046c08082a101f60bd4bb480ff2e220a4c2b185dd006d046e01080ad025a01340fe813b05420084056812d00b601341498b5708ee24f4766892b029e281a086c0c70b8902b6010812b02761ad4150811b05f61e0c34280ad0572417a056c13b0d6a0a84010810d132a0becb4e80ad07ee1e0c2438685232e5bd481e40ad804202b408d810d05f61e0c243868502760a844ca969d03ee0a4c09581230d6a18acaed963318562394127908f074a0ea4204808f224a053c3c98a990d1e08841348d390ef627dc36e42fb82760a84010810d132a046c05686b506f21a1423482a307ee0bec11a91970572401a17dc2fb20790fde848825b22523acc0638af686f3043408d80ad0276008409581230d6a0a843458eff0ad221bc17dd73107ee0a5e41588a8821b046c09d8293004204ac35a85dd05f6484c3c186b52e220a5c08642fb8bba04ac09d86b5054211ac24386b0852f5c4441c8036823704ec05681f70042048c35a82a1052e046c4ca931f0ac211a4243847705f60ae44b590070176003c0a7827310fe225c43988891bfe21f217dc021024604ec150829702364c7c2438efa852f590c96c981b28a5046e010812b024604ec35a82a10236599c889411b8042048c09d86b50542046c345846b052e0ae44b58f9d200d0a5e010813b05421ad408d868b0692163208dc13b015a008409581230d6a0a842b3856512d252a486380b1226a11741bb83b4815b008409589b702760084056892b05261ad4b88811b11725c0415d8036823704ec495802105421ad47668123029e02b4765899502360a5c1a48685025607bca2c829305f65c0415b82bb200e465c2d6903d2f121534139887f10e622246ea887c85f704ec49582a10042265476694590a3e0f748204297ae2204ac14981230912484c4d597710162586c1d58036823704ec1508021015a2654495812b02464c7c1a4847702361144a6a411b8042048c09d82a1015a2654495931f069211dc22f812b03de3b34a2c84fb029e046cac382b912d602c4b9881f30d1a50b443f8897212e222208dc5cd015b008409581ef02763b34a2c851f0246053c49586b50542571c08d85dd015a0d241dc40ad815a04ea08dc2970236590a14bc13b0d6a3b34a2c851f0542571c0108123029e24ac17d911b069211ac2ba84772e024c24186832128b25e2421a854d12c20a5caec889a85f70084b88813b0d6a3b341508123029e24ac09582fb0d0a0d2423584772e024c241bc82b9223e401a23bd7ef12d6008a17dc13b0d6a0a84345856305f625a21fbc86f12f900b6015802d0ae504367bd8036815b1ad415082b70959027eae296f68043027c05688dd013e02b409d92ef00420fdc08684772b1a47ac89896bb30dd11de09d8021015a027c1fb810d0d6a0a84ac6844b2b8e0eea1fbd2ef0d0a1ad415088ae821b027c05683f708960084342871726ea04ecb54810d059a07dc22f92db08ee25e4699887906b206064b78b2503021ba452844778d6a0cb40ec82d70ea10fde05697f3013d060634686c710861f4423f9595143502b604f82930302269405682cd202902b601080ad08ee060409d86b5013e0fdc4d282cd03ee0a842f585211bba4a3c275819b06461bdc2d482f48a43178c10d818102761ad438b8021013e0fdc34295db0a42269416682a100aa02648e080b5065a0bd418686750f0917ae0c087170042027c1fb86852bb614844d282cd0bd65c0c21d855d15ad17ae166871700421a14aed86748bc7060438b809f07ee2694166829311ce23bc2d49014815b008404f8521134a28ec0c0813b0d6a1c5c010809f07ee1a14aed8521134a0b3496d88e711de0b542d486752d963f9c056452187ee52dc04f43f783020a4c08682cd115a027c0108685291a0fdcc00885487ef0084342809f291a08940c0810d02761ad41fb85210062178c04c80b7017223ccae645e386e65352290c4630d0a5234112822302761ad41508479282e52a49df84f9065a4c24190844d1346100a27cc6b5018e0c8c7b143f780421a1404f948d044604ec35a82a1058222720c0c09f00421a1438b813b12563b34a2c851f0302576c7659247021a0fdc231c029005a11e21fbc9b32a6a260c2ab4181827624ac04f8021021a046c51d88fb013d046e09d86b50d0a3b3419689b5291904364d2809f8e2e008408697b50d0a04ec35a809f02364ec488c862109d60c8c19683f7030207dc166846311de003c10d950b1a6637744e795c513a5118e31086ea87ef04ec086811b22320c8c9d892ef00421ad4234891f021a046c0c0c13b22320c8c31093b125de231c290411b813e1c5c08697b5023606041668675059a5c0c21d855d0ed10de61498fd883031c5c08697b50276046c04f8918823704ec149871700420434bda809f0d0a11ac234846d0342046c0fb81810436542c4be88a92ad238ac34794d6830307dc0d082a10922465c9cc897d06f2178cb9880348237008404f868502761ad4150849102360ad402e905e8237124445d813b00421a141498717021a0a848cb837914b200da04fc10d2686043408d809f05260b342e69014813f046c086802102761ad4234809f25de4ec43b0891e813f)))) (q (q (ReplayFast.packedGroup 6 0x40c96180690bba07f4696916f04ba014c01b41fd804248ac036813b0206008496180690d6a119c10a85dd05260ac2034c10300da07f401091df0566607403442b382062e34010813b23be07f40368b5703ee0a4c35a8069291a0dcc342957706da27b417d87bf28721e4c55f9549056621d21b6d1e50762100a034cb8d16ae07dc149810f2e220f8c03482fb1eee15241c098472cde0f0c7a141fdb0320082081c13b004201b4150894902060db469685dd05261ad40fe91e5287e00dc87182f486db048c0958da9016244d40fe42b387ca20b2034cb8d021e5c44a9687bf2dee01a47bb85ff2cde129a086c2211c5d040e010813b0d6a0acc134406d815a04ec0108103021a086c2d7806d03ca0db41db8e2f013f2e3404f95e928710ede147952c86f31ad4b3596db05e90db609d80210f22378497788811206186c8c18a54851f38e4a90838a83cb04ecb46802080db008409d81031bc216bc08680ad051e02c448b96bb03e619f4036889f1226251c461896d03ca2612036c087050a175c0364285916222f445a86970f690436010810325fe04ec05686b505424b0c086968d03860a149e08b8d06da38bc225840106b2305a1b6cb8d2a5a0bee450838a850b02b4081813b25b60084961810d2d1a070c0fb8de1033e4bfc97786b512061d1c30d91830cbe033418682d70cb261bc0708409012e0d641d08c7d096a4f5412782851c5e481ca1c8ded101e0884b0e4285a766506a0e1c02111022e3459281c305f638bc14285fd080e20ea142c285089e088412885e485f70e2c34b8b5e838754b471783cb2ded0436081960502760084961810305424bbc6de95a729fe175c8a38037021a163cb5d899c820704ec05680210526070c10d81030bba16bcb4695e506d638e41c5855b1a0e55f2081c1c30276008417d828f3002040a17dc813123a4b32081c1c3027602b4010828f016202ec05f97ef121207cc2f382fb117e1a3441e870502060e2c441887512fd040e09d802103860a3c05f97ef0bce040a1b5c8f92bc9040e09d81f7108e070c1498021051e02343968102851f0a8414742fb82760a84b98828fa37204344de41c382760a4c05680210d6a4b0cb65828f0bba5a340fb82972bca07f43c791e503850a5eabc872c851f008409d92c3052602b435a82a1052e5234342810d0ac615948ef8847171a13e4c00836d12d215fc04b94d522c255dc6a39427086a1134190828f0bfa0beca1a83e529590bee3468dd925d50a5e09d86b500424b0c96d8293015a0a5c342856323be211c5c682fb0b1e0dac18682d7096a0e94c1085fb0e410dae0fb8b8d2d963d8c37880b70bfa02747ec8323286a50e41f285171ddd0c8e3468ef325d50bee14993990afe00da14bc02102764b0c96d82930d6a0a84b48858d0b125b6c9cc83ab075e0e8425882f524d61bb42ba830d064207dc10b941501e22e3429698212e61043635a95010292067c19182f481bf370432d40ada5be008601082bb027602b4977802101be34b4086823b04b3174431088ff25810436010813b015a1ad4150810d22320c8c17d410d86f2008406f813b015a1ad4086844b2c0a1ef48b7805b126d043609d82a10d6a008406f8d2d021a0de40568259052e1d1c9ba83230d0a0adc2e284ac852f00845ab950902764bbc35a82a122de4aec02691db127a571c14880ef07690966010813b0d6a0a8412c9297200d096615b802081bf04ec05692ef00421ad415081230256096415b836b1fee5cdc847832317ce037c14b93b12d3a247a14bc13b05421ad4095836b056e4bbc256823b0f7a11a4243802b29aa460c8b0887881bf04ec15086b506d64dcc01a821321b64dd406f4259804204ac091813b015a1ad4150825922260a5c9d89119132a0c8c1fb8235207a431c05896690a650a5e010813b05421ad405682592226048c97783f7047600ac1088487230e5c4421d81f708a20c341918be7123e499437795c7276a147cc3780e9076e0a5c3bf87e904423c947c4451f877211de329870888a30a8415b973688771ad415098412b8e58e21fbc13b05421ad40108123056e5a7a1dbcb8d2a5a55a433387e90d1e238212cc12b0246599cb3f40ad80420aec056411b889a0eea056c13b0d6a0084056811b07ee11dc150845104b20b3414986752e0610ec1108f8a84b309641fb811b004202b45ab813b0d6a0a8476692d7076e42dc28f868b0b76168c22494d122ba0eea1dbcecd046e34b45ab86b5110e382cba295f50b6216a42dc919f13660eda28fc02102760fdc15086b5015a046c228847704b22d5c85b96df2b6a11fe186847e88a32d5c2b48f992949096609d82a10d6a00840568d2d02360fdc228825905260de4166855286f304ec1bc802088ff2c94a69872088a32d5c7cc90b70c610fde1fb80ad00420a4cb88908f08a204ec15086b502360fdc84797b5004202b45ab8885216e1a2c98f85bb0b4654241dc81ef809a07ba23bc5611a4616321fbc13b023600840568d2d0d6a0a841499711021a5ed41fb8451859a3f621fbc6b516ae3b3444285c5216e2e3417a931f061a1e32086c25721c6043208dc021057604ec01080ad1a5a16dc09d8293023600840568379059a24f449c91e5303a0dcc3a643798d6a0a8476682fb8b8a438212cd6a304b2043608682f484d3158c69180228237) (q (ReplayFast.packedGroup 6 0x49409d82f70d6a408415081dd044652a4094809f05da0c8486c821b05e205bc90a819b061a160434583b500da118c4b0844d0141077609d802105ee0a4c35a82a105e201440b781250252043c8108b590ac625a42b28567171a021cbc994a90afe0ed4a6a84352e621a340c0c859107a1f54382864f12b612044a1410d80f2046a028c021027601442ee82f72f390146028813b00420bdc150829312aa1ad48108223044a01b408692a90302070c4b4884e8387243480a41818276043415086b500420bdc81089550446089403692a900a248540cd8581109e021c4848a11121a377414288c2821b04ec15086b500420bdc81089550446089403694a900a20bb419090d9043648540cd830d05e2027c0c08581021a1a2c23c8463277e0284226925c81432e3414981830b860abc351869101423bcc2ff9305086e2f6a0c1cb8d304106065c68955044a088c54789692dea5cc4346883d0e0a0ee41d990bd086a193c45f410d82761ad415085810d16118c998409f8b06505a036d7ef11490146010813b12aa1ad4150805121b642742c192f280a304ec01089552f1a4b942ee813b00420bdc150895505261ad4176832121b2086c90a90210336089c909820d00a22e34034809f0dde559c4798533013207e4212806c813f04ec01082f70542485435a82ed06422554972805100d22e342ee8293043640840cd95cf0c7a02e48b88427013201b6a138491202a0d640368c1704f501b634688f50afa375c9e94069844e00ac35a933080a3008409d895525ca089c10686b505ee0a849ad82ed0642436481089a5269d00860288259004204ec2d7806d20b204ec149805100d208dc0108dab03ca07dc0e1804d00a6027c00d80f103b9027e03681c300a6008409d82a100a2539c034908f2f6a016ca6a809f03022c945c681e5107a202c21a810d03fa38bc3df81832f620e6a086c18103ca04ec010805100d201b404f810c838704ec010805100d201b40c086b5267604b42d996f0830304ec1498069211e01b4028823500420a84a7393ab207a06042d180ad810e00da04fc6b505421584ae5933b1a4608942c6406d804204ec2d781e5013e01a403691c100ba003c84780ad164a008402883992f6a2e3441e870503860ed421a81fd0c9e1efa0e1c0ad00da07940288069021b423cbda81c2813f01a409d80ad00da2c94028823500420dd4477846f0bfa18ac5c6968d03864dbc134406d827601a4028802105424c7c237908f13962e340368cc5016202ec0f988bf2aca52dc2fe97eb2e6101b647785a9205d01a60108051021a01b40288021030201a43c8985902760794034802100a2027c0368181164a1ad415092c3056a2e3441e870504ba09a42fe94d90d0a515c71c8e2e84d32e3419186490f7d0976010805100da060409d92c300d2027c35a82a1056a11fc176418182761ad415095cb08ce4bd4909406d80a20084036810d8c4257aa036c021027616bc0c085590d0a00840288069013e2e34086806d02762c940f28399038646fcb78943f025a016c1da843503fa191c71741fda60a4baa0e1cb8d164a20f4405872d1c5e5ec4b7b4181821a04ec35a806d2676014c026801b00a2008403494d90c6a18dc2fe809f171a41641498b2503ca07dc0ee80f1086a37646a392eb0f7d0436028825900420144149809f108e043401b91612f250436010805102764b6c1cc810d0d0a167c9e482d7237d0436010805102760a8496d86b52d225364b6d83790dda12c204fc5690c565362036c13b00422e0402882a1275615b42ac933500d2539c0568123025640f486380b1123a5aec89a97930ba248ac058973108ba1cb44488359236901a602884a500410146010813b0d6a01a403680510436081c9b2911f2ce602f40639255254a14940cf809f2bca0a3c1b5409f854246e44de8149234a5402028c13b00da01a49b580210d6a0a84028810d1bc24bbc97f93b5047602c41098d2d04224ea49ba88ef25b6117cae782d905aa49540e191830b1610048b0835903024ecc7178221013d06060fb8d3303010436028806d00d24dac14985dd021a34b411d80b7227e00da086c051027601b403480210e764b6c23782d524aa0a5c08695e480a304ec034805125de040ead3823a80a304ec036806900421ad40288d2d11b501469b5813b0d6a1cec47792db0d0a11bc238847305160b54a4680511ec501b6034802102761ad415093ab08ce084c46488ca80d301b415d806d03fa34b45ab8103027601a401086b5054209748b785730036013402d80532d220de413481f7056643d41de42b39bc21ad423b90f5106e1bba134c0212d4a01a212ec1fd00da01a409d80210d6a0a8415b82f1029204b402d82158bae163a0fec1fd02761ad4081806900424b0c97f82a1275653145c092ef1bc201b408782b705da0c3410a96bb052261bc8bb957303ee2e34c108f772cde3c846a982431e550856010922b02761ad415082b705da00845c081f708ce4eac97f8de12e22122410a834b005615ca10ad2ef019a43d433083af01e107f698c8068820704ec010806925de378403686b50542252448187470c364d841869199020634b4134865f2d664dd42ac81fd042a38bca618646842b38e4110828e83fb2c94a0d88c482070a849d58571207901a603682bb02760a4c03680210d6a) (ReplayFast.packedGroup 6 0xb41dc8651076900b609d86b50542014401082f7242a4bbc02a8955027a0bc40b6816f25c6247c93295c70dde186c08f81290696505ca84802d0236194c6bb4055815a04ec02880550d6a008417b92ef26ca408407182250bae110cb5d81c281c704a412040ad82760a8402886b500420bdc977921504ee5aec33e405580a204ec01092ef00aa040c09d8955023e04a428782f70d6a0a84178816f01c63ba4b1b80ad12d2086442740e382761ad41508b5912d202b6b5d809f921a351a02ac13b00a24bbc081813b00420bdc150895500a21ad4178816d25c50146010805100aa04ec2058145046a0bdc056809f0bda089a04fc13b0542014401080550816423cbda80ad05ee603c5928293028a027c11a94e70e3e255408785ef2586316c0468a11031246fc1cc845f0d0a532427d86ed29da0ec41d7840101c6246c4b3894f212e24fa071c0871fb102b609d82a100a2008402a840b028a027c17b931f289e003c6628a112e75027e8cc851b0b41015609d802105ee0154bce40978f16087a02ac0e3015a014409d802105ee015400785a903c9015609d802105ee0a840ee9215015a06043c8819b0d6a014402a809f069e0bb41868321032e5ed404b868501da01dc1d48079044e52fc015901a81db0bdc592818b03be474c0fc80ed081203c491883d681e30a4c07840978d16484c27996f32e5a14a404b80cc83bb04ec01082f7015a060435a805100aa027c1a7821b06b201741d081dd044e551c43885fd052607ccb8183e52be252220f9ccf5218a42647f7409f825242741b792f280ab02b415d80ad00aa003c028813b00420a840f996df040628ec02a805102760a8401080ad0d6a0bdc0fe820317ca027a101d2e52f1a47020fec0ad00aa003c09d8051004216a415d81f385ee07969e48be7030d0776150931f2425015602a80e3857602b204fc561013e161a02ac13b00420bdcbce80ad00a204ec15080e300aa00ac00d8463263e089a02ac05102760a8401082f72a3a1ad4176902101c60b9c5c680ad064243641499215033e0604592912d08f24174aa58eff0b4a351402a86ef28ae214c42c94d509f623cc86086670fca20045ea81f921323184a398dd70bc22a4a0c0c5cd00a1038e056805101c600ac00d85cd044d038e09d802105ee0a84056935b0d6a4084149821b00a24ad482e89a50546122c248835907423514aa385fd1fde2e3486286670d1a214c41e87e50e0a31842608649188d02b6028813b00422554287811f052606040718235211e0774056901683bb04ec01082a100a2143c4aa8129023e060414980e3046a1fd41a7810f0d6a168c427868b1212117c4868bf1231a4ae434c892c81c704ec010834f05ee255408f81290a1e1ad415082ed032e038c1508d6f129a08643114197a25221c441c418182760a8401082f700a2143c4aa8129023e485435a8181046a08dc0ee81e503e635bc2f7941706a60d441ab8635032d07ce05f84630a66232437741e5804204ec4aa81290302423c028944f164a168c2d495db27922e3420341dd827600840c0908f00a22554094829303ba02b40108051027606046d682371e39077609d86b50542168c345846320b9060609d82a100420bdc02889550252047ca278293021e1ad4176951d02da0b9c5c681811fe204ec01082f712aa04a435a82a1164a48540ee80bf08c614cc2d286ee83bb008409d895502520a8417b951d02de0a4c08f850f0d6a35bc4a69417216e0d442e383b50bfa10d46ec90771fdd06062ab8435171a2c9482e938303025cc2086d16122d25cea028c13b00420bdc028980f2daa102c9b586b505420514256953712aa043c38f830d021a177414994a1242a574c9da80792e7645a401b410d88de117c109936b1c2e52342c689d106b20ebc1d08b8d2e7653240ef84fb01420c0c34892fc81431a348d7405182760144050911f040e0b82050c0a10bba014409d82a100420bdc90a86b512aa4b5c09e81dd07a20f3409295c7276a02c408641dd827600840288293014225542ee936b0561065e2e083b8827b255409486b5027a2f9c37896731182084209ec2f705420ba425688c12d2d0286028813b0542008417b92150d6a028488f822326ca08941749673017a032c09e86f712d625a410184750d15028609d802105ee014415092150d6a25542878129023e01b4345948d16b2163423a9711024a16241d783ab09ca0282092c0bd046617ba050c29326d608ec01580a11ec60c345f3818903be45c431e8fd920ee03c40cb959f2e8d03c63468749235d02861498dc90bf217f426f857501e21bcc0ef830d1fb20cdc83b406d842625a405e823a80a30084028806d0576177409d86b505420bdc178816f306901b609d86b50542008417b82f100a205bc0929021052601b427280a1044652a47f8822302761ad415085810b0a213c1da80b1017e600422e40a180da0084028812502760bdc35a9021014243c42c440a18276008417b80510d6a0a84178806d09ca0a4c0b6816f024a04a490a902103360bb419080a103ba4e94c00844d10f1077609d86b50542008417b82ed0642096c149857f0d16086431180e3921a3fba050d7ef00463dc407183ab2e2203c406684df07b2085a036c13b00420bdc35a82a105e201440b78125025240840ee8223013e52a41dc802100a2))) (q (ReplayFast.packedGroup 6 0x34a21e6c3cd1d823b0c6e6899f1d7d0f360b083cc86a30d449ae42c38f12126475282c31a790f5e74d8ed684e3577413843cf876a153c21795c6879b3d146f38f3f133e3d021e5cac514490ede3548c2e87674f8c714816902ba35021cdc7b1018e42821c9c0b5251506c635081b08703493cb9f90f686f3017c0328d8c86eb3fa47e983011e050d261a483b486df3ecc20d8fba863f5aec04589c112260bbc1898fd485df60544d642d7811a0af60458f51135900d615e8059044600d44de42bd85420af41118225006a0c7a108ccb12926091c5d1413d85421abc16b821105420bba01ac6850aca1aec4d7813d00690db61b692f882435e441c9812086db43fc87c42a98d760aa21b5c69d102d0d5e999868a86a711242a7958b2ce20b0429d434f8ac6030a120c5d712a20904b72919c866f3404b2b43318c0e3bca191c5d92b410c8631c8ef520310c1630e865885170c4c27f828b03221fb2181d0852dad0bee27d954c85af0a8416b82ef857a1e44174d69f223e4d9417782e7818e053a170c5db0d990a362ac969a84230a340918edf04225a7a16bcd2d051b0a34b4b90092d3d0a3617782ed051a1712162d5ef1cc10aa615496ee858302e41e78441284d0ace36d86d713fd0ac647b9348846b5f7416741d7828a46fc1cc82c524e25284a6481d7046a146463e80cd00ee5842157d62d0be50a9e1e9803485470eac8184023804655d214bce2d09650a3e1d58488851706448824289ad92594a142d03f0b2e3f1213dc4fb1cf909de3d091e884d3086c0c1425da62e4d5c402425ba09a2f6204bc00b04261afc00d8097209a312c34c8259260d025e109800b012e1afc00d904d01c62b2c12d82032a26294a12dd04d01c6255c6484143896213740a180cc84b31b54a0942038e3e080c144840a844f11a4153902281c71a343cb879901c6209210cd16d303e213210bc5691a55025e35f8096842708840c1420d849e0c12101c1c30be107f69b9892e83e70a849e841e58ba256120eec46b0c2d070eb86801a83631b547d6419b8b9a44ea0cbc1c12915060e37c967b260d060622a97e4827b0524256413b95da155a092c5fd1d5d046e36a86d718b1043634680ad10861b04335936c815b1f440564103a2ea1622078c22f183903b623986b32cba5372071c66b28e1030e1ea8ed11f2619042139426815b4e144124023898e50f2005d44f015a1afc00d800b05ee2554071858929fe0a4c2c68369075e03b451183308017030c35f801b0016008ca3781030016008c06186748017030c35f801b001603c4a3781038d7e006c82688a127d503c605686bf0036030c00583730542158c95e8c65075620c49d496c926fe02e4b0d82fa801702b406186bf003619d42b192bd18ca0ebc1498d4726d60b04119800a81db0bdc205871f2e760494b2f40e38ace159417b89550a1e047c2f7806d2d31030e1bb8efb06ee499c0568eed06ee3af409581230d7e006c2c682a10cfe25a403680bb2fea4eda056c6bf012e241404840a1afde024204bc0970036027e826809f0db64c1c336869b160629f47198b48813f2e945798a8d16ca38cc34d8673260d025e826801b0d1a024444a8023257a0d646d780970db659f45818a7d01260fd41df86dd243e1dec41a409795e62a345b2809311a233346678243075e330a034cb5d2135015630c85d12a09014617f82bc805b0884658402ba82a4b3c12b80cb2795008605a95b08037014412c80210276006c02892ff028a102c17b92ef0542485435a95372daa4dac9da84ad0426255423793750056114c086858a805704ec01082f700a2006cc07840b0e3e0c34a9b96d50542051435a84ad26d6084c9ba846f2b4e2e340c18667164a0f8200dc05104b200ac09d86b500aa0a84034802100a2006c17b92ef26ca24ac176830d213a2c9410d809f005a025a04fcb252836027a034c13b0042014400d805500561e4435a82a105ee4bbc90a890300d2197c15d804f21da062a04fd703107a202c04f95c5262e32ca04fcc8f0c4e44bc5d1402b82761ad415080510036476cae392ef00420bdc90a809f276a00ac03c8459076900ae09d86b500a2006c15080210a1e255408f8069111601540948b2506b200ac061802da1322a5c5c3822130064ffc0d8402b804204ec150805125de1ad400d809f12aa04a402a823b06b2084422f850f023e01a4087802d004204ec15080510d6a006c4aa81290a1e047c034810f0055027e09d802105ee1ad4150805100362554445812923b6571c17682f102de02841dc83b521ea195c04f40a1804204ec4aa86b505420bdc178816f05da0c34028801b0a1e047c0349637242a4b5c445805502522c941ac834b2a1238fc2f793d509ee0ff405080ad01875c0cba394af043d02b6bd98b868143326c7c740698c365dfc49285f309d21a2a016d703182e4634609402b818652c200dc05500a204ec01086b5054200b43c8912d003600ac23c868b041616f47398932805700840288055005a006c09d86b505420bdc977936505da0c3486c92150252122c3429375123e1244377926500ba573c113802b019a01e42488359171a086c0c581df23a655cc03490c50ccd01a65c680a0803704ec9779379003601a2016c13b00a24bbc150802105ee485435a8955027a0bc40b6816f25c6247c37792652b8e) (q (ReplayFast.packedGroup 6 0x2a6054857089cb10347da40a9816202e405480b709ca149e7958525931a3e7a272c4ef1ad200e47dc80a909ee3edc2a298af02d61c3c38987150e321d643e792811e0a149c7d8852507ce0fac272452589ee3edc06780b52816025421c8e5d081a1492293c4ef1ad23ee401c98af0e2a1f3c387871909ee3edc2a280a9016a0fbc90d84032816149a2d1c51f1cb909de7da84d9081a09dca18459f8a5a3eca124c0dd1bee0394795940b1cba033c05a80950492162e0d384d90a530124782450b9e0a1396bb78fb48493033c05a940b012a352c29340e181c23fc2054c4f71f6e3eec054853f1f7102a67dd80a91f6615946fb82491e560c160758f9e849301fc03284f71f6e104406781bb049200348a687c7060a10e46b483ef1f620e461d78fbc849316640dd82490bfa13dc7db8411019e02e46778cf1060a1f2c3f8843907ce0fac1f78fb51f620d1c9e58d8909b209d428585090d3e37aa182c0390e22162a124c06509ee3edc20880cf1f7e3e7c07580e71e5635a41c88fb5067e0fac21c82490f961f242cf87bb06090e467df8f9f01ce35a40758f2b00ca13dc7db80b50a520e4442d87cb0f8e1c442cf87ef24ae184c0ff81571e6e059424984e487233e7c0758f2b0376039c6b484f71f6e104406780b90c1218341c88fb10b3e1f2c3f884390a160f9c26c93ca8b3f02d48a4871100e6623492b84931d5a055c0b284e48a5335a401c8f2b00fe13dc7db800d0e1a162a054c5711f7614a405485999ad213be0738f9e81533e7c075859f1f6a02a427b8fb70822033c79585990e1a1c4c38a87ef0eb21f3c21c843d07ce12dc26c85090a16124c306974d1f7e16d47dc84ef2b0616860d38f048b331664795459f89ee3edc208857f0f961c447cf80e101d6039c6fb8f2b1ad2166601c858bb15e3ee22c0c3a31ad115fe27b8fb7019e10e41f485738aa63ec2294c5290ae337dc2b2c0e11f3d14a627b8fb71f761044067807f0a523ab403081c510061ca43e387f708720f9c1f58fb5096e136428484971f7114a605c80b7016214a479586fb1f3d154e1d08fbc8a5301fc27b8fb71f761044294800d00be15266b4852d87523ef2294c4f71f6e033c38687c708720fbc7d88fb9074635a401c98ac8a4f3974292c51f1f6914860d587532759147e0d389a91e09146ea3f8f048a3315047dd4517a5ae3c12287cf0501e651fa27cc16b1f7113de0778f9e89cb171472e44df9e0a4a3c75644dd942a07a44e444c18d52544491986f0896b1abc15082f92c6e3f4a259d53128c912ae35283170c0e557a253d39728c9113e17c85d30d990a3656093f0802f01940428016832306445d4426b861a1bc42fe864a8323129c568917d0f2a41ec3cb877504d62f6c0c883130442024c6518c6704ce198c12782510dca08c4659426b8322086c36d917d04421e5c65192d920c2306a0c8c31315a20a348be87970f2a1dd43c3907b2d9e32cc2278191192a1dd49e78bdb100e1b6c830826b1836023caa8835906fa15ec651419195a245f43cb8775279e2f6cb678cb30f2a41ec18981910dce415c63c8c510956328a0c8c4ff03223562146d17d0f2e1dd4b678cb30f2a41ec18986df13420a4c132824f04d6023c1468563282a487c2fe920d2abe531c7019303137a2d3a146d17d0f2e1dd465b8265049e5b3c659879b0e0a201c6518649051a15e2256c01b1de912ae2b183d508de5822092c4ff27420494acd44a7803632ea240c3130c5111fe36a953a85870b0c6a3427184e239ea23cc50112f64d2223bc9e313ba10dc4f5445b89da5ca21f1c6971d12543a1efc08324710c1630883c685d71364298422b825208ac24542dbaeaa505215dc2430b310a461498f9e84571a0497d4199811a0664a5e822b07c60f7405c80c9060908ae0cc8661297a11e423b808d045650bc2778291057655042b0805d1a564484b5a83df085a40a215dc29104560aec89894bd05d64a3c96b82da85d7490cb5683de85b7160c9a594bd08ee5ab41ef82db2d6e116c87682b5030a4fec01e901e85774a3c9b482ea8007000c03a4291833216249dc865884570a442c4808d045621542794291a97a1a142b1959709e508ae2768575045611e40cc8477011a19648c593b90b0e0d1c02e8d5d057625ac14896e70956441a23cc08d1b49066604684210902158c95e924327960d1c02e819910aa35720ccc4810ac6490c95e847904461a0421093cb011a350c279819908fd1206a7891cd2aa511e623c8563011a11fec1490a288f3108492193cb257a158c2ba8477018e076429384790cb6186423f8481093f0ad4369448180ba0d1c0468bb088ff031c9b282eb856a0baa23cd2bd0ac6195486c85f488ef11dc3a386a9003511de23b834706aa161c2ea801a88ef0f7cacb842d0de905460a98151016a491223ac16702d634ba231c9d5300628021f2c3e52246312a22cc4470609114e0b081631abd114634a9306889f19e41068dc4889b337c6638cd0888312ec28084612692127c432886b0fa22004ad688b288771a4441e441b84a2280a204c3990d6e3d32203c4032c2e50c21c8c3ef213e0e42201c40d07d221721fbc7350f5a126c20d9837281d0fd601f80752fae035c79843e5a24646020e6c1cd039e3a121f0c1692026058c71143d99a6638841ec929b02ce34da1ecce211a4a) (ReplayFast.packedGroup 6 0x42407e852720fe10e40e987cb2a8a3ebc39c831d0271101e06d87f30f9a09de293843883eb3edc0828fbb08223ee429f8109015209dc7568497080e071478288d3039213640fa850902f21fc46b487112fad101e0828fbb1f723edc13b8ead092e0424aff85a321963ecc38997d70a9109de054816d24f904160828f2b22ba02a41ac81051e5609dc75681cf1f6e04246b497d703ea1c3439a87a10a423c1493a8493072613e213bd3bd00f657b2082c3591f723edc0d981090152151413b8ead03b201ec6b483b5077a5f5c868842f09521c3438984d90a721e849118759080e42940828fb5121a3c141a6974d09d24a042d58df700a626ba13bcfb71f72151406d85270b3e3c1407e81d528fe09dc83f459f815204242cf8fb71f7215142d4d2810ac9167e7db85a91ad23ee43ab91492e2e167a2d4cfb71f7215141ac8109015201bcbeb83bd0e2a1f3c293885d08263efc91e8f9e8a67149c42e4105885e0b740ea8fb5020a14ca2d2d2571bee3fc48aa98348b4741ac99b452781520f9c29345999ad2042405490cb0e2615fe92b8565a27e37da14cc26d05323e7a27cc53109b204246b497d70e1a1e84a188fb508565984b3c8538846b150499f98ae83673ee40d98fb71f7a08d427c8fb1261e15fc7d983b50aca15c624c857102de3ab22bfc109075235a4beb87150f9e15fc2018fb52e9a12dc2d383e71f7e104c42e456589f24c3c7d882351f7a3ee40d98fb708f604242b28fb3075235a4beb87130fc213442bfc5450a7e3cac7dd842f2161159627c8fb11f7206cc7db847b02120e1c99b83b50f661f8426885450a7e3cac7dd81790ac913e611a8fbd1f7206cc7db847b01520dc41b383af074235a47d9850f06bb042492b87130e2a1d643e7835d092a12647dd8ead277a3cac2a2928124523c141f5845b1f690d7608492570e261f84386873509de13447da85450a7e3cac7dd93bd08b613e4756423583663ef41ae8fb32456124c7dc8fb708f6042405488571bee08d47d88367075e35a49ed84ef21961f847da84d10a8a14fc7958fbb039e116c0fa8f0502da49d47564235a66e01141f7823486bb48ac7db847b021202a41d483a11ad23ec4987803f2fae12dc42b870f1f6a38343d2835c8ae3125424c8fbb27023ab22b2c1cf2e9d14a6beb83e9067a368c387452787de143e42b8df6836714942939267261e06cc23d8fb91f6a3ef41d883a51ad23ecc2878fbb084a14cc56a8f9e8a4f06cc2108525261e5a84244452587563ef2287c33f0212125463184ef1e56217c6fb41b3836610fe7d983f5874a3ef21aec33d06bd06ce7dc83e708f604241fa8f2b06e23ec4244930f0676119c6318fbb087e14cc0d981d503b23c1475680f9093204d439b873f0f4a1f8c1ae821309a513e693a8f0487eb0dc41fa44f7893213be8d8925687eb3ee40848fb109124c3c23390b311a64ef47dd8f051d5a125c835930a8727429400d432d9f6e0c561d88fbc85030a0421691c2860b02a48eb42df81aa45e404a41099f3e055c08492691e55092620984111f7e33f47dd410982ae02a427c8d6902123ab40ac91511cb907c61f787aa8213042472e81671f71042627c8d69015201ea070c3eb087102a62b880e11f760c1479581bb09ee3edc2a18411019e07c421c87c90f9a1c643ac80a903da02540ab804300723de46b490d51f3d02a60848e5d060a3cac05480b5034e14a20f8c4f71f6e0fbc0f88fb0821313dc7db80e11f760c1479585430822033c02081ab02123ec40f895f7012907c605484f71f6e02e41f383eb27963ed2054c0e101521a242798393015104261f795f72435038627b8fb7049203847d884ef1ad20b7c1fa870f0e32042490d8570821315c40708fb109ee092427782df1ad20fd438687a11e5602a47db80b5034e137c7828fb5021241fc082c4d9286103862cc82491e5613dc7db80b500de0b7c0828ead036e3ee42a281f11f660e8418a87130e2a1d643e791dd065a3ed407084df8356168a196c4f71f6e10342bf41f1893236ea0aacdb31e09041605481f1016a0414150815485bf09240f880a90d0e1a0c05a8157065a3cda124c0b7017202c429241f1815213dc7db849305be3ec426f82491ad25f5c38687150f5a1cd43d087cf266e3ecc2548fb91d5a07c493a8faf1e0a5f640848e5d0a1e3cac290c8d309b213b4a188fb48a1f1514201947f1f69092626f82df1f62124c05484f71f6e033c05a80dd01ca09246fb8f2b1f6612a47dc8ead0a8a06dc2908e5d0a1e1c6c39c927525163c12287c4f71f6e486c0d394371e09137e26f80e51e5609247d984a91f720584756424985be3ec406e8df7008a13dc7db83ef09264cdc3d787bb0e32092226fc2df1f6213dc7db8d6909be3ecc7dc899f0ae1137e2548f7c85bf124c27b8fb705be103c2068fb31f6a0e842548ead074635a47be80b9016e02c426f8f2b131a3fc226fcd69062a1c3439a883f24ea143a18acd6924ae03860708df685bf0c541868cef19e2426a0f8c1f11e56124c054935324ea0afc9968f0483e3124c05480b9016a02dc4c18df724ae1c3439a81f11d5a49d49d18f0483e302a416f8105249a07c45094315817202dc05885271f5e16640dc85651bee01fc24984f71f6e033c02f80391f7215140b598af0e1a1c4c39a88030eb20c54940904f09bd))))) (q (q (q (ReplayFast.packedGroup 6 0x15347db852722ba04066b482490ac900e602c8f051f72042405495ff21961c4c01c91591ad100e6084803880b34a14a1b8fbb038a3ee424b812f009a3ecc02d8fb1000214f40848f2b0aaa0e9c6b48189007e01ec11a870d0e261cd43f0813909a20afc23d8091025a06847cc8059012d01ee01f98ae809b016c7dc80010a7a0424026847b0912040403d8ead09325d9c3ee87ad0e6a0fdcadd92751f76146c7da407b8002013402d848902024c3c933847b1f620cec7dc853d021202a49de94b51e563c146318fbb2f5e05bc6b4803f01ae01d438787130f4a1d64167928107ce143a026c0a90aca0134000807b08923eda026cfb900b63ec408480a910ae37dc0268fb507da0414756943f1ad2494492b84ef0e1a124c24a87a1277a3eec6a58f2b03b2162a082c04d1f6a105405488571bee016c7d883ed1f72042424c9227235a1ecc26c90cb24ea4164782404d8152215c6fb807b1f6e0e1c7dc80010a7a04240268ead093204141b7854d1e5605e4ac08f0482f35214940404d80f63edc7dc805b1f620004084943f1ad2495c38687ad26163eec2a681d92a563cac26f804c820b3ee402d8fb1000214f40848499244e1ecc86587f324ea3c1407e947f1f7607140ff850880f73ee402d8fb1000214f4054840f0a4e03540d984391ad21f2c03d91492e2e3ab202dcfb9000214f408485531f6604147db83ff1bee016c7da81791ad2495c2778713092a12643ac8fbb1d5a15340ec8f2b2502145a0bcc105075a3eda02dc1051f6e0eb46b4834707f2473404683ff1bee154c7d9805b1f72042492b870d0e261cd43ac87e102f211ec1c283ab257a25ac07d80fd1d5a3c1424c927482f33ee4000853d02125d9c2688ead0926125407d93bd1f7651fc1b241058aa63ecc7dc81090152103c08287cb0f8e1c440fa8fb503ba37dc92b8d6900f645440bc8ead1e5612640db81d283bb0ff442b41058aa63ecc0ee81051f72103c21a805b000214f408483611ad20364166835d087237dc7da83e724ae0e1438983bb0eb21f842c2809709aa124c24a84991f763ab422d93bd06cb3c149408f2a86c310d400080a922a205e42ab41059f72103c054834716ae3ed40fa87cb06ba35a40bc83651e564a84082922886bb000429e80d9059a041421c41f59f7204248a487112b76124c2b88d690073495c01c41dd815207d4018834703ba3ed49508df707d609241c88d6883eb11ec7d9810901520d841c88d6903ea03647dc840f000214f416684391bee0f9c1ae4361890e11ec7d98fb9081e10d4000853d0212124c26887dd0fbe1eb43e595bb1f6a0e242888360871351a42aa436188565ca49e683e71bee035421c42498212495c38a87cf0e261d6406880010a7a10e4208840d1f763ed4a3f808d1e0a3e7c94082491e550b361ff8fb70152215c000853d01b203820ffc4d9034107d63e587110afd06ce000853d021207fa09ac3ad1ad103861f383fd09ca10e2006c0d10212495c00687131f761d6476a404d9e0a0114000853d02120014929925124ae0f9c7db8fb50e2610843ac92811e5615343af93bd0d765e54b6684b7095d001692b80d1230900060028001015201341fd8856809b000402683151ad101366fb8001000a10840708fb11f7a0e947d9833b009a086c6778cf1048a1d9c37f404d81a201bc08480a91ef235dc32b845d07ce08846a74005800a3ee201cc0391bed00167de80a9000a01ec6b480e11f623ed419e800102120e947d98415007237dc92b83ed09de1c3424984950f423eec1e2842503b25062002cfb501c23ec4000810901523ab400283a507623ee47d98d69093200fc27795bb1bee1ecc3db885721961c541f39275315e46b478281f51e5500167dc8005009a0164c1a40059d5a00040d980050926125c24c8fbb1f6610941d3813503125984369801a826b2d5c16690af073900167568fb50712042400083a71f6656ec3d990cb24ea3c140708fb103663fac0bc8f2b036e04d40028361080f0f9c1f692931bed0d86add87b30fc21ebc3d280e11f620cf408491ad06c21364109804909aa075428c43899d5a06cc084831d0e1a1cd493a8f051fd64a140c4431d9ad204242d2429987fe37da070c52500033edc0708fb90a8a3cac00082991f7503860008fbb01c20a660e780a903f104161f58df681c304147d8839101c1074e3d687350712004c09a40e19f6e3cac06d80011f7604147d8805b021235a401c8df703a6495c00681890e2a07643e7851f1f6a10340704039815244fa006c0db021200e492b870f0e261c643ac809526724a041f3850a80033edc7dc853f09f604147d8805b036604240068f2b214e3ab424b80011ad20e8c0bc84b114490006084800104ef154c7d941f589b2234a000c0d9038a00041fb9236801b3edc7dc853f09f604147d8805b036604240068ead092e07d45128feb09623c141d185992bfd07d60ef83910311074e0d981091fd616844e6400d9f6e036c2088fb90a7e04147d88109015201ec6b4805f03a6216c21c864507ce4a846fb807f24ae1c3414c800c83a7036c08487cb0e22495c91a8df71ef245547cf41059f723edc08480a9020a3eec29f841103ea3cac0e98ead00f635a40ffd7d70e2a1f3c29941d38376036c208853f0212125c20381ff0a1213640e98f052bfe1cfc3e7827683a7) (q (ReplayFast.packedGroup 6 0x3ee47db8fbb00263ed40008e5d00723ecc1c88fb107d201cc1f494c0807302a404381db085e033413f8f9e8007000472e81ab0005004e0008e5d007237dc04783fd1f620fec7db80131e0a03dc0548099000239747dc810900960132047c0391bee02a404e401380260402039c7a70f9648a2009c0731f6e00e46fb83bf22c235a406c801280e700e46fb83fb28a900e67dc80011cba042402080391e56034c0d5807300063eec210808f1e0a13b429a8fb108fa54ac75680f51f96364429e83e7285e0b7435994a2811f00e479580731f76000472e81ab00063ee407b81b5023e07640b6872f1b6a04e47d887550a6a1d0c30f40399f7202340008e5d0212023c6b480d124ae00e478281a9164e0624001812d1f6100e60478d6902123ee408b8fb324ae1c4c3f0870f0f4a1c343d683bf00723eec0008e5d09da041429a90b31f62124c23e833b244e0e342698363083a0f8a082c3bf011e00e47dd84ed1f72045c7d981cf08563edc0ce952b219204147564117877e023c01c8fbb039e35a408b8f0509da067a08bc34d000239740d48178811f023c1d3808f07463ec42148fb9000239747db800307de06a478290bd1d5a040406a8411092e062a047c3151f663ee40008e5d02123edc00181a91e0a42f47568105022e3eec29f808e822f13b421584eb219104160008e5d021214f404781019f7613b4ad2408f8932103c0e283f702021f7482684d480e70efc01c80011cba3ee408480d3037606ac2a0800303da0eb43ab8fb122924c2c08240399ad20344009cfb91f6a02340008e5d1ad200ec02f81090152004c7db853f082201d4c1d870d0e261c543d687350f721f843e7932708723ab41f38073022e3ec423e930b09a23ecc24994eb096e5d342ef84d925ee0ef42c885a7011e3efc066826d2e92141401c8935100501ce3f787ad082214fc7da8109085210b47d98fbf092a01cc2ca86071046135430486c30a0e0d048d190f2822f3ee40098fb70a7e35a420881090002397401d80750e2a1f3c21c83e7279613646b48fb91f6e000472e8109007601d438687ef0f5a14fc208983b0aa63ecc24a8823071e14242838343038e0daa047c0011cba072c0e881551e55004e0008e5d1ad200ec08480750e1a1eb42928fb91f624c2c21f400da36201d2002c39f1f65000e7cf80131ad20034047805d0002397408b80f71e0a022407a8ead001203cc0018fb701aa010408480a9000a495c1f383eb0e223ed41a38cdd08b608247dd8f9b0822064c79582812a9e3efc7d781c707bd023e001808f01522e64b278f9e822f000472e80410212004c6b4811724ad004e1c8800d9f6e3ec408480011cba3ee490d871b0e5e035423e920b002607c2001cfb701aa000472e804102123ee40018fb108fa486c0f8871b002608b2001c6451f6e000472e804100063ed41f5840d05bd000e0018fb90c8a3edc0008e5d008204240068fbb0a7e1044c1d8580801b000c7dc8fb7032a3cac2a2800d0b01065600183450b0205e604680011cba01040849257000a0f9c25b845b09b2062478240039f7219147db80d500023974020808f02123ecc20782df07ce0fac7da808d068e0654795817908b615d4bb695971e0a122c26c81a11ad2062400141a1868e0cac89985d7033105e67db8fb3081e3ee4322810901523eec29f983b087a35a43e383f702f23ab20cac40f0002397402082df07d63ed41f380d5021215149a687cd0eb207b494081bb1e0a116c7dd4193800239740d585430019062e03f80011cba042405480f5038a1c8cb53826d0e6e376c38c940b1e5506260008e5d035203dc3868741032a07040df8fbb1f5e10ac4c58f9e82f305cc20f416f9d5a05bc39780011cba03d40d58109075a3ec49058fb882df000472e871b28160fb40b74139800239740d280f702123ee409c920b1ad205be1d68fb082db02a46ad8421000239743a281931f3e266c13f8ef88273000472e81b51b6e3edc06b8b271f6214d426c8db2823f06d40008e5d01ee3ab408f8d6901ae472459387451f620654096c4d90a69047e0008ead1cba03dc08483ad1f62482c39587352f0a04161d38fb2820303d424d93ed281d03f624a8fb88073154c01c405b8002397408481d9039e07547568f2b1e0a06946dc4059afae468420140398002397401c8ead01ea3ec47db8fb9021214b4026cd692fae1c3c895945e807300e40e591b71f623edc29e81091ad25f5c38a83bd0f9e100c7da974d0ba20a4201ccf2b1f623ee40008e5d08fa00e4296818a8073000472e81092d6227240d28f04800302a4000805b1f6200e475680fb009a3edc2938059287e040202cd267277a155a026c04d1f6601641d383a50639016605480010892215c6fb87130eb200e4756853d021201647959281251e3c1202cc1cb02da1534a2c4039809a3ecc7dc80010a7a0424054803901fa3c1402c81051f6e0e9418e870d0e261cd43ac95ff1f7611242a688571e564a046fb410580b235a401c80fd1e0a01347d9805b1f6204240d997d708261c347df873524ee124c93a4059807202a408f91508073016478281bd007204146b48f2b009a3ecc02d8fb1000214f408480a9074e3edc29380db227e37dc02281a724410416795805b1f623ee4000853d021202a403d87130eb216a201cc05b1f62000405480391f76) (ReplayFast.packedGroup 6 0x475410a94ff07460dec3439025000625a4b78813f01f60142001c005042a53fc1d19025011600a4043800302ee4ff2008c01b0c85001600791d500220014bf78038800b004c1b4800512d5004e00891d50082004a023c01b0c710106921800f0073006c205832701420c7a009c005009e4a72008c005009e44d405889690b0e0014027913501620da44b54005801e129402791d500220e8c1b983770b0603b4009803b008200e489a82ff0c82001201cd1d5001e1294008837306ee160c0098041074603b4027803b075a124c09f807909625c8c3418047055e18e47e3804b000a18e4048800f237a4a8401c404b82fa0012023c13f006200a4017842b2796116c0234041809e0e8c01d80ed075a00c4014802f03220244020813f09625c8c157845b0d0610ac9e580478bde580a020c1910122013c89a90d5268e0bfc05c937f1fde0e2c2888554807700a4017905080733bd47ba803920b63a4411c8e1e800b005400240399f92419c2cb9054802b5c7c81a40138022068c00883a30b0603b41b983ad08e600c4014802f001e12948ea813f00f25e3c2589723002600542f796e6802b075422d861d259d004e0488191056a003c002971f206a10cc8c94011806200a401782b5002204fc00992f1204a42d400a85ef030900561d380291afd004e8ea801b23aa003c25282b50552490c04882930641004600782b50552129402791d5226a43540749243003659dc32e80911dea3fca006cdd1190d00260788b148007163c2c4837b083e02c44b44001800615cc0008e5d1f7211f408480051ad2004c7da8003007614a41fa8fb6800b14b4001c015000a3ecc0018f2b00263ed40008e5d021200247db8011215635a401d80d9001900460048fb7002a3ecc0098fb50a7a00448b08df701aa0facbed401180123edc0098fb51f6610540088d68801300540028fb300063cac0098fb50002397408480390a7a3ee400481731ad213bc6fb95bb07fe1ecc7d887e1265d00e600a80031e5600140098fb51f660cfc0008e5d021202a48558d6900763ee42778df72b76029c1ff87b30f4a3ec43f094c108fa0f9c26994fd012d00560018f2b000a072c05481f91f663ee424a8fbb00063cac00280131f6a105429e854d1f6e00446b48173001100460018f2b00263ed40008e5d021200ec06c805900ea3ec438a87cf08720f9c1f592871bed002600183051e5500167d98ead1d42004c7da8fb31d5a0014add80011cba03d40098fb5067e105408480a90f5e1ecc3dd90cb078e5f8ca0792752fb20afc7dd8f051f5e02244c0829b272900160008e5d1d5a004c7da8fb3082a04241f380051f620fb46fb92931ad23a8402392270f661edc865871501465a9a002cead000a3edc7d980091bee04d40098fb5021213dc7dc400980c200161f380131f6a000c79583eb07d237dc9438fb0800700240028fb70a86036c0098fb5082e000472e80031f62011c19e83e908721f2c3d394b31f71000e13b8005000637dc0048fb70a86036c0098fb501520cfc00a8fb11f7212544119149002100560098fb5067e00240028fb70a86036c20b83e908721f2c00a9149104500463e5804c800b3ee40098fb5010a00147d88009082e06ec00880571ad2000472e847d067a04241d38c631f65005607e80088023004400483f501fa3eca008c0a5002235a40008e5d000a3ec40238009021201d438987e11f721504997401180263ed40028fb1067a00240008e5d02120e9c7d987631f71001600880391e0a022400281d1026a004c7da8009082e06ec0008e5d021202a402f803b01ae01d438687130f5a1e8400a875904da07b4066842708463efc7d9833f2b765d9427e86110791001600480011cba042475680411ad200ec06b80750e1a0fdc002404180263ed40b78298807300240098fb50002397426d8db3026900460008e5d03560a62004c0131f6a002420a840d1f663edc008839f1f6100467dd80131f6a00242068fb708323efc7dc80011cba00e46b4803b315e1c3c3d2847d067a0d7c1f683c11bee36cc0438f0503aa00447cf403980263ed400484151f6610341d38fb6801300247df80391f5e06e47dc8fbb00263ed404280011cba02a40258d690076035cc5780650e2609d43ac8ddf0082016c0ea8df70a8a3c147db81a5164e0ffc7d8404b80123efc0548041229e37da020c00324f23e7a004c0391f5e06e47dc80131f6a02140008e5d04f200247d8804b1bee01040698003026a019602f8064809700e47d7827903723ee40098fb5010a000472e804b1ad2017c01d80d700cb44f4c57404b80123ec401c8faf04f23ee41d18fb300ca012c030c3ff1f6d012e0098fb5010a02a406d854500965e0a026c0e12541002601c8faf04f206e47dc80131f6a02140008e5d021211f402b8d6900e601840048ead00f637dc02680131f6a0cf40008e5d008e04241af87a30f521e8439883c5023213640d294b51e0901ee1f68d9080e7004c7da80851f7200e47d781b904f2015c6b4807301b60cb2039c0131f6a02140dc827900ae35a419e80011cba11f4023914d0f4e101c1af405780be035c89e807a809b0f9c949403980723e7c13f91951f7900e67dc80131f6a000472e810901523edc00180db0a8a37dc01c8d6900760164c578fb10e2a012e02b87cf01c2026a01cc0031bee))) (q (ReplayFast.packedGroup 6 0xad485241059496273c6df89e48207437c00d40f781ee2902080c9dd11c6271a07cc4370d2210ec84d870504d50286807816902d6058c7358f450ebe3b0a00bc0f923c627f400b8a052216276c01e832727ea28042ed80a081fb0dc4248844903de21e200bc0f9002e01e48f189fd2b7e27ec2ad807113ee191a00bc0f901fa27cc00b868f262627ea07ec691002f03f4500801713fe0acc37f880901f23bccbd885ff020227ea00bc0f9253203e400b85d913f5005e07e8a0101f21a3c2e989fd002e040c4fb8a888207156c07e8a01020627ccbd2930f077e0d6441487c30aed040e07e8a01086e48141ad89f51ce20a0a00bc0f90ba627f44e286a913e200dc36c89f71be64c441ea83d113ea4d744f98f990d9e12ec66c8d171a2a044408a8017056a087467540fd81f2176c07e4101a80a27f207ed29901f103eea4d948681f303e44218a030036281436a913881f3006c502916d140503de4f1822f147e03c611084a681db12cc19940e7861e01e2071c7831dbe2692070ccf50dfd037628691e081b70be409e403b803a00ea06cc56d203900360ec800c800f18b400340ad8d2202b206ac1c30c29034e112844281a3066c77d40cfa3c21b4c83c85570aa20ec41c140cd9f8219ec3ed40cbad2a440c90040a98fae1e7c9cd40a785263fa2052c7870419028e331955e8143164411797b71f89027618b955e81371b0c42188490eea1c1404ac26510f61922047c369271902261be895d2199011e915804680f70ccca33879680f301ec04480791729022603d8ae701122e7498980150d2211fcadf8b9e81131afc044407b80f62e74044c01b209a2e7a03dc2f90d5e0b840448b9517360a4c1108ff10ba62e5c03d8771173d022617c86af05c21764bce407b97364f9ca4c407980f22b9c8f18b9d00361a6c3618b9f2282213203ccae71c322e5a039c313198101c6430892b0a2a01c427a84f103921a0461740718a2a01c4a88801a80e31454216807300e202d41db801a80e3382c28a8ddb00e256a4ba240738a2a237c00d406d87ce025a034c56312a101961bb806480570a1c01540658b9a490a031c55b045e166c24c82c680c31b74982879f086a592c19c404f809e4b8a02fc3d9056e09ca02dc6810d1211b41744059ad5e1622028c2510901013e2eb87c10a9a35fcb5d8660809b283c04989d680975ad49be4049993e07a456e4047a6220d4a022c22f0001010e00d8cc0808329e43038a74807323c43b28797006b0914b928332802b00545848b6b061e1b6c01a95e7180100d600a8b0916d60c3c36d8035213645ac1998663049e09443cc8c050f025ed4b558974806b00545848b6b061e302c350955f22d617f41278251282a301200acb6b002a24c449a86db006a301c01c8c090d1a4c1c071904d30423bcc982869706720c44209970f2f0500e601a8c070db60be41498cf3213620941868313105a302c5d693c8806b1b6c01a89210b9e300460180378ab6191a01acc090036086460540158dae00d400a8b6b1242173c60088cf180500565b58931180e00dc00a8c08806f094436b868d2fd6214c36e9089260e038c98286030c0a424c40c877b0cda19c419c85e904ce0c2c0218862806b3024228801b1815005612885df052612d2008c0dd1be203a47c48f8707d6103407280cf008a005401a871d0f9e004201ac0dd1be2039478f80cf016a502c04a8e57034e012478040159f123e1c1f5840d09b250c43d087c700233e2c7c4985b087100362519762800b00342528005006a003400082bf0006124c044808b00fa021c0468e151b263f848158f1901a209bc00a80111da640d40de80f922b500560a28003001a129401b800101163f841378d93010e385406880891e32023481597ef00c647542498011002a0b5c7a884a9112e40c481984cd032d0046bf780bf017a003425291d5002100de046902b010e3854bf780bf011626647f88f51128a4a4449183eb2059003600280030926081c006859107324b7415f8379006e02240458087011a38546c98fe12056409c78c80d12eca10543d9914921964f0c76982e3203e06fcc304037801a15840028207137a4b72006c00528ba4d9405e8034800b000c002821529fe53dc1bd8039001a60d4081814900d9003601c800529fe159ca7b821500060034bc9967305b24aba006c00d006e4754005800529ee0644a7f8685257a000c8c88041017a02fc4d686430c1e1d72020c00529ee53fc01c92bd042a0dec01b896902924eec951403980060014a7f856729ee08f4bc99835257a08541bd8369006e00e48ea82ff2d7644c44b485ef29025a3a006c00526324af401b800b23aa5664614869100d2001410a837b29fe607400591d5006e27044b48be3257a32fca7b81910ace19fc34281490082032c1cb823b09725d2c219852300190106002821529ee53fc1bd800b23aa00dc4e0896902924eec95e919280731154a8297c5232500de8ea801a800b513c00240139a564f1a002c005257a475400584ac800b475495e8293008e4062001c0050006004c043808b26e200da009c005002600e41d1804102ee40942c44041800a00e420f80e7257a000c00591d500365becab28320807300142c74029ad020bd2009c005002601dc2c78589074650944b44013800a004c20f858e8027039c7f84003800a) (q (ReplayFast.packedGroup 6 0x2646eb818327a5018e35f801b209a3bc2013c02701da004403186d7260e5c1451140ed802203b4826888c81db538c031c01100c613148268c5880c7413452f4027a09a00447ca401d986212f45fc401187260ad400d86a90022070c1c986cb003a0be4038853d0d7e018c23d8b81289a174c07e80f72c360ec41d583a5088a03b424496a1004d03de00d801100c62e041c986a903861b2c2e980fd05f2513423d801d00e214f408186bf016202dc05a80b901f6098401990a101ca4d741ee80279a8e1e2416184cf0fba1eb4add802680c7006c35483930d960aac03140ed80361aa43659295247a43da050c7e30e65018e050806281cf156ca5d40a180360e4c17c88cd0021018e00881c300c601be1d8966480c70e4c00d801103860be415b86a90ba60d4408182932b7e29dc00e80711a8e0b0c01289f72bfa0184516402587c23ac200ec01b07260be48f183808023006cb8680ed0036442cadf90a502061aa4149801104360ae43c8915f003a009403180a1086e568c416882f100e1d9c98b8245049a08bc03789e4814302844ee8e19141102860f5957f23521e643328afa80c70094081801b2532442c85295bf0ba603b4008821b05721aa43c8915f003a0a4c0508a0b00c62f4a050c4372b4620b44178767049a01bc4788a4a80df01bc07380a0804b007400d910b2b7e004410d81032532174c01240e7ab660f62012c025149e32845a2957f21f641b2012c02514ae018eabf88f10f2d009607891a9045e07ac4f5401d803656fc08192990ba6442c00e8c8d1926386459d401d80364a6485295bf0ba603b4081801104361aa4885879122be0ae41498381004a006c9f3801c804b2cd451f8c89045e396c7d4815d1d55007634793170af22f3c33990531579004601280f70036442c8528063003a12440b881032532174c1c08293002207dcadf86df03f6039a012c01b22164294031801d092205c408192990ba60e041498011022a07dc07695bf03f6282c0128a0881ef040c00d910b2532174c1c0829300220454adf81f70f262a64347822119ce2a2200ec01101da006cadf81030526018c88592990ba60e04354801d0202041407b8109141a568c416880702220d6c52589e5045e33b407c4111942e519450c4109899255fc3cb879b100e1c14ad18c1128ca3062082c109020a28242648bb88213282c2648bba820b041470c89dc820b132470c8af4820303b400d92990ba656fc8858101179a2be470c8bce8203005400e8011003656fc08190a50526018c88592990ba60e0407b847d06b62cd451f8c89045e396c6b3817102c63aaa07bcd7b1f46090c7c1401d8022006c081829322164a642e983811a8d004600d90a5056e006c94c83a923ca0ec407680630ba656fc88581030d5212440088a7700390046088801b214a4794082806309224a641d483b101da56fc08182930ba6442c3549451002250ec5c6915f021257f400b80f702322a240804111803642948f2806309224a641d483b1020603b42e995bf22161aa415281f322be0072082c1cd2e9d007614981f7021257f400b8d81288100462ef806300364a641d491e5076203b4adf81030526442c2e983810d5254a4a2893dd07ba04440fb96cb0c66007481284b10bf214bc6ef810900220884082401d80361aa494c83a928a25b2c852806309220ec408180ed2216174c1c095bf22be00bc00e8147050e44d419291e50526004408b8fa31cd238147888fd71fea080417941179fb20b14110847d182256bc19b401180223e0a076c06300364a6433b801b22161aa407690a522be05c4adf87912532174c08182931c5a0e0408b411988c62912084c3cd1e8e3b140ac8e6c81db006c94c80ed00c619da076c01b214a0adc00d81f700c6442c94c85d30702040c4d283d901da0a344f58a57143a08bc7228f2d08fa3cca076c9a501da006cadf81f707b257f4031910b2532174c1c081030d520a4c0848a99044223c441686490c9e17f421a85452a220ed42708d0506a21284a81957c82130f647248f3f1aa23a5c7a38ce101ea517c98287310e265f5a076c01b03ee442cadf86df02120f64073ca3f0e96278c07380ec8213006c15b90a480c7006c85282b70036442c354810914ee4a641d083af0ba60e04adf810303ee0f64031812d023228b44f5811f14ad04b65258a2713ca047e1178e951e661264797411980c6046410d801b25320ebc88586a9021229dc0fb83d907560e841ac85d30702040c2be8805101a203c403877d10221f543b5882d026a04b44d28139023e286483689de827328a483689e0826b3db47b48f311d3a126432685971451018e00d86a9214a0464156834b00ba086c94c83af2216042453b81f707b20eac1ac85d32b7e040c1468a99079615f4402880d100e1df440887d5105a018c09a89a5025a403c6d08e8322aa035c31d81ab1c3904d600d95bf1532047c26e412d8afa203c3b595c120da11da031c0630a8a193a031c01b22161b7c031411f8036442c36f8d6d0976018e3a589e301ce1a94031411980364a641d7910b0d52042453b81f707b20e842e9838102321e4c16183ca8233040c149410980364a641d083af2216174c1c095bf02061aa4a2881092d960a4c08bc1f70f262a641108f011ac2214472b411583ee0a343c94111a1ee5b7426041098036) (ReplayFast.packedGroup 6 0x3e441bb9031215e0e642b0979d009e4924172825f1fe23f848aa93671c2a1d6c3869256802702dc2e685610d7216fca2485cb046e004cc1180bc80270e542b085cd0b7e52dcbf792cf00b2004c31184b6817b0e54a5b94eb271a0e8c2b085cd0b7e42bc1de837b057a004c4ce810701fe0b4c0c3804c816f02dc2e680bd2061031615f80f3020e042c07f8ed31e3239d40de815b0265023e2e6856101b252dc35c97ef248601640478d71133a213c1ab947b01a102f62e685612db20014005800f046e409c06c94b70d720afc00d83b907765fbc1b4837b1ae2004c4ce884f01e6041c0858bc11da63c6409b902a816f173400280b70ac2002c35c83950b724b2c818801b2fde25aa05bc56100161734a5b86b90b7e51242e5800f016e40c400d83bd2fde4b3c1bd8d71109e12da05bc39f2062490c00d40ada2fa01e2042c68f1e35020e11b862481030efc931406980220c9a022c011167d00be0348c87005e1abc17c82e1008900be0178a3d166601a4643804521de578463d8c37045e03c4639804f010631aa017cb3300d2321c17e90d718f608bc000975528ba08f4a31823f249e007c01780b7018e41fc5c9809906e901a64b980690d361a5c9af8b3318f60a841098c73001655942528cc52dbd01a6034821b019d01a605e868d010a3214034955722e501a62eb808118d601a49218bff06b2131c36080ad108502160408c6b1d1a10dc5e594b718f6031404d8c8081031bf4067821b0d86210c3ba808101f23204b678b928103021464280cf04361bf436188490e0a210c40386bf12e631cc0409345211a391c3248bff06b2156464085fd290e08242fa40f9819e086c0428c850dfa026a067c00b017b084c6394085809e31cc110804f18e61bf43618843100e4c5c7238c7b00aa3202040c081190d020e75c8b9281032ae404083f10511020626381e903590116149808501020114369408180220be459991e30105011600891e1008a478c63d40458b2201142ec813c808b004461b8a3d166604c402280811d75021600882fd20f21b3c59986ab010731ec9258b928103054c063987880f701ec437981b11865fbc4b6892705de374a03dc377010204ac091911b12d211ac03d408186ee293475e407d816207dc1498f4880f725ac2c6405188da123a026c04d143e1a4400b8011301a2992026c017002229948be8797009a415c528404d809a005c0088a65113e4b641be821b044a088c00c8051015e048c07c8a5c809b005c0088a6522fa1e5c189807d14a20134633807b0cc6093c20d955f0462297203fc6910db901f6110801114ca283c34789d70daa414a01ac01100fe020401a808310860214361869707e615a434c916d00fa258c4de800a80ff00d404188430d8619b48b6807f00221dbc4c84085810a020c42180352eee004447540858106210c8b680348107020c00881050109020e3ba803500fe020c005821b04c502163ba807f0106098a040c0cf006a0244040808501f64aac40e8821108a20243f5916d0d861b1c9d3801b06b2499c07e80bd12964a9c26586fd0a26228a07ec0350202131c008898881f702040418011136203ec01a40cf806a033c0408083002226c407dd16d10861e1c07d40cf802200d4040808500fe03f440e8821108a1f143f5916d0d861b1c4c8866f0d2e006c1f994b71252033c84189b912e2265c548898881fb00d4042807f010617a433686c328ce210a067c03501221584a7b85c924920214041825f1fca3c2ca668198817b00d4363801b00fa411201ac07f010600d407e8266806b00d408180bd0106077c0f481e30212033c8b58078819f02f401a81df020607a40f1810900fe020c067801111460c5c03d40cf817a077c067410991ae21dc067c2fd019d03f63bc879b067100d605e808100fe020c35780350c8a099c14987790f360ccc18682f905423adc7864035806a02f400880fd1242041604080830442264447e8105061103f64dc890b01fa0416385917c806b02f435782f9054201fc04182630eee1de43b3879b0069040e05e80832216229c8b588aa820300444a540fd8102020c184890a81f70c2448340bd80fe020c1338773212624440408083061200444df408d812e086cb3d406d811a09a4036408d80da086c00880bd0daa324456581e9011902f6036821b0d1a209442180bd002245b456540bd8d1a414a046c3392bf24f3a045c08b011a02f405f8f4e81f3023415340d18bea24542fc40b1acde34d2031cd7508a6018a001c6bb073203442e684a50ac252dcab2803b06d20dec06c8003000a431c4ce958905a20b5416c80b101764ea4258845d2232458a07bc23f058503b6708975b0aa101c6217925f0ba642fa031cd4902d63a8a02ec6d50661009e625831316f50076624821118e1006e048801d004e006c008805d00c6002c09491d104463c5a031c01d004e413462c8c4b1bca571202ed04d12c9006e00e80270d7e006c73395571d0d007607686bf003a006c02e806318b259448b6406380ba00742ae405d8d7e006c031904d158d007602e86d90dae046c038801c80c703b4031809704361afc346801b023641345579053178d03b625e805d1d0e58ac038957a80c728dc02ec6bf0036009c03181293026024415082f71dda122c10d83030d02124402e91c12cd60bc4b40814103f2)))) (q (q (ReplayFast.packedGroup 6 0x48ac0088051002248ac00f8371303652dc96c86bd04460894044895d003202bc1aa90ac80a72c5c0239311003e48ac0088531024e0bfc05881f71ead014605983e514e62cd458d81e9090900a676c8f5f02be367200fd31100a22c5c915801f018a036a00fc01f0892112c008922b162e00bc014868d1d32000a014c531005101461b8981b00a22aac96c4051a96e2c5c1b8922b0912016c96c401fa622014400f837100a6434c1da405386e21002028cb1723ca50a200fc783003e0dc420083d3162e50a48f2922b0d0a17d405489a48053049c03e401f80a20dc4247846d08025bd4a1483d301722c5c915801f04ae0b9c041401f8d02007c1078099016a00a2028c371091250a4029837108025bd41e980b9162e48ac340895d041e014c04c912500530144008802881530d2405483bc81731a2444c89ae80a31714028814e8057158c015405d94d2255c57c4059a55a613a02ac56300b20044bf781991fe248941978c1f1446152a015c0d10056095486c402f8172478c067805d002200bc02a80c916522fd4348847e8193033c008802f0daa032401b8b2a819300440178317013b1b54af34055802200bc02e8055019e02e4115809d0d26035436a80f301922caa079c011005e017402a80cf017208ac04e869301aa004401780d98daa00da06ac6d5146a31b4594831703c608bc38086691cb1027605c90eb002200bc02e80cf01aa03645958c770d42547c04e9629044231d42fe80f191b21e6a06cc0cf01b2386459740d980221dc401740d598de31b42558b28819f442c05c40c58d5e113a02ac0b900ba00440178ab1018a29bcb0f8293156a1dc402a8ab2818b017455880b91c32478c55940b981720174638868f0189032618b95e680bb02e4008802f0daa03240678ab7190601ec5fe869100ba0644a5b8bc920a6086ca2740cfab6e4c4c0648011005e1b5406a8ab5019e2fec61983232c7a28e206ad31301aa1a44008802f0bb2603423f973315c90356008802f22162c1c9fa91e317ed033e1498011005e1b54597831721360c9c67b40238d56008a064c0b900ca01ec5fe8691018b004401786d5104a1e5c8be8b90817b175c8fc40bb8b3a166c370918e81730044826802e816f044c60940b38d360afc10986c3109a1e7c0089393066502a62189216811f426410f408d819202e422c40478022011a043c1e301524e3a041d0e3211e5042016c011005901de86791c280cb175424f930080af015c622801118a61b5403b91170f2d015e02b8a29010606440328c4f009e004403b8c3b1b86314a041c01100ee314c3cf86d5262601fc5f5405780ae013c6278065052641e458e801105fa314c679847e80cb01940c8405780ae06440088a23293a01de0088c5322fa2df2032c00b043600445118c532562026c6264057955230ec0f483390f2e00441158c5317d61b54830405585f2174c7f840238ac20b6c2df401ba09615047b040038022000c8b686c30d321b1c00d8f950d2e314c335866d05ee00143238c4a80371b1c001801b0d861a5c8b6869918a601941098c4a80071b0c34b916d0046000c5c08055134e499c97a92df08ce1a4c337868d0542048c915836711262b4c88a8bab005e2f7485d8cb480ab008c915802324ce452c1b384fb0046000c5c0916d00aa510c017926706b24bd423386c30cde19ac336868d1c761c1c4c98bd90786085c6554055b032008a001d16d0022015402b80030075015e02a801100461b1c8b684cd00ae40141098a5280af000c02ac0110046119c36386c30d2e1a4c8b689a7192e084c2668ca514b6002c974820b0241008e36386c30d2e45b400880550d8e008c26582030105008e0088077004645b402b8c268107004403b802322da015c53140778d861a5c363916d04064faa02bc0110d8619ac33686c722da0e64bf585fd27b2035432393f280ab4fa40018035842651b401d40238022008c36386c30d2e1a648b68035003601546294035806a0e6401180572f2201da02bc4550ba258c4ac481fd009e015a03bc4550ba256240f792de80af44cc23896d2806b0044011804f0d861a5c335866d0d8e45b46528bab006a4fac93383591c7500d600886c30d2e45b4011804f194a19bc335868d0a2600bc0468ad305f6139a011c0110d8e008c00d86c30d2e1a64349916d1de241a44b28c53044e174430c873d0b960dfa011c011006a008c36186970d8e45b403b8c97099a015a03bc011000600d202bca5b134e090201ac0230d861a5c8b680350426329201dc213192100d6233914b0ba20e648df80d9010600ec0a58035017e21bc29b40358ba2119c85190b920ca57ea011c6c70d861a5c349916d00464fa40a280030ba20e648df80d9299202cc237907322c64b8405d863f00ee53a4b3683b90896548a009c03500ad003e01a8728800b17342b08589011e17342b080bd2db200148138013016e52dc2c8800f1b26033c213940306ee0a8cab190af20565d943db8715018a021c4af89471c2a12fc92b40c58b9a02f481385910026033c213808f296e500cab1902b2eca1ecc865837b06d21584b6c800f1b26036435c899d018a34aa067c5610b9a02f4b6c800f0775023e05e85cd011e4af205ec0130b9a158435c83950b724b2c05e97ef12d64af205ed38d0b9a16441d18d93002616e400082bf0486) (q (ReplayFast.packedGroup 6 0x31207cc0dd000603242ad80f9020a499c3e080d306b21b648f3410581ba000c064855b002260442bd91e7101e1b543cf810380920ce207cd2df0122119c07c80ff8252102207cd2df01ba006423380c900f61774008971101fe1b5407c8cd681ff000c07f8e4e81236064885800308ce4b7c095910b0246004408180b5012225340824103a2160a84081410581921a3c062c6ff1012499c1ac8dec8123004404880c48207004499a80c9020302f401b40ff86b2122207ec0930526334c82940fb8aa204ec070405581260152047c08f0c0201fa07cc07f012600d2066c4c30a020c5c06640f3800e122a074c4210e05038e36a88530fca04949d0869d077e5e2c06440af800e02ba070c4d90a75036e26c819e805f13cc01740d587aa00ba069c511005d02fe237802e80ef525c03b408d817e0232068c4bb056102ce0088c1480f74c4c03d409180225fd2045c4bb08f101661d880588103412424c8eda80b3115407486d324120eb43658681091a57841d3961f00ca004417e91ff02a207dc19380591db639e481f904920723d8423e80b280b34e4ca4a960b170a088425d8f9680633fe478784db1ff50076045801d0062024200ec019003900c600e8011016a01ec88e8002803b02043488059002202d4412879722fa00c2001c003003900b6001802c80f7000c03d40cf80064622026c003009901ce00180728087000c021404980060122064c00303210316001831e8187000cb0640bd8006591205cc00316b902de0019686816b000cacc40b3800649fa058c0031375027e00184d28137000c26a40978006135a04ac003170502460018bde811f000c5f0408b80062b5a040c003184101fe0018be280fb000c5db406d8006317a02ec003193d016e0018c2880b3000c5d7405580062d8a028c0031765012e0018b728077000c545403580062b72018c003197d00ae0018aa0804f000c612400b89f6153a003c469005d000e025802b05ee009c04880070ac6002c04b82232fde26f400880b52be6086c00188490e0a210c3e88775209a025405b402b8096001c1498003108a1a3407040078016025c0038091006a0ad403697ef0ac64bc42eb930d0062015401540318062034c8964035809e009e062804a8017012c001884d0f3e210c3f380110122084c00c800b0896009c02782c1006a00ec01792e309ce011c0ef84fb080a020402d403b88960f540238404806b4dec225801105ee5ef49c184e72ce2187403f91cf29be0142013c00b0096000c0088213017a009c56580b10075009e048800b009600d400880bd0032000c4258801108241ec10986bf00b201f4186871f011e009c28086e72d0901660258003109a1e7c05640358016012c001884d0f3e004410980bd2b25002e0258003108a001c35f82930016177468380588017004404880350116012c2b1800b137a28da01ac04b0006211401a802f0db2016634686fe806b0064826804b0006212c4008011000e024410980c3069e1a1460a80350076151c1ac810c8097012c36a8007002223a2025c04b0016086c00380112ae2024402c8b5114fa543c04d8843109a2d6c3ba879f009e02f49e7805c80b3012c005821b000e0044ab8809100b2013c05c809b19710166008804b0016086c00380910a56088c05a97ef2ae2016404f80b3017308bc8bf950e8167001c5698c9727d253d204fc95d1915016600395710d7e0bfc4ec8001045e325c52d84cd2995012e0088007042602cc9c987fd1681001e02580c9000e004404f40078426012c06480112726012c10980c9000e50cca9c40078096032400c80110122001c2b497fd0d6e0e64472862f00b2510c067405981221adc025821301920e6447285fd03ca006402c80350172131cb9383288173084caae8c10806b004401a405981221adc025821301920e6447285fd0022079402c884910821c1483d80b90426004483e883309f65f1c6e58ee3005d033e0178213272602cc5748b4914e62c2c6c786950516091c36284fb166a2c6c4f28399028501b6008821300da096a064c04b018b084c008800310861a3412c882481731924657404b8016173402582b52f39012e02580918022024400188430d1a51bc41240b795b63174613938f14c502d6112800a81632cc4426407d8006210483d8329221e527c2fe807c815f13c401740a9a61e00ba04cc2bf15be4f7a044c4b101070e942aa407f85ee1c7c03f97f503ad01fe20595370e3e08ccb2f407d84f600ba02dd2ed066901461ea8ed10bee423c055401d9592016c008805119622e8c00e917d301e1e5c5928c6680b70044028802f009a078c5d1949300b602dc884405b802201440178ba329260074a97910880a70c5c0d8405199622e8c0288c490daa45f43cb886d09f6014c23490611825014e8be87970f0e1e7c36a84f3031a5afc33486dc80a3524c5d18cb100a2323c8be8181195a1b6c4c787970f2a1e7c3c3907b2cb206440298ca90ad2016c1ed807f182611a418d8b470d7234ac86d92f5053a3124183869f031a4b4487e405ba512312434f90fd09f6256403f8c1280a71e5483d87971036138caac869f077e4a24624405186260ccc3ca907b0f2e1e1c3cf83130daa14f403f88251826198c33490fd2d7e13ec7d28ca6808f243c2ab401f8d1e56aa00cc0e3003e011c02982132622) (ReplayFast.packedGroup 6 0x3060489626817b000403b8aa327ea2a6a04cc09915be2c0a05cc04d03ed02de0008a9a816b10bc059c091073a480c02cc46b0911000e02c800280cb0194001407180e2000a058d5b7000502be08e8002815b578c00140abaac2000a054d1010005029ea558002814b475400140a3a1de000a050d0eb0005027e3658002812f1ab400140958bb6000a049c5d30005023e2ec800280ff000c8ea964880fb0ae401a407780022a7a03ac00114d501ce075807680db0ad401a406b88fa517c050809680d300dc193405d80ea4cf404f405b8006001c24483670122478c038974d015d015601180f2809f383c0e780e0804f478c0014023856e00d2000c001006e002400a802323560054280804d13be009c3ce40238022008c026c00305fa00d2011c037162a002400a800114423ae45ba4009800600dc0088023162a000401a82fd1442478c0f18131001201349eb82c6809b0044b0540238006004401b80010d3e008c01a82fd13be078cb05800323c62c3419a93f50f2a2c4483d8455001643f2011c003004600d417e91e3009a386450c404d800600048f1831703c604c49cd80cb0f321e04163822f16dd008e0008003062e008cb14803505fa1e6450b91e30f0204c474f8c0c8047000c18b869f0daa0044249806523c60a4caad93f7066617f42b58799259e1e04ba6909b0cd233ec24d82ca801f346485040018002008c026800f006e2c2a007c051182202cc18b83330f2e1e1ca8f8c0f27ee003c00a804f1d4e2db2007c00301660c5c0358c0d0ad21ab427f80bf0d160a74007404d80060004adb802397d200dc0018b0500ca2fbc0088bf30bb2547caad84ab17da17f401180568003000c026801500020bf417c868f00aa1b5423f808513bd0156001804d002a000417e801117e6288402786d901090146af08002809f000c8f086ad017e034c0ba404d809a013c00881e923f60ce471386d90ce658ac3cb8435086e201c5df80730aed013e026800300222fccaf08c26809b1b543b6404b8d3a1a7c02b4017b01a005a01ac003221601a40019525006a029a024c22f13de4fd44f5404380ae2c6461f806b188500e602b8b370a022d4201ac0032216000c008803523c22e1201ac003002200d42ed8001292a00e4115960b0976574201cc003006a176c0088001292a299c0fb829303d23cf201ac00300225cd45c28001292a00d400180112e6a2e140009495007a130c81840358456582c25d90308003000c3698037006a478ca2e85d92a4a00e40088e3527260004117872528ca201c416880f0f3e2e2201dc03700d100e601b8011064e000c7f49525052500de8858002806b000c00895250da2598c19382931fd20a4c008939304423dfa016c293006100ae01e960b14ce044c1624027898612fc00a401d898613f47b740058cae23b2001c00300f60012001c01d004e1b54001868f0dba1e7c45b802700061a3c07c4027802200dc0248035007201fc002809300561b64013939919963354079817b03ed00ae0168011006a000c01c802b00fd00de0088035000600e403f868f003a4b8c0ef80bd00fa21648d7874f005a024c1298301035d007601c8003006e027400e40398032001201bc01100061a3c1498037007201fc01680dc80731a3c02a4037802200d4189803a80571a3c8294027800a1b64054401d802201fc01a83330f2e1dd401693ce8027031c886400faa2e43a48df40058056001401386910022010c36a80512135001600e80050022016c025805d301a45f42fe8669164a1e5c0529414800b1a440028011006d001602780110d2202f483086ff0eca1e5c41687d3015a023c15080a3061a544c19c804d03d2078417b871f000a01f404a831908c20304241931b01921ae417682290c92092c3058012800b0c3438f82f7067200443488313200602c403684610182120c1ac800501924c143248413001e004c3e7824b049a10e41148593043652ec055858d0005001615086b9000a000c01680388147004405e909a809f1a4400880bd0dba1dec83087970226013c026408f81720cca027c011017a043c84d8339017206ac17b959d25b50076008801c806f00d4c06803a803b00ac01b80a3003a1a44aca8797009e1804047833903be4e0c02440ad83ce0ce2051c02b0146007201bc01d006e00ac051c05b0186017602580b70146603201bc01d0d2200dc300804fab2a57c201bc691003a00d403e86d704a251aa015c05d0056004405e804f000600dc0fe80c880bb0044015805d016a02b406297f3164902b602d8691104a1e5c081405d8056004402e805b0d2202b4bc596c501aa093c36c9089043653dc01640ad802200ac064855f0202000a02ec02b00ba02b42af8b24815b1b5405b909a80bb1b540158691104a1e5c02e978b0ad2035407180ac80bb0324015855f01b2000a015c02b164a017436a88250f2e033c8be803a819f01740158b250006015636a86dd0ef620943cb917d00aa4e72015c05d009e03f401580cf002a03e40f4844d1cfe44c4a408cc881fb0174027869101f31b54062c8250f2e45f419c803b03d201e202ec011006a004403f805b0d2202f403e980300ba013c016905280e70d64062405180e6014206ed05301fa542c67340c581aa1002048c07b018a4b7c048846701fd031606e800301921a3c07c802d0daa))) (q (ReplayFast.packedGroup 6 0xdc06a400b803a124c03a809b0fba1cd400540338022013401b80491ad6030c6b340238022013401b8a5b062e279a005c04d00a2025c0088037004e0c9c01e80231a825d446b5804914ae296c4f395d927ee10d400540238022013401b803d064e02942498075025e49d46a6802301124a1401940238a3a036c069401d8022013401b8075004e023c03f8009064e007401e808301225d6c0118d411a5e03d424c806b1b2e0e846ca401d802200dc1938075003a04bc04e805b097e2e1204ec023076500760088037064e01d4026801d097e2e146a080231c22006200ec011006e0c9c026801d00b63502041c011006e0c9c03a807f00120134013803d1b3a024424b84951a82365c708808281230044054407f804e025422a807f0a9d023e008804d004e005404784bf010329040408a48811f004401b80271886015c0108b188117518498b4081806e00844f1407b806e00844f04079806e027203bc69f0a020344045934906b210d443383b50fb2127203ac075052601dc0368d4680ef00dc01394631b0501d604a8da680e338644f74065804227aa002c00501b9018e00280bc805700140154015800a005202ec0052bf9016e002960a80b300148e34055800a02da027c0051431010e0028a20807f00144ef4031800a3032017c005183900b60028ae08053019404780088043004c1178317298e0b2443386791b8d006600c84751c9a05a46aa40199b3639dc7ae4001800a000455140098526004401b8327009a002401e8ffc801300640048113006e0044149803b14ce3ff200dc027006e346411f4009806e004400d8027000a01d403b8009095602da00ec03701d9006e002801503d60a4c0ab81f719c2337cad54019806e0a4c0528e6f202a00d4764816102c63d2c8ae8d86801f2bbc5da4007812e0a5c0174005802200dc007853d01720244007853d00b60064007853d064e00747ad801b012a0a3c0028021000e11acb6b80e90061007600e800f01222e1427e8054803b003c1938091003a03cc01a8029009e0c9c0078091003a03cc01a8029170a130c0f58f6e80533d6c01f802d0051007600783270122010c0ab944d003a3d6c01683d6803b0244021800f170a07ac00e4043801e0c9c027803f8a7a024423d8f5b208e3d7c0168d9d01ae006c1d58491206e00d401f808100b900b61d883ad2c76027a00dc01b2091003e0169495001e155c0488043013e02bc340803509120eb4031804f809a00f2021c02d01222e140139495001e4b8c2ab855100b20eac14783b10922001c00680fb018e0a54038400f805a52540488b85004e030402784890922028434086890196027c0f7807d079e346400783a501ed00ce6ce8d41264e34ba016c091006601ec0138057005a010c2ab8c391632310c34786a701624042021c0270122013c24880a10196028c021402d812200cc0138019064e01e41d5809507620a3c2488043000e11ac01a845701d202ac0ab83d70d92153401640ab804e00cc03c8091012a02a602b804d145a4fd45184079813e1a04011848a80670c9c048803300f2020401a849109160eac05540818032024404083a5012a4d8c1384081813e1a04244839f010240fa03cc32700f2154402c80a907560244057903f006a0202054c32700f2154402c80910922122401a8681000e027c07d80c7232a009c1d88071847e01f4161405981220e7c02c807080f3009c2a680c104e2108c05940338066009c03c854f016a028c067804f0769028e013854f016a013cb0d80e5076901e601983270182013c01380910912001c8b882eb016609c2019c557012200cc02dc2eb00a900ce0268091004e513403c86db064e09c402d803308ca02a459f829f014502a628182472eae3f0a051c091167e01ec01386a719224e1c64b409d8bfa004c01c80a301521b7c71a809c8153013452580a919120334028805681530254a824039808217f400980a30dbe2bac71a80950cb245f43ca907b0dbe027c04b869308aa00e487e4041802601040138b4c80830a4c36f8327002617f43008041004e38d2020c041004e2d02020cffd01262d2c199822101e1004e30380b1002600dc04a808f168a00dc05886070026025402689eb235202c401b8013012a16440f18040811b35848f283b1075e0ea46f88f891f06267c7c24013806e02ec2fe80510c1e02c4026808d0cb2196ca8280ef002502362c880a900a25d3404685f30ade0e72054c0650b2238c44f480a915fe014458f806516861964a828447167202cc2618205161d02ee05d86070162183c36a85fd018a00dc5a98b11282a4af4348824f04364222062c0d90162181c01b8b44817700dc048860701620a4c02689eb00f651345a28ec9202a05848d440a1ac760282009c5fd0cb61b7c06f922504fa004c14286e11f9d02c605883170d3a4fdcb148e19045e492c3cc8781102a0b1c05d849b00a201945bd40b1862e183c30393f7066638643cc8781102a08bc18b82c7025e13ec14982bf0d3a164436f80bb070e126c06280e101623152070c52b00763e82062c4b10189037601e960b09925252027c04d03ee008c245868101e60244008809f009e254a01ad743006903567318034819f05fc01a40cb82f600d2004c009154503262809494818b312c62384ab1635030e14a962e806708f411f803325a5) (q (ReplayFast.packedGroup 5 0xa403c40078052003c002801d0daa001c018801f0029001e014801d001e001436a8007191200d60428abc800f00a40078005003a00dc003802b80ae03340208440800f0074002800f006e1324015811314ea07ac0ab86a1062e4acc27d84ff017e001a015c01d000a003c36a84c9006e07ac1b691fb002f00a405f81eb02ae2d043508317256613ec003400f803a0036026802900ba005a002c01d000a004c026800f006a01fc006801b00a200ac03d4035809a00dc017803b00c900be014804d006e1b7c527942b27e900ae25d8076801f001400e802f001e01fc0158051012a013401b86df007a01a401a8e112eb6010c0b28f61007e3dca021c0370dbe39e4747803f81922e1201ec005001e025401e8243007e235403e881e807f0014007807f017100f60288095007a3ad40b18fcc807b013401b80351c22397c0b28f34801f00cc01d8221006e00cc00986df001e097201dc69d00264c6c416882f100e205415d9316806700a401b86df168a4e4c9fa402f80420072015c095006e5eda00ec00b003a00960148011006e2d249258ba4803b002c0088037003238647048a7c80330044026803700e1002e008802f0d2200dc5a88d811755001601d8005001614f4008804d006e006403a401b8022013401b8043009e008401f4005802200dc1938075006e002c29e8011009a001400d80951b3d006e03a8027006e518c00d800b0a7a0044026839b1d36355401985410a8a295c52d886913cd006e005853d0022013401b807500d2063c002801b00e635542a085451b3a3664bad93510149006e0268011001614f401b807500d200660028d788017004401b8027003a0144005800d003201a4a4a8d79002201340348037052a0e6c0244019802200dc19380270016003401b8011292a01340fb83d6801b0044026808080170074005801b00be00349c180252fa60062012c03700ea025c00880271a6e0f640b3807d03f6493cb8e8d4108be009402d401980520044026803700ea01a40a691f100b2006402d939301320d6c6ab81671a61003600e800b0036017c006803d008e072c0154047804e01ac6a0402b8052014401b8075007a025c008804d004e5d440a691f100b21e440358d9500ce11f4031400d805200f404b8011009a00dca4784490a3a34640238d3d029a47c400687912ee200ac6bc406b8052004401b8e3527260884045405f80a20a4a024d1f1003100960148011006e38d49c980e70131006e028829300ea04bc02f801b009201b4012404980ea0124014804d00fa0294008803727260884046401b809a006a02fc12f00bd01260978011006e0c9c04e403d809a) (ReplayFast.packedGroup 4 0x27000200a40038003002200dc0028c911c320112002c0290002001c001800f006e1b540108b35010a29c2001c005009a000c004400780160034001c0050006001a006c00500160134004c06f0011002e0148001009a002c36a8c89006a2902003c04d2cca0012000c027000e000400540078002009400c81eb2351000600080d9000d000600680510002004c00a802700ad004e013800d009a014400b853d00ae008c8ec92b6801b001400483a90002003400e801b003e004c34e86e310d620048cd401f801a001401480090752007400d8093006e00048cd87ff0ff21c1483d947d007219245a6401d805200240498037000200ac0048093009600dc0008013088200840f5961915c5006e27d84ff017e029a00bc00109920032003c037000e005c014804d13c9005e01480070002009c01c8b41088200cc0288b1a800f001c00b80cd004e008402b4017804e0084014801c800f00a40568051000e00bc00e40078002132405686a1062e00840f592b309fe005a000c0270036004400081eb00aa00dc009869d2c3200840164005804e00140038054803b01345254007800a001c03f801d006e1a4436a805300c22d32003c005003a003c003805100ae015400a8037166e021c55e40158882)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39538 : (runProg 6 (evenMask 217) (s39538,get4 s39538 0) p39538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h22 h28 h32 h46 h52 h54 h64 h84 h90 h94 h100 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u24 := (R u32 (R u22 (R u20 Z1193 20) 22) 32)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s39538 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R Z7711 u24 24),(R u1 Z3 1)⟩,⟨(R u1 Z814 1),(R Z4823 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5768,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2827,(R (R Z6982 u24 24) u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4010,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z4969 u78 78) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2159 u46 46),Z5834,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2956 121),(R Z7159 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4403 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,Z5462,Z1461,Z1461⟩,⟨Z2407,(R Z6515 u24 24),Z2407,Z2407⟩,⟨Z3328,(R Z7309 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z593,Z4662,Z593,Z593⟩,⟨Z1757,(R Z5556 u93 93),Z1757,Z1757⟩,⟨Z2590,(R Z6834 u24 24),Z2590,Z2590⟩,⟨Z3575,(R Z7513 u24 24),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3808,(R Z7742 u28 28),(R u65 Z23 65)⟩,⟨(R u22 (R u20 Z877 20) 22),Z4867,(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨(R u71 Z2007 71),Z5784,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2856,Z7038,Z2856,Z2856⟩⟩,⟨⟨(R u7 Z302 7),Z4046,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5019 u78 78),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2226,Z5854,Z2226,Z2226⟩,⟨(R u57 Z3031 57),Z7199,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z470,Z4535,Z470,Z470⟩,⟨Z1597,Z5478,Z1597,Z1597⟩,⟨Z2437,(R Z6720 u24 24),Z2437,Z2437⟩,⟨Z3384,(R Z7401 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4704,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u100 Z1847 100),(R Z5573 u93 93),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2642,(R Z6874 u108 108),Z2642,Z2642⟩,⟨Z3620,(R Z7579 u24 24),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,(R Z7787 u108 108),(R u1 Z40 1)⟩,⟨Z969,Z4884,Z969,Z969⟩,⟨Z2058,Z5800,Z2058,Z2058⟩,⟨Z2876,(R Z7066 u52 52),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z327 71),(R Z4114 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1352,(R Z5039 u78 78),Z1352,Z1352⟩,⟨Z2248,Z5872,Z2248,Z2248⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7241 u24 24),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z525,Z4578,Z525,Z525⟩,⟨(R u1 Z1674 1),Z5494,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2461,Z6755,Z2461,Z2461⟩,⟨Z3441,(R Z7437 u24 24),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),Z4732,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1873,Z5717,Z1873,Z1873⟩,⟨Z2662,Z6895,Z2662,Z2662⟩,⟨Z3672,Z7598,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R Z7842 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u22 Z1082 22),Z4901,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u57 Z2086 57),Z5817,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z7107 u24 24),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4356,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1381,(R Z5421 u93 93),Z1381,Z1381⟩,⟨(R Z2318 u46 46),(R Z6307 u24 24),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3231,(R Z7281 u52 52),Z3231,Z3231⟩⟩,⟨⟨Z553,Z4618,Z553,Z553⟩,⟨(R Z1735 u36 36),(R Z5538 u93 93),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2535 121),(R Z6795 u24 24),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3505,(R Z7459 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u32 Z761 32),Z4804,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1921,Z5750,Z1921,Z1921⟩,⟨Z2735,Z6932,Z2735,Z2735⟩,⟨Z3729,(R (R Z7650 u28 28) u52 52),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3778,(R Z7717 u24 24),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),Z4853,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5772,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2832,(R (R Z6990 u24 24) u52 52),Z2832,Z2832⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4020,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z4975 u78 78) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5838,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z2963 121),Z7166,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4408 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),Z5466,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2423,(R Z6535 u28 28),Z2423,Z2423⟩,⟨Z3339,(R Z7333 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z597 u108 108),Z4671,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1787 u36 36),(R Z5560 u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6838 u24 24),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3593,(R Z7517 u24 24),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3824,(R Z7754 u28 28),(R u65 Z28 65)⟩,⟨Z917,Z4871,Z917,Z917⟩,⟨(R u71 Z2016 71),Z5788,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2860,Z7044,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z314 7),(R Z4064 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1277 121),(R Z5024 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,Z5858,Z2233,Z2233⟩,⟨(R u121 Z3045 121),(R Z7213 u52 52),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u90 Z482 90),Z4551,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R (R Z1602 u93 93) u96 96),Z5482,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2441,Z6733,Z2441,Z2441⟩,⟨Z3390,(R Z7412 u24 24),Z3390,Z3390⟩⟩,⟨⟨Z657,Z4712,Z657,Z657⟩,⟨(R u100 Z1854 100),(R Z5579 u93 93),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2646,(R Z6883 u52 52),Z2646,Z2646⟩,⟨Z3637,(R (R Z7584 u24 24) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R (R Z7792 u52 52) u108 108),(R u1 Z45 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),Z4888,(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u100 Z2067 100),Z5805,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R Z7071 u24 24),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4316 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),(R Z5045 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2255,Z6041,Z2255,Z2255⟩,⟨Z3106,(R (R Z7246 u24 24) u52 52),Z3106,Z3106⟩⟩,⟨⟨Z535,Z4586,Z535,Z535⟩,⟨(R u65 Z1694 65),Z5498,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6762 u52 52),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3451,(R Z7441 u24 24),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z733 71),(R Z4741 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1897,Z5730,Z1897,Z1897⟩,⟨Z2693,(R Z6899 u52 52),Z2693,Z2693⟩,⟨Z3690,(R Z7625 u52 52),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3884,(R (R Z7849 u52 52) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R u22 Z1101 22) u30 30) u54 54),(R Z4955 u78 78),(R (R (R u22 Z1101 22) u30 30) u54 54),(R (R (R u22 Z1101 22) u30 30) u54 54)⟩,⟨(R u121 Z2115 121),Z5821,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2937 57),(R Z7120 u24 24),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4366,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1387,(R Z5425 u93 93),Z1387,Z1387⟩,⟨Z2332,(R Z6363 u28 28),Z2332,Z2332⟩,⟨Z3254,(R (R Z7288 u52 52) u108 108),Z3254,Z3254⟩⟩,⟨⟨Z561,Z4631,Z561,Z561⟩,⟨(R u100 Z1741 100),(R Z5543 u93 93),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2544 121),(R Z6808 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3512,Z7469,Z3512,Z3512⟩⟩,⟨⟨(R u32 Z774 32),Z4809,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1925,Z5755,Z1925,Z1925⟩,⟨(R Z2744 u54 54),(R Z6936 u28 28),(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3738,(R (R Z7688 u24 24) u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R (R Z7725 u24 24) u52 52),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z4859,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1986 7),Z5776,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2838,(R Z6996 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u22 Z263 22),Z4028,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5003 u78 78),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5842,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7172 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z447,(R Z4415 u93 93),Z447,Z447⟩,⟨(R u32 Z1555 32),Z5470,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2428,(R (R Z6563 u28 28) u52 52),Z2428,Z2428⟩,⟨Z3353,(R Z7345 u24 24),Z3353,Z3353⟩⟩,⟨⟨Z609,Z4691,Z609,Z609⟩,⟨Z1791,(R Z5564 u93 93),Z1791,Z1791⟩,⟨Z2613,(R Z6845 u28 28),Z2613,Z2613⟩,⟨Z3610,(R (R Z7529 u28 28) u52 52),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R (R (R Z7764 u28 28) u52 52) u108 108),(R u65 Z32 65)⟩,⟨Z943,Z4875,Z943,Z943⟩,⟨(R u71 Z2022 71),Z5792,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2865,Z7052,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z318 71),(R Z4084 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5030 u78 78),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R Z2237 u108 108),Z5862,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u121 Z3055 121),(R Z7223 u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z503,Z4561,Z503,Z503⟩,⟨(R u32 (R (R (R Z1627 u24 24) u28 28) u30 30) 32),Z5486,(R u32 (R (R (R Z1627 u24 24) u28 28) u30 30) 32),(R u32 (R (R (R Z1627 u24 24) u28 28) u30 30) 32)⟩,⟨Z2448,Z6740,Z2448,Z2448⟩,⟨Z3417,Z7418,Z3417,Z3417⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4719,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u100 Z1863 100),(R Z5583 u93 93),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2652,Z6887,Z2652,Z2652⟩,⟨Z3645,(R Z7589 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R Z7821 u52 52),(R u65 Z65 65)⟩,⟨(R u22 Z1032 22),Z4892,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2071,Z5809,Z2071,Z2071⟩,⟨Z2910,(R Z7078 u108 108),Z2910,Z2910⟩⟩,⟨⟨(R u7 Z335 7),Z4338,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,(R Z5049 u78 78),Z1369,Z1369⟩,⟨(R Z2264 u36 36),(R Z6057 u24 24),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7254 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z543,Z4594,Z543,Z543⟩,⟨(R u65 Z1701 65),Z5502,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z6782 u24 24),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3458,(R Z7446 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z742 71),(R Z4746 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1902,Z5736,Z1902,Z1902⟩,⟨(R u100 Z2698 100),Z6919,(R u100 Z2698 100),(R u100 Z2698 100)⟩,⟨Z3708,(R Z7632 u52 52),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z3974 u78 78),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u7 Z1143 7),(R Z4959 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2123 121),Z5826,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2941 57),(R Z7128 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z386,(R Z4384 u93 93),Z386,Z386⟩,⟨Z1391,(R Z5429 u93 93),Z1391,Z1391⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6411 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7294,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z575,Z4647,Z575,Z575⟩,⟨(R u100 Z1749 100),(R Z5547 u93 93),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 Z2551 121),Z6815,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3524,(R (R Z7484 u52 52) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z802,(R Z4815 u93 93),Z802,Z802⟩,⟨(R (R Z1945 u46 46) u54 54),Z5759,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2764,(R Z6948 u24 24),Z2764,Z2764⟩,⟨Z3753,(R (R (R Z7695 u24 24) u28 28) u52 52),Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R (R Z7732 u24 24) u52 52),(R u65 Z19 65)⟩,⟨Z859,Z4863,Z859,Z859⟩,⟨(R u7 Z1993 7),Z5780,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2852,Z7017,Z2852,Z2852⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4038,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5014 u78 78),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2198,Z5848,Z2198,Z2198⟩,⟨(R u57 Z3021 57),(R Z7192 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z462,Z4514,Z462,Z462⟩,⟨(R u32 Z1562 32),Z5474,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2432,Z6713,Z2432,Z2432⟩,⟨Z3373,(R (R Z7360 u28 28) u52 52),Z3373,Z3373⟩⟩,⟨⟨Z638,Z4696,Z638,Z638⟩,⟨(R u100 Z1799 100),(R Z5568 u93 93),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2635 u52 52),Z6851,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3616,(R Z7566 u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R Z7774 u52 52),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),Z4880,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2052 u36 36),Z5796,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2872,(R Z7058 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u71 Z322 71),(R Z4102 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u90 Z1328 90),(R Z5035 u78 78),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2241,Z5867,Z2241,Z2241⟩,⟨(R u121 Z3059 121),(R Z7234 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z518,Z4570,Z518,Z518⟩,⟨(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),Z5490,(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64)⟩,⟨Z2452,Z6750,Z2452,Z2452⟩,⟨Z3425,(R Z7424 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),Z4727,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5711,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2658,(R Z6891 u28 28),Z2658,Z2658⟩,⟨Z3661,(R (R Z7593 u28 28) u108 108),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R Z7830 u52 52),(R u65 Z69 65)⟩,⟨(R Z1072 u86 86),Z4896,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u100 Z2075 100),Z5813,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R Z2925 u118 118) u128 128),(R Z7093 u52 52),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4344,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,(R Z5054 u78 78),Z1375,Z1375⟩,⟨Z2295,(R Z6155 u108 108),Z2295,Z2295⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7262,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z547,Z4603,Z547,Z547⟩,⟨Z1712,Z5506,Z1712,Z1712⟩,⟨Z2507,Z6788,Z2507,Z2507⟩,⟨Z3472,(R (R Z7451 u28 28) u52 52),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z749 71),(R Z4750 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1911,Z5742,Z1911,Z1911⟩,⟨(R u100 Z2706 100),Z6923,(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3719,(R (R Z7639 u24 24) u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3992,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u7 Z1149 7),(R Z4963 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2131,Z5830,Z2131,Z2131⟩,⟨(R u57 Z2946 57),(R Z7143 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4396 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1424 90),Z5457,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2347 u125 125),(R Z6503 u24 24),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3319,Z7298,Z3319,Z3319⟩⟩,⟨⟨Z583,Z4654,Z583,Z583⟩,⟨(R u100 Z1753 100),(R Z5552 u93 93),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6830 u24 24),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3531,(R Z7491 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4819 u93 93),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1951,Z5764,Z1951,Z1951⟩,⟨(R (R Z2770 u118 118) u125 125),Z6965,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3758,(R Z7699 u24 24),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R (R Z7714 u24 24) u108 108),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4824 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1973 u118 118),Z5769,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2828,(R Z6983 u24 24),Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4012,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z4971 u78 78) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2161 u46 46),Z5835,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2957 121),(R Z7163 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4404 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1464,Z5463,Z1464,Z1464⟩,⟨Z2413,(R (R Z6517 u24 24) u108 108),Z2413,Z2413⟩,⟨Z3333,(R Z7310 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z594 u108 108),Z4666,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1758,(R Z5557 u93 93),Z1758,Z1758⟩,⟨Z2596,(R (R Z6835 u24 24) u108 108),Z2596,Z2596⟩,⟨Z3579,(R Z7514 u24 24),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3809,(R Z7743 u28 28),(R u65 Z25 65)⟩,⟨(R u90 Z899 90),Z4868,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u71 Z2010 71),Z5785,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2857,Z7040,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z304 7),Z4047,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5020 u78 78),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2228,Z5855,Z2228,Z2228⟩,⟨(R u57 Z3032 57),(R Z7200 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u90 Z476 90),Z4536,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1598,Z5479,Z1598,Z1598⟩,⟨Z2438,(R Z6727 u108 108),Z2438,Z2438⟩,⟨Z3385,(R Z7407 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z651 u93 93),Z4706,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u100 Z1848 100),(R Z5575 u93 93),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2643,Z6875,Z2643,Z2643⟩,⟨Z3632,(R Z7580 u24 24),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,Z7788,(R u1 Z41 1)⟩,⟨(R u20 Z973 20),Z4885,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2059,Z5801,Z2059,Z2059⟩,⟨Z2877,Z7068,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z328 71),(R Z4116 u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,(R Z5040 u78 78),Z1358,Z1358⟩,⟨Z2249,Z5955,Z2249,Z2249⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7243 u24 24),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z526,Z4580,Z526,Z526⟩,⟨(R u1 Z1675 1),Z5495,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2463,Z6759,Z2463,Z2463⟩,⟨Z3443,(R Z7438 u24 24),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R Z4736 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1879,Z5718,Z1879,Z1879⟩,⟨Z2663,Z6896,Z2663,Z2663⟩,⟨Z3675,Z7602,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R Z7843 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),Z4902,(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨(R u57 Z2089 57),Z5818,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2933 57),(R Z7114 u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4358,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1384,(R Z5422 u93 93),Z1384,Z1384⟩,⟨(R Z2319 u46 46),(R Z6309 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3232 u64 64),Z7284,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z555,Z4619,Z555,Z555⟩,⟨(R Z1736 u36 36),(R Z5540 u93 93),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2538 121),(R Z6802 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3508,Z7463,Z3508,Z3508⟩⟩,⟨⟨(R u32 Z770 32),Z4806,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1922,Z5752,Z1922,Z1922⟩,⟨(R Z2740 u54 54),Z6933,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3732,(R Z7671 u52 52),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3780,(R (R Z7719 u24 24) u108 108),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z4854,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,Z5773,Z1977,Z1977⟩,⟨Z2833,(R Z6992 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4022,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z4977 u78 78) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5839,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z7168 u52 52) u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4411 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),Z5467,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2425,(R Z6543 u28 28),Z2425,Z2425⟩,⟨Z3341,(R Z7341 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R Z598 u108 108),Z4674,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1788 u36 36),(R Z5561 u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2610 u122 122),(R Z6839 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3594,(R (R Z7518 u24 24) u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3825,(R (R Z7757 u28 28) u52 52),(R u65 Z29 65)⟩,⟨(R u20 Z922 20),Z4872,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2018 71),Z5789,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2862,Z7047,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4067 u78 78) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5026 u78 78),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2234,Z5859,Z2234,Z2234⟩,⟨(R u121 Z3046 121),(R Z7216 u24 24),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u90 Z486 90),Z4554,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1603 u93 93) u96 96),Z5483,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2443,(R Z6737 u24 24),Z2443,Z2443⟩,⟨Z3412,(R Z7413 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z663,Z4714,Z663,Z663⟩,⟨(R u100 Z1856 100),(R Z5580 u93 93),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2647,Z6884,Z2647,Z2647⟩,⟨Z3641,(R (R Z7586 u24 24) u52 52),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R Z7794 u52 52),(R u65 Z62 65)⟩,⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),Z4889,(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,⟨(R u100 Z2068 100),Z5806,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),(R Z7072 u28 28),(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4330,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),(R Z5046 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2258,Z6043,Z2258,Z2258⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z7247 u24 24),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z538,Z4587,Z538,Z538⟩,⟨(R u65 Z1695 65),Z5499,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6764,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3452,(R (R Z7442 u24 24) u52 52),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z736 71),(R Z4742 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1898,Z5731,Z1898,Z1898⟩,⟨Z2694,Z6900,Z2694,Z2694⟩,⟨Z3691,(R Z7627 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3885,(R Z7852 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R (R u22 Z1102 22) u24 24) u30 30) u54 54),(R Z4956 u78 78),(R (R (R (R u22 Z1102 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1102 22) u24 24) u30 30) u54 54)⟩,⟨(R u121 Z2117 121),Z5822,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2938 57),(R Z7123 u24 24),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4367,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1388,(R Z5426 u93 93),Z1388,Z1388⟩,⟨Z2334,(R Z6387 u108 108),Z2334,Z2334⟩,⟨Z3256,(R Z7289 u108 108),Z3256,Z3256⟩⟩,⟨⟨Z564,Z4642,Z564,Z564⟩,⟨Z1743,(R Z5544 u93 93),Z1743,Z1743⟩,⟨(R u121 Z2547 121),Z6809,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3515,(R Z7472 u52 52),Z3515,Z3515⟩⟩,⟨⟨(R u32 Z777 32),Z4810,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1928,Z5756,Z1928,Z1928⟩,⟨Z2757,Z6937,Z2757,Z2757⟩,⟨Z3739,(R (R Z7690 u24 24) u28 28),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3786,(R (R Z7727 u24 24) u108 108),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),Z4860,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1987 7),Z5777,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2843,(R (R Z6997 u28 28) u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u22 Z267 22),Z4030,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5008 u78 78),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2189,Z5844,Z2189,Z2189⟩,⟨Z3018,Z7188,Z3018,Z3018⟩⟩,⟨⟨Z453,(R Z4416 u93 93),Z453,Z453⟩,⟨(R u32 Z1557 32),Z5471,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2429,(R Z6567 u28 28),Z2429,Z2429⟩,⟨Z3355,(R (R Z7349 u24 24) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z620,Z4692,Z620,Z620⟩,⟨(R u100 Z1793 100),(R Z5565 u93 93),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2626,(R (R Z6846 u28 28) u52 52),Z2626,Z2626⟩,⟨Z3613,(R Z7555 u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R (R Z7766 u28 28) u52 52),(R u65 Z33 65)⟩,⟨Z954,Z4876,Z954,Z954⟩,⟨(R u71 Z2023 71),Z5793,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2866,Z7054,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z319 71),(R Z4092 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 Z1322 90),(R Z5031 u78 78),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2238 u108 108),Z5864,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u121 Z3056 121),Z7224,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z514,Z4562,Z514,Z514⟩,⟨(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64),Z5487,(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64)⟩,⟨Z2449,(R Z6744 u108 108),Z2449,Z2449⟩,⟨Z3420,(R Z7419 u108 108),Z3420,Z3420⟩⟩,⟨⟨Z705,Z4722,Z705,Z705⟩,⟨(R (R u100 Z1865 100) u108 108),(R Z5584 u93 93),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2655,Z6888,Z2655,Z2655⟩,⟨Z3647,(R Z7590 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,Z7824,(R u65 Z66 65)⟩,⟨Z1049,Z4893,Z1049,Z1049⟩,⟨Z2072,Z5810,Z2072,Z2072⟩,⟨Z2911,Z7079,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z336 7),Z4340,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1370,(R Z5050 u78 78),Z1370,Z1370⟩,⟨(R Z2266 u36 36),(R Z6059 u24 24),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R Z7255 u28 28) u52 52),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z544,Z4595,Z544,Z544⟩,⟨(R u65 Z1703 65),Z5503,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6783 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3469,(R Z7447 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z745 71),(R Z4747 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1903,Z5738,Z1903,Z1903⟩,⟨(R u100 Z2700 100),Z6920,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3710,(R (R Z7633 u24 24) u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z3976 u78 78),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u7 Z1145 7),(R Z4960 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),Z5827,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2942 57),(R (R Z7133 u28 28) u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z387,(R Z4386 u93 93),Z387,Z387⟩,⟨Z1392,(R Z5430 u93 93),Z1392,Z1392⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6493 u24 24) u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7295,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z577,Z4648,Z577,Z577⟩,⟨(R u100 Z1750 100),(R Z5549 u93 93),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2556,(R Z6818 u24 24),Z2556,Z2556⟩,⟨Z3527,(R Z7486 u52 52),Z3527,Z3527⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4816 u93 93),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5760,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6957 u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3754,(R (R Z7696 u24 24) u28 28),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R Z7734 u28 28),(R u65 Z20 65)⟩,⟨Z864,Z4864,Z864,Z864⟩,⟨(R u7 Z1995 7),Z5781,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2853,(R Z7020 u52 52),Z2853,Z2853⟩⟩,⟨⟨(R Z295 u78 78),Z4040,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5016 u78 78),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2207,Z5849,Z2207,Z2207⟩,⟨(R u57 Z3022 57),Z7193,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z464 u26 26),Z4516,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1566,Z5475,Z1566,Z1566⟩,⟨Z2433,Z6715,Z2433,Z2433⟩,⟨Z3375,(R Z7381 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4698,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1805,(R Z5569 u93 93),Z1805,Z1805⟩,⟨(R Z2637 u52 52),(R Z6852 u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3617,(R Z7568 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3837,(R Z7778 u108 108),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),Z4881,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2053 u36 36),Z5797,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2873,Z7059,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z324 71),(R Z4103 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5036 u78 78),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2243,Z5868,Z2243,Z2243⟩,⟨(R u121 Z3060 121),(R (R Z7238 u24 24) u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z519,Z4571,Z519,Z519⟩,⟨(R u1 Z1663 1),Z5491,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2453,Z6751,Z2453,Z2453⟩,⟨Z3427,(R Z7430 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),Z4729,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u100 Z1869 100) u108 108),Z5712,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2659,Z6892,Z2659,Z2659⟩,⟨Z3663,(R Z7594 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3877,(R Z7832 u52 52),(R u65 Z70 65)⟩,⟨(R (R Z1073 u86 86) u93 93),Z4897,(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2076,Z5814,Z2076,Z2076⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z7096 u24 24),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4346,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1376,(R Z5055 u78 78),Z1376,Z1376⟩,⟨Z2310,Z6173,Z2310,Z2310⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7263 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z548,Z4612,Z548,Z548⟩,⟨Z1729,Z5507,Z1729,Z1729⟩,⟨(R u57 Z2509 57),(R Z6789 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3498,Z7456,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z751 71),(R Z4799 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1914,Z5745,Z1914,Z1914⟩,⟨(R u100 Z2709 100),Z6925,(R u100 Z2709 100),(R u100 Z2709 100)⟩,⟨Z3722,(R (R Z7641 u24 24) u52 52),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z3994 u93 93),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1158 71),(R Z4964 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,Z5831,Z2136,Z2136⟩,⟨(R u57 Z2947 57),Z7144,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4398 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1430,Z5458,Z1430,Z1430⟩,⟨Z2401,(R Z6505 u24 24),Z2401,Z2401⟩,⟨Z3321,Z7300,Z3321,Z3321⟩⟩,⟨⟨Z584,Z4655,Z584,Z584⟩,⟨(R u100 Z1754 100),(R Z5553 u93 93),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2585 u54 54),(R Z6831 u24 24),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3534,Z7492,Z3534,Z3534⟩⟩,⟨⟨(R Z809 u96 96),(R Z4820 u93 93),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1954,Z5765,Z1954,Z1954⟩,⟨(R Z2771 u125 125),(R Z6967 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3759,(R Z7702 u24 24),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,(R Z7715 u24 24),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R Z4825 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5770,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2829,(R Z6984 u24 24),Z2829,Z2829⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4014,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z4972 u78 78) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2162 u46 46),Z5836,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2961 121),Z7164,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4406 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u30 30),Z5464,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2420,(R (R Z6519 u24 24) u108 108),Z2420,Z2420⟩,⟨Z3335,(R Z7322 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z595 u108 108),Z4668,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1763,(R Z5558 u93 93),Z1763,Z1763⟩,⟨Z2602,(R Z6836 u24 24),Z2602,Z2602⟩,⟨Z3589,(R Z7515 u24 24),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3818,(R Z7751 u28 28),(R u65 Z26 65)⟩,⟨(R u90 Z910 90),Z4869,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2012 71),Z5786,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2858,Z7041,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z305 7),(R Z4062 u78 78),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5022 u78 78),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2230,Z5856,Z2230,Z2230⟩,⟨(R u57 Z3033 57),(R Z7204 u24 24),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 Z480 90),Z4546,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5480,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2439,Z6731,Z2439,Z2439⟩,⟨Z3386,Z7408,Z3386,Z3386⟩⟩,⟨⟨Z653,Z4707,Z653,Z653⟩,⟨(R u100 Z1850 100),(R Z5576 u93 93),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2644,(R Z6878 u108 108),Z2644,Z2644⟩,⟨Z3633,(R Z7581 u24 24),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R Z7789 u52 52),(R u1 Z42 1)⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),Z4886,(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,⟨(R u100 Z2061 100),Z5802,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2878,Z7069,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z329 71),(R Z4118 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1359,(R Z5041 u78 78),Z1359,Z1359⟩,⟨Z2252,(R Z5987 u24 24),Z2252,Z2252⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7244 u24 24) u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z529,Z4582,Z529,Z529⟩,⟨(R u65 Z1689 65),Z5496,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R Z6760 u108 108),Z2472,Z2472⟩,⟨Z3445,(R Z7439 u24 24),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4737 u78 78) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1893,Z5723,Z1893,Z1893⟩,⟨Z2664,(R Z6897 u108 108),Z2664,Z2664⟩,⟨Z3677,(R Z7603 u52 52),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R (R Z7844 u52 52) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R (R u22 Z1098 22) u24 24) u30 30) u54 54),Z4903,(R (R (R (R u22 Z1098 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1098 22) u24 24) u30 30) u54 54)⟩,⟨(R u57 Z2095 57),Z5819,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2935 57),(R (R Z7118 u24 24) u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4362,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1385,(R Z5423 u93 93),Z1385,Z1385⟩,⟨(R Z2320 u46 46),(R Z6341 u52 52),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3233 u64 64),(R Z7285 u52 52),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z557,Z4620,Z557,Z557⟩,⟨(R u100 Z1739 100),(R Z5541 u93 93),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2541 121),(R Z6804 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3509,(R Z7464 u108 108),Z3509,Z3509⟩⟩,⟨⟨Z771,Z4807,Z771,Z771⟩,⟨Z1923,Z5753,Z1923,Z1923⟩,⟨(R Z2741 u54 54),Z6934,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3733,(R Z7676 u52 52),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3782,(R (R Z7721 u24 24) u52 52),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),Z4856,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),Z5774,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2834,(R Z6993 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4024,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z4978 u78 78) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5840,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7169 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z436,(R Z4412 u93 93),Z436,Z436⟩,⟨Z1553,Z5468,Z1553,Z1553⟩,⟨Z2426,(R (R Z6553 u28 28) u108 108),Z2426,Z2426⟩,⟨Z3351,(R (R Z7343 u24 24) u28 28),Z3351,Z3351⟩⟩,⟨⟨Z599,Z4686,Z599,Z599⟩,⟨(R Z1789 u36 36),(R Z5562 u93 93),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6841 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3595,(R (R Z7520 u24 24) u52 52),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3827,(R (R Z7761 u28 28) u52 52),(R u65 Z30 65)⟩,⟨(R u20 Z924 20),Z4873,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u71 Z2019 71),Z5790,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2863,(R Z7049 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4068 u78 78) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u90 Z1316 90),(R Z5027 u78 78),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2235,Z5860,Z2235,Z2235⟩,⟨(R u121 Z3047 121),(R Z7217 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4556,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1604 u96 96),Z5484,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2444,(R Z6738 u28 28),Z2444,Z2444⟩,⟨Z3413,Z7415,Z3413,Z3413⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4716,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u100 Z1857 100),(R Z5581 u93 93),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2649,Z6885,Z2649,Z2649⟩,⟨Z3642,(R Z7587 u24 24),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,Z7809,(R u65 Z63 65)⟩,⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),Z4890,(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,⟨(R u100 Z2069 100),Z5807,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R (R Z2903 u24 24) u52 52) u64 64),Z7073,(R (R (R Z2903 u24 24) u52 52) u64 64),(R (R (R Z2903 u24 24) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4332,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1366 u28 28),(R Z5047 u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2261,Z6047,Z2261,Z2261⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7248 u28 28),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z540,Z4590,Z540,Z540⟩,⟨(R u65 Z1698 65),Z5500,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2489,Z6770,Z2489,Z2489⟩,⟨Z3454,(R Z7443 u24 24),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z739 71),(R Z4744 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1899,Z5732,Z1899,Z1899⟩,⟨(R u100 Z2695 100),(R Z6906 u24 24),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3692,(R (R Z7628 u52 52) u108 108),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3886,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z4957 u78 78),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z5823,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2939 57),(R (R Z7124 u24 24) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4368,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1389,(R Z5427 u93 93),Z1389,Z1389⟩,⟨Z2336,(R Z6407 u24 24),Z2336,Z2336⟩,⟨Z3257,(R Z7290 u52 52),Z3257,Z3257⟩⟩,⟨⟨Z573,Z4644,Z573,Z573⟩,⟨Z1744,(R Z5545 u93 93),Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z6813,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3519,(R Z7479 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z780,Z4811,Z780,Z780⟩,⟨Z1931,Z5757,Z1931,Z1931⟩,⟨Z2758,Z6939,Z2758,Z2758⟩,⟨Z3741,(R (R Z7691 u24 24) u28 28),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3787,(R (R (R Z7728 u24 24) u52 52) u108 108),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z4861,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),Z5778,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2848,(R (R Z6999 u28 28) u52 52),Z2848,Z2848⟩⟩,⟨⟨Z269,Z4034,Z269,Z269⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5010 u78 78),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2194,Z5845,Z2194,Z2194⟩,⟨(R u57 Z3019 57),Z7189,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z458,(R Z4418 u93 93),Z458,Z458⟩,⟨(R u32 Z1558 32),Z5472,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2430,(R Z6639 u108 108),Z2430,Z2430⟩,⟨Z3359,(R (R Z7351 u24 24) u52 52),Z3359,Z3359⟩⟩,⟨⟨Z621,Z4694,Z621,Z621⟩,⟨(R u100 Z1794 100),(R Z5566 u93 93),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2630,Z6848,Z2630,Z2630⟩,⟨Z3614,(R Z7559 u52 52),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R (R Z7768 u28 28) u52 52),(R u65 Z34 65)⟩,⟨Z958,Z4877,Z958,Z958⟩,⟨Z2030,Z5794,Z2030,Z2030⟩,⟨Z2868,Z7055,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z320 71),(R Z4096 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5033 u78 78),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R Z2239 u108 108),Z5865,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u121 Z3057 121),(R Z7225 u52 52),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z515,Z4563,Z515,Z515⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z5488,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,⟨Z2450,(R Z6746 u52 52),Z2450,Z2450⟩,⟨Z3422,(R Z7421 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z707 7),Z4724,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5585 u93 93),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2656,Z6889,Z2656,Z2656⟩,⟨Z3649,(R Z7591 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R Z7825 u52 52),(R u65 Z67 65)⟩,⟨Z1062,Z4894,Z1062,Z1062⟩,⟨(R u100 Z2073 100),Z5811,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2914,(R Z7080 u52 52),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z338 7),Z4342,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,(R Z5051 u78 78),Z1372,Z1372⟩,⟨(R Z2267 u36 36),(R Z6063 u28 28),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7258,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z545,Z4596,Z545,Z545⟩,⟨(R u65 Z1704 65),Z5504,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6784,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3470,(R (R Z7449 u28 28) u108 108),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z746 71),(R Z4748 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1905,Z5740,Z1905,Z1905⟩,⟨Z2703,(R Z6921 u24 24),Z2703,Z2703⟩,⟨Z3713,(R Z7634 u24 24),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3990,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1146 7),(R Z4961 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),Z5828,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2943 57),(R (R Z7135 u28 28) u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4392 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1393,Z5454,Z1393,Z1393⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6495 u24 24) u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7296 u24 24),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z578,Z4650,Z578,Z578⟩,⟨(R u100 Z1751 100),(R Z5550 u93 93),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2560,(R Z6825 u108 108),Z2560,Z2560⟩,⟨Z3528,(R Z7488 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R Z806 u78 78),(R Z4817 u93 93),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5762,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6960 u24 24),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3756,(R Z7697 u24 24),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R (R Z7737 u28 28) u108 108),(R u65 Z21 65)⟩,⟨(R u20 Z868 20),Z4865,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u7 Z1996 7),Z5782,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2854,(R Z7027 u108 108),Z2854,Z2854⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4042,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1235,(R Z5017 u78 78),Z1235,Z1235⟩,⟨Z2210,Z5850,Z2210,Z2210⟩,⟨(R u57 Z3029 57),Z7197,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z466 u26 26),Z4528,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1571,Z5476,Z1571,Z1571⟩,⟨Z2434,Z6716,Z2434,Z2434⟩,⟨Z3380,(R (R Z7393 u52 52) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z647 u78 78),Z4702,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1817,(R Z5570 u93 93),Z1817,Z1817⟩,⟨(R Z2638 u52 52),Z6853,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3618,(R Z7574 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3841,Z7779,(R u1 Z38 1)⟩,⟨(R Z967 u84 84),Z4882,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2055 u36 36),Z5798,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2874,Z7061,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z325 71),(R Z4104 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5037 u78 78),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2245,Z5869,Z2245,Z2245⟩,⟨Z3069,(R Z7239 u24 24),Z3069,Z3069⟩⟩,⟨⟨Z522,Z4574,Z522,Z522⟩,⟨(R u1 Z1666 1),Z5492,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,(R Z6753 u24 24),Z2454,Z2454⟩,⟨Z3428,(R (R Z7434 u24 24) u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),Z4730,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u100 Z1870 100) u108 108),Z5715,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2660,Z6893,Z2660,Z2660⟩,⟨Z3665,(R (R Z7595 u28 28) u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3878,(R Z7835 u52 52),(R u65 Z71 65)⟩,⟨(R (R Z1074 u86 86) u93 93),Z4899,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2080,Z5815,Z2080,Z2080⟩,⟨(R Z2927 u118 118),(R Z7097 u28 28),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u71 Z361 71),Z4350,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1377,(R Z5056 u78 78),Z1377,Z1377⟩,⟨Z2313,(R Z6191 u24 24),Z2313,Z2313⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z7276 u52 52),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z550,Z4614,Z550,Z550⟩,⟨(R Z1733 u36 36),Z5508,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u57 Z2512 57),Z6790,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3501,(R Z7457 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z754,Z4802,Z754,Z754⟩,⟨Z1919,Z5746,Z1919,Z1919⟩,⟨(R Z2714 u84 84),(R Z6928 u108 108),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3725,(R Z7646 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z194,(R Z3996 u93 93),Z194,Z194⟩,⟨(R u71 Z1161 71),(R Z4965 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,Z5832,Z2151,Z2151⟩,⟨(R u57 Z2948 57),(R Z7156 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4399 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u90 Z1436 90),Z5459,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2402,(R Z6507 u24 24),Z2402,Z2402⟩,⟨Z3326,(R Z7303 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z586,Z4658,Z586,Z586⟩,⟨Z1755,(R Z5554 u93 93),Z1755,Z1755⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6832 u24 24),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3572,(R Z7497 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4821 u93 93),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1957,Z5766,Z1957,Z1957⟩,⟨Z2825,(R Z6972 u28 28),Z2825,Z2825⟩,⟨Z3760,(R (R Z7703 u24 24) u52 52),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R (R Z7716 u24 24) u52 52),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),Z4852,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5771,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2830,(R (R Z6988 u24 24) u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4018,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z4973 u78 78) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,Z5837,Z2171,Z2171⟩,⟨(R u121 Z2962 121),(R Z7165 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4407 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),Z5465,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2422,(R (R Z6527 u24 24) u52 52),Z2422,Z2422⟩,⟨Z3337,(R Z7332 u24 24),Z3337,Z3337⟩⟩,⟨⟨(R Z596 u108 108),Z4670,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1765,(R Z5559 u93 93),Z1765,Z1765⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z6837 u24 24) u52 52),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3591,(R Z7516 u24 24),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R (R Z7752 u28 28) u52 52),(R u65 Z27 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4870,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u71 Z2013 71),Z5787,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2859,(R Z7043 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z306 7),(R Z4063 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1276 121),(R Z5023 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2232,Z5857,Z2232,Z2232⟩,⟨(R u57 Z3034 57),(R Z7211 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z481,Z4548,Z481,Z481⟩,⟨(R (R Z1601 u93 93) u96 96),Z5481,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2440,Z6732,Z2440,Z2440⟩,⟨Z3388,(R Z7409 u52 52),Z3388,Z3388⟩⟩,⟨⟨Z654,Z4708,Z654,Z654⟩,⟨(R u100 Z1851 100),(R Z5577 u93 93),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2645,(R (R Z6879 u52 52) u108 108),Z2645,Z2645⟩,⟨Z3635,(R Z7582 u24 24),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R Z7791 u108 108),(R u1 Z44 1)⟩,⟨(R (R (R u20 Z993 20) u24 24) u52 52),Z4887,(R (R (R u20 Z993 20) u24 24) u52 52),(R (R (R u20 Z993 20) u24 24) u52 52)⟩,⟨(R u100 Z2062 100),Z5804,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7070,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4314 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1362 u28 28),(R Z5043 u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2254,Z6029,Z2254,Z2254⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7245 u24 24),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z532,Z4584,Z532,Z532⟩,⟨(R u65 Z1692 65),Z5497,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6761,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3446,(R (R Z7440 u24 24) u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),(R Z4740 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1894,Z5724,Z1894,Z1894⟩,⟨Z2665,Z6898,Z2665,Z2665⟩,⟨Z3689,(R Z7621 u52 52),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3883,(R Z7848 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R (R u22 Z1100 22) u24 24) u30 30) u54 54),(R (R Z4952 u78 78) u93 93),(R (R (R (R u22 Z1100 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1100 22) u24 24) u30 30) u54 54)⟩,⟨(R u121 Z2112 121),Z5820,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2936 57),(R Z7119 u24 24),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4364,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1386,(R Z5424 u93 93),Z1386,Z1386⟩,⟨Z2321,(R Z6359 u24 24),Z2321,Z2321⟩,⟨(R Z3234 u64 64),(R Z7287 u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z559,Z4624,Z559,Z559⟩,⟨(R u100 Z1740 100),(R Z5542 u93 93),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2542 121),(R Z6807 u24 24),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3510,Z7465,Z3510,Z3510⟩⟩,⟨⟨(R u32 Z772 32),Z4808,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1924,Z5754,Z1924,Z1924⟩,⟨(R Z2743 u54 54),(R Z6935 u24 24),(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3735,(R (R Z7683 u52 52) u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3783,(R (R Z7723 u24 24) u108 108),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z4857,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),Z5775,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2836,(R Z6995 u28 28),Z2836,Z2836⟩⟩,⟨⟨Z247,Z4026,Z247,Z247⟩,⟨Z1177,(R Z5002 u78 78),Z1177,Z1177⟩,⟨(R (R Z2187 u110 110) u122 122),Z5841,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7170 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z440,(R Z4414 u93 93),Z440,Z440⟩,⟨(R u32 Z1554 32),Z5469,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2427,(R (R Z6555 u28 28) u108 108),Z2427,Z2427⟩,⟨Z3352,(R Z7344 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z603,Z4688,Z603,Z603⟩,⟨(R Z1790 u36 36),(R Z5563 u93 93),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z6844 u28 28) u108 108),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3596,(R (R Z7527 u28 28) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3828,(R (R Z7763 u28 28) u108 108),(R u65 Z31 65)⟩,⟨(R u20 Z926 20),Z4874,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2021 71),Z5791,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2864,(R Z7051 u52 52),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z317 7),(R Z4082 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1317 90),(R Z5028 u78 78),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2236 u108 108),Z5861,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u121 Z3048 121),Z7218,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,Z4560,Z493,Z493⟩,⟨(R Z1605 u93 93),Z5485,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2446,Z6739,Z2446,Z2446⟩,⟨Z3415,Z7416,Z3415,Z3415⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4718,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u100 Z1860 100),(R Z5582 u93 93),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2651,Z6886,Z2651,Z2651⟩,⟨Z3644,(R Z7588 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R Z7812 u108 108),(R u65 Z64 65)⟩,⟨Z1023,Z4891,Z1023,Z1023⟩,⟨Z2070,Z5808,Z2070,Z2070⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),Z7077,(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z334,Z4334,Z334,Z334⟩,⟨Z1368,(R Z5048 u78 78),Z1368,Z1368⟩,⟨(R Z2263 u36 36),Z6051,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z7253 u28 28) u108 108),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z541,Z4592,Z541,Z541⟩,⟨(R u65 Z1700 65),Z5501,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z6780,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3456,(R Z7444 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z740 71),(R Z4745 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1900,Z5733,Z1900,Z1900⟩,⟨Z2697,Z6918,Z2697,Z2697⟩,⟨Z3696,(R Z7630 u52 52),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z141,(R Z3918 u93 93),Z141,Z141⟩,⟨(R u7 Z1141 7),(R Z4958 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2121 121),Z5825,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2940 57),(R (R Z7126 u24 24) u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4382 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1390,(R Z5428 u93 93),Z1390,Z1390⟩,⟨Z2339,(R Z6409 u28 28),Z2339,Z2339⟩,⟨(R (R Z3258 u125 125) u128 128),Z7293,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z574,Z4646,Z574,Z574⟩,⟨Z1746,(R Z5546 u93 93),Z1746,Z1746⟩,⟨(R u121 Z2550 121),(R Z6814 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3522,(R Z7483 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z791,Z4812,Z791,Z791⟩,⟨Z1937,Z5758,Z1937,Z1937⟩,⟨Z2761,(R Z6942 u108 108),Z2761,Z2761⟩,⟨Z3750,(R (R (R Z7693 u24 24) u28 28) u108 108),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,(R (R Z7729 u24 24) u108 108),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z4862,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),Z5779,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2851,(R Z7007 u52 52),Z2851,Z2851⟩⟩,⟨⟨Z286,Z4036,Z286,Z286⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5012 u78 78),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2196,Z5846,Z2196,Z2196⟩,⟨(R u57 Z3020 57),(R Z7191 u24 24),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4420 u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u32 Z1560 32),Z5473,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2431,(R Z6659 u108 108),Z2431,Z2431⟩,⟨Z3372,(R Z7353 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z625,Z4695,Z625,Z625⟩,⟨(R u100 Z1796 100),(R Z5567 u93 93),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2632,Z6849,Z2632,Z2632⟩,⟨Z3615,(R (R Z7562 u52 52) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,Z3832,Z7773,Z35⟩,⟨Z961,Z4879,Z961,Z961⟩,⟨Z2044,Z5795,Z2044,Z2044⟩,⟨Z2869,Z7056,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z321 71),(R Z4098 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5034 u78 78),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R Z2240 u108 108),Z5866,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u121 Z3058 121),(R Z7227 u24 24),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z517,Z4564,Z517,Z517⟩,⟨(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),Z5489,(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u24 24) u30 30) 32) u64 64)⟩,⟨Z2451,Z6749,Z2451,Z2451⟩,⟨Z3424,(R Z7423 u24 24),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z710 7),Z4726,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1867 100),(R Z5586 u93 93),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2657,(R Z6890 u24 24),Z2657,Z2657⟩,⟨Z3651,(R Z7592 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R (R Z7828 u52 52) u108 108),(R u65 Z68 65)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4895,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u100 Z2074 100),Z5812,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2923,(R Z7084 u24 24),Z2923,Z2923⟩⟩,⟨⟨(R u7 Z339 7),Z4343,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1373,(R Z5052 u78 78),Z1373,Z1373⟩,⟨(R Z2268 u36 36),(R Z6095 u52 52),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7261 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z546,Z4602,Z546,Z546⟩,⟨Z1706,Z5505,Z1706,Z1706⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6785,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3471,(R Z7450 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z748 71),(R Z4749 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1909,Z5741,Z1909,Z1909⟩,⟨(R u100 Z2704 100),(R Z6922 u28 28),(R u100 Z2704 100),(R u100 Z2704 100)⟩,⟨Z3715,(R Z7635 u24 24),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3991,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u7 Z1148 7),(R Z4962 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z5829,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),(R Z7141 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4394 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1423 90),Z5455,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6497 u24 24),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R Z3263 u125 125),(R Z7297 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z580,Z4652,Z580,Z580⟩,⟨(R u100 Z1752 100),(R Z5551 u93 93),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2581 u52 52) u54 54),(R (R Z6829 u24 24) u28 28),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3530,(R Z7490 u24 24),Z3530,Z3530⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z4818 u93 93),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5763,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6961 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3757,(R Z7698 u24 24),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R (R Z7739 u28 28) u52 52),(R u65 Z22 65)⟩,⟨(R u22 Z871 22),Z4866,(R u22 Z871 22),(R u22 Z871 22)⟩,⟨(R u7 Z1997 7),Z5783,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2855,(R Z7036 u52 52),Z2855,Z2855⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4044,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u57 Z1248 57),(R Z5018 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,Z5852,Z2212,Z2212⟩,⟨(R u57 Z3030 57),(R Z7198 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u90 Z469 90),Z4534,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1579,Z5477,Z1579,Z1579⟩,⟨Z2435,Z6719,Z2435,Z2435⟩,⟨Z3382,(R Z7400 u24 24),Z3382,Z3382⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4703,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u100 Z1845 100),(R Z5571 u93 93),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2640,(R Z6854 u52 52),Z2640,Z2640⟩,⟨Z3619,(R (R Z7578 u24 24) u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R Z7780 u52 52),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),Z4883,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z2057 100),Z5799,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2875,(R Z7064 u108 108),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z326 71),(R Z4112 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,(R Z5038 u78 78),Z1341,Z1341⟩,⟨Z2246,Z5871,Z2246,Z2246⟩,⟨Z3071,(R Z7240 u24 24),Z3071,Z3071⟩⟩,⟨⟨Z523,Z4576,Z523,Z523⟩,⟨(R u1 Z1672 1),Z5493,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2459,(R Z6754 u28 28),Z2459,Z2459⟩,⟨Z3430,(R Z7436 u24 24),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),Z4731,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1871,Z5716,Z1871,Z1871⟩,⟨Z2661,Z6894,Z2661,Z2661⟩,⟨Z3670,(R Z7596 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3879,(R (R Z7838 u52 52) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1075 u93 93),Z4900,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2083,Z5816,Z2083,Z2083⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7105 u52 52),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4354,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1379,(R Z5420 u93 93),Z1379,Z1379⟩,⟨(R Z2316 u46 46),(R Z6305 u24 24),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3211,(R Z7279 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z551,Z4616,Z551,Z551⟩,⟨(R Z1734 u36 36),(R Z5534 u93 93),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2518 57),(R Z6791 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3503,Z7458,Z3503,Z3503⟩⟩,⟨⟨Z758,Z4803,Z758,Z758⟩,⟨Z1920,Z5748,Z1920,Z1920⟩,⟨Z2719,(R Z6930 u52 52),Z2719,Z2719⟩,⟨Z3727,(R Z7649 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4008,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z4968 u78 78) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2157 u46 46),Z5833,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2955 121),Z7158,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4402 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5460,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2404,(R Z6513 u24 24),Z2404,Z2404⟩,⟨Z3327,(R Z7305 u52 52),Z3327,Z3327⟩⟩,⟨⟨Z589,Z4660,Z589,Z589⟩,⟨Z1756,(R Z5555 u93 93),Z1756,Z1756⟩,⟨Z2589,(R Z6833 u24 24),Z2589,Z2589⟩,⟨Z3574,(R (R Z7512 u24 24) u28 28),Z3574,Z3574⟩⟩,⟨⟨Z811,(R Z4822 u93 93),Z811,Z811⟩,⟨Z1963,Z5767,Z1963,Z1963⟩,⟨Z2826,Z6976,Z2826,Z2826⟩,⟨Z3761,(R Z7707 u24 24),Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39538 ok39538)
