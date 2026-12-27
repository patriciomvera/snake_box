import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s27860 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139647037456480) (lf 57349) (lf 57349)) (node (lf 864779649745649808) (lf 105561169920064) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13758931139) (lf 7305793440084505690132) (lf 13758931139) (lf 13758931139)) (lf 3514795)) (node (node (lf 9740205143287027277830) (lf 1053954470104891416) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1400875) (lf 8053882976) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 6494019610548032061466) (lf 7449731143) (lf 7449731143)) (lf 3391797)) (node (node (lf 3288604689) (lf 9371999917527620468764) (lf 3288604689) (lf 3288604689)) (node (lf 12953460909) (lf 7453205256490795139080) (lf 12953460909) (lf 12953460909)) (node (lf 69825498701915) (lf 7674755355251759988778) (lf 69825498701915) (lf 69825498701915)) (lf 3252619)) (node (node (lf 120407060603027) (lf 864790090944610356) (lf 120407060603027) (lf 120407060603027)) (node (lf 11946770586) (lf 6051225687487578062860) (lf 11946770586) (lf 11946770586)) (lf 17114718415) (lf 1053936877918584839))) (node (node (node (lf 1597573) (lf 128652189565034) (lf 1597573) (lf 1597573)) (node (lf 12013854883) (lf 1053947873035337792) (lf 12013854883) (lf 12013854883)) (node (lf 1477224663142154308) (lf 7231844335302459260950) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 3211535)) (node (node (lf 81000834017453136398098442) (lf 6641602571436743295004) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055082509) (lf 5534653800828964536328) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395977) (lf 828753601639006240) (lf 53331750395977) (lf 53331750395977)) (lf 3178821)) (node (node (lf 1812111379) (lf 819749698234925100) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 7305676339897124077576) (lf 1466531) (lf 1466531)) (node (lf 193520556818464) (lf 909834889216999492) (lf 193520556818464) (lf 193520556818464)) (lf 3539327)) (node (node (lf 88521223397517) (lf 981883682867068980) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575583) (lf 828755799320117260) (lf 12953575583) (lf 12953575583)) (lf 679987) (lf 98964099989515))) (node (node (node (lf 1409392645) (lf 94566053412888) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499043) (lf 128649974808648) (lf 99517413499043) (lf 99517413499043)) (node (lf 8634058124478226456714) (lf 7674638250666331865110) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3162395)) (node (node (lf 647185) (lf 9371756723147742019612) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 7305577260705321746440) (lf 4228259887) (lf 4228259887)) (node (lf 1826967) (lf 8191210140623480274976) (lf 1826967) (lf 1826967)) (lf 3293515)) (node (node (lf 83417800140907063963435012) (lf 94566053642284) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638307581975) (lf 8191210127429340741640) (lf 34638307581975) (lf 34638307581975)) (lf 13208400242012121219142) (lf 119855827861528)) (node (node (lf 4228112411) (lf 7527136373262611120182) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028256) (lf 828744804740546580) (lf 175926223028256) (lf 175926223028256)) (lf 25233924214) (lf 105562176782400))) (node (node (node (lf 1105927) (lf 105557948629016) (lf 1105927) (lf 1105927)) (node (lf 1368229) (lf 112158239932492) (lf 1368229) (lf 1368229)) (node (lf 121510062301381) (lf 8191246163922941165590) (lf 121510062301381) (lf 121510062301381)) (lf 3227941)) (node (node (lf 1695883) (lf 8633995046589074866204) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 5903651732698609958920) (lf 16040583343) (lf 16040583343)) (node (lf 122610379350171) (lf 882806693175001126) (lf 122610379350171) (lf 122610379350171)) (lf 3440993)) (node (node (lf 10256632915856606773254) (lf 1144008871808598060) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 6051198665889813790732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 876621) (lf 85770967646236)) (node (node (lf 35736342749213) (lf 8634058111277509328950) (lf 35736342749213) (lf 35736342749213)) (node (lf 1597507) (lf 7305658332095684329492) (lf 1597507) (lf 1597507)) (lf 140203773386943) (lf 9060679752)))) (node (node (node (node (lf 548869) (lf 8053882891) (lf 548869) (lf 548869)) (node (lf 105563922088080) (lf 9371864829330008408128) (lf 105563922088080) (lf 105563922088080)) (node (lf 56629748359235) (lf 7453376399873705295892) (lf 56629748359235) (lf 56629748359235)) (lf 3211529)) (node (node (lf 221195) (lf 119854821228568) (lf 221195) (lf 221195)) (node (lf 10994736874783047434250) (lf 128650914381920) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14966989007) (lf 7453277323980437848090) (lf 14966989007) (lf 14966989007)) (lf 3522871)) (node (node (lf 10805715085) (lf 8043591158634331406380) (lf 10805715085) (lf 10805715085)) (node (lf 1450129) (lf 828752500516749320) (lf 1450129) (lf 1450129)) (node (lf 69825364451359) (lf 909828291610361904) (lf 69825364451359) (lf 69825364451359)) (lf 3449251)) (node (node (lf 14698111123) (lf 98962757976116) (lf 14698111123) (lf 14698111123)) (node (lf 35738356211743) (lf 7453178237092054122508) (lf 35738356211743) (lf 35738356211743)) (lf 1144045712696787118) (lf 94567329103916))) (node (node (node (lf 1597575) (lf 85768618082328) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 981896874993221704) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 6493992586751244533782) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3326223)) (node (node (lf 95118293082253) (lf 7527046286976412385308) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 828739306377019400) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502292496) (lf 7453250305681208459296) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3162439)) (node (node (lf 5570224147) (lf 8043645201829859950636) (lf 5570224147) (lf 5570224147)) (node (lf 169328347856932) (lf 7305703361494888349704) (lf 169328347856932) (lf 169328347856932)) (node (lf 6913040483) (lf 999907981276201030) (lf 6913040483) (lf 6913040483)) (lf 9060286475)) (node (node (lf 121506840682645) (lf 1053941275965521972) (lf 121506840682645) (lf 121506840682645)) (node (lf 140200686117023) (lf 7674611223571009454092) (lf 140200686117023) (lf 140200686117023)) (lf 1859763) (lf 100062269456395))) (node (node (node (lf 4630683653) (lf 918833285130780696) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 128650914381896) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921925) (lf 891813891356016662) (lf 44535388921925) (lf 44535388921925)) (lf 3293467)) (node (node (lf 385031) (lf 819740900799725596) (lf 385031) (lf 385031)) (node (lf 4228243495) (lf 8781316786604770230280) (lf 4228243495) (lf 4228243495)) (node (lf 14966907031) (lf 8191246169420499304480) (lf 14966907031) (lf 14966907031)) (lf 3244369)) (node (node (lf 10537312403) (lf 918828888695078956) (lf 10537312403) (lf 10537312403)) (node (lf 11437512780695877238806) (lf 8781532959386884407304) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 7449960523) (lf 9060679704)) (node (node (lf 6375858207) (lf 8633941017687197483062) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389105) (lf 8191029990041315360788) (lf 106115691389105) (lf 106115691389105)) (lf 2105565) (lf 1053947873035026443))) (node (node (node (lf 581639) (lf 105559827677208) (lf 581639) (lf 581639)) (node (lf 1515687) (lf 119853479100506) (lf 1515687) (lf 1515687)) (node (lf 990906280989769868) (lf 6125039693076896153626) (lf 990906280989769868) (lf 990906280989769868)) (lf 3260711)) (node (node (lf 1433759) (lf 8634058096983858167836) (lf 1433759) (lf 1433759)) (node (lf 11215908654132681342992) (lf 7231817306008113594376) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122060556427418) (lf 999900283486847014) (lf 122060556427418) (lf 122060556427418)) (lf 3391845)) (node (node (lf 18143619768341) (lf 94566053888044) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653868811560468630) (lf 828743704692031500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 630829) (lf 810742494416699403)) (node (node (lf 53328528777241) (lf 1053942375477149750) (lf 53328528777241) (lf 53328528777241)) (node (lf 5570617411) (lf 7453250299084138692628) (lf 5570617411) (lf 5570617411)) (lf 1153061708313116862) (lf 112157031759883)))) (node (node (node (node (lf 286739) (lf 139646433263627) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 9371927879724791709760) (lf 2885984291) (lf 2885984291)) (node (lf 12027736542807803314182) (lf 8781587009179482718228) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 3326217)) (node (node (lf 1269899) (lf 8053850136) (lf 1269899) (lf 1269899)) (node (lf 15772000427) (lf 128650914381924) (lf 15772000427) (lf 15772000427)) (node (lf 16040714443) (lf 909828290133966874) (lf 16040714443) (lf 16040714443)) (lf 3326271)) (node (node (lf 11879456905) (lf 810742498980167724) (lf 11879456905) (lf 11879456905)) (node (lf 3557187603) (lf 828753600028393480) (lf 3557187603) (lf 3557187603)) (node (lf 14967070927) (lf 7674728336952530599984) (lf 14967070927) (lf 14967070927)) (lf 3187075)) (node (node (lf 18143888236557) (lf 918833286473154612) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216672815) (lf 6272631652368769122316) (lf 69823216672815) (lf 69823216672815)) (lf 17248936113) (lf 98965106982964))) (node (node (node (lf 1335443) (lf 810742494416699416) (lf 1335443) (lf 1335443)) (node (lf 29140078338053) (lf 1053954470104891464) (lf 29140078338053) (lf 29140078338053)) (node (lf 129206509478091) (lf 7231871356900223533078) (lf 129206509478091) (lf 129206509478091)) (lf 3211543)) (node (node (lf 112710479093893) (lf 8633850931400998748188) (lf 112710479093893) (lf 112710479093893)) (node (lf 96768634470564) (lf 5682263782215928414216) (lf 96768634470564) (lf 96768634470564)) (node (lf 114912791199888) (lf 855785095008075808) (lf 114912791199888) (lf 114912791199888)) (lf 3293511)) (node (node (lf 10403111059) (lf 864785694508711980) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740181) (lf 891813890416492552) (lf 101716973740181) (lf 101716973740181)) (node (lf 15772442787) (lf 7453376422963449479230) (lf 15772442787) (lf 15772442787)) (lf 94567060045848)) (node (node (lf 990878240020267148) (lf 1053941275965554740) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325167) (lf 882806691430170636) (lf 17114325167) (lf 17114325167)) (lf 8121147495) (lf 1053942375476805643))) (node (node (node (lf 11074084997) (lf 1053941275965161496) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 981896877006602316) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436448837) (lf 1071957876451164182) (lf 5436448837) (lf 5436448837)) (lf 3440925)) (node (node (lf 81605370723245044590002182) (lf 8043645193033766928412) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 6493929528659879837704) (lf 11879702695) (lf 11879702695)) (node (lf 52232909840411) (lf 7453250307880231714852) (lf 52232909840411) (lf 52232909840411)) (lf 3359067)) (node (node (lf 12147990677) (lf 981879283209945132) (lf 12147990677) (lf 12147990677)) (node (lf 105015777091735) (lf 8781541966586139164680) (lf 105015777091735) (lf 105015777091735)) (lf 131407411962027) (lf 810733703893778460)) (node (node (lf 14966595743) (lf 100063611781174) (lf 14966595743) (lf 14966595743)) (node (lf 141300197744817) (lf 7453178241490100633620) (lf 141300197744817) (lf 141300197744817)) (lf 1720444884563640414) (lf 119855827861576))) (node (node (node (lf 1630343) (lf 112155286896664) (lf 1630343) (lf 1630343)) (node (lf 12416491657) (lf 1144034160576036954) (lf 12416491657) (lf 12416491657)) (node (lf 5436465227) (lf 7453205266386399789082) (lf 5436465227) (lf 5436465227)) (lf 3195179)) (node (node (lf 1187857) (lf 1053928081825988636) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 8781343808202534502408) (lf 11879702701) (lf 11879702701)) (node (lf 1810651) (lf 7674728331454972461094) (lf 1810651) (lf 1810651)) (lf 3441003)) (node (node (lf 1261025489527685128) (lf 7084369478396991160372) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 105565532897460) (lf 7453151215494289850380) (lf 105565532897460) (lf 105565532897460)) (lf 69826438291535) (lf 918828887084204043)) (node (node (lf 35736342700049) (lf 100063612010550) (lf 35736342700049) (lf 35736342700049)) (node (lf 15235326147) (lf 7674638249566820237332) (lf 15235326147) (lf 15235326147)) (lf 3162371) (lf 119853613269003)))) (node (node (node (node (lf 1106053) (lf 8053899275) (lf 1106053) (lf 1106053)) (node (lf 11476967587) (lf 1144019866924875840) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 7453178242589612261398) (lf 44535120453701) (lf 44535120453701)) (lf 3260685)) (node (node (lf 42334217805837) (lf 139646433263640) (lf 42334217805837) (lf 42334217805837)) (node (lf 8633859947400709554314) (lf 1144042956669141094) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8781650092566125297862) (lf 7674755346455666966554) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3440961)) (node (node (lf 14027202705) (lf 8043600165833586163756) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 7674593206973476683784) (lf 12148170899) (lf 12148170899)) (node (lf 17114587295) (lf 936853188446388286) (lf 17114587295) (lf 17114587295)) (lf 3383707)) (node (node (lf 1279039888305635340) (lf 9371864822732938641460) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 96114251527134608588390430) (lf 828753600296828940) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 17248690353) (lf 98962757812235))) (node (node (node (lf 872488965) (lf 981879282806915096) (lf 872488965) (lf 872488965)) (node (lf 10773348923200854310916) (lf 119854821228616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314800843) (lf 7453250300183650320406) (lf 129207314800843) (lf 129207314800843)) (lf 3326231)) (node (node (lf 7526974222789667537028) (lf 7527082315773431414812) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96768634421388) (lf 6493920521460625080328) (lf 96768634421388) (lf 96768634421388)) (node (lf 1613973) (lf 936849888300892192) (lf 1613973) (lf 1613973)) (lf 3490121)) (node (node (lf 1220629) (lf 94564443029548) (lf 1220629) (lf 1220629)) (node (lf 101167217803412) (lf 1071957875511640072) (lf 101167217803412) (lf 101167217803412)) (node (lf 1603336999258325028) (lf 8781560015069509140550) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 105562176487448)) (node (node (lf 2214846487) (lf 98964100399156) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588483047582) (lf 999900281742016524) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 7986798647) (lf 981890277923356683))) (node (node (node (lf 13221601413) (lf 100062001020952) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 112157031956556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121510062301387) (lf 7674728322658879438870) (lf 121510062301387) (lf 121510062301387)) (lf 3244321)) (node (node (lf 1433745) (lf 9371810766343270563868) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 7453160220494521352200) (lf 12819226795) (lf 12819226795)) (node (lf 1558297154224209946) (lf 828755801064947750) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244383)) (node (node (lf 30238650343447) (lf 9371927868729675431980) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669463) (lf 8781650052977196253192) (lf 135802102669463) (lf 135802102669463)) (lf 130857656139946) (lf 85770967253020)) (node (node (lf 12819095703) (lf 918834386387435574) (lf 12819095703) (lf 12819095703)) (node (lf 141300197630113) (lf 7305649324896429572116) (lf 141300197630113) (lf 141300197630113)) (lf 141304358887615) (lf 6711476235))) (node (node (node (lf 9739988966106397196292) (lf 128649974579224) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1515697) (lf 119854821326938) (lf 1515697) (lf 1515697)) (node (lf 5302214727) (lf 6494001596149522546714) (lf 5302214727) (lf 5302214727)) (lf 3211569)) (node (node (lf 5435957261) (lf 85769960849436) (lf 5435957261) (lf 5435957261)) (node (lf 12953460909) (lf 828750301493461000) (lf 12953460909) (lf 12953460909)) (node (lf 1810589) (lf 882806693443436586) (lf 1810589) (lf 1810589)) (lf 3342703)) (node (node (lf 85232590831888008332066826) (lf 8633895980591412068404) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12013887643) (lf 6272568601973985820684) (lf 12013887643) (lf 12013887643)) (lf 13503584176538181550126) (lf 94564442800139)) (node (node (lf 87046201075363972919820304) (lf 1144014369366786102) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1017924579749298371) (lf 936849887495585812) (lf 1017924579749298371) (lf 1017924579749298371)) (lf 3260675) (lf 9060532320))))) (node (node (node (node (node (lf 90117) (lf 6845923339) (lf 90117) (lf 90117)) (node (lf 88521290514576) (lf 918839883811356736) (lf 88521290514576) (lf 88521290514576)) (node (lf 13758931077) (lf 7453367392674450538516) (lf 13758931077) (lf 13758931077)) (lf 3547567)) (node (node (lf 79174032212100) (lf 112158239719448) (lf 79174032212100) (lf 79174032212100)) (node (lf 58826892337187) (lf 139646433263712) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449862223) (lf 828755800259641370) (lf 7449862223) (lf 7449862223)) (lf 3424565)) (node (node (lf 5436088337) (lf 6715425585324827770924) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 7674566185375712411656) (lf 11879686289) (lf 11879686289)) (node (lf 69825498701903) (lf 855785096081817648) (lf 69825498701903) (lf 69825498701903)) (lf 3375481)) (node (node (lf 14698127515) (lf 864790091213045812) (lf 14698127515) (lf 14698127515)) (node (lf 104465551409306) (lf 6272586616372495335436) (lf 104465551409306) (lf 104465551409306)) (lf 17114718383) (lf 1053936877918584843))) (node (node (node (lf 1138823) (lf 139646433427467) (lf 1138823) (lf 1138823)) (node (lf 15235080355) (lf 105561170165824) (lf 15235080355) (lf 15235080355)) (node (lf 1477224663142137864) (lf 7305631311597431685142) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 3244303)) (node (node (lf 81000834017453136196747268) (lf 6715389547731715719196) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288703013) (lf 5682227753418909384712) (lf 3288703013) (lf 3288703013)) (node (lf 53331750363153) (lf 7231871362397781671968) (lf 53331750363153) (lf 53331750363153)) (lf 3195205)) (node (node (lf 3422724115) (lf 9371765739143089799212) (lf 3422724115) (lf 3422724115)) (node (lf 1466515) (lf 7453250292487068925960) (lf 1466515) (lf 1466515)) (node (lf 1585320401457250336) (lf 936856486981271620) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 9059893259)) (node (node (lf 121506840682651) (lf 9371927873127721943092) (lf 121506840682651) (lf 121506840682651)) (node (lf 17114341567) (lf 7010528436916257636364) (lf 17114341567) (lf 17114341567)) (lf 1666396739890462770) (lf 100064618414134))) (node (node (node (lf 2483134469) (lf 1144008871808172056) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 8053882952) (lf 12148121765) (lf 12148121765)) (node (lf 8634058123378647646346) (lf 8781442895090918227990) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3195163)) (node (node (lf 253963) (lf 7527091322972686172188) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 7453151213295266594824) (lf 7449485359) (lf 7449485359)) (node (lf 2023623) (lf 7305793446681575456800) (lf 2023623) (lf 2023623)) (lf 3342667)) (node (node (lf 10182728842672787832836) (lf 1144008871808401452) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 65424633159703) (lf 7305793433487435923464) (lf 65424633159703) (lf 65424633159703)) (lf 13208400242012121219110) (lf 9060483096)) (node (node (lf 6375596059) (lf 8043645207327418089526) (lf 6375596059) (lf 6375596059)) (node (lf 1441187619047604256) (lf 7231799298206673846292) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 25233924214) (lf 105559827677195))) (node (node (node (lf 73735) (lf 918839882200645656) (lf 73735) (lf 73735)) (node (lf 12416589991) (lf 1144026463994691660) (lf 12416589991) (lf 12416589991)) (node (lf 114912724033677) (lf 7674755344256643710998) (lf 114912724033677) (lf 114912724033677)) (lf 3162407)) (node (node (lf 1302663) (lf 918820093944234012) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 6125012661583527231496) (lf 1450033) (lf 1450033)) (node (lf 121510733373595) (lf 891813892429758502) (lf 121510733373595) (lf 121510733373595)) (lf 3490145)) (node (node (lf 12282159251) (lf 1053936877919043628) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 6124985642184786214924) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 876589) (lf 85769960259595)) (node (node (lf 35736342749209) (lf 981884782378696758) (lf 35736342749209) (lf 35736342749209)) (node (lf 4765294659) (lf 7674593213570546450452) (lf 4765294659) (lf 4765294659)) (lf 1153061708850118878) (lf 9329115208)))) (node (node (node (node (lf 155659) (lf 9329115236) (lf 155659) (lf 155659)) (node (lf 105563922071696) (lf 981890278594658368) (lf 105563922071696) (lf 105563922071696)) (node (lf 56630151028807) (lf 7674737328758622568468) (lf 56630151028807) (lf 56630151028807)) (lf 3227913)) (node (node (lf 352267) (lf 1144034160575987736) (lf 352267) (lf 352267)) (node (lf 11745468587) (lf 1144042956669141088) (lf 11745468587) (lf 11745468587)) (node (lf 16040730831) (lf 8781442897289941483546) (lf 16040730831) (lf 16040730831)) (lf 3244351)) (node (node (lf 11879456909) (lf 810742497369554988) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 7305649318299359805448) (lf 12953460881) (lf 12953460881)) (node (lf 12913153249393756454942) (lf 936849889374634032) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3473785)) (node (node (lf 8043492070650799079562) (lf 1053941275965325364) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823350956087) (lf 6272613637970259607564) (lf 69823350956087) (lf 69823350956087)) (lf 2105583) (lf 864790093561856052))) (node (node (node (lf 1204363) (lf 1053928081825431576) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 112156629106760) (lf 1351717) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 7305649325995941199894) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3195157)) (node (node (lf 112710479126669) (lf 8043555121041219354652) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 7305541231908302716936) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502259728) (lf 828759099197227040) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3211591)) (node (node (lf 10134659219) (lf 864785692898099244) (lf 10134659219) (lf 10134659219)) (node (lf 169328347856916) (lf 7674638242969750470664) (lf 169328347856916) (lf 169328347856916)) (node (lf 7181492323) (lf 1071965575314260038) (lf 7181492323) (lf 7181492323)) (lf 9060483083)) (node (node (lf 121506840682637) (lf 98964100350004) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819292335) (lf 828759097855049740) (lf 12819292335) (lf 12819292335)) (lf 16510632114) (lf 100064887078966))) (node (node (node (lf 4630814725) (lf 981883680853491736) (lf 4630814725) (lf 4630814725)) (node (lf 810742502000967812) (lf 139646433427528) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388921869) (lf 909828289865531414) (lf 44535388921869) (lf 44535388921869)) (lf 3326235)) (node (node (lf 385055) (lf 819740900933943324) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 5682272789415183171592) (lf 7449468967) (lf 7449468967)) (node (lf 16577716375) (lf 8191291205416773091360) (lf 16577716375) (lf 16577716375)) (lf 3260753)) (node (node (lf 12147925139) (lf 8633995055385167888428) (lf 12147925139) (lf 12147925139)) (node (lf 11437512784544503480342) (lf 7453376393276635529224) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 61030076604459) (lf 8053260299)) (node (node (lf 10805829787) (lf 864791192066850870) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389089) (lf 828747003763834900) (lf 106115691389089) (lf 106115691389089)) (lf 2097372) (lf 105561169854475))) (node (node (node (lf 1122439) (lf 1053947873035026456) (lf 1122439) (lf 1122439)) (node (lf 1368201) (lf 119853613318234) (lf 1368201) (lf 1368201)) (node (lf 990904631520952460) (lf 6272613645666841002010) (lf 990904631520952460) (lf 990904631520952460)) (lf 3309863)) (node (node (lf 1695903) (lf 981870488727535644) (lf 1695903) (lf 1695903)) (node (lf 1369121227842879504) (lf 7305604282303086018568) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 999920078253801626) (lf 1071957877524906022) (lf 999920078253801626) (lf 999920078253801626)) (lf 3359079)) (node (node (lf 13745439023113) (lf 1053936878858616876) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639157) (lf 7010429357724455305228) (lf 12416639157) (lf 12416639157)) (lf 1957999) (lf 864785690750451723)) (node (node (lf 35736342732817) (lf 100063611977782) (lf 35736342732817) (lf 35736342732817)) (node (lf 6644359235) (lf 828759098391920660) (lf 6644359235) (lf 6644359235)) (lf 2105599) (lf 1053954470104891399)))) (node (node (node (node (lf 548883) (lf 139647305891940) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 105559827939392) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106405347334) (lf 6125012669280108625942) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 3178765)) (node (node (lf 1400971) (lf 139646433230872) (lf 1400971) (lf 1400971)) (node (lf 11745452195) (lf 1144042956669141092) (lf 11745452195) (lf 11745452195)) (node (lf 14966972615) (lf 7305793443383040573466) (lf 14966972615) (lf 14966972615)) (lf 3350935)) (node (node (lf 14026940553) (lf 9371756731943835041836) (lf 14026940553) (lf 14026940553)) (node (lf 12282405043) (lf 7231871349203642138632) (lf 12282405043) (lf 12282405043)) (node (lf 17114587355) (lf 7674737344151785357360) (lf 17114587355) (lf 17114587355)) (lf 3219847)) (node (node (lf 15944730714125) (lf 918833286741590068) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216672799) (lf 7010501415318493364236) (lf 69823216672799) (lf 69823216672799)) (lf 2105553) (lf 98962489376779))) (node (node (node (lf 1597587) (lf 864785690750451736) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 112158239719496) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 7305658333195195957270) (lf 120410282221763) (lf 120410282221763)) (lf 3227927)) (node (node (lf 112711552835717) (lf 774704905868115996) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 5903624711100845686792) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586627) (lf 882806692772347936) (lf 6107586627) (lf 6107586627)) (lf 3342663)) (node (node (lf 12013723795) (lf 9371810775139363586092) (lf 12013723795) (lf 12013723795)) (node (lf 101167217918116) (lf 909828288926007304) (lf 101167217918116) (lf 101167217918116)) (node (lf 128658095751330) (lf 7674737351848366751806) (lf 128658095751330) (lf 128658095751330)) (lf 98965106622488)) (node (node (lf 990879889489035404) (lf 98964100382772) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 17114325151) (lf 891813890684928012) (lf 17114325151) (lf 17114325151)) (lf 8121147447) (lf 100063611633675))) (node (node (node (lf 13221568645) (lf 98964099989528) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 9371927886321861476428) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388872717) (lf 7305766419586253045782) (lf 44535388872717) (lf 44535388872717)) (lf 3490077)) (node (node (lf 1187979) (lf 864776897073512476) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 828744803935240200) (lf 12819243183) (lf 12819243183)) (node (lf 50033349713947) (lf 7305766427282834440228) (lf 50033349713947) (lf 50033349713947)) (lf 3391835)) (node (node (lf 12147925125) (lf 981879283478380588) (lf 12147925125) (lf 12147925125)) (node (lf 135802505339063) (lf 7674755336560062316552) (lf 135802505339063) (lf 135802505339063)) (lf 131407411765419) (lf 810733698323546123)) (node (node (lf 10671579287) (lf 8043699250522946633782) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744801) (lf 828750302298767380) (lf 141300197744801) (lf 141300197744801)) (lf 1720444884563640382) (lf 9060483144))) (node (node (node (lf 1122313) (lf 119852807815192) (lf 1122313) (lf 1122313)) (node (lf 1515685) (lf 1053962166686482522) (lf 1515685) (lf 1515685)) (node (lf 5436465223) (lf 8781370839695903424538) (lf 5436465223) (lf 5436465223)) (lf 3244331)) (node (node (lf 1140957193) (lf 85769960816668) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 6051252706886319079432) (lf 11879702701) (lf 11879702701)) (node (lf 14832853197) (lf 7453376409769309945894) (lf 14832853197) (lf 14832853197)) (lf 3162479)) (node (node (lf 1261025489527668744) (lf 7527091336166825705524) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12819259563) (lf 7674512144379207122956) (lf 12819259563) (lf 12819259563)) (lf 69826438291503) (lf 981879282806915079)) (node (node (lf 53328528744465) (lf 1144014369366769718) (lf 53328528744465) (lf 53328528744465)) (node (lf 13624729795) (lf 855785094202769428) (lf 13624729795) (lf 13624729795)) (lf 3187075) (lf 119854821228555)))) (node (node (node (node (lf 1138821) (lf 9329115238) (lf 1138821) (lf 1138821)) (node (lf 12013838499) (lf 1053947873035321408) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 8781343815899115896854) (lf 40136939708425) (lf 40136939708425)) (lf 3293453)) (node (node (lf 80999653353768227677749252) (lf 128650914381848) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 139646433427558) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 828752502127362080) (lf 1712209) (lf 1712209)) (lf 3506497)) (node (node (lf 7674638256168252833928) (lf 819749696624312364) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499315) (lf 8191102041038283653128) (lf 1499315) (lf 1499315)) (node (lf 1144036915530023070) (lf 999903583229689918) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3408255)) (node (node (lf 1279038238836817932) (lf 981883681256456244) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732696719070564040734) (lf 7305658327697637818380) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 140753461969072) (lf 1053941277911760948))) (node (node (node (lf 1409359877) (lf 94564442800152) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 6711672904) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314768067) (lf 828759098526138390) (lf 129207314768067) (lf 129207314768067)) (lf 3408153)) (node (node (lf 7527046280383705464964) (lf 8043591149838238384156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1433647) (lf 828743704423596040) (lf 1433647) (lf 1433647)) (node (lf 14765555860) (lf 999900283084193824) (lf 14765555860) (lf 14765555860)) (lf 3162443)) (node (node (lf 29139004465171) (lf 94564711465004) (lf 29139004465171) (lf 29139004465171)) (node (lf 1499191) (lf 7231979435594699227144) (lf 1499191) (lf 1499191)) (lf 56631493189671) (lf 9060286488)) (node (node (lf 4228128799) (lf 1144013269855158324) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 1071957875780075532) (lf 1581121) (lf 1581121)) (lf 2089207) (lf 105562176749632))) (node (node (node (lf 11074183301) (lf 100062269456408) (lf 11074183301) (lf 11074183301)) (node (lf 12282290339) (lf 1053954470105088076) (lf 12282290339) (lf 12282290339)) (node (lf 114912724082829) (lf 8781532967083465801750) (lf 114912724082829) (lf 114912724082829)) (lf 3277089)) (node (node (lf 1695889) (lf 85768618442780) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 7674521149379438624776) (lf 16040452267) (lf 16040452267)) (node (lf 1558295504352788506) (lf 828759099599880230) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3318163)) (node (node (lf 84022336846697872777953286) (lf 94564711661612) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841239) (lf 5534689831825006821388) (lf 105015642841239) (lf 105015642841239)) (lf 130857655943338) (lf 85770967449628)) (node (node (lf 14966579351) (lf 8633995060882726027318) (lf 14966579351) (lf 14966579351)) (node (lf 1153027620231119024) (lf 7674584206371291693076) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 141304358756543) (lf 9328951368))) (node (node (node (lf 79791760533807327459983364) (lf 8053653528) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450121) (lf 1053962167626055770) (lf 1450121) (lf 1450121)) (node (lf 6375989323) (lf 828753601236353050) (lf 6375989323) (lf 6375989323)) (lf 3244337)) (node (node (lf 2214731785) (lf 1144000075715608604) (lf 2214731785) (lf 2214731785)) (node (lf 11879686289) (lf 7010483398720960593928) (lf 11879686289) (lf 11879686289)) (node (lf 14832738461) (lf 891813892698193962) (lf 14832738461) (lf 14832738461)) (lf 3482023)) (node (node (lf 10404368998033136959498) (lf 9371765743541136310324) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12752142506) (lf 828744804203675660) (lf 12752142506) (lf 12752142506)) (lf 17114718443) (lf 94564711235591)) (node (node (lf 87046201075363972919787536) (lf 1053942376416755766) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 999900282278887444) (lf 1613893) (lf 1613893)) (lf 3318163) (lf 6845890571))))) (node (node (node (node (node (lf 155653) (lf 128649974808587) (lf 155653) (lf 155653)) (node (lf 105563922088092) (lf 8633995066380284166208) (lf 105563922088092) (lf 105563922088092)) (node (lf 112163408068740) (lf 7674728321559367811092) (lf 112163408068740) (lf 112163408068740)) (lf 3383707)) (node (node (lf 1138699) (lf 1144026463994478616) (lf 1138699) (lf 1138699)) (node (lf 10994466657705893576714) (lf 128649974825056) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448523) (lf 7453250302382673575962) (lf 14027448523) (lf 14027448523)) (lf 3522869)) (node (node (lf 5436219409) (lf 7084360466799689891884) (lf 5436219409) (lf 5436219409)) (node (lf 12953460881) (lf 8191075019440519381000) (lf 12953460881) (lf 12953460881)) (node (lf 69825498701855) (lf 882806693846089776) (lf 69825498701855) (lf 69825498701855)) (lf 3408249)) (node (node (lf 10671579283) (lf 8633941016587685855284) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 828747003226963980) (lf 1564735) (lf 1564735)) (lf 140203773485263) (lf 94567060668460))) (node (node (node (lf 1204359) (lf 774704900767711256) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 1053947873974894656) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 7674566193072293806102) (lf 1663051) (lf 1663051)) (lf 3260687)) (node (node (lf 95117487743109) (lf 7084324429206577840156) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288702989) (lf 5903588682303826657288) (lf 3288702989) (lf 3288702989)) (node (lf 101553310987325458780586000) (lf 7305658338692754096160) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227973)) (node (node (lf 1812127763) (lf 864785691287486508) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 828759097586614280) (lf 1482805) (lf 1482805)) (node (lf 1585320401457250336) (lf 1071964475802632260) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 85770966892555)) (node (node (lf 86322065875085) (lf 98962758172724) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200686117047) (lf 7305676342096147333132) (lf 140200686117047) (lf 140200686117047)) (lf 2023651) (lf 100064618610742))) (node (node (node (lf 4630618117) (lf 819754091852234776) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 139646433263688) (lf 11611185285) (lf 11611185285)) (node (lf 8634058124478159274122) (lf 855785094336987158) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3244315)) (node (node (lf 385035) (lf 8043600157037493141532) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 7674512142180183867400) (lf 3154468903) (lf 3154468903)) (node (lf 1630359) (lf 7674728328156437577760) (lf 1630359) (lf 1630359)) (lf 3178833)) (node (node (lf 10182836929063844724740) (lf 8043699245025388494892) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437260579116744491030) (lf 7674728314962298044424) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 13208400238163494748198) (lf 9060515864)) (node (node (lf 4228112407) (lf 864791190456238134) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 7305586274501646270484) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 25233924214) (lf 105562445217856))) (node (node (node (lf 188423) (lf 981890277923356696) (lf 188423) (lf 188423)) (node (lf 1450151) (lf 1053954471044661324) (lf 1450151) (lf 1450151)) (node (lf 121510062301325) (lf 8191291199919214952470) (lf 121510062301325) (lf 121510062301325)) (lf 3211559)) (node (node (lf 1433735) (lf 9371864809538799108124) (lf 1433735) (lf 1433735)) (node (lf 35737416622125) (lf 6272586614173472079880) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610245001371) (lf 909828290939273254) (lf 122610245001371) (lf 122610245001371)) (lf 3514795)) (node (node (lf 12282224791) (lf 94566053871660) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 6272559594774731063308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 827469) (lf 85771236081692)) (node (node (lf 53330676293663) (lf 9371927874227233570870) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033730115) (lf 8781397857995132813332) (lf 5033730115) (lf 5033730115)) (lf 1153061708850118846) (lf 139647037456456)))) (node (node (node (node (lf 286731) (lf 139646433263623) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 8634058116775067467840) (lf 1335331) (lf 1335331)) (node (lf 12027628456416746422278) (lf 7674755343157132083220) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 3260681)) (node (node (lf 614411) (lf 6711672856) (lf 614411) (lf 614411)) (node (lf 11611234467) (lf 128649974825060) (lf 11611234467) (lf 11611234467)) (node (lf 13893198023) (lf 882806692369694746) (lf 13893198023) (lf 13893198023)) (lf 3277119)) (node (node (lf 14026940557) (lf 810742497637990444) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 7674584199774221926408) (lf 1466419) (lf 1466419)) (node (lf 12913288357932668928030) (lf 7305766433879904206896) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3506553)) (node (node (lf 1286173) (lf 98964100153396) (lf 1286173) (lf 1286173)) (node (lf 69823350956079) (lf 828750301761896460) (lf 69823350956079) (lf 69823350956079)) (lf 1958097) (lf 98965106786356))) (node (node (node (lf 1335435) (lf 85769960259608) (lf 1335435) (lf 1335435)) (node (lf 29140078338083) (lf 112156897542216) (lf 29140078338083) (lf 29140078338083)) (node (lf 99740291233317385788735498) (lf 6494001593950499291158) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3227925)) (node (node (lf 112711552868493) (lf 774704904257503260) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 7674476113383164837896) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448525) (lf 7231916398394055458848) (lf 14027448525) (lf 14027448525)) (lf 3227975)) (node (node (lf 10403094675) (lf 864785693166534700) (lf 10403094675) (lf 10403094675)) (node (lf 1387137825643986964) (lf 855785093397463048) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6913024067) (lf 936859785516154954) (lf 6913024067) (lf 6913024067)) (lf 9060532235)) (node (node (lf 990879889489084564) (lf 1144013269855109172) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819292319) (lf 7305703363693911605260) (lf 12819292319) (lf 12819292319)) (lf 2023543) (lf 100064618659894))) (node (node (node (lf 9463472261) (lf 98962489376792) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 981896875664425036) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 936849887629803542) (lf 42336231399437) (lf 42336231399437)) (lf 3375389)) (node (node (lf 647199) (lf 8633895967397272535068) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 5903633718300100444168) (lf 7449600047) (lf 7449600047)) (node (lf 135254830006422) (lf 828753601907441700) (lf 135254830006422) (lf 135254830006422)) (lf 3293521)) (node (node (lf 99516339626117) (lf 918828890037256236) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957927) (lf 7674737322161552801800) (lf 101717107957927) (lf 101717107957927)) (lf 13355938164155175485482) (lf 139647037456408)) (node (node (lf 10805829783) (lf 9371810780636921724982) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744825) (lf 7231817312605183361044) (lf 141300197744825) (lf 141300197744825)) (lf 2089087) (lf 1144019866924613643))) (node (node (node (lf 1237127) (lf 105561169854488) (lf 1237127) (lf 1237127)) (node (lf 11879620745) (lf 1053962166686449754) (lf 11879620745) (lf 11879620745)) (node (lf 990906280989720716) (lf 828750302701420570) (lf 990906280989720716) (lf 990906280989720716)) (lf 3326247)) (node (node (lf 1695919) (lf 9371927859933582409756) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681342992) (lf 7453178234893030866952) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 120960977551514) (lf 7305766428382346068006) (lf 120960977551514) (lf 120960977551514)) (lf 3457383)) (node (node (lf 18143619768329) (lf 9371999926323713490988) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526455) (lf 7231790286609372577804) (lf 12953526455) (lf 12953526455)) (lf 69826438324327) (lf 94562832187399)) (node (node (lf 53328528777233) (lf 100062404050998) (lf 53328528777233) (lf 53328528777233)) (node (lf 13356277955) (lf 7231916391796985692180) (lf 13356277955) (lf 13356277955)) (lf 17249067201) (lf 112158239719435)))) (node (node (node (node (lf 548899) (lf 128649974824971) (lf 548899) (lf 548899)) (node (lf 3422871587) (lf 1053947873035288640) (lf 3422871587) (lf 3422871587)) (node (lf 12027736546106338197510) (lf 6272586621870053474326) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3195149)) (node (node (lf 1663115) (lf 128649974808600) (lf 1663115) (lf 1663115)) (node (lf 15772016811) (lf 139646433427556) (lf 15772016811) (lf 15772016811)) (node (lf 16040714439) (lf 7453376403172240179226) (lf 16040714439) (lf 16040714439)) (lf 3375425)) (node (node (lf 11879587985) (lf 7084369473998944649260) (lf 11879587985) (lf 11879587985)) (node (lf 1482931) (lf 7305658325498614562824) (lf 1482931) (lf 1482931)) (node (lf 14967070879) (lf 891817192172601406) (lf 14967070879) (lf 14967070879)) (lf 3416479)) (node (node (lf 18143888187405) (lf 8633995059783214399540) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732417495893667069982) (lf 7453223273088327909388) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 2105521) (lf 98965375418420))) (node (node (node (lf 1597603) (lf 94562832187416) (lf 1597603) (lf 1597603)) (node (lf 55528894275589) (lf 1144026463994478664) (lf 55528894275589) (lf 55528894275589)) (node (lf 129206375243971) (lf 7674593214670058078230) (lf 129206375243971) (lf 129206375243971)) (lf 3277079)) (node (node (lf 112711552966797) (lf 9371720694350722990108) (lf 112711552966797) (lf 112711552966797)) (node (lf 96768634470540) (lf 6051198663690790535176) (lf 96768634470540) (lf 96768634470540)) (node (lf 1810629) (lf 891813892027105312) (lf 1810629) (lf 1810629)) (lf 3424585)) (node (node (lf 12013756563) (lf 918828887084433452) (lf 12013756563) (lf 12013756563)) (node (lf 101167217918100) (lf 936849886690279432) (lf 101167217918100) (lf 101167217918100)) (node (lf 6778806309) (lf 7674737355146901635140) (lf 6778806309) (lf 6778806309)) (lf 98965375057944)) (node (node (lf 1302559) (lf 1144013269855141940) (lf 1302559) (lf 1302559)) (node (lf 140200551833775) (lf 909828289194442764) (lf 140200551833775) (lf 140200551833775)) (lf 8523800679) (lf 105562176553024))) (node (node (node (lf 10000375941) (lf 1144013269854748696) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 112156897706060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436448781) (lf 7674701301061115166742) (lf 5436448781) (lf 5436448781)) (lf 3522845)) (node (node (lf 1187975) (lf 8633941003393546321948) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 7231799291609604079624) (lf 16040468655) (lf 16040468655)) (node (lf 1558297154224275530) (lf 7674728330355460833316) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440987)) (node (node (lf 810733704834072708) (lf 8634058105779951190060) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107859607) (lf 8191291192222633558024) (lf 101717107859607) (lf 101717107859607)) (lf 129207851638955) (lf 819740903148535836)) (node (node (lf 12819095707) (lf 918834385984782390) (lf 12819095707) (lf 12819095707)) (node (lf 106115288670369) (lf 7305631310497920057364) (lf 106115288670369) (lf 106115288670369)) (lf 1720444884563509310) (lf 6711476231))) (node (node (node (lf 40133852209157) (lf 6443040792) (lf 40133852209157) (lf 40133852209157)) (node (lf 1351817) (lf 119854821310554) (lf 1351817) (lf 1351817)) (node (lf 6376005711) (lf 7453223280784909303834) (lf 6376005711) (lf 6376005711)) (lf 3309867)) (node (node (lf 2214731789) (lf 1144000075715575836) (lf 2214731789) (lf 2214731789)) (node (lf 1450159) (lf 6125039683181291503624) (lf 1450159) (lf 1450159)) (node (lf 14832853149) (lf 7674737338654227218470) (lf 14832853149) (lf 14832853149)) (lf 3285391)) (node (node (lf 1269787) (lf 819754094670823476) (lf 1269787) (lf 1269787)) (node (lf 12819259547) (lf 8191020978444014092300) (lf 12819259547) (lf 12819259547)) (lf 13503516619794991923246) (lf 981879282806915083)) (node (node (lf 53330676293657) (lf 1053942375477198902) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235342531) (lf 882806691967041556) (lf 15235342531) (lf 15235342531)) (lf 3195139) (lf 6711672839)))) (node (node (node (node (lf 1204357) (lf 139646433280011) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 105561170149440) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453641) (lf 6125039690877872898070) (lf 44535120453641) (lf 44535120453641)) (lf 3326221)) (node (node (lf 81000833945388945089052676) (lf 1144042956669141016) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 1144042956669255786) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523156041) (lf 7231862355198526914592) (lf 44535523156041) (lf 44535523156041)) (lf 3522881)) (node (node (lf 1204243) (lf 819749696892747820) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 8781397851398063046664) (lf 12282388643) (lf 12282388643)) (node (lf 53332689952801) (lf 1071961177267748926) (lf 53332689952801) (lf 53332689952801)) (lf 3441023)) (node (node (lf 1279039888305586188) (lf 981883681524891700) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953575607) (lf 7453232280287582666764) (lf 12953575607) (lf 12953575607)) (lf 974899) (lf 1053941278180196404))) (node (node (node (lf 2483101701) (lf 94564711235608) (lf 2483101701) (lf 2483101701)) (node (lf 11611185315) (lf 8053850184) (lf 11611185315) (lf 11611185315)) (node (lf 8043708269824413548682) (lf 7231916392896497319958) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3424537)) (node (node (lf 7527046286980775231620) (lf 810733701544968220) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 7010429355525432049672) (lf 3288719403) (lf 3288719403)) (node (lf 1827015) (lf 1071957877122252832) (lf 1827015) (lf 1827015)) (lf 3195211)) (node (node (lf 29139004497941) (lf 94564845682732) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638307680279) (lf 7305766411889671651336) (lf 34638307680279) (lf 34638307680279)) (lf 61029808136231) (lf 9328721944)) (node (node (lf 6375612447) (lf 1053941276905127988) (lf 6375612447) (lf 6375612447)) (node (lf 35738356162593) (lf 7674728317161321299980) (lf 35738356162593) (lf 35738356162593)) (lf 17114783927) (lf 105559559241739))) (node (node (node (lf 13221666949) (lf 1053942375476805656) (lf 13221666949) (lf 13221666949)) (node (lf 819750800901554310) (lf 112158239916108) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 7453376400973216923670) (lf 112713566560397) (lf 112713566560397)) (lf 3326241)) (node (node (lf 1302667) (lf 85769960620060) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 8191029983444245594120) (lf 12819226791) (lf 12819226791)) (node (lf 12765570287405265141786) (lf 7305703377987562766374) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3342687)) (node (node (lf 10256524826167014998022) (lf 1053936877919010860) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 135802505322647) (lf 5682263784414951669772) (lf 135802505322647) (lf 135802505322647)) (lf 129207784521898) (lf 85770967482396)) (node (node (lf 14966841503) (lf 9371864823832450269238) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231053472) (lf 828753600833699860) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 140204310388959) (lf 9060532296))) (node (node (node (lf 9740205138888510980100) (lf 139646433034264) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515657) (lf 1144034160576233562) (lf 1515657) (lf 1515657)) (node (lf 7449731147) (lf 7305658335394219212826) (lf 7449731147) (lf 7449731147)) (lf 3309873)) (node (node (lf 3288473609) (lf 85769960865820) (lf 3288473609) (lf 3288473609)) (node (lf 1450157) (lf 7231844327605877866504) (lf 1450157) (lf 1450157)) (node (lf 1826911) (lf 7453376411968333201450) (lf 1826911) (lf 1826911)) (lf 3359091)) (node (node (lf 10671595675) (lf 7527136372163099492404) (lf 10671595675) (lf 10671595675)) (node (lf 12752142490) (lf 7305586270103599759372) (lf 12752142490) (lf 12752142490)) (lf 16040943823) (lf 94564711235595)) (node (node (lf 106113677910173) (lf 9371999931821271629878) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505183301) (lf 1071957876316946452) (lf 55530505183301) (lf 55530505183301)) (lf 3350935) (lf 9060679776))))) (node (node (node (node (node (lf 286725) (lf 9060679780) (lf 286725) (lf 286725)) (node (lf 864779649745649808) (lf 918839885153534016) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1630279) (lf 8781532965983954173972) (lf 1630279) (lf 1630279)) (lf 3178761)) (node (node (lf 106507) (lf 119853479051288) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 8053899360) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448519) (lf 7305703371390492999706) (lf 14027448519) (lf 14027448519)) (lf 3359031)) (node (node (lf 9731940489) (lf 7527082324569524437036) (lf 9731940489) (lf 9731940489)) (node (lf 1581233) (lf 8781370829800298774536) (lf 1581233) (lf 1581233)) (node (lf 69825364451407) (lf 891813893100847152) (lf 69825364451407) (lf 69825364451407)) (lf 3424633)) (node (node (lf 14698143899) (lf 9371810779537410097204) (lf 14698143899) (lf 14698143899)) (node (lf 35738356211759) (lf 7305604284502109274124) (lf 35738356211759) (lf 35738356211759)) (lf 140203773485231) (lf 94566053412875))) (node (node (node (lf 1335431) (lf 85766739034136) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 9371999937318829768768) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 8781370837496880168982) (lf 58829979623499) (lf 58829979623499)) (lf 3293455)) (node (node (lf 112709673787525) (lf 774704902646890524) (lf 112709673787525) (lf 112709673787525)) (node (lf 3020201997) (lf 6272523563778688778248) (lf 3020201997) (lf 3020201997)) (node (lf 12396576851988690042896) (lf 7305676353091263610912) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3342661)) (node (node (lf 3422740499) (lf 7527136367765052981292) (lf 3422740499) (lf 3422740499)) (node (lf 29140480991253) (lf 7231916385199915925512) (lf 29140480991253) (lf 29140480991253)) (node (lf 193520556703776) (lf 936857586492899398) (lf 193520556703776) (lf 193520556703776)) (lf 100064618266635)) (node (node (lf 88521223348365) (lf 98962892390452) (lf 88521223348365) (lf 88521223348365)) (node (lf 140200686117039) (lf 7453250294686092181516) (lf 140200686117039) (lf 140200686117039)) (lf 2023603) (lf 100062269456391))) (node (node (node (lf 2483200005) (lf 864790088797028376) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 8053899336) (lf 12148056197) (lf 12148056197)) (node (lf 1679437) (lf 882806692101259286) (lf 1679437) (lf 1679437)) (lf 3277083)) (node (node (lf 647179) (lf 819740900531290140) (lf 647179) (lf 647179)) (node (lf 4228243499) (lf 8191020976244990836744) (lf 4228243499) (lf 4228243499)) (node (lf 2023575) (lf 7674737335355692335136) (lf 2023575) (lf 2023575)) (lf 3211601)) (node (node (lf 99516339626131) (lf 918828888426643500) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512784544503578646) (lf 8191237149027105013768) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1925227) (lf 9060532248)) (node (node (lf 6375596055) (lf 864791190724673590) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 7674521155976508391444) (lf 175926222913568) (lf 175926222913568)) (lf 3080313) (lf 105559961894923))) (node (node (node (lf 319495) (lf 105559559241752) (lf 319495) (lf 319495)) (node (lf 12416508041) (lf 9371999943915899535436) (lf 12416508041) (lf 12416508041)) (node (lf 990906280989769924) (lf 6051252716781923729434) (lf 990906280989769924) (lf 990906280989769924)) (lf 3227943)) (node (node (lf 1695879) (lf 981870487385358364) (lf 1695879) (lf 1695879)) (node (lf 35737416605713) (lf 828747002958528520) (lf 35737416605713) (lf 35737416605713)) (node (lf 122060556427466) (lf 936849888703545382) (lf 122060556427466) (lf 122060556427466)) (lf 3539297)) (node (node (lf 819742003734659206) (lf 1144008871808630828) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 6493920523659648335884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 827437) (lf 1144000076319801372)) (node (node (lf 35736342732825) (lf 100062269800502) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033746499) (lf 7231889370199221420052) (lf 5033746499) (lf 5033746499)) (lf 1153061708849987774) (lf 112156897542155)))) (node (node (node (node (lf 548875) (lf 139647037456484) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 981890279936835648) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 8191291198819703324692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3293449)) (node (node (lf 1155211) (lf 128649974775832) (lf 1155211) (lf 1155211)) (node (lf 129204227498147) (lf 8053899364) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 891813891624452122) (lf 14966972619) (lf 14966972619)) (lf 3309887)) (node (node (lf 10805715081) (lf 8633886968994110799916) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 6494001586253917896712) (lf 3691421747) (lf 3691421747)) (node (lf 12913288357382577569822) (lf 7305793455477668479024) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3539321)) (node (node (lf 18143888236565) (lf 8043699249423435006004) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956063) (lf 7305631306099873546252) (lf 69823350956063) (lf 69823350956063)) (lf 1958065) (lf 98962489376775))) (node (node (node (lf 1597579) (lf 1144000075715018776) (lf 1597579) (lf 1597579)) (node (lf 55528894275619) (lf 112157031759944) (lf 55528894275619) (lf 55528894275619)) (node (lf 120410416455883) (lf 828753600967917590) (lf 120410416455883) (lf 120410416455883)) (lf 3162391)) (node (node (lf 95118293049477) (lf 774704904525938716) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 5534689829625983565832) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 7305703374689027883040) (lf 14027432081) (lf 14027432081)) (lf 3260743)) (node (node (lf 12013707411) (lf 8633941012189639344172) (lf 12013707411) (lf 12013707411)) (node (lf 169328347742228) (lf 882806691161735176) (lf 169328347742228) (lf 169328347742228)) (node (lf 15772442819) (lf 7305793463174249873470) (lf 15772442819) (lf 15772442819)) (lf 85770966892568)) (node (node (lf 990879889489084556) (lf 98962892423220) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17114325175) (lf 855785093665898508) (lf 17114325175) (lf 17114325175)) (lf 8523817079) (lf 1053942375476805639))) (node (node (node (lf 10000343173) (lf 98962757812248) (lf 10000343173) (lf 10000343173)) (node (lf 56628540137507) (lf 8634058123372137234508) (lf 56628540137507) (lf 56628540137507)) (node (lf 5167996941) (lf 999900282413105174) (lf 5167996941) (lf 5167996941)) (lf 3391773)) (node (node (lf 647215) (lf 9371765730346996776988) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 6124994647185017716744) (lf 11879702699) (lf 11879702699)) (node (lf 1794139) (lf 7305658340891777351716) (lf 1794139) (lf 1794139)) (lf 3342673)) (node (node (lf 10537312389) (lf 9371864818334892130348) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091751) (lf 8191246156226359771144) (lf 105015777091751) (lf 105015777091751)) (lf 131407411962059) (lf 139646432641035)) (node (node (lf 12819112095) (lf 100062269603894) (lf 12819112095) (lf 12819112095)) (node (lf 106115691323553) (lf 7305604288900155785236) (lf 106115691323553) (lf 106115691323553)) (lf 69826438225983) (lf 112159246352456))) (node (node (node (lf 1368199) (lf 1144019866924613656) (lf 1368199) (lf 1368199)) (node (lf 1450149) (lf 119854821277786) (lf 1450149) (lf 1450149)) (node (lf 1695823) (lf 7305631313796454940698) (lf 1695823) (lf 1695823)) (lf 3162411)) (node (node (lf 7600842271574581133446) (lf 85768618639388) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1369129474381430800) (lf 7674539163777948139528) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 122060489179290) (lf 7305793449980110340134) (lf 122060489179290) (lf 122060489179290)) (lf 3391851)) (node (node (lf 18143619751945) (lf 1144008871808794668) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526453) (lf 7305577262904345001996) (lf 12953526453) (lf 12953526453)) (lf 61030076833839) (lf 94567060275244)) (node (node (lf 53330676293661) (lf 1053942375477182518) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624713411) (lf 7305703368091958116372) (lf 13624713411) (lf 13624713411)) (lf 2105537) (lf 119853479051275)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060679782) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 105561170116672) (lf 11208532131) (lf 11208532131)) (node (lf 113263053914246) (lf 7305604289999667413014) (lf 113263053914246) (lf 113263053914246)) (lf 3244301)) (node (node (lf 1155085) (lf 8053882904) (lf 1155085) (lf 1155085)) (node (lf 15771984035) (lf 128650914381926) (lf 15771984035) (lf 15771984035)) (node (lf 16040845519) (lf 7674737332057157451802) (lf 16040845519) (lf 16040845519)) (lf 3408193)) (node (node (lf 14027071633) (lf 7527091331768779194412) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 7453232278088559411208) (lf 12148170915) (lf 12148170915)) (node (lf 17114587343) (lf 909831590682116158) (lf 17114587343) (lf 17114587343)) (lf 3359103)) (node (node (lf 1279039888305635348) (lf 918833288083767348) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11732696719620923834398) (lf 8781388846397831544844) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 1712305) (lf 98965107015732))) (node (node (node (lf 7158066364012550996100) (lf 918828887084204056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773132750418740527108) (lf 119853479051336) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129207314784459) (lf 8781397859094644441110) (lf 129207314784459) (lf 129207314784459)) (lf 3293463)) (node (node (lf 6346382602072256233604) (lf 6715425576528734748700) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119165653132) (lf 6124985639985762959368) (lf 95119165653132) (lf 95119165653132)) (node (lf 1810581) (lf 909828290536620064) (lf 1810581) (lf 1810581)) (lf 3457353)) (node (node (lf 801725406134829203) (lf 981879282807144492) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 99517749035156) (lf 999900281473581064) (lf 99517749035156) (lf 99517749035156)) (node (lf 6778560549) (lf 8191246189211708604484) (lf 6778560549) (lf 6778560549)) (lf 100064618266648)) (node (node (lf 2214846491) (lf 1053941275965571124) (lf 2214846491) (lf 2214846491)) (node (lf 140200551833759) (lf 936849886958714892) (lf 140200551833759) (lf 140200551833759)) (lf 8523800631) (lf 918839886160166976))) (node (node (node (lf 11074117765) (lf 100060390408216) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 1053954470105055308) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082885) (lf 7305793441184017317910) (lf 114912724082885) (lf 114912724082885)) (lf 3178785)) (node (node (lf 1302673) (lf 864776898415689756) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 7305586267904576503816) (lf 11745452199) (lf 11745452199)) (node (lf 1558297154224275482) (lf 7674737337554715590692) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162463)) (node (node (lf 30238247673875) (lf 981879284820557868) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802102669479) (lf 8781587002582412951560) (lf 135802102669479) (lf 135802102669479)) (lf 130857656139978) (lf 864776894657298443)) (node (node (lf 14966579355) (lf 918834386253217846) (lf 14966579355) (lf 14966579355)) (node (lf 141300197695649) (lf 7674566191972782178324) (lf 141300197695649) (lf 141300197695649)) (lf 141304358887647) (lf 9060515912))) (node (node (node (lf 40133852274697) (lf 6711476248) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416589961) (lf 1144034160576069722) (lf 12416589961) (lf 12416589961)) (node (lf 7449747535) (lf 6272640667264605274138) (lf 7449747535) (lf 7449747535)) (lf 3178801)) (node (node (lf 3288473613) (lf 1053928081826021404) (lf 3288473613) (lf 3288473613)) (node (lf 12953460911) (lf 6493974564656153624584) (lf 12953460911) (lf 12953460911)) (node (lf 1810637) (lf 7305703380186586021930) (lf 1810637) (lf 1810637)) (lf 3309935)) (node (node (lf 10404098780955983101962) (lf 819754094939258932) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819194011) (lf 8781316788803793485836) (lf 12819194011) (lf 12819194011)) (lf 13503584176538449985582) (lf 94564442800135)) (node (node (lf 87046200935750735069642768) (lf 100063612026934) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235375299) (lf 891813891221798932) (lf 15235375299) (lf 15235375299)) (lf 3227907) (lf 9060515936)))) (node (node (node (node (lf 1335429) (lf 128650914381835) (lf 1335429) (lf 1335429)) (node (lf 11476983971) (lf 1144019866924908608) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 828750302432985110) (lf 44535120437257) (lf 44535120437257)) (lf 3162383)) (node (node (lf 81000834017446539126980612) (lf 139646433427480) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 5460866824533992112136) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412361) (lf 7305649331493499338784) (lf 53331750412361) (lf 53331750412361)) (lf 3547567)) (node (node (lf 1543675923) (lf 8633895976193365557292) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 828755799051681800) (lf 12282388627) (lf 12282388627)) (node (lf 193520556818512) (lf 891820490707484740) (lf 193520556818512) (lf 193520556818512)) (lf 3506559)) (node (node (lf 88521223397525) (lf 8634058110177997701172) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575599) (lf 6494019602851450667020) (lf 12953575599) (lf 12953575599)) (lf 811059) (lf 98965107179572))) (node (node (node (lf 4630585349) (lf 1053936877918584856) (lf 4630585349) (lf 4630585349)) (node (lf 12148056227) (lf 6845923400) (lf 12148056227) (lf 12148056227)) (node (lf 8634004080183119200394) (lf 7305703369191469744150) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3490073)) (node (node (lf 253969) (lf 8633886960198017777692) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 7231790284410349322248) (lf 3288719399) (lf 3288719399)) (node (lf 2023647) (lf 7305766425083811184672) (lf 2023647) (lf 2023647)) (lf 3244363)) (node (node (lf 29139004465157) (lf 1053936877918814252) (lf 29139004465157) (lf 29139004465157)) (node (lf 30239992635415) (lf 7674701293364533772296) (lf 30239992635415) (lf 30239992635415)) (lf 65427854647335) (lf 112159246352408)) (node (node (lf 2080595991) (lf 9371999930721760002100) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028272) (lf 7674737324360576057356) (lf 175926223028272) (lf 175926223028272)) (lf 2023607) (lf 105559827677191))) (node (node (node (lf 13221798021) (lf 100063611633688) (lf 13221798021) (lf 13221798021)) (node (lf 12416508069) (lf 1144026463994675276) (lf 12416508069) (lf 12416508069)) (node (lf 121509793849485) (lf 7674737329858134196246) (lf 121509793849485) (lf 121509793849485)) (lf 3195173)) (node (node (lf 1433739) (lf 918820092602056732) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 8781325793804024987656) (lf 16040452263) (lf 16040452263)) (node (lf 122610379350219) (lf 855785095410728998) (lf 122610379350219) (lf 122610379350219)) (lf 3408225)) (node (node (lf 10256632915856673923078) (lf 94566053838892) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 7010591510958326464662) (lf 5903624713299868942348) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 876645) (lf 85768752300043)) (node (node (lf 1318945) (lf 981884781036519478) (lf 1318945) (lf 1318945)) (node (lf 1153027619828400288) (lf 7231871355800711905300) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 140204310388927) (lf 128651921014856))) (node (node (node (lf 9740205143286557491204) (lf 112156897542168) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 828759099600830600) (lf 128649974808672) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6375989319) (lf 8781397861293667696666) (lf 6375989319) (lf 6375989319)) (lf 3375413)) (node (node (lf 5435957257) (lf 1053928082765594652) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766673) (lf 7305631303900850290696) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332690034767) (lf 7674737340853250474026) (lf 53332690034767) (lf 53332690034767)) (lf 3473779)) (node (node (lf 10537361555) (lf 8043645206227906461748) (lf 10537361555) (lf 10537361555)) (node (lf 12752076954) (lf 7674521151578461880332) (lf 12752076954) (lf 12752076954)) (lf 16040943791) (lf 94564845453323)) (node (node (lf 106113677893777) (lf 105559827742784) (lf 106113677893777) (lf 106113677893777)) (node (lf 11953832472922519257092) (lf 7674701299961603538964) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 3449251) (lf 8053850123))))))
set_option maxRecDepth 524288 in
private def p27860 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10f604a843c817b023c05e40bb811e02ea21fc095087d110e04a844284bb01bc12e429981260a620b3c06d02cd02e604780b8816f023c05b418b8122062a746c0531ab134ee0378d3a9d170b847094dc580da3712744c0890242063c0bb4e878a5e00da703c0fd1c0d3a1603681cd02cd3a0e1eb85ca8c3f04cc1c140d181a211d428e861f0e223a0636284a89cff07441014e7d8c661a2a73dc4ed0a3539e62bd8e778bd617a2347c6db0d1d312e672834118951b0e34986c28c831c443204e75810e03dc1508043013539ce04881d71cd5352e0298d4a9ce30b6c2c44e6f820a37aa12ac06704a939b6244859a81a3041423a80d08c4b18940684e6b823239a624480ee9bf737ec04f4e67883a129a732c08b1c15398e35486069b4303446d0861e85eb0bd40774e618c861aaa310c0d10d7a188271fc3e71c7d37766ee80d09b670b146d94e5d8232397272fc6ab0d7b1c4c35e4e5d81260b3c0774441812a110272dc06301a2187c388860700fa001c6da4e59860603ba6efc447094d1ab60688ddf02b9188e068861f0c461c4438086070d5a01ec004840c9ca7034430f86230e221c0430386ad1ca61032222c0950889395e03782d101dd395620f84a49c9f07040448e4e9ca7002403e4e51868219aa727c1251c9b0d0470545798a7a15e2313c039013d15e606886270db61bdc2bc4e4b8c1619ca723c47100c60f9c7234e4980c6391e20e840e9b7336e406846298c520342722c5cf0735390e068861f0e22181c03e4e4180c605b40ae4e3f8a9610b26aac51d1aa938f630586c89c77187c0684e3985360baa6dacdb504a938ce0318e329c6f182c33d4e3581f6020603180809c6700f403c4e3182da03ec15f866a9c5f018c6e94de9877a0bba6e1c51d095519ae0318de90db619ac1298011000e370a6f4c0630c1e18dc6f44ddd9bba095a346c6f50d1938b631986449b8f005c0688dc70be919d636d86748d4b1c043524e2b84320ad2359c6930d6537ee6fd80d09c5318840684dc981a237240bb4d5581a212ac6aa861e9c4f182c30b428581160a12700c6cf0d261872157c08f02160abc7004e258e0e1a62711cd790a411b4e38a86d28e0f1c243834e218c4e034270fc47d1bd538766d383289c370c1c1ee4e198e1e34fa70bc30707b538562b38a1a9baf04246eb462b8c561c4c3044e13891603ba708c4970a35198e08386628d13035c06e86889c1f01b40ec835102cd19be388866e8ccf1c043334e0d8cb2182e380860a9c0f019c7034e0b80ca03446ef81609c130ca46f1cda70b85185630a8de305d5381e01d80789b5336a42e14e05820237aa701c7130c29380602b80b69bff0b0c6f546718e2619c26eecddd0ccd37c60338df09bfb06dc0c880d1013a37ee30f87110c25376607b82a105d5198e047804d016d17f6026804f036117ee35980d10bfa18a22f9c6630cd617cc2fd86070d6237626fcc62301a137666ec807c9bef1c043564df58cd61b6c3584df38cfa0baa6f8c21304a937be1f384149bdb045c1044deb81a2187c2f9867705d537a603c800502b5379e04d82e91bcb18546f1c7130cf1378604a848501dd376e6ed80d08c671c043194ddf8c66377638086229bb718946b2815a8cfb17ec33e4dd98012103a6ebc08f034e1a22317c7110c5d3756032803d01f605b46e9c0791a8b03446a286069ba30eec17746478dea191a6dfcdbf0cc5373e0df815a9b9b1c4433146438e26190a354c7110d51372e0bc80d11b93190c6e3c7130c4136e66dc86269b8b04ac0b346358c6a1bd43344dc382b601e46e0c62f1b7f1c443034dbd8e2618aa041c04d010536ee18383de9abf02546af4db984a636de2fd866a8ddf1c543774db58cd603442fd86269b67084c1294db185d2034433b8d458e22187a344c055016d180e2d78d448447180c34442218442088c2d540ab89f602aa38bc5af1b56181630287169b5f07a42904dad8b6217026d5c5af0ba936a61958da78e0a1a0638a86809b4b1c142e245ff8e0e17fc34c83be8c0b181438185c49b470b8c1df4da18be61b142534d9f86260cd26cec1390655366e2d0832a9b3316bc2e24d97843600da6cac1ef0a41180630086e30a41364e29086e30c02364634d83c09b1f16dc2ea4d8d83ea0f02343c7190d0d362e0f783c08d071a0c1e085ff0d3119fe38b87190cfd3626187832a9b0f13cc2e5463f8c0218fa368c7190da13616328830b8e121a0a17bc30b05ee03ba6c1c031006614ca6c0c22705b60a62055c1ff015606ba6bfc2d7053135f6279843708cd35ee28f8d798e0e1c243704d7786fa0e04049821905b20a626bac3a306f935ce2e482050406073c1ed4d5387e6354a6b8c095091a0fcc2224d6f85d635b633187110ced35ae2f685ca9ad3036c0758202882f01c420b4d678d5e359637a86349ac70c541994d6181c2039c01b421b843608742d54d5f891e1112041c06b022e020a6aec49701dd356e23884a88a4714042914d59821e355e03580828daf1c4436b420b81aa038c10342058416035c1024d558e221b126a9c095091a10f26a4c09507de35226a8c4871a9f01c41f684169a9b0744244851a9a9701ac08980829a93115c242843c9a8f13ec2e546e98e2a1ba26a2c5c30ba6350e3818d418e321c5a69fc5b30b8934f62e2859d065134ee10f82d704b9) (q (ReplayFast.packedGroup 6 0xd1a7c7c3470b8a088e111870e9f1b15ec2cd4f8b9b82056a153c681054e0cba112c225044e16aa7c4c5ab044e0e027c3c6d30dbe14827c2c08b057a38827c1c47907ce105472f842c8be3019c10785f09f0311f41f3853d08293dfe29e84129efb04943564f7b887e111427984e89ef3023423d86e49eef0b240e48df89eeb03dc0808aa4846f083c11b4f738a8e0a627b8c1151edf073c0774f6d822a07440774f6b87aa0f2c6864d3d87821a5c34c86810e0e34f27b4c0511aad25a62b389689ecf3d6c077809107013d96225844916d93d8e0e782089ec33cb469f4eff9dfe10321a5c11702122dca1a2c3450b3a0d2a5f2c2bf05862f927afc039089602727aec4d108513b3e0df8ece9e1338f42534e979d2e185a76ac0f300723c24258818d1da93d6e04982d901dd3d6608f812516b91ab603286ac9eaf06fc0bb8e2d02b9392e72582849eab0a7c7a9c21305093d4602f80369e7f02b415a4f29857a084414e82868fd312343f44bc9979212f45e2481d86161a6240cc39d102b0c6c1bd480389f602d40d943df85f20f7a199c24306651fee32786de8fe30b641dc475f8ebe20623f4c3f3082d1f1e05a82b88eff1404290475f9e5220743af87051b311d7e36988031e522074044808d0aca1fa43af84f31e7e1fea3afc8030da6159c3bf8f510fe220542b287e90c9e172c2f787fb0f8e3c643af80b51d6611a27a8cf29103a02240468f3d0ff53d3e18a83809e9b0c5419b4f4b89e602d40c181b09e9316fc2664f47861e0e2c1a34f4585220e0240ac55f0aca1fa421b88149e870e141be4f4189e610dc2734f178a023c5c26c4f3f8fe23cf628084d89e773c543704f3389ea3cca6ddc5ef1b753ce62f785ca9e6f07d42934f298bd63ca279ac14f097539661798e589e67060c2744f318b0603ba797c5c51e5b38941e04f2b82a20cda794c8030b96159427b87e89e4f15ec792c2910ab13c8e148837a9e43086414c4f1f8e0e1bc278ec2f907b53c6e78a86509e330224043819983de066278bc6d51e2b1c1c2e24f1380ce1ac46fb8db71bf2003412a4f11811a11f43724f0f811e04240774f0d89e613b22d1c5430dda168a785c05901713c2608b82069e0f380c355440f881e398e731807c9e0b074408b8e689e07019437e8d6702c10e5616083bd07293c0616083bd1c421a3c1ca4eff9cc601ea026c04d01713bf60988e849df714442734ef9838a0d040ad4ef781f20114229809e9be737cc31b4db98112019c16481c11b713bd60e683cf04113bc677881a704093a1e2988e869de714cc2d54ef1822a069c02a80b909ee0f62777c4f90b953bb61fa85aa9dd71acc2064dc981160b1c6e44ee988ca06ac05c4c4b9896345a1ecc3d90b953b9e24384169dcb13e40d74ee38b02178a6dfc20f1c6636fc1294ee186260cca76fc4750dc93b7603681d901dd3b6e713809c8b2316442e54ed98af6156a76bc2f90cc53b56223809c8b3316642e54ed381da12c2768c5ed0bc93b3e09281769d9b13dc2e54ecb838205da764c3b91d8f0c6c1c04ec585a607747354d5d83ba3572761c3e308193b062be80ee9d1707640368e8a9d7f0d741ad85aa9abb0b846ae4ebd8c5a185a706ce0d03ed3aee229809c9d7305746b280169d6f06ac7594eb5890e12c2759c5930b953ac61e685ca9d5f00d42024ead809a041c6ab4eab8062092a0a3c147047e00da754c15d1c5a05e2753c6db0aed3a962ae853104953a8e10d824a9d43182c03e4e9f8dca3a0274ec5bb0bc53a6e0ec8dc49d33178417083b89bcf379c3634e978c1601e274ac10d08c602ea749cdf30c1d3a4608b82029ccf370403c4e558d3a0f02727c3f10b5539260e186e49c830b842ec83b89c7f1b8c28f4e3b857e377607b804305423772718c117096137f60b68dce9bf73a0c10443678cce094a1afc35f0b4e0d9a6f7c2571bd337d42074de78ce20a22068c10501a137760438de69bab021c6fd4db580ce36d26e1c0671bb935ce07a8dfc8e33041473345f380d217ca38ac1b91ba91c4e07f8e548e2311d46e14709858237a2380c08d1c7d1bfe1648e4e8dfb11ec6f746fb89f635ca37cc4f91ae51bde0dc8e408deb06e471846f388e63922313c0870c4d01f6031807c80f3018c03c407f80c601fa03dc06300f505de044817684a7019c129409f810e027a051c08701450a1e045828682f302240bc417b811205ea208c0690821103e034840e8137021c04d442b811a10aa206c069081910560348414882701a4209425980ce096212bc06704ad0586032816082bb01940ae415f80ca057a0adc06502b510a60468428813b021c04e40a1810e0282144c08b051110b6046842c8d6b1c2435a463d8e1218f2327c7150c9d17de38085f68cc31c04330462d8e0218b2372c7111c7517c638885f08d771c44379469f8e221aea34ec69f0d391a1634f86848cab1a7c32a46e38dca1b8a35cc6e50d71194e37286528ddb1bec37646b78df61ada2fcc7190bf11bae38c86ea8d271a4c37c46dd8d261b72367c6930d9d1a9e34986a68db71b6c37b465b8dea196a2fac7130be91a8e38986a28cbf1c4c32f45a38dfe168a2fcc6fd0b45005e2fc80168bef17dc00b45f58bea005a2f8c5f1002d3a3e0e082c7072936ce0338db29b9f04940328dce9d1306dc7444d81812636026bfc0931afd) (ReplayFast.packedGroup 6 0x8225e6c27917e11b0607380d50962165c2c9858d18de301c5f680fd0d82300c5e1c4591d651b060378bdf0a7a0b2c240806d1786039c06a84b1088e03940718061004a009c04683e70d82151c2a58be705320a6c6f585cb1ffa06fc27d818b17992fd60dc8c68970f079407380d500e22e1c5fc8bf70962106c5fa8c6f88c23aca5c3c1e5170e01c425c86fb16752e1e0368b871fce106c25c8bd9988e2f260b68cb2970f07945acc749168f35ec2e34b3b9a4e2c7620d8d228f5b3f74007841483cb01c403585790f5a2cc480681e509722fda0f2c57900d601c43d68b3100da31240b581e4963709cc5ec4b17832a3af2587cb0f18de064c5c74b0f832a063c5c34afb8bd6172a571c029003210123d6c7b7083e15e4038806d15c61eb457d84b918ae05b46614afb81c60354101820903523a0a578cd2f0dfe324a3d6c5790f6e2b8c0368af10f5a2ba2578c16f02da2f22574c07100da308c0b58bd48f5b038c06a87ad04052b8e0f287b68a8b13cc80d41e5883e15e424f84a30e92171c382870b0e1a1ba437686e30a421d140f2874685db16bc2e841e58e4601c403680610b6214a42a285410a7238cc16585670c0e183c38a87310dca19f417e81e505da30fa56fc4370aad1ede038857900d601bc58a806d15ae127c25180e301aa1edc57f820304120f2c59e81c506820b2437f8aeb0342067c5558ac1010e047c70547b780d615e4038806d15ae06e40378b15093e1284251849b0f6e2b0408f8169202a0b2c15f8b510b1e2ca23dbc4b9096e2b7c39f81f51e721eda56fc06b00e201b456b81df00de2c545a780e701c6119c2e585ef0bd6162c28d8b51099e13941658afb15d52b7605a846c95b30f2c1044ab1841e3f6a3d6c20909f23a0a2bcc4a30942127c20e85790bde162c2ca85c90bd62cec5588ad90f5a2b8a56cc4cf01c60354037806d00d6018458d8acf163a2c3c27282c3162e02341f384290d8618a40dc820915e91eb6267806d00d61eb42728ae915be2bc456c47ad81ca038c038806d00d62d64266853d0b7e0ee456e87ac960f388c2e34ae9899e038c06a806b041212e45748b0716022bc61f38f811cbe10a2574cae90e7207bc0c1872e95d301ac0b48ac915860b2c29e83e70a921b02571c419083a128424d80e301aa01ac5a384e508ce082439f87b703ea2bf2558c4a3093e107420c85790bde17ac2c58b3b099e038c06a806f00da01ac5588b1315aa2d2457482cb04122bea558c4cf01c60354036806b00c212e41048ae315e20b2c5588acd155e2b2c090818f011206dc6e54ab195c601ac57d8ae1156206e408f816920292bee07280e300d601840448125037e1bfc7be8e291c16190c19d8179077207a457d4af180da01ac56f8af115923aa45834ae380de01b40358acf15c62adc7548af49677039c071851b00d601bc58d8b590a7a01c40368b3b15ba13342df87ac9677038c072807100da3d241dc45798832107424f84a301ce038c03580250f3e2d1c810851b0af22ba4777818a8af31734035806d15aa01bc5898061011206fc37f8b3b0bc22d241658578a04313c42e5501f87ce10a280ec1bf1ef9406e07180251a8e062a3cfc4b50b951e163c2879f0466201a80cc68106512a8e5518aa503262b82551c195031e2a8a80bc0e301aa08248024ebd813a3af40a150158e461ab2809c2cb057e2ce42c78b24a0234034598440f802a001c2074d1b8716346a807c06b165d2afe0388abf083a107c6004abf80e201ac5608419157d4016036806b2009055e0ac81571b8d403620e841f1a3d402e30386a908194026719860704a21b92802d003200a2aec036806b200f05a4569500580da400c0358af8a007400c0b6816f1781400e5e9900182d6307a7ffc2590c6a05827fec0e701aa361c2584ffb82d631327fcc4b70b952d060b68cba8df7035407384b10b2e1bec7594add80da01ac56e8341168138fe2ea8e3f0e3d3fde34e87209feb1a041954ff38fa61cec0fa87b49fe305b40b78bc69fdf0c2c370462b828618ac03c4fed87460f727f5c31b06d13fa60fa8af89fcf01c4036806b1fcb3124598816d19693f8e037806d074a0d7a144c54b05113f8630686af083a1034004807a9fbf087c17e8298872b06ec1ca4fdd857e3c4a7edc2bf1b6917ce2f982549fb30c6c1be4fd785960952750c4a51d421b226b0cd61082d3f5624a84169dc717ac7714fd381d6036c1044fd181b603642f085889f9f11747e6c3ef08793f2e2de85e49f930b0c07b8df88d8310ac2ba86db0d813f1e268817a9c8b07241668e449f8b06fc09281609f8701940e38e209f8304240d080b69f7f0fdc2d54fbd858a096259fc2d10556087c14c43978b9a178459f83bd072d3eee0e281609f7313cc2178efa9d5306fc092818f02d23aa27dbc1f51e5b3cb42e34fb58922153c1fb843e9f6716fc2d54fb189ce1fa42664faf839e3d6a7d6c31902960cda26ac50109a93eae05a82b49f530e2c1e04fa79a4a2ce420d8d2a9f4b2c44670841b19c53e8e66c8ce50a9633aa7d0cc3b19b60d046814f9f89f23ce27cec4fb08d12f2e5e98bcb03222da27cdc30f027a0caa7ccc095012213c42764ee5811e02447724f97811e024c15a4f9585fa0ad27c8c08f01263e427c9c09501263b627c8c2f905693e3e12182b6868f16cc7c742238446))) (q (q (ReplayFast.packedGroup 6 0x33bc0368c5701c6035410482030796067c578424f8686107420d807500da1e1412787ad02da14ec62c47ad81c6035429d8cc5155a37ea3c2c07100da2cec62386fb17910d0e20e841b009611fc03a807100de01ac0308343038e1e1459d8ce10b1a165c7d38d050a7a03f43d687908f0b012c03a841b083a0d0c0e3847f0e4601bc030853b19e21b063c882791a210d0e0368c5900da01bc618858d18b614f43a3424f8d82301203ac0290032101425c807481a301b403581bd038e2b3203ac3430096034423f8abd07f601bc0368aaf0d822f1c5f181c70f0a2dcc22e8c0d07ce09e45f8808d057e03f403087911bf201d46fb8127082a00441278e0a8f0b0fec3608447179a03cc01c806f17c601842058784955f01ac23f806d158a2abc559845708c6071c5618a9f00d601bc55b80610b1a165c5648ab91f0237dc7e44ab3810e023454f845d15850d0e068841d157a012c223847f158212d4035834300da2abc0e380e700c22c6c559810309521b1436b8f790dca142c5618087099e3f3c54f4ac1896a2af4068806b083a012c07180d50a3a37ec55940d1957a012c07180d500e22b1c25c8c0b01a214745ea83e984120f5c3cf40d180e201ac5608b4500da2f140e3847501fe0184014801901a22bbc31486cf080a111c25440d180e22d4c5ea83e900e213f422384f301a22dbc22e84e681a301c40368bc5168a071c030808701a22c325a9c4cf00e201ac5608b4500da2f140e3847501fe01845a98bc18c522e1e36e850a96ab083c1294b5381aa01c400c8087011a02245b78c09179e068422e80b8968b01bc0388be1057e2c3613c8bee95df039c0388087011a2dbc7e78c08958f012c27e80e701aa12c423084570972139c038806d178a01ac56084fd16362f54266816d0b761d043a185010e992af655e804b00e201b425c8bf7178211fc0e38ac70df62f4a563c06f17ba01b45e0806b157601840b687230f22165c5f54abd80e201ac25c8abb17ee10745fc4ab58b4e1332556c0e301aa06a4101479181fa0afc3a2c6e50d5a181c00280788d73084c6da468d858a37c233dc0fd00e201bc6678b9b007a0a8474b862688170afc10782a11baa027c20586170cce0952332c5b30c7b378c6c4453f83063f62204ccb9083a32d21f5ccc3083a33120abcccb083a3322025c157096e012c3fe87f90b6217043818d411e721eec1f58afb10010fae037806d0baa0e141c587a5072f16fc7f5415782ae01c40358ac1072e302c5fb8abf00da2f1402580e301aa1d0c25a816d1bf62f521f4cae3157d0e5e02581570936039c06a84b10ff21ff42d885c10e161adc21083fb045b13dc25d415782ae106c02586c1045908c629e87f8845b107407180d500de01b45e38bf917c61d0c0b68bd704120f2c1b68bff06821e920abc06b158e012c035806f156e01b45578abb01c6018439587430ffa0e5c562847306860fa41f5833f1c422b2433e8db70ff214fc20485c10e1a18fc0b98279157209cc55a8157041e1eec12983bd06763a6455e41578e5601841dd836d06de0ba43d28791045a08c40ab43eb81c603540358103020a2acc55c83d504110fa6036806b155e038c06a81c503722af456c8ab2868701ac0378ab7057e09e455c433f8a7a0b2c6fc8df7082a004c1f583e91c160d0c19f85c10bf21c0a025c06b03ca19ec0258397158917ee3578df71aca37e4005815c872f039c06a84b100d601bc55b806d155e01c4560806109ee2c6c25d8ab308ae118c0dc8ac3153e023423c80f50b2e163455c8ac917ca17ec7c0404b8cf60794038806b00962f9c5a6404b872e079433d804b00d614ec1398b0c8a77039c06a84b10a4b13dc759439783ca19ec1cb806f00da01ac59a8b1115a606e425c858d0b2e2cbc59c8b2507c6120429e81011fba1052025c67b03ca012c1cbc5250dc218f40b987070253171c3a4404b8cf62f9c02540c78b8e108c35c870c809701ac0f28b55166a12e45a283e3009604a406382791655031e036806b15b606e40378b19041e04040638126825301ac04380890e462ab457781e9034a1c92093c2bf00c238a47108fdb0bea36dc29f853b024e04a412985f902ae1c0c2e08748818f01bc0358b19057e01b456d81b901ce038c03080c70902102c23c8b5704aa2d4c33286690bea1a340928aef09ca0e5c28d467b83ca01bc0368b870cf612e425b8bdb0e8a106c5f680fb1d6633c462c820f02da38cc391860704f2373468882bf0e2a102c12a4c03811235ca5f6c4b709723acc07180d500de33146788bdf04060f540d38d110776063471d8bbc8e8b12dc3a284b700e22f9c58d8cc697cf12dc75947459d6603ec038806d18be05b43a48e330b8e181c381862f0e8a1d1c37b85290b62049c09485f897b719ec5c381e517b6106c13984b700e23acc66b4bdb8cf612dc25c81e517b609cc5c34bdb9d6633525a3c2c91ca12c6e79c8bde8d6b1a04197467b970e079433d8b1b168e201c28f86e10d6a14dc2104b1b80e22c6a33dcb8703ca106c3608c05096a19ec3c2c27317b519ee5e6806f17c600f4607806d057e2f9c33d8b4706de1e1233dc3bb01fa0a6c17485cb0cf60f5c3058bd71fe201e25f3c06f17c60afc07e820f00da2f1c0718bdf17ae3fc40dc86f51c66394419d860717fe373474c82550a7a30425efc0e301aa) (ReplayFast.packedGroup 6 0x68424e8c170c92191c04481c10cfa189423882eb18ba0a6c22e80ba893b01b4038818d03423b2c60b44218542026a11cc0170096048c13c80710f5a00ec036842101fe01e4303862f093a08e461f811f1df23dac5ef449d80e209cc13c803b00de3374036807100de30cc07f872300c201e4303823b19da0b040e286e5093a11c439f867b08ba33ca11dc3cb17bd08e607f874903be00ec09c82bf1c0e181c304860f0c5e373432f867d04e61ccc19d85b30b821c2c38786ed0d3a1cdc39c823907820bba11ccdcd057e083c12a872300e201b40308341155a150429685290be208e411d8121054204ec60b8b7d03421cba556c2ef08ee0e24372473980e201b46158cd3023e3be239bc3cb1e9a0dc2399c07100da1cdc6df825306da0dac61580110e721ccc77c8d3c8843005c09180710f5a05043a483fb04f201bc67a8d1308420afc07e86b70e1609cc2e08cd70b6636fa3d6c123009604e407180d504061c5627c84ba8283039c07180d5040612c427d8b1a824701c40918cb5028209e46574141809601c403681231846047c0378ca50272005c5748e07057e181c337862f1df232fc0a08715171e2c3c1bb8f55194d1c560258017024601c40a0818d02722ba40378ca51c0e183c33e82bf01fa035400c8e39016d0506038806d1846047c09c8ae900de329470386091b7a00ec0a141238096005c01d807100de01b40b7853b02821c543d680cb037206ec6198c3f1c0e181c3048dcd1b7a050c008812304a60d1c3a447ad802e012c0b7807100de01b43d68cf518be344c08f8b0a8f5b005c025816f01f600ec40b87ac8e2b050400b80fb009600ec038806d0e2a205c13c8aad18911c5629d8017009601b40388c5f055f047c0b780fb00762bfc03c41418a76005c025816f01f60354038806f00da00640c68195031e050467a8c5f177e325c0dc80b705361c5415782ab19ae33fc719820f058a392a38ac06d00e2317c0378cf51a262bc47038e510c0e34cc33783771ea633fa0a0c04b032a063400b816f01f601c406a806f00da018400c841f15d605046248c3316fa315c05c80b708ba0a6c13c8c5d187e2bc404684711c0e181c30786e50cfa07841744141831a012c00b841f15d6065403880d500de00645628ce3173633bc05c80b704f2117466e8cf3011a11c4586814106ee333c67682c10e292c3613c827305612b16025811f031a005c20f8aeb032a05bc0388ac5176609e45d68b0b9c0e2bfe303862f0ded2bbe2798468958b005c0258aef04f22b12577caff15e2035400c80b901c600940c5841f00e211742728d370a3a11d43958aee95ff2bc406a80190172038c012818b09e606e40b780fb00e2172c57f8aef08ee11c42c58d3895ff022c0468cfd06ee39446984af180e20afc16482c51a1a0ddc67b4aef837205bc07d803b00c2374a575c18f031a05bc07d807101aa01bc036806100322c3c63e8c8f182e324c05c81b908ba325413c808d08e2321c70382bf1a892ab60dc8aac9593181c3208ece958f205c3ad4ac58a76005c025816f00e2349c55ec8170e85151675985930a892aae7138e068e5b039c06a84b106871194759401780d601c40368ad700962cc41a18aff0372047c0b4815d0c66196431b867d1aca18c400b8b4d0206205c0fb818d032a1cb455548178a3a0792396c06b00e201b456b81b9023e05a40ae86370cfa035400c80b70536205c3968b20902f01ac038806d15ae06e408f816902ba18c4338806f162a0b147a9401780d601c457f80e701aa12c400b88170082012455584631685205e2238e0300d601c40368ad7023e01bc58a806109be2aac2318b4308b61cb45a58b2107ca1fe2396c0d5003202dc14d806f00e201ac58a82ab16520afc08082ea89bf065426f414181aa006415680b6802f111c6de8e0300d601c40368ad715fe05a408f806f162a04e40308019004e0634401872d1556118c22d8b43169601241f28141011a005c192820f04962c2a3fcc08b042617d2396c04109bf03d404e434380e201ac0368ad7023e039c06a833f17be0f5c1a18b4d1a8e12c21a1cbdf077601ac038806d15ae0f2c59e81c500de2c541ea8b29057e0d040b086370d1e0e642e6833f020a0d0c70586ff010e2bac0d08aaa868701ac03880e701c611d42388b4f1696146c26f8b1a867f038c06a8202849f01040c9814283e718b43224075808203d458b404b8a76093c03a807100d6012c5988b2f08322cd2025c075049e0d0c025807100de01ac0308abd096e03445608ac303e62d445a18b15169a120c16581030a3a1cac3fb83fd1d3d07ce03a824f068612dc0258ac3157a2b04068806f00d611fc55b81f3083214745898231169107ce037806b00c22c645ab853d0ff21d1c40b872d03e60cfa561c58b0b952b06038806b157f2bf4581841915fd2af602584fd00da093c03a834301c6035410483cb0406067c0388ab9899a169c1be4ab780da01ac56a8ab388322b6a1a1c06b157e2b12127c07100de093c1a1841f156614ec67a4ab38a760d0c20f824f009613f407280e300e201b46938c0b18be09e468984b7099a16fc2dd8f3916360ee46638d33155f0d0437a4aad82da1eb670680788f0b0a8404f4343849e01d402580711a3e300429d80711a6a11d407f806d18ae0d0c1f5851d02da1d0a1a1c07100de)) (q (ReplayFast.packedGroup 6 0x1b407380d5083a0344258812307d23092068c41b083a0344759841b083a034403685791849034607180d500da13ec068820318490346036814108c23082025c06d018e01dc00b804b00de034401d841d02de049c223836709ee3acc61a8b7f04f2137c5558c4086cf049c1b384b508ca048a1b3ceb3088e05bc07d841d00da039c071806f00c2048c61a845d04f2172c6318c41011a11e41f382bf1c0e181c34f86e5085206ec0de84cf18aa31942ed851a824f039c06a8029003212c4202812281a3077c0638017009604e407380d500da01ac0688aa1032a049c258812315b62b1c25a81b2824f012c063806d00d6034455081950082077c09c844709be184c3208231158e2b6c75985c909e6406c093423189f606ca068c06b018e01b40378acf00ee005c396812315b612d4239881704f21ff456882bf15c6111c2e5872b0206077c03085eb1d3e2004068812983761c5a093cacb024206dc0bb412380da2adc20d841d18b1031e00b8123083a031c093804b02d604e4094870d09761b8c1188366824f012c063813901ce035411684b08247031c025812302d2049a157c1a10171049e09c80e701c6035425d84f909ee080c2588ac08247031c025813901c603540358025003212ec27c84f709e2080c397818b01722a8a063c04b07f6049c09181690e92031c02582af024701dc1f48077024e005c02581230e921d1c2d885c10e1a1b8c1b3c5270e85048e07380d500de01ac030816b15ea2c0c0918279154a2bdc0208f750962111c1b3440b8c0a1742093c04b024e05a455e4127802e107403b806b08160fa4552827915ee2b8c223845d160202341f3849d002e1074035806f15ea041403b84730096047c023820f0be2049c36281c70f6e12a21f4c0e301aa0fa22bcc3d70b95102e025801700ee12d40208ae3088e03e420e85cb07ae09e4139806b15ee01bc57a809700c22bcc15c840a86cf0d9c24e43d787ae2f7a205c2a10e620d9e10782bf0f0a102c30b815906cd15162ff85c68a8313940c5449d84e62bca1e2c1b902021ab219fc087011a2e7211bc2c30dc908c625a84f709f201dc00b841b083a01bc67881b900960354030801901722ef404381950eb61d842e3870d0dc6147c23f86c080ef012c03b806b002e01b41188ad308361074623833f1ff508c6025807702d608c4035804b027201dc8028017201e106437d8b34846301dc0258139202e082e25a8f3881cb13ec79c4077802e012c036806b00ee2b4c08f80e5166a11cc11881c7093a2c94105807700960f143188dbd046e01ac0368ad3023e038c06a81430a5b0634101449d80d601b4569806f16220afc0829014846301dc035801701ca2cd40378b1100da2cdc2bc87fd093a1e941af8385046112763fe806b166e01b4569806f16220d041188b2c878b01dc035801701ca2cd4025806d15a6047c0378b111df22cb40a28b370af21ff4118c717100217841188b38846f01dc03580e5166a2af457c420b808e09bc58440e581ce0354258806b00ee0d0c5548bc3002e01ac03b8b3308f20234223804b067e2cbc02483e300da2b4c08f806f1622018407290130b2e15145928ae701ee06fc71440e5810e01bc0358b1101ca018401386bd1c0617d43fc842b041e2c7c2a38b0905320a6c154809f01ee2c92091c0e701aa118c258407780ee03ec07e80f3002e10740918d0b175608dc65541238b2e005c20e8071167612d42ca85ca80ef012c01d80790c0e18bc3048017083a012c037806d00ee048c1e28c4d19ce047c77c8d190096005c20e806d189a047c6de803b096a050c0c6820b08430f4c2e543c580ee0cfe07380d5047731bc25841238246012c03686070c5e005c20e8cb9189a08e60dc81e5823e0572091c04b00da18247018017083a00ec07380d509621d0c223846303ca048c27e8b5883cb307c26f8b7a8247012c303862f023e048c65d8145838e0572091c04b023e2bfa03bc017083601bc670841d1a46183c33e86070d763734072807100d6009c2c685971f4e3414240853d05860bac6f8857505363dcc67c4017802e01dc038804b0076048c0368c4902d608e469380ff023e01bc6718061028a34a40e3847503ca08ec68382bf1c0e181c372808b011233ec1bb8c8e847701dc00b804b00da01c4624816b023e00ec09182391a4e03fc0a28d29038e11d40f280e301aa0f3c103818d0c5507960368071189201bc671806106be345416483410e4e376a0a2c07700e2005c025803b024601b4624816b0472349c0378ce309fa07943fe814504760e141a0835f0f4908ee0388d0703be34541e787bb078a38942e34145802e012c036807100ee31240b5803b024608e469384fd03ca1ff407f811f00de338c0ef806b05c60afc70386070c12183c13f862f1b7a19f41158ef9028a34f4177423980e2039c07180d5046e16345d985971a5603cc03c8d07058618243078e030cfa0bbc1dd8ed4846f035400c8ee91d6501de3d6804b002e048c13c807100da0504139823902d601dc62f8c3f185608ec629823716fa0cfc24e81a10242305a11bc06d00e201bc0b58c33007603540308087054210840c6813d1cfe08dc630866108ea3dda210c2a1041e0afc6ee84210776185c3308667046e094c192833b06e11276036807100de30cc15f814118be03540308019067e) (ReplayFast.packedGroup 6 0x300252dcc551295258e18d839d06f9252e4b185670aca252a4b1c9630ad2296a62ac5610abe158c4a44c5394fe31262b3895c988f015c05c4c09861e3022342c6850d3a07bc1e183c7061a0b8c60683288d070e2c34143c38caa1a740f7838106f605d41c281990786025c17182b4988329fc2b28a56986b15842af8a5498672fc45484bef97de23da618cbf7143530ae2b0855f14b9309608680b898431584608c55f1405303e17e8c0d84560ac210ec3f7181610fc00f821d01b602e415b4c0b87ee14ca604c22b0651301e0f785c50e0a1c3432786e3033211542934c0583de1a62600c4850922166a5ffc18909d12ff62d38d7497f7025c15c4bf78aca28125f8c56514c92fbe2b288e097db15845014beb936215944ca4be587e6123421f4be38abe158446f4be18ac2157c4c94bdb9caa1c825ebc18b1d911bee37d85e697ab14041c58716979f0c6c1d6837a979b16bc2da8a8e9793157c5404bc786f607540c547d3802e1f4a5e2c45b0b320ad25e1c30f1c392efe04b8198977b396401b8bad81660ad25cdce5905620ad4059823d006d2e3e72c8f3f01dd2c2e2dd85aa960b07bc0f3888c955b2ab455c814095a72c142e24ab9816a0a3404a8b4d15d60a2c6b884f7154a1d1c24284af0b32111407783f702fa2ae40d74aa5812a0fbc25c803702fe06c2396cda70b8d116604a803702aa1cb20abcad311a50506556815709ee0a2c14684590b9617ac5758b4d1ae22a940a04aeb89ee008420180b315a31114256846c828305540a04aa59ae200cc1918b21088a0df4506c0eb0771050604a84bb07de00dc1918137164205041be47bb83de20aa302cf3b0a41055e22c8aad06ee0a3414581570396081c0c580db006611120abc4f715f62eb40ab8b8f084a157c5d68175169a35c427b80950976115c1f78445006e036c0988605099a3d242d683711aae1eec5408a1311de279c4468a8311d3079c5bd47bb91d2171456887050da6283409e87bb1fd2234a506c8991e7a221a474ca75152a27c450e85011a35181655288bd161613320abc4f715f62eb45cd8bad02ea2d346b88095084a111c14d845707de1174222803701b61244096813102ae3d241b8825d0c0a23c4545888f027a2baa302ca0d11d207bc5688ca1196232e465e8b8d197604fc03382c903921812589cf3d0a023e1a474c8e912022c4c47f4a0d944a28345898a2682af355c0ab4bad803a00840c580eb08892eae27b84031e692e761b6835e973712ec5c7c12d02a92ab627b84e9085e10cc04a8aad15812dfe00b87e08f6b005c3da4b7d83de2dee1c58f608fbf005c3ef4b0189ee2bea560c189051a13dc5608037015a100c23684bb02322c025acc0eb02cd26ee6d689ba865b0c3c1964b4d80522d325abc55f151d2d4e2af8a7496a30bf415c4b4f8b6e0e2c2e94b4d81ce1112598cb31133d2d2e2f685e296930e346ea4b4583a604c40c54b439c3a171a59ecf1b158d1a0e3418d88967705d41be4b3383de0672598c55f13392c962af89b4960b1ad4382498b806e0c8c2d54157933e22fc4c289a9137e262c28081ef02ae2c12590c1631e912c6e58d8a8895732ae4257846d0b92166c73885bb0b560dcc2f34ab9851603bc7d781cd15712c7e28087169637140453d4b198abe271a58bcd410e7d2c560828da08d331a641e34b138b5e3c5a587c55f14252c2e2af85bf133a26d44d289770a0207bc1c58cc09613157c4d2445986022c2458582b91e7211642f88b0d074639c2586c5ef060209cc1ed4b0b88be3ce2584c4ad092217c2580c05b05712bfe6bc85c695eb15b43014af38a5615b42a64af185f20ae234ccf150d312bae5f98bfd0b9e2fea574c30b06552b760e580ee95b70c042f846bb8ada14ac35d854c8f1b005c3c64ad383d221a2568cbf917a614745fd4acf802e1d62563c1ef032d1fee0f785270ff6065a562c2fb05712b06145818701dd2af63838650956f0b047374aad802e1f7c2af87d692f716bc2d9897a955726cc2af89bc954b26142af89828f2f1e5c2af879a954703fc7504147848e051a550c1c11b9115e62488578902f03fc7f04801810e3f223fec1c71e051c6623b871886cf072c1b347f9822a3bd2127c121049d1e1602187848f7705bc80047b785ae3f7a3d6c1c31f8d1e962408f7e8f3f03e475d476185a63dc23adc1251ead1d2608187108e130404384470188f21c0237ec0690df91656238859488c3075c230454183ae1502068c10b01a1137e02084de8e8f13ec56e47438bde0f7a39fc38b1b1d1ce60ee8e988c4f03cc31343a58bda0e92399c5511b011cc621f872d87de12ea395c53d081d1c9e06c80db053200d421f4723892e0b6c07746fb8b4e0dea376c31b06c10e961d28fca8c47188c001800f1dfd1b062dd8ed08d773c7c2e2467b82da2d1a330cdc100f517ce1e58f62881f103c2f9465f892e07742f0851a8c93084c7de46418a2613a2154c381055235da315c20f0592094a026c1070099181607c84771ba9102e2d7840a8be317bc2cd459587ca112421445798aa63dea24ec21f1afd118624784e50a350fa60988e0e87af14bc21a855686cf068c101414183b20ee2093c2910561048e716817a81a30aac063c059016d01de0298d56809714f47eb401780da01ac0638077002e012c0688acd02820f5c3cf812281a3)))) (q (q (q (ReplayFast.packedGroup 6 0x2b4a0cdc71d0fbe050427b88f1151616bc5568bc514b2066a3efca630e3b050409f871c8ef714046ca471d99e2325c3fb842518a616bc38e8567125e255428085c50e061c1c6a086d50e7e0c6c48f471d8b5e29cc50d871d0a020c6c2e289ef162e1c0a38ec5af0e3a29ca3aec4bb03de2d245bd89788ea31c143408cc50ea2159c48f8f9b107d1d464f78f9b11290a060f48196827f13c479c828102822fac2788afb02820a043a88c3309e213a47998bef18820a6c61881750eba04f444e85af180e1fac09f475d958e2cf43ae86508ea305044a5828189e22bec0a087f709e23ccc27487df085e10cc223809505021d4422e8a85061213c427481750ef6325c6838cc50b5e07bc2e287050e1e193c34e8199078e0a943c0813e950b061c72c8ac105691dee5138a9d1202171c382864f158e04f444e47519e6613c45ff87510ef612ea140c4f10fbe10bc219809515162a2453f85af0b861c143408a85097604e41404a858b5e170c38286e9085e10cc04a83fb08ba2a1429485390ace08ac54c895c850326a40c38281065e39645608c0c8ea313c457d8750900f159c497475189e2115c25d813902821fdc79984e902ea2ffc40384f108ae12ec09c87f70fbe0254217845b0866111c0ba8155003e34a46058a99050211643a889bd12f226145be88be8ea31d442b3896b125e1e0409f88b08ea3286c54888f70ea22a32140ca89135229fc140895c95332b0415b4807944e2a744808a8b0ea22a6235dc13d03ce1a0a10ec1a51d91050610e8141185508760a08aab16022af435d80b5043a2bac27b8b4d1572201c3a34ab989ee2ae235dc55f0d752e6e280873e957b157c55e4b8f80aa042c05b4abd843a050435d8aad14b21fdc27b84bb02722d2454a8a81143a23e467989f08d7731bc0a0c6bb02822f82302c50103ea181235dc4f715f61fdc10e86bb006200d422280ed01d62af41468cf517ad2a9624e837a8d77087427b8b4d157a2bac35d80b5154a11b455ccab917891aee10e8abd02822ab42af84f70fee26d445e8a591306269425d81ef0d762d2618d8bcf025a0e02592c4f70162100c2364ae987020df416c8298957b318c0a0c21d0282316c3fbc4f71e71050610e87f7088205042dd8ee28283157c0a042818b5e08cc5694141843a1fdc0a0828117c51356250851e8503110c1f784f9097604e42128561186a0a042b085c50e0a1a04369832b19a629342d084d48fef157c3fb4807954a0a3467a47f789ee2bec0a087f711a6298c65f47f7843a05043fb880714c72ab467a4807843a335c63485af0ac6254c2e2883d0a021c34300c1f50c011fde21288ef11f6239c2808d990e061c1c6a086d50e7e0c6c464445986363eca0a0c55f043a2d340a084410886124422c85eb1dc639dc60085ad070a0b8c2ff8bec88b300cc010803508b2172460082e319a616bc61a8c05184111660c68458828306346b884f70fee172c2f58141178a201c52c85af0337066c6d24a5988ba3e520cdc6810c9e13dc23684bb012e04e41958ccb0335203e2d4837a900f06345418a1f0d0a1c3c69f8cd513e51fde27b8afb19ae16bc2b18cbf12a6256c0f785010c0908762788f3904391f061f7879780ba10123bdc46d00aa05523aec59d15d11d465638abd1b590a062d785b114c508762af821d18de087414087510eba3ccc653475d997e111c27884e902ea157c2b1877b15f6259c4ad813f83de16bc2e287050e1a1c3c32786e30d3a2b1c0cc85210a4e362c09f84750a0a03e45a44751843a3152140cc63043b0a0410e842f086613c4274818702ea2ffc7998aad0ea2157c50e4751979233ec04a855f03de201c72c8bbd056a0c8404b837b03320e143298d9085030874217843309e213a40c38bff1e662ab414087510abe1d723c5c31b07560dea3aec0950f822e6a3a8c4f1085e10cc274818717fe3ccc04a878b0ea2157c04a875d17351e2e2af80950fee2e6a3a8c4f10b9617ac274818717fe1a14387855f1b32203c5cd4281885e10cc04a82810f162e6a140c42f08660254140875117350a06584842f09e2172c2f5809503de2c94140855f0d772dec4bb428186360dec1d58797171d0876615821d18423ccc140855f17c630d40f78b7b0ac2275a140c4f10b9617ac669421d89e2172c2f58cd30abe3ccc18d8281043a3eca140c425050215842d786bb14b134ae0f78fa89a5313c468fc05f00b612ea38ecf150dab140436a871d1e7a346e6d581751e8517fe2ff85c29a1b0ee41bd4d0b9af63662683ce15125d33e62f58cf899ff33fc5394d058ace255267fc565149d33ee2af88f899f30bf460045d18ada16d42e84cf78ac2293267ac2fd1f5533ce0f7868299e32a4c677c56712d933b6549856514cd337614c837a99af158c4b34cd596422f3e18d8381179e062a669c55f0ac2297a667c0991771332e0ba830d0701316e2f78c5b08812f5e0c58bd706fd1bae3758702997f157c65f4cc98ace243a660c3851b453296652855f1981329665288f6998b22c42b388f6998708cc5e1cbc31a7d33062b388b0997f158c4964ca78abe32962b188ae992f2a442b3896a9927025c0ce4c7d860e17c2637c56312c931a62b1895a98cb318c184c90f0ace26c217ac30905e9318e2af85631219318624d856b0b3502f602b80bc98bb0c3c1944c5b860e) (ReplayFast.packedGroup 6 0x37a271dc553087d1f4624d8c7c8e4b3ccc39247cf861e372a3b7cb7f0b7e1e3400b85ad0f460c3c71d876f0fbe08b23b7c5bb002e1f943e980e701aa12c43e785690ede17bc56d85cb0ad613c420585010fa138ee3fb8ae29c73388c6d64e1d8b5216941b24e1b8bd63f2a70ccf250522203a40bc473102d08e60b482388e6317ac3984c0f816a303a3c2c0f70f0934f627a8d3c9c2f019c8044ddb80ca376a70ac1bb1e0117ee03285fa9beb14f47c08df504ad37a629e8de90095383620f803f00f5381e0b68817083a359437b8013000a3bfa6ffc0511b2d1c7615282a70e3937ee7568aba9be3013c6ab4de384860ae20cdc5e505b6066c1bf81350315372e09e8da89b93160479843a985aa3db21d3c3a9074e03ba6c7c5011b1d369e047809508d536963f48ee708cd368e2d381368047024404980dd01be3b240114d9d84c60da21b1c5a90b4a0d8a6cdc6430c11364624284b0951b2ae427c8a8d006d362601b817f15a1360667d859a86b30d642d54abba0062be48038aba9aff105c28d84cc9af7024404983809a6702546994d798a3611846b9c1dd06f9351667c8fb29a7b06042744d399cf613aa5f7c0d717dd1e7e022879e9a6f0c5419a4d3583a604c40b34d3387de00da698c4fd0e2d1a462bb86930d21298e2d48a629a5f0b842c44d138b6e3d1a688c43308cd270e4e1850113892cae5958d110836344a68dc40915f12a360a4817f1519088e2d782231b31341e25f821a86330c5c18c803699f30c7467c4cff80b23a5267dc0d901b6162267cc31f006d32fe24484b08f23019c3c84ca783ea31be250852698b3054419c4c578b7e0c7c2d54c3189fa102a610c0b51f39188e0348622825f04bc2d54c0f89f611aa56acc5915aa107462b4b599756060c5ac4bff802e1dba5edc0d901ae0ee25accf9917fe13b259ec22b04fd298e1fc8ab892d71124551495587160efa4a5ce0109511fae1c58bdb169d1cc61d885830bc9181652c85e48c03159c4ab419b8762298c1bd40ab833630c40cd8605015629cc27c8a91112a1cc454985af0a02171479c870d0c02286a398c605129502ae27c819b0c0a2a440c18f3309da123c398815113622d640558b3c8c0b3e7c3f5819b12aa181418d896a8c0b25543f5819b167a32fc2b1896712a620f42d7860492d732fc2b1891d12ce2c5c41e4955988231523f5cc6f033730843f5855f194e25ac5ac84f9063633e479c819b0b8a303c2b3870312aa24bc48f8d41173533e62af894a96b313e418d830d03063ccc276848f0e6204e46d48b590335329e3f58315194d33ce0ef8e2299e315944a24aab97d62aaa66ac565129d1cc627c84bb036211743984b3d9e66144c0c18c010b7e2cf23f5c7eb184133160c1837c92db100425d47eb8fd60a4c2af896d19aa14042d78cc50b89335628085af0ace24bc2e2870d0dc614840fa883e92db157c2b3894b12d9334e38287030da6350468d84d69997040c6d04cc58bde1c0c3868d410dc636ac290838503be386a653c55f19911fae3f580ab1869325e1b68c638bde385a3f5c7eb0b7e30040c18c348fd71fac2e68c35167b060c6318f328fd712743f58c41181d1276799818316b2318a055cb3d030635dc5748381093a02aa631c5150fe1144611f8247006d0a4e4b58c628157060c1c08227006a0df41d084f51e6614442768293015610fa634c5631435318e4b285631521316e70084a4929717ac4a54c538d3e184a4b5c5670abe25aa624c1051bfd31062f58d46986b159c2af89549867160c17b889d01dd30c66348a7e9843157c6244aa586362a943764231816208c2607c55f19e1252e6a3894a981b0c8c5744c078e7e19fc62e4c019f122ba25ffc433157120766c6881d06552ff627c818309d92fbe07584b0907307d441c4beb891e11025f0c485088102ee05d8bcf80b206c23f8c3810fe20df25e4c48f087d2f160fa83c6977b16ec5274b7d9af6171205dc1ad0362042405d47eb8fd615842b1894496b3144c799473b802e1cea011c09100462b425a6cab906f50a4e0138229052603ba59ec091005a2ba24fcc5af0b6616c44fc4b1783ea2dea575c1df03652a36546837d039e06b24ddcd9913752b461be837f01262ae2560c09101260dfa55ec0d301ba08247724ab986420c8c01b4aad8122023c0d84aab9ae211045ac84cc95332ff45274a8d835a06c4084820895172b442354a85859e0a62531c2db0bc929661bd87330b55293e2f683a30bcd289e1f7843e92f316bc6d4490f9b36135a44ec1ff07b91fae4aa8569149d1d762d0875c8fbf04e46d4475d9b3a12ea38dc22b1c11174e18785d320321c6a396c31b075e0df238ec697078d1a161518c5c8d0704f4197442587de110a0cdc5af0b6627f20a0c72d065d04fe0cd8141186604fc0cd84410d0605046208cf9028204fc67f814119da04fc2208491090a05042128adb186214046cc87170e0e0e2c36a831b13de15944ed4683833605044a5419b827e050427b87f7033626f44c289a91362159c48785cb155a17ac4df8683117e29643ae4683828233d4487419b89ee2bec0a0813f0fee13dc38e87df033623fc5448a25153a07bc5568a59097604e45a4868313f5066e09f871d0fbe1fdc0a084f703362ab452c84bb16921fac513890113fa1a1470c47eb89ee12ec09c85af181e)) (q (ReplayFast.packedGroup 6 0xa7614e90619a762d9282fc2c305dd373e0e681cb16b6373c5ae4dfd839e07640ea8b5f1bfa2d6a81cd03916d53df68308f7d16be07340e581cf16b62d745b5902b16d22d8c13c905f0dfd3df65b48f7d04d22d8a7bed06102da2d6c2628b6f01f606d403181d916d60b340e98b5d011237e43338df720ca3df420a50658a7a418e2628b6ea0c31204241905716dd417e07e8b669bfb37f45ae505d9c662d8282dc26316d1416607f8e42a0770b041668b6716ee04642458e569fff11c41f2842a9f8b2d9c13c8b6884b3071403283411f8a37e47058667002209627e2c00b001a3ffa6b6c10505760b7416c8b6316ca09c45b0868d1ada40ea31ac2bb05a20b4c5b18b6b04260d0412c86351f89415e25e8b74a0ab0f2439c505382da41460b38b5a850b0af414e8284a09f00c416e903904b9355623a8d54a09b2da412f8b60a09701ac08880ee9ecb06ec16086e49cbb0afc1628b671cba2d927a8ce4f1ea13bf610782bf08e601a408280db092e12445ba8b71011a3bf45af81bd0a3a1b943628f65083201dc5b64f6588e6129403b8f649dfb0234239806909c62cf43588df71b6e37e412981c703860cec5ad8efd16b941262718b67020a00f403e86070d5240bc5bb8491167a2dc2823c10f06962a7c271803d20852d0623f8b4116e9411600e8d58a08703fc03e504196ce40fe13b8b68a07b041425544e3883a106454f8e8d16d9110616d84910aa6162422085eb09c6172a81dc29d05d50d561aa8b68a0730d3c5b446b981161ae2138d03504e140de00a804aa06b0414165841d0e55289e22b8a26968311e42398b7116e602545a0503388ae2db26f3c08b01122d941bb8b5c8baf151c2ba4271953e09c45b441c1888e379c5b581c1038a2d745ad87671a8e175c2304de7891e02fc06585e11a5e151c2a984a71bce2d92818c25f16d140be5b382c3020a1074395902d96c640ae1348b68a05317847f88d2ea037406c5af8e85204f04c4812cb5d0386408e2608b74a03706dc69a8b5c9dc709f45b44ecf8a7a0f8c24084149c5b3f147168ece9cdb17ac0778dc91cda3b8a80cc56513313bd677a883d0ad221fa66ac56719a93bd62b38565106d2f2e77a8bcaa02f130c2d550159a7e27ca809c5651299403e2f58f30a01313ec2334bd997b22cba0afc16d02bd401e24186e49fb73f6c15b4e019c02129a802c6ad0bf6400e009840ca0030e040ea837a9ffb0a4415a4ffb821a119465f4ff18b5215441c04feb85fa08ac0934fe98a3634e40774fe7822637c23f5c1e70fd524d62b3856512693f8600d802d04963f6c7cb4f8f811e024c7c74fdf811e024c15b4fdb803600b47ed4fdd87962b02780cf010e7d3f6e17e824a9faf025404784689a73038406e8095012234e27e7ccb102da3112763c09301223b1a7e4c19103ed0ace17e82b29e9f024c0488f4e8dfb1bf4730ce610f593f1e3f48ee708d13ef615582d3070207540774fa79f3a0a345a64f9d806e06245684f958522049c188c2b7021602e209dc31102760caa7c4c2e10ab13e1e08f8144842b083c10a83289eff15944414f7d802a0952350c6a90d413dde2318f0a9eeb380c04e4f73838a0792706c0ff1c193dc62258aa29ed7145c7714f638aca28ca7abc03104b93d562b28a60953307440e58a9894b30de452c4f5381520ae27a3c3a307b53d0e11282989e770a341c04eaf803e3aba79ac10f04050ea624b83a89e6316ec28c85e69ae7075c6b94f1b80c63c6a581c0fd020204145814f1b80ca01a456b4acd837e06dc56641f98a3a07e277fc06301fa0af43124ddd877a0b046ee42e985d238ca176c50105d91506148837f06f616a409a85410ab93bd678d8ef51dfd13a609684e89e3f0dac7704f1b832a3bfa395c4810e553c5e079807c9e2b06ec08186289e0717b41d385e69e033fdc7d44eff971a063c5c24ef5832631b2774c03102a93b9601c809a824b04940ae4ed5825e0552768c12502f13b2e24784e51f9938de2478fcc85d338dc1744ebd807201ea513c485144d3aa600e8ea89d77022c0448b829d5300cc2024a1982d22da247ac6a70c39236600e8d5690df003c00a8db4905f20bc50c886f03d22362417c82f11ea079c449482f83ea07bc4174ea187de2f2228fc48308ee147a1a4c06500ce0d2274fc2f905613a66756827e9d2f18cc0f24e95886e3c32320c4f10c813a4e07e8e9300f93a0e02f824a9cf7123c21e4e778ad62b6a6d8c10508ea36c2737c3010bde0f72734c05f1a65395614a828b0155394608284a69c9706940c54e4380c6390a5a0c11300d607747344b3d88f20f9c206476f824206dc0bc4767826215023aac1c702c11d362bd85588e8313c4274472f85c62cf2392c5ed1ddd16b607e807c81cf13f4290406196fe1dbc3da8b410fa6018407387410a021d32073c5bf0b5a1f4c3c685c50e1e1a743b7806f00d607d41e382e306e2405c09c8b3d15a501862788b4109fa01843e981f503de3ccc3974061968216b43e985c50e1e1a741e3870d0dc6149c082806107820b040e4847509fa1c14327872509d205d4273801701ce00a46d08447087e1d9c3aa8c4f88aa06623b3c4fd1e651d561c284fd1cf21d9c1c585bf0ea91c9678c8724968316fc3b7801701aa038c10483711fe612fc65d4b37989e2d0459b474d8b761d326f4c481041e) (ReplayFast.packedGroup 6 0x2248158b630a7a370a3fec07d16de10b45ad811d004a00ac0ed80f11bfa03bc5b98489090a2dd43fe8b708d7310b45ad8089037e04740648e0a8be70b4c16c8b6716ca419c35c4579885a2d6c012802b03b615e203ec03300fa105a03fcd650c1a01fa2bccec502322dac72b834116c501f603e833b085a2d6c064811d003a00c407680db08de124c246848704ba2dd45b88b7316c6071c0468dfd06822dac5b486ad1aae17cc54f816d16bd01f62168b5b019204742bc846f092612342438b7516e22dcc0e3808d1bfa382a003c00700f91eb62d68007800e094a3b0d05b16c51bce249848d16ea13445b8461f8c8a199c10984cb8682094a216c42d09962ddc16d82e10262187a265c42d09962d9c09882d3059e187a265d06309962d8c7718a9f00c604c45ae842d05ba2dac16b8b6520ce409c06c8089019204740ed84811c422a8433e818d0de60eec1de820116bd1bce833905e8997419c2608b750906409c033813116ba02240648df91bee38846db84c516de14f4025c761009510b621684cb16de15e601984168997132c5bb802b004a076c21680ef01e215e45b1813116ba0224064853d09021bcc5af81b71e2636d43b0c01508291bce0788ee3069619e6271872b153d132e09881331562132c7f885aa89971bcc21681db026204cc3b08b6b15622e1c5b8802b004a03bc0788b5d019204741ae83b907760bdc5b382ef0cf2190c3d684cb16e92e1e2a9838095631bcc21687611a5e2daa379c02b004a076c21680ef01e21d845b5857916c6019c0988b5d011204cc064811d0066177c2f085ab16ea070c37f8b7108f6189432387ac885b10b43b08b6b03b637f45b98ee3153e03f407d8b6716be0f3c6f6442d8ec22dac2168b6906a2406a216c46f0af22d8c033813116ba0224064801d0c4a38846fc86471b6e37dc2168b77170e12342428b6f16e614f481b80db0de62ac25c3c13116ba0224064846f0af22d8c03386250c8e10b45bb8df91bee036c08e801d16e21eb45ba849309122dbc5b9853d1c8e2ac66ab8a9e885b047424b849108591e46012802b03b603c46fe80ef09162dca3b0c131070a04cc1be457986aa3d5a132c265205d032615d803101920974064905b16ce0b0481c442d96ea0b163d68b708553107483240c985760094015803103b62d8c15f82c516ce2d9406482a91cb20a62154cb63058a2d941648b6b06ee00cc0158025003a2ae41658b77006215441548b751316132c09b42a996c60b145b282cb16ee154c5b882c916d60ddc5ae82bf16ce00ac06480250ec22d7c2bc8b73019e032c08e851d09a21eb45c3864a81932d8c1658b7709222dc424a8b6f07ce125c5ba8025058a2d9415f8b6705922dac06780c9018a0474019801d00562ae41bb8b5d09a21eb4322864b0d8610b42a382a916c2083c2fb803d1b7d15e61658b7703b6122c72e43e989fa0fa47078b5d023a04cc26284c716de16ac20e857916e2398459e45799c1e00cc1f4857916ce1e445bb82cb04c62d8a3c8c4910dff153c7bd457985860af45bb857916c91a2e367903c8cf706f46aa43998b9a2d7c0dc833b01e2034c5b381db00e605b408d8b69069e2dac81d83bd07321a2c305825f20b90d6618f83588c930b5470945fb8bf61032128cdb70c91076e37f82510f222dcc0ed8b6f01d6107c6a78b6c84a31e445b9825108ea2dd40ed8661897a2dba128c661153e1e445b98dfd04a219ec8158b63036a035c7b48b611562410233dc79116e637f48158b63011203145ae81d303aa2d6c12c8b6a8cc341ac5af879116e637f48158b630cf60224001800b16ba074c0ea8b5b16d605b43308ef88cf741ac5af879116e637f4128902b16c606d433d8e5b16ea0b245b59069010241be308906d8d9e1d22835c79116e637f4128902b16c606d477181cb039e2a7c5ae8b6b01120b2472d4dfd81fe4192128c2510dff2a7c0ed8b6f01d6035c20b80211aad09460ed8b6f036a03ac12884170fd20fb45b88b6d011a1bfa128d02b16c60b241288b6b20d241ac6fe46ff807e390a0edc79116e61bfc5ad81cd16be040c0e98b5d011206d48158b6300ce07645b582c903b62dd48368a9f083a3552836d02b16c6019c3c88b730dfe2d6c0e68b5f020611cc0e98b5d011206d40ec8b6b059237e46fb80d71aae014c5b6903f88323b0a803c27d14311bfe3c88b730dfe2d7c23981031c0e419237fc79116e611cc8158b631dc6072c0e78a9f16ba2dac07f86fe9b7f40fc54f4791a0ca36fc5b581cf03b207545af8b5b1eb21e446b286f68f2336fc5b581dd16ea41a40ea81cf16be03ec3c88b6f1efa2d74044902b16c6019c0da860d1c662d8480386249efb120c23d8b771efa2dc2803d02b16c60afc83647919b7e2dac0ea8b5d0112073c5af80fb03ba2dd40ec8b5b1eb241a48158b63036a11fc0a287911aca2d9c3068e3320e536fe6df8fc49efb0fcc7ea4dbf9b7e2d6c0e68b5f01f6074c5ae808903b62dd48158b630592019c0da858d0e122ddc80386769b7f36fc7be8dcf8b1a2dda6dfd02b16c60d0416490711b9e2d7c07d8aaf1b7e41ba839c26f16c141c631b8db720562d8c1a081b5168e18ac07e906f96c241b61378b66a0d737040405069839e07645af816d16b519ee8158b63036a076c0ee81d116b62dac33d8b5ea0cf03f4832cee3153d))) (q (q (ReplayFast.packedGroup 6 0xb400d802f012a2dc423c8d6116dd0326037807116c62dbc557847916d62dc42f08461026901f65af8a9f16ce01f423781db01de03245b181c104a20e6419d8b5f153e033423781db0a3606042678f5916ba048c0af425196d60ef454f816d0182033c8188b61053a0ba20e0cb5f153e178409a818188c22dc423c866081931bd45578b6906762dac39c83cd019204d67ac8b5d019a197c26781230ded032632f84e10b9501f616f82e116c62abc5b5404b806601f45b7804b16ba04d4064846f090211fc23c8b7716ea2dc427284450a9e16ac2ee84608193012c5ae842d16b6032408e80250056076c13b8b7504a209645bb85f3092e03bc0c08b73069639cc0898b5f16ce2a7c0b683c48303094413b8b7504b22ddc2f983cf00fa2dbc2168b5b019204740c08b5f0372381c3569007153d0606128825916ee17cc13b8b75079e06045b1807d16de10b45ad8065019200940158ee30752138c54f8b671ca6070435886b31b6e18443d681590101070603e8b6f09c609645bb827716ea3b8c54f842d16b603240328251079e17cc729849700962d740198b3d081a2dc400a84e5038210f212cc25104ee2dd4012804b16ba09645b38e7316e601f45b7818116c614f41e7842d16b6032416281b916be3b8c33c425980fa2dbc0c08b630a7a09dc5ba8251079e10b45ad80c9004a00ac16281b916be3b8c7828a9f206a2dca128c18116c601f45b7842d16b60324132825104ce2ddc29e825916d60b4c16c8b6716ca35b43468b730cda1acc7c08ecf16e235245b6425181da06045b1827716ea01f45b7842d16b6047405f8dfd20ce2dcc5b3857905aa0b3c0b08b7716ca18dc29e825084cf06045b1842d16b6032408e82e105b62dac5b281c506823992132c18116c609dc5ba804b16ba10b45ad80c9023a13945b8808d04ca099c5bb82e116d60714726426784ca012c5ae827716ea13945b884cf03022d8c03e8b6f085a2d6c064853d04b23e0c5b5854b05b22d92132c0ed04ee2dd42168b5b023a02fc6fe906716e62d9c2bc82d5059e05845bb8b650c621af4287418184ca0b5c5b2808b01920b445b39067085a2d6c03282dd16d607146fc8633023a06045af86ad0dee28641338a9e8a1f012c5ae807d16de133c272870116e106067718a9f04ca0b4416e82df16ee036413b8b7500962d7403e8b6f03b639fc817818104122dcc3608d4c84cb09dc5ba842d16b6032408e8031079e09945bb85f304ba0cec70581c5209e2daa132c50f04d62a7c03e826516dd143e13b8b75079e10b45ad80250056076c5b98f0509122d7c07781b902262a7c0b6827716ea012c5ae807d16de10b45ad80c9023a1ab4311808d08362dc45b684e51a910f3e012802b03b603c46fe80ef09122dca1e4c2dd04b909de81683c916be143c5b3807d16de0f3c5bb853d085a2d6c0648b690c6a03ec13b4635838e0b121e4c3cf16ee143c5b3804b16ba10b45ad811d02fe0f241698b6b0682391473e87548793143c5b3811500fa2dbc1e78b770a7a10b45ad81db0c6a1ff41a08b6b16d20f24100463580fa2dbc1e78b770a7a10b45ad81c701920b121e7c50f16ce10b45ad81c700962d74064811d03b60b543c885f31c1618d41a08b5f16d60f3c08a817f040117ce0258b5d006617ca31ac50f16ce0b543c8842d16b6071c064811d0d5a05b450c827784ee2a7a287c50f20c9187e29e82c4872b39f41ca450fa0ce10b45ad81c700fa2dbc0258b5d019200cc162853d16ee143c2f9c08b011a2d945b884910aa60624222450f885a2d6c06481c716d2012c5ae8135023a1ab4705816d06760d045af8b6b07960dc41398336858b3c4c437841480970b140258b77085a2d6c044807d16de0324012802b03b60b543c8850f01de412c08a8119153e2d7c5b9816d08e64072287c04b16ee10b45ad81bf011201f45b78065019211bc248848b0c522dc45b986b30a1d0b160258b77085a2d6c0df808900fa2dbc03280c916ce419c35c86290d660b14248848b16e22dcc287c3e705521032162c17500660074012802b0c6a10b45ad81db02ea368c0258b7716ce17cc30f902b16c60d045b586fd16ea00ac01280ef20ce06fc064808900ca1ae431486dd1c52190c08e8033058a173428784cf09a22dc42a98444858b33ec2a982c48dfb00ac0128033003a00c4814898a8d7310b45ad902b16c6187c1a08b6b16ce17cc0258b7702ea01f45b78033003a009401581db08de11fc23c80ef16ea2dc47e885530c6b2ae41c0461f96ce17cc8158b6300fa2dbc2168b5b004a00ac0ed861f16d618d42378473168203bc1a58a9f0dea2d7a31acb6720ce1ae230fc5f320ce40ac5b186b900fa2dbc2168b5b004a00ac0ed846f08e603bc5b9811306962a7c5578b5e8be7419c0258b7720562d8c2168b5b037e01f45b780c9023a00cc0ed80ed05c20b6c5b58b650682187c35c817b08fe11e42678b7516e211142c38e10809740ac5b1842d16b606fc03e8b6f019214f4240804b0c6a2d9c8338aa1068217cc5b54635809601f45b7902b16c614f42168b5b059e18d45b2404b80fa2dbc8158b630a7a0474012802b03b6012c0788dfd01de2dcc244848516ea1bf45b8404b80fa2dbc240902b16c614f42168b5b037e022403280c91c4218a46db86b300952a8603e8b6f090210b45ad81bf0192) (ReplayFast.packedGroup 6 0x36412e404b82be00545ad8b6b038a3b8c54f8063000e03c400686e50c0e033c5b6804b03b6374c8298b5f16d2097c0d18b60819f3b8c54f803f019d00360af8b6b002a2d6c00380d50096022c0468003001a2d945b8817b16c208647348b6d019e181c6e684cb20622d8a067c00701e23b8c54f804b03b6095c03c834b019d05ee005801516b62dac0bd8b63068218ac3348d651f7505ee0af808b20c1057e00a8b5b16d6071400380f101aa3b8c54f804b0676057c5b1817b011602340058b6516e2087c1098b6d1cd22d84128834b16be05b40ad42518096022c5b2821f011a2dc400380d51cd22d84005833b002a2d6c771849b20b6046c0d186070c5e3eea0d1c00701b6068a0adc15b1b8238ca109c17b0016000c19d801516b6071400380f11dc62a7c1098b67023204545b98b5f083e05b47c5807a842705ec0468b7101162d94005833b002a2d6c0e280071dc62a7c109834b16be05b41ca815a8427001c0788ee3153e107c5b4834d06ae084c30786110cfa1b3c25382eb088e0a6c39385550b55084e7718257153d05ee19d801516b6071400380f11dc62a7c03186e50c0e084c0bd825716d9084e00380f11dc62a7c0318b73069604645af8e1516cd05ee00a8b5b038a3b8c54f8063000e03c4372860701b60354069804b0936416c08d8b69069a0d5c0bd8b610347411c0c0cd4f16dd05ee10b8f5082bf00541268396824714742864015802a1d8483181230d52001c00a811916e63b8c54f841d0f4a163c5bb4123802a1d843038007002a04545af811916e63b8c54f84c509822dbc5ba8473037a057c1648b6907d22daa00ad06316ce05ec5b182bf0302181c3548dcd0246068c1288255002a10420d1c1810c0e1aa40918b6702f62d8c15f8ee3000e37340258b73023611cc206801504a60cec74241238302181c5b3817b16c60afc7718a9f083a2dcc12884c102462dd20c0c04b03b6059c5b3817b16c60cec81182bf1dc62a7c003847f02be06f45af834b09c604d43d680091dd619b20afc00701e23b8c54f8063058a09445b9841d02bd05ee02581db06aa059a0afce53000604d2091c47f0d52001c0788ee3153e018c2098415083a003c1a581230dc9001e0af800716de06045ad81c720ad057e0af8b730346001c5b780711f8a40ac5b182bf1dc62a7c833804b03b6084c5b2817b16da00fc20f82571c86181c046800d1b9a2dc4129848d06763d6c1328b6a82f7068c0038b6f1f8a40ac5b182bf1dc62a7c833806307da05ec6fc800716de02345b8848d1a9d05ee0038b6f082e199c7718a9f00c63f1483381a320562d8c15f800716de12345b8808d1c52190c2498b751ef219dc17783bb01da084c5b281db04b22dac13385cd07720cec1bb825316ba0044379817a84cf3f148158b63057e419c7718a9f00c6068c0038b6f091a2dc404686290d2612545bb8deb053603b41098b650aee151c2618f4284b33f148158b63057e419c7718a9f00c6001c5b7848d16e2124c5ba8f790cee0bbc1dd87091fa62d7a109c15f16e6068c0038b6f1f8a40ac5b182bf1dc62a7c83380630116084c7c28df90cea182c12b8b6d07da1fa47ea8b7105122dda12bc03f083e410a0afc58d000e2dbc24380711dc62a7c7e2902b16c6419c0ed815f04b23d6c5b28d5116da00fc12b86bf0c16199c03c81591b65095e0038b6f090e105c1f0825716e22ddc0ed807102be09647ad8b650a96068c21584471d69057e7e2902b16c60afc833825716e202347718a9f00c6068c5bb8f110cee001c5b781db1aa22db401f84c51ba62d6c0b6815f16bd09961a0905084b32dac0e281c916b613245ba4257800e07063f48b6e8347001c5b781a31efa2dd20d1c0070cc1060683180078382012c0ed8007067641440d1800703022dac0ed81b916be2b645b441598676012c0ed815920a1001e0038b731dc62a7c7e2906720562d8c15f82510b1a2ddc207841b16da095c33686931bea2dc42eb8a2684a314f46e741c188f211fc5b88b75000e2dcc2448ee3153e070420d9033096107060038b731f8a40ac5b182bf1dc62a7c833872b1b9d068e7e2902b16c60afc83381a316ee120430f41a3800e16345b94007880e3f148158b63057e3b8c54f906703b640d4003841d08e62ddc0e08b6501260b6c077806d16b6068c3948250838340ac5b18ee3153e3f1481a8b77080e001c0e08b6b05c209640d18b5b1dba024481241a38096076c0df81c703722d745ba8b5f0b16172c0d184e1031509668158b63011611cc7718a9f083a3f1415f906704a3018c72941c1a0562d8c109808b08e63b8c54f841d1f8a0afc83380631ca611cc7718a9f083a3f148158b63057e0604129866d1b9a181c2d680091dd506060e28b5b0676406a0afc2c31ba237b209ac41d2085033e8298b5e800f2dbc5b1800716c204d45bb903520c9001e15f80691bfa11bc1388b770922125c5b88b75011a0f9c15480071bf237dc20640078096076c0e38b5b1dc62a7c59e86b10d6636dc30880cf000d04d615f82e309222dc424b8b75055202346fe846f1dfa2a7c01e90491c86048e0de8b5e819f0cec0b340c987da3f52060c1190c9101f65af8a9f02da030406680cf00fa01bc0648b6316ce2da40918b6b20aa0cec3354123818203340378b4716c501f609181db00fa0b5473541238096)) (q (ReplayFast.packedGroup 6 0xa3e298828f0ab126f64de8c27036e306a4dec1bf037231ca4dbc4911c7526c63588f071ded1c8e049872293530224724499f9a7e350c5a7499588ee2c524c2cab90fe101e601d80fb02de01e24b6c08b057a37e24b0c08b010e2e9249fc6e11cbe2cf2487c5ed1fd923d61b58d9e917f11a40638466911f02d4545486f90de29742b4896490df159c80948518a6208a2403c57b0bc51ff62da85010ba91f462b28a508f771e146f28dd88d2f0f1c34c86970b3a3fd23d6ccf9006e14c47d947a58ac2264a3a2c0f90e891e761c28f2c83db07b46e3479b878238946cc479184d20da23b7c163026d1d862af82f68eab08f412280368e8b11542388dd4832f065c328864d06161b4448746f5990231ac63b8c150dea2b9239cc9a5117a07bc4c14737961e2852394cbf3196205a462247279d5212ea164c997027a238a163c2c9058e3362321c1b70c851c862868a1511e2079c447470996a629ea380c55f14d1183e0db860e8dfb022c77f46f783a20822379c4771ca11b8623c901e8dbb11247ff46b98bde4082358c473207d09762f5825c8d1b07346f6467f89ee25b233cc0f31d7919de01c8f168cdb063c3b74023805e008a335c4f109cd0a160d382848513067c14446698b763daa333c0871d7519860868f7683370ec40cd464b80d637fa324c48f1af1190e23b8c488c6b13dc5ac40238036008a315c4f31a21188e2438e308c3f042478542af82120aba30cc05b1b2d183e07a8fc8824b06fc09245f3853e3b922f3c05907de117420243d187a2172a2f2c4e51abd175e16d85531e41132616584c88aef4044693450f87da1012286c50d03d207d446a450d8f7621aa277caff1b5d0bde4de84ef070a143417b850e89df13bc4df85bb0bd614344de89a90bae179a277c50d137a26a417b89850b9a15dc6cc85e50e0a1c34280864f0dc6267c09f8f3309ce13bc45f84f302ea149c62789948bcb26f428689a91c463662286c2f7130a14344d4450389e2140a2eec5011b250c261bc8bad15710bde4d88cc9061216ec7b5879b0f3a179428c82f70bde17740ef83dd074e178456d8565095e26522f2cbbd061117764de83090b7626a44db8dad0e1a1b8c29084fd149d175e27e8521136e1b843838dac861326f44df89a9061222fc2f7885103d226dc2ee8e388613175c2f789a9061226fc2eec5012042267a184c79b0f3a177418445d786121e743cd85dd137a26fc4d485af0bae0e147378cf30b8117762dd8f6b0bba17941d18e6e8bcb16ec7b585ef079607f461986c08bbb0c042f783db0e8607fc1d345d78e2e26fa2d6c5011c7d15de27e85768af307bc7804577937a26dc4d489bf081615ac6858e390fa214344c2454b968a0df2287cf2d130914360fa88508a0704fc27344e38bde3c721e4c3c91a760dea270cfcf1659132e65e8c5102da2ce2264c4810a7a37ba24ac55f100d04a60de812889270454104442d852e08a2208cca1185e05b4588440f879209fa203c1d507710fa62af893e879f14046d743cd8bda3d1a1ccc04507fe23d404e43978b5e2b4a0b8c06500c605c21cac7210ba90d8627c81b286af3a1c2ae435588e6381a1a6c1b903ed0d2e10b85331b06007c0aa42ef893e140c68542e9874e403c6e442e18b62382216fc48508790b4620d82d085bb11ec7ae42d7826a11cc80542d5835e01540d642d19cc62cf2167ce711a5e0dea162c5650ac22a4a154c12d03150a7602a8c24851304b40e5818a850b042413bc055017109c62bd82678b7617ac2f242658ad215944a9421f85220aca0a6c14d043d097e1228b5084bb15ec2f2425998ba19fc5a742558afe3b02129c403045909460f38f2c8493090c78f421f84923d3210bc03300420552109cc4d17f205ac59a420f83963cd20edc56712c10706148855c834700dc2988297030310dc2ae417b806e100438a415f8b920566233846b019f043405b40b189f202c4201846a80fb16a42d28360809711d40e486e4802b0b847b74011825a392a004c47501f2112c26881790c96191c36186190852002404e400d82063b7a003c5151e6500168168b69000a0afc13c8b66800b001c002801116de0034025834a801b0014771807d000e046c0068b7100220702006c01516b63b8c23e847b001901f6002800702322dcc0088b6f009711d482b4011802a2d6c0038ee308e6120423f8b73069600365bb807d16e900160258b63001a00545ad8ee3153e00140b68b6916be0d3c12f8736800b00140af86070cde00545ad81bf16ba00340258b631bce00445b3837716ca41341088284800b00340258b631bce00545ad800701e23b8c54f80631ba6001401e8ddb16c20cec067404b9dc62a7c0bd8b61041e001c078800d0302181c6e6825302b219bc0258b67050a2d9412a801516b6379c1bb8e17037e2d720acc17b16c2083c0c086071b9a094c006800701e23b8c54f806302b2379c372418182f62d847718a9f007a00545ad800701e2036c03c816d16be0d2c12b813503022db20bdc27316d1057e003801516b606e45af834b038e2dd40788ee3153e02042718660809700346f38011802a2d6c003811516be06e40788ee3153e018c3a2400d800e03c47718a9f00c600545ad8b6b038a00346fc86670c66012c5b18341099600447dd404b82be3b8c54f804b007a2d84067c217000e) (ReplayFast.packedGroup 6 0x1d463a885c6958b216c09e88c8951702b4562405d804202cc02e8a8a866340046864317866219fc18b8bdf04a60c62518c3b3076228c21d3c6c10a2e0e9a34cc5c50d321c14171864f19260ae2698c1e90a4d34b615f8e929a4f07547204d238a323a7257ac9b515ea26ba513c4d1144d34860bf8754830f061c2764b599a22062a133c5eb1e622d641334d118766403a606c1891819247e688891d0abe247a688c5630ace27ba67cc3151ac633e42038d7699f30c546b18f2106f533ce02d803687a705fc5a381b1070206b405483d31fa62b8a174c30105d1315e62b82b0999304e40ce48778a7621dc5224cc79a7e1c3c34e870d0dc616cc6c581ef070e0e2434c8cc38a4e128c24f8dea988f04346234c979842256a640c5b30f9e309a63bc1bd1c0931ce33289f28b07144c2788fb0876b0ed42c18e1a98d7062428d4c69979204fa62bcc47056912be25784ad01dd1e363c68a2c989f259c2b48a5e9893237c2b488ae986715ac70d4c278ac221fa612cd8318ad1ed62e2870f0d3a1c3437181f51b5e149c3da869898470bf40934c218ad2295260ec2fd05223eaa60dc291070a0dea60cc39d192d305629885589827035c06d851a97ff013c25d4bf9858a297a5fac3ab075a03ba5efc15317bd2fce09e81e717a52f3e27984e696fb16bc2808b7c892b12545e74ab788ea2ada5efc14b006d2f666948ea2979f31a44964bad8582012a5cec12b06c92e2621a815e8e370c3c38d48e9815e101243bc8db13fe23a443b41af816a13ec0d74b878636075c1be4a59874616f452c83a496ff3b347b14a5994b2206229dc5eb1d9a40845bf893500d614ea5bfc5eb20423b3451685690ac224ec520806b8b7617ac0354b778bd63bba5bac3851f6d2dce14883c2826f04dc129803696e3145c077424184822dbe5b7844b08922ec25b7cd2108a62ed2120cbb71a5a1134691417b857a33620a6c4f9016a06c40bf8aad029a3d34120817a96830c545a04b6d85c61f1a391c1111aad0ba61d18ac10bda227433482e8802f005c3914aaf802e2aba3d6c0170f59186600b86188eab005c3aa4985802e2612184c01706110bd600b82f486af005c1ab4255802e0952174c01705d12dae00b8de096d3005c7a84b67802e39a200ac017002905ee00b817a96cb005c7364b63802e3ef25b0c0171f4d2d7e00b8f9c96bb005c7f4498b802e262a5adc0171e052d3600b8b4c874f005c1d34b59802e37221d4c01707512d1e00b8d8894c7005c5314a8d802e2a3259cc0171a652c3e00b8d448633005c18c4aff802e33e231ac0170c69144600b85109573005c55c4ad1802e2b42571c0171f5d2b4e00b8f6c9597005c7ad4a31802e3d9a4a0c0171cb1203e00b8f0e8fcb005c6ae40ef802e03ba01bc017006d1f7e7b18a4280d715ec148806a8faf09bc2cd406b80d6178a3d1c06d1e49068e29d81a28f1b15a449d453b8aca14ea0d1c1a314591d66521856712811d362f5857b05fa166c1a18de28e772b4c1f4c56707d11cbe1c28f1c8df302d415b406b9db201ac3a6453b8abe28c214ac55f1491068e2b08a4082b7100c06a40e7802e3a540c38f41086e13cc6be84af1596095414a855a814f005c74a81891e8210dc1bb83570ab6357425780a715dd038e148880f0381035600b84051d2a06240d140c180da16aa038c323062a0552037c1ef10e901b600b8e8680d714bc73d406181fa056a014c0171ffa0a440e0855b0b524004060402787c60ffa00cc3e31bd1005e07383070a76039c00c801716fe0db41b787a30f1a16cc18787df002e039c1b687a30b661cec1b7878d0f9e1d6438a802715c61f1c3eb8cc317fd009e073801706da1e8c1b78b390f190066038806f00da01ac39787e500c2133413f8aff01ce038c06a80290032009c10186f90e2a3a0c2028eef016a30842f6846103611f965878017168d1cbe5bf8017027201bc035827f04561cbc3d18d3f0e0a1a04196878d161e2d1a397c0e700de01b45ce8fe30e5e0e1469887e496a7106c6634b0f81ce01bc03582f9161d2d4627884ba8fc30e143fe47dd88e610323e9c08d011230623dac3c108ea041416081c91bd615a46d0435f82723d32073c01716a21f74073835f002e0dac3d180170fc21ed439d85bb0fca0e2c7db87d296a3005c3ee806101cd2d1e3eb856717fd039e00b87e10b62171438686e300e201b43e98ff301ce13325a0c2431e552ce61158bc2817f02fc03d4b15870a39e2587c24304fd2b3e0a88d368f3b06f40fb472f80e201b47a4435f8f6a01bc036806b002e2dfc58783fb17be1cbc3ce8acf0e76079c2088c1f06be1e8c1a08f608e5f1ed43c68b7f002e3fcc1af872f0f451e760a8871486bf01bc036879d06bd2c3e5ef8aff0e7612e4036806b17b12bfe036806b15761cea397c5b30b8a1c14340806f00d60c3c194872f0d312b9614b838095c301745e74add85223d141bf85a9063607742e58e411e492b661bc85aa95a729042b1893a959712b42578fe891eb0edc80742e985d20e9c1334147875e0972012c033004a23d40a38f1e9563112c3134aaf81222b72550ca750a022a022fdd005001e17ea54fc087011a2e2253dc4810825297623b84aa949f07042488f24944f19b46cd8078943306dc0df8c22942b28540db81bf183928565fa8c12937f2b3457081b91595))))) (q (q (q (ReplayFast.packedGroup 6 0x2ba407482a882a73d3418a8f4f1f5a054c385806d052e155c5ef83f3167210d421d886b17de24d246bc86d0fd6235a49ac205126a1e342b3856507d622a449381e7106d24d610281570f1a0fae55f83eb083e2d4a074c0e90532400248fca491466109c51c42f1851a090c18a836f06620bc4158490189fa3d02478c31506de090c148812705e20cc246ac66b10d520b6076886519b91106220882c8b1316242cd48cd9a6a13043a0487795ee32bc20d8cac86732be419c8cb290e7060c27a843b09d921960768a0c82972b3c0a548638abe2a5a3c6c9350f190c4618882b08ff708f414947eb83d2079c50b47b1912e1c862b38840888322440f7886c8673106c65a414b9e9e1c84220836f1a6e052c18a8cf901d221ac2788d63048e036405b83391aee05d409c823d09723acc23687b10fd621ec441882d112221b425087fa8fd708f42bb8a47140223744e88a4b149215b43f5406f80de2182220c4410e43090c582463582220ae2220cd6304ea358c123823f0632091c31a852f088210ec810858b0aad18d62008b891d99110669b836f062a14bc11f83c9202e1102270c63515f1132e432850110cd1106019886b17de1a246b988630a5e081425c83f90aee21dc220872110ea140443944419ae62cdc208844103aa0e042a984cb09c214f47f244e1945e159451f444186f60df427084410b9e132a43bccd5148921ae0c587f090c734d474d837c90bb3dfc44b482b886a1572406c48f0ab51f162af889686df0dbc2f78ff91a6d1ed6439887d0a0221d23d8c4bd17ca19aa3d7caab0066110a004c12100111e9e20f841d1a1d1e9676684048e4320d44388ccf104d103e3908b10866b2b542078ab315ad0c6618c833488d713dc2354751a0b2390c0798bb68e43338c20e8ce68e1715642ad809500d918d631a8cb88dd7036407482028d6f00ec01c80048d332c9c20c8b2883f703ec0fd440f883e106c62f43db881e0f6a19ccf691aae054c19c45778aee1a6458e8b34866b2f7c19a4699a01a10645974635883e32ca302c6eb0b85174615283c6893f024c0478fdb056912767ef89411ea603ba1c4c0ff00f50d7e17a859a865b0a7415c431783d224aa128cd5f027d08f611e831713de247c11e8317139221742e3870f0d3a1c3437187af0f620a6c19688cd03ce09441e389f50b6227a416081e71b2a1ed40e48cc2865b08f418b89c910ba27a42e3870f0d3a1c3437181f51b1a0e145bb89fd0aca1dfc4ed89e10c6a331218bc32d0b8e08f418b8b1905361c3438786e30d3a157c39b87a70f52216c4f388c90a42094429381c9156e0f1a18bc23d062e2d0448f4317862e0cb611e891e862f08f45bb85c70e063504196822b0abe25dc4f989e713da2d0c2e8830d0a0212744ef42d7858236c2133c3e305ad08f6133823d07120d7c18b85b30b821c3c34e872116f60f041c28315093e2a4c2dd85eb0c09127e11e835f04ce0e243908b7b14b63b342f58cee8713099c055435f84ce125218bc267047a02ac3a842678712090c24f835f05fa3e5c2d9823d0e42099c35b8b05062e0cdc09c8b7b0d32240235bc5b3047a0d7c24f83890e42099c2e0870f0d3a3ea467642678486170438686e30bd63b3429d8267105623c465388e0893f2d041c4c5b3047a1704382868105ee3174115832c86bf0bf411e886b0b6617043828681071223547cd82f704860ae404b864f0e420d7a1c4c23d14360bf4510838904861f1c5fb438985ee0cb4187822b05c10cb61b88b0484cf3d3409c8698847b08f4133832d0712157c0ab8b7b19ae2c0462a438984ce02aa196c49504cf0cb42af8b410b661704387869d0e1a1b8c382864f04860a6c17e8f8f160a0ae413e820502ae025c43b8b7b078e3cb4160838507121adc545834304ce2c0c408880d150637ac24f85268d6f2f8c1afc35f03390cb62af85b30b820cb446987c50e1a1b8c382864f0486284c0ab89ff18de280c17e8b0505720c5c04b8cc9066d0cb63e2824318b23cac18b8bec847b08f424a80ab0abe21dc63285b30b821c0c343830f0692158c652877d198e256a11ec5b30b821c3c34e87050d020dc411e832d0abe1adc27b870b117a213c0f38fa915f626d2385cc5d04562c1235bc7a519022f8a196c23d065a157c1b88b0504562f0c6208c9315e90cb62af8c27047a157c1b885b30b821c343718b0504562f0c4c48993194e269211ec23d170e16cc2e087050d02157c19644238a322dc2196c9831f36234a11ec23d084621a42b28862847b16cc2e087050d020dc45d58b051fc208ac11e855f13060cb409c867f1519108e6088371160a08ac2d985c10e1a1b8c38586b70e0a1a042af89ff13060cb409c871507f6284c2508c6f02de108a582c2fd160934362f5859a970f157c4344b0585620ae469d8e988ea31d4417b41579a1a2c140ab8a1296c70eb45c3414d82a2053252ec10514b917ce07985f2824711d409141f9820607e21aac0fb06a91bde08b86f6948b14ec5224a9f81122a7a4cac2c313292d7e0478b62833703a40cd42d7883a0b5a168c03f05a11f3e2d987ce8dff04047b2400d837a0032091c1bd024500260e1800887ef0fdc37f472b95822d7a165c2cb0e5507e60de81f896c32b045b04b4d95822d3239bc7210abe343458281570e6d3436469882903ea23ba649c38b1369) (q (ReplayFast.packedGroup 6 0x8f45e18c050a220a8c4a4442d864210b2124c0250b020b14124823d046a158452d88f714fe1fac41b8bf88fd70c6c30a42498b0215a412487eb112a3e4c44248958b9a22e23f5c581112a08d42b4824911c214442b4895b11e607bc6cc879b0e0a0e14327831b0fd62cec56347eb827a3bd2124c2350fd62384288895b123a07bc124827091c308d447047eb8fd6144447947eb846a3664387869d11c2144411a895b1a561faa470c5111891225611a85690a222432442c5bf0af619a42f588f515f6178c4a082b91ff63e322c0c2c5046a160416282350ad2144449645818ac2286a11ac0250b020c6c2b282c50abe08d452d8a57140a238430a8a67106f2bec39684f11a2230940c5461583de16bc6cc879b180a1c141c282e30c9e0df415c8175177d08d630a85670b020b142b28511117208d447846158abe221444a423592ee3664387869d0e0a1a0432788371392079c197819d0f360f1c11a80f7013e0e3430a48b9828e23ca454c53b146918f67918cc1024d16062b285670c7a23942c082c5117216cc2e1823d0e1e1a7438686e30ace308c2a8823f11512396162823d1846249a31ec2c5004a159444088b90b66170c387869d0e061a1c6a0863d0ace23941c58b4f1a2625547b082c3020237cc11c48e5858a08f4611897691730b142b3823d1846245a440c23d12fa25cc4c888b90b6607bc2e18f610e1a1c3c1c586e30d3a08fc4cc4581858a08f42888a16858b0b144408e9f0b022bc22e0c5c1134922061d1827114b520b618383cc8e8723ec4f985b3061e372c44c45c1911a23bc7cd89e6858b22042e08a5f11e6288416245c191021d0c52a85c10d7229343e7c5011a16102c24d8e76854f193c0f4813d054e06723a1c8e50ac23a7c35c8af1060e2204012874306da1f3c093882c8f9f223447789a50f9e279a472c8811b3215a4624870d12b61b8c49d8c6f03d220f2442c51105ed2206527888114b2159447282f9110a1f3c4ee8af105620db43a14a5991e622066cc87050d02159c2af856514b22bc474f8307004a1d0c1b6888094b30c1c6cc87031a8229642a845c19832170252cc5650bde3ce42788a8b1289293e0129019004a366438185651a8217bc183898f93221ae44c74a0d8ad22472440c127110127f61ce8f1c912b159c2b28906885b14c421643f789220fda415c52f105504de33f8136911f0094751467b820619ea2c1c5bb0b051bee52c89628613024418445e982162d7a2e0c5c10ad61ae4479840b0df6223c132850112b517062f48385004a1ae44fc85c10e0a1a044798ef50e2e1bec4478a0d13f9223e2a885650a02251237dc5670df609922f4c5e9060e17bc63e8e9107b91bee2808c208bd32fbc63e45418522150437d45818bda0e8c1458e6f1532203c2c085e915b514461488f95111e144400e802116a222542d48bc71e8922560e08a4f08791d0e3a184e31ad20424571482d912a23dc4168a72931f263c545c2ed18c22df251fcd8f05da0e142b58e1894430c040934a178ace253a506c8af1f3624724fec90d0ad2264a4fac091012a13aa4f7c2650ace33c20a3c5bd028d27b628985028dd7096c21645898dd635a4718858887a72ae427c803709720f4a4f4c297151927861d1827091030bdc47089db1f3622024e4c837027a241a49acd151a321074596488f9f2a016410f486b8aca159c48b482d8a0213ba3f5c91d0ad2275a3d3ce4f06d51a664448427110517c63f48fd50ab517a624584890bd10dae10d8ef286cb161c2c280ee865b15ec2f842d981b20bcc16c8c57056a11942cd4249870a3d82123ca8111f207bc50e423f9b2a07bc27e8b150781056627d888e81d32cac3d38698804b03a47a783150fd6092478f82471f660564012806d052505667a787eb1e3e091c11f83151f660dac6cf85bf04920cb41b28c2510d6302c5b484f302b10d7e2f5857b1f2612bc1af474d85c62fea199c01f016d0cb6074882d062a0ccc43742f59a460bd2121ceaf1c9e14ca0a5c57b1a1904d62ac855b0a5e10f2074c13501d20dbc124823d0e9a052a09ac36f01d2092411e8243026a0c547a68f45034a087a09ac0e906de092411e814b048604d42bd85eb05fa0cb42cd45119f2a015410f413581d2090c7a6403d807a04d2074c82d0fd60c4c1b28f4f1ac634dc6bb823f048e04b401b80e90b7e3efc5528b69075602ac435851109e6235e25784668a23296c1b2c8d70fd620b449a83130b7e3ecc1b2852f02c63d3c288493584c2235a12ac2550ab123ce66a8c4e86af00dc21d835691e3159c45448d7905a358a315c1f50c5523567cc80c0905b0dac3f5c14b0bd6172c3f584b71a6d1fae0a582731e9a17ac7fc462b83ce22b2178c62b05e11de63bc8dea8aa315942b3894682a71fac46b81f511e5052e0a58b4102960dbc478823d02a61544315cc2b17e1154611e82f198562a420a9c14b05e2090c7a68f4f17be100427b836f11e208f417e82b91d5a3acc233862b1ae224d4102855f0e6e0fac524414b82a6052c18a82731e55054e1b781530aa20c5416780eb105a124424b803111a915460a5815304e60dbc18a857f066215442a982971e9e3d345ef84b9202e0fe2132c265149925de2b28567124d24d6540893514ea140454a415386de052c139827d02a61fea49ac15713e22a547808a1c90d7) (ReplayFast.packedGroup 6 0x1e63a68ce30902046466d81131622018c0868b99022e3284400860b00f223f625c8bdc9037101425c844709be2f723a6c11919b60b0c0898b11021a2e6401c8087022e328407884bd098a33a42088483037a38ba34dcb1119ce103c20f86539a9e3382328cca1162210440b78dc517b917760c1893a8ba70ec405545b783de1a7432a83c70e9a2cca1cfca8f1292248c27b839f0b6e2a6c51185d311fa206c54381ef0abe2a5c053830914f20e142ee45b78ca2252457d84f714c201ac2db465189e22bea185c6510ca60c2c34d8907065d24ee56e8f3290c7197c324855a8ba72a3c49d896905220bf47d58f548b6f158454b439f90c60e7c40d83a1129216dc56d84af124516de2db857d152e15843fb8a608b6f2524431856b004a26e460c89f707462a6c2db8385060234bc14882b10456174a491c92314c1218e4a484e304e62a3c611886292db0a2c15a435783120d5a44ac13d1f3607a444a494992d22a3a49dcb57152d248e2b28a8e9237139473d417983260104090808900d2120416186251c52191c7018179013a133c223843c92330f9422682dd18a60272424c565109120c62b38830922b007c77444139d86104c692853d19c11a4616684831c8a173c34841ff83fe03ba3bcc5bf0ef1065e0f48501032d244e2dd8b4a920f0a8c1e3481d861e0e2c40e4905870a20da481caa7174a10745d4490185222f5a35bc6b700f50d8e2d285a91b3a0d8a47bcb0f02cd15b65238a4b0ada2922478c2bf16a92396198823c86e300941b848e18aa2325a468c219004a092a449cf450b520702433c301056a3a7c56d855b08b6311a389c0f712d911c623884490e2511fe31786a908fe400c0a2485994be275c1c58a028927224c42c838b10cd06ce0d984930361233e06c8ed291972ecc554841b1761231e50088dd10f62fcc4c648c5842e055457f8b9c838b071472148c38ace055a460cce308fe33a23b7cd5700ee2ffa249c1cb09250c7e18f876e917312bc23448b78bf21eb245ac98303ea213a451ca450a0228da450c4af08d922566c2819c910b0c6c17e8ffd1e463d1414880a9075a0954297817f00da1d54057821e908322cc09e88409103085c33f44439f7e110a428c95f108207a4459431d89f2053c570871484b70c7412d821b044a2142435cbab151920de18d8f228623089418847eb86360ebc79146eb86361baa3bdc59908d11a8635080268bc717ac2bd8f8d04ba178c0ee84ae8ef30e74376471b85fa3ff217ac52505e917fe592835f0bf3100421a900885eb0cc411e82f502522c9477780230b160f5c54689e91829020671e808085eb17ac7c6857b0cd23e4c17a45e984960864752459182fe0e022a0c435006d14d671386768463053c11844cb87ae156414b8036876310dc5fe435f90d62d1a198cf9f02530094094432d87f614e2170c3c7132a148a138c291043e02cc056882b011e2ae45a6900114620d94218855a845f0a44093821f1056023c0598ab9169a21942f4412985c21fac11e8129045e17ac14885411db20ecc1d8843106bd08be09487eb047a0b8411784f704e227e42e187030e1e350434e8309070a0cc41968d8b0bfe0b8c093822b1786231446787fd11950cb6094822f05c21fac1388331047a13dc184838513f2170c382868109960cb44e644cb8e2e14044e188d11f36132a198c2e10fd608f427b8309070a27e42e187050d020cc42ff82e3024e08ac5e1832f118e04f442c4309852220ac70c8f2306fe16441844331847a2714196cfeb178509c611e897b0b861c0c3878d410d3a0a4424f882b04e226b44c388c103de0f0c1e38ab905c602cc7fe4271847a0a44415869d04e214d4198832d03de0f0c1c283c706fe0b8c1844535847a25fc51f897084e309c44c04509843e18f40598ab8866322dc5cd88ba84e30a6c4cd878f0f2625d44d38b4f0e7e25547d485730ae21424702422f8fd604a417087e1047907b6480873e82770a44198412985c21fac11e81290bd615ec13886691a460ec41af41298e3620dc17087eb0e36159c44a87eb0b861c3c34e88810e1a1b8c38186871a821c14340877b110a19945e1830f0276011c29a822f0bf20d240948d130e7e25541c58fa9169e0cb40e38483058604043bc4129925224943b5892b05da1dfc25982ef163e0b3409481ec8ef7246c45189150ef62462440c9031102228244ac4f7047a34e430a852f02b7056c0734885914a22b45ea88aa91032414695890a90d70a5c5a6471b8b5e16cc38d48378b86159c38288b51226248c3408f9b10851fae3fb82e08fc313cc69c80a68e37159c49140a7886e029c071461595be3d042b58c30865b07bc3cd42e1804a159430a832d046a08ac5e182350456159c11e89d51186270448b89d905c236b41868b730e1d185619686150b661c6c11a4615865a159411a89d5045627642d8855f13b638246d6886b061a1c0c35c8d4113a601ac79187e113b90cb62b288810aca08d44b985b30b86159c483855f05ee1c0c6a083010c2a26641968c471ff9185618085ef131d160625d82c580b63aac0aa42a79d5e3a0a11ac025049208d41628993054e297c41b8580858b092411a8993054e297c2c0851111290a9e2c082c5046a092450188df14aa3664382831b0c2a2524153887e8b03092411a82c51406237c52a89d70b66))) (q (q (ReplayFast.packedGroup 6 0x14d62608355185d13a63548059067e206c59e8ce48957041c5888ce3067e03c401f807b0c0e01e467386a90d610a1e25e800f80f2339c06d80d701b233a423a800f0a3a3284087880f16222e64143843f867e01e467380f11e1219da143c00f007a338c06b80d901b601e46738ce90a3a32844078b99089624ea01ec0d701b2036c03c8ce719d21474650880f1732043c5888039022a336c19f828719ca10fc01e8ceb05863a4c673845319c2336c14d82a1053e333466c805f11a110fe1438ce501ae036406d807919ce1474650880f1732021c0878b1100c6045466d8475067e10fc14d82a1053e333466c85d71e4233ac2a382c3132a1c642828ea70d9910fe06b80d901b601e4673851d1942203c5cc810f16220cfc29a8626850f01e4673851d1942045466d80d701b2036c4078b99021e2c4423a833f07ce0a1c55886171bee2cf2143c07919ce112c19f80d905360a8414f8ccd19b23c842a3842b0dfe1afa007cce909d2338c0078b99095632840878123088a3392091c10f162200e4091807919ce11d419f8aa3007b045466d810f1622021c034807919ce11d419f80f101b6035c069844708a60d747da8ce119b20fbc15e843f0a8e0a1c33986710cea182c7148fc3007a070c617805f18f604c447b4287853e0af403482871e5208346668b670dfe1c4c0e181c718f604c461744ab810e01a403c8ce7067e19ec091807919ce11d41678b110222336c16082bd19be336432986c70d7a380c2558ce507ce112c16e874c895701e467380f101b2154c1ae8785199a3c8414d83770d3602821aec44708a626dc1f78ce0859f01e46738475067e03c416786c908aa1292167c33f00f2339c6fb860b0cf205bc5ee86b109723382091cceb059e336c08a8ca100d20cfc03c8ce706ba1d2436486c509561b5c2b9812289570cfc6fb8a7a86bb3284043807919ce0cfc33d42cf810e01a403c8ce708ea0cfc07880d70586297433d86c90d8e1b14650860b1c061b9402589a9021e00f40e38cdf18f62c442228c2f00723394098897108a6059c670835d04362d9a007c4e919c633a40078ce5020e2c4403c8ce719d20cfc25582cf19c112ae23a803f12d50b3e672808d021232840858cdb00d201e4673833f059e336415e867a859f0164083807919ce0b3c01e82ad11a100f6588803d1999003e00782cf8c221b3c167400f80f2339c23a833f01e2003c25542cf867e01e467384750b99003e0848ca100d201e46738475067e1b243628df7059e0034007840c859f042c66d80db05820b0c15e8cdf19d633642a98595087e3efc2ef82ce8b2b041c58880790dba339a274c07919ce33a423a866f0b2a33941f984e91732041c0858b1119b60b0c15e865319d6336436489b70c161b7622e86dc89d333a403c8ce708ea13a430e86cf0ca513a6674866f0b2a33941f980d30ece2c44088810f19b6328416182bd19d633644db8553088e35c43c284df09e633345ee84e9043233ca3b3c07919ce11d419f86530d921bfe30586768d37064463d459580f2339c23a833f0d361b24363860b0d7a165466d810b022a04445cc8b110ece19e22cac07919ce0b0415e8cdf19b2165437f8ce08b2b1654268874d86ee31ea37fc0db1a9d1b7612b8ce08d370cfc03c8ce701e212942258b99021640f466d466f80f2339c674847508262e6408381090ca62c44650807919ce0cfc078876700c61b24362860b001a000c03d4653867e01e467385cd81e212aa209c07919ce33a423a833f01e2021c2628c2f00ca071c2094445962200e403c8ce708ea0cfc7b844138dca2f0436284cf094a111c2258d5319c90cfe209807919ce036c22280c919c2131425e869b0fd230bc6748111020e043c6728b6f067e019466d8b9919421204309869f0dae003436e8123057a151c2e68e7119b1111620980db19d6194c2228ce900f2339c23b80f1083e2c440888107021e336c5cc8ca108a6120428e894a888b12f4209c07919ce03c42078ce30222041c087806908e6106466d8b9919423384043874d0c26380c2098ceb058638a400689228827044466d806900f2339c239810f1942041c5cc80870e9a184c37f8cdf0d3e014c4b9897b19d2104c67286e1099e197a209c11119b6043c65081071732021c37f8cdf07de19bc66c8445082525ee0888cdb020e2e64029807919ce043c650874d12e61874367847301e21474254466f8aa63f42222c0430cde021c03c8ce701b60af47948c03001a151c63d8ce909ca11124b9c07919ce2526223844b19ca206e1f784048e9b014c240844b19ca0fbc40d44818f0a104e13a8ccc80f301e42c68cea80f3044c588810d173200e408b80f100f2104c674874d1f4a120403d85f389821042240c74d19c612042098ce90232336c16181131622018c0868b99010e045c65080f10c0e17cc37281b718f5104e03c811919b60b0c2b581131622018c0868b990072021c08b8ca101e2120c0de88011bee182c2098fa51c5e044c08b8767898a1042209cb110cf21044262841319c517ce3048e030c0e01e4670811919b60b0c0898b1100c604345cc8039010e045c65080f112921bfc3728cdf037230bc4b8844d19ca1d9c0c685f312d125c604f829f12d30ddc66c4949890211f4671893b8fd2339203cc117194201e40de8923837233a4483c4c1185d) (ReplayFast.packedGroup 6 0x1e14379829b053e33346758cd90432175c16d829919ca151c7ff404f9732013c0108051199a114c022827b19b61e1430b861d0d4a1b3c3798ceb1faa009c671404f8002355a021c47708ea33ac1d48ce8807b000401e8b11008630bc0b48df117b9010e01e8b110086339c000807719c2131413a827b19c63ab46668cdb17320a844d840438086024401e8b11000209d47f38ead04f633345ee8b9919b6021c07a81951bba39d466f8613098a13047458ce319d223046758069037a08da021c03d1622000402188d9098233a45ee800100ee33840248c7b031e3da47568ccd173203d448c8ce504f6336c6ee8e7519be184c0ec8167098a3afc67188c107ee01a44d482c319d5010e01e8b11000237c201ec1df00e61044262807303be17cc4608ce302de2f7407d84b919c23e9401f8e631d85003e04881a500222fd47dc8276801b184433b400181a6035c00785a7007a32840008b99020e2c44006818d008605bc3288bdd06260154462404380022e640838b1102f633a401e8ca100f2339c19f906f1c6900360008b990216336c0bd8ce9007a328403c8ce70a3a11d419f800d0d161972006c0011732099c0858cdb020e05ec674803d194206f403c8ce70a3a003c07880d703f207dc1de8cdf06b61942000c17b19d200f4650807919ce147423a833f01e2021c0df84a50d8e1b143658e030cb6013c0fc809d0002010c01c800d199a2c441368cdb05ca0282027c09b17ba00f4650804f01ae06340c88178813701e4673817b19d200f4650851d08ea0cfc0788041032a0b3c670809b18b6027204dc04f00f2339c06d844708963f34672403d82f633a406d80d701b2203c08a8b9919b6026c5ee803d0c8a032c0e28c7b0386064c0908176819700f430b80d701b2036c4078b99021e2c4401c804f00f2339c0788ef71562027c6708ce5088e3f3201ec09b17ba035c06c80db101e2e640878b1102f633a419f8df70c1619e40b58c2f098a338c01e8b3d0245026e027817b19d20a2463d81c3001e035c06c80db101e2e64043810f162200e408a8cdb00f2339c0bd8ce908ea0cfc3a882c1057a0d7466f404f82f6133c3a0807919ce05ec6748475001e035c1ba8cdf06f20c6c0e48cd9009e2e64083810b02122c4466d8ca10dfa14741de865b0ca207ea027c00f013606341bc8cd901160dd466f82c702f633a40e480cb1622043c0278ca0819701e4673817b19d211d419f803920b1026e03c8ce702f633a419f80f105522e6404381111942043c08a8b1119b6018c01c80cb007a338c1a684c5185e0f8c7688c7b038a0dcc04d8cdf175a184a1f1c6ff0c890dce1ba800e869b05ec01e8ce319d2071c099c4c5185d032e0888ca1021e0aa45cc817b19d204cc0658413088a338c091c12319c904ce03c8ce7067e05ec674847505522e640888ca1021e2c4428586ff0db104461548b9900f2339c0bd8ce908ea003c19f80f101ae14740de811119be04cc61782cf19c2142c36c8633047223f2167c45318b61e7a088c17b19d206f403c8ce70a3a077c1548b9901e20d340fb81f9077a336c0888b11082213141678ce2869b05ec674807919ce0cfc836865c855301e4673817b19d211d400780d70216042466d8ca10a3a06f4133813319be0ef40fc86570dae142a099c13306b6059a133c07919ce05ec67481091942147408380f1185e10441a686590c160aa2027c19517ba013c03841c5801e16a42d3829f06e505ee1338399038a3384083817b1731099e0e28ce100f2339c58884bd19c600fc13341c580f2339c0e28473073312f4671437395b23362154cb11067e38d20e2c00f00f2339c0e284bd0982338c61782a906e62c4440b8d65024a0dd463d43738552338c007833f01e204440878cdb194206e42fd82bd06bb0dcc66c42a9850e043c1ae8ca0850f2c440b588fc838b337c06980db01b20a1c6508ad319b60b041548b99021e2c4401c8087067e03c426081c5185d0a1e66f833f01e206ec1438b110222336c16084bd0982338c61785fb06bb05a447e428780f20a1c67342a980f2339c083810916223284143c4bd0a6a338a0dfc07908aa339a0bcc2a918f5003e007828719c6129c5cc81bf02f233840bdc07919ce114c0888cdb067e05ec67586f30d8e380c240417b80d201e4673847308a60d7466f817b0cbd0d760878ca10222336c043833f00f2339c07882c1037636820bdc07919ce114c1f1833f099e05ec63d84e5127e33920bdc07919ce114c0878ca1067e03c40c8839882f306fc0878ca10222336c2538b99010e01e4673828719c611cc034800f01e2036c21f8447089633941f78e371236133c63d84b9036e2f7433681790c8e33ac312835d02f510fe0df811119b6129c5cc807919ce0a1c6718473067e03c421f8ccd1c021e1221fc1bf001e0cfc06d80d701a6014c25f84c11a0e393c325853b080a12e46358136837f129c5cc807919ce0a1c6718473162210fc2538b1117320cfc37f8447001e129c5cc807919ce112c672845319c20fbc48d8c7b1d42034c06d80d9050e338c2748ca115a6336c2398069097e13042d58c2f0a9e06fc4008cea89d32c4403c853519cd12ae63d8ecb19c9129e007833f020e04245888ca10be638d403c8ce7001e0a1c6718107021217cc2558ce108e60cfc07886070c221b3c253844709d1)) (q (ReplayFast.packedGroup 6 0x40c22380731d01004e1cc80391942013c22d8ce7088e004c67080cd18f602240db81150246025c028809500020aec07781dd19be0b3416382c119d6336c2a982ab06660a62091c02700720334027845f0359045620c847300d2332a066c09700a2013c22d8ce70026338420c8473007232840818095001a00040eb80ef0576130461781b90bf5025e027845b19ce004c670841908e600e46508103088e33a428e84a50d9237dc3584051809e116c673801319c2106423980391942040c223802717ba0034247842f19d201440de851d03ee12940c6818f0d8a31ec23f8b45185d013e01e8ce7007232840098ce1004e2f7402784bd0982338c617847308323b0c03bcd670471013e01c8ca1007a339c081801319c2003467481bd0a3a01440fb818d009a2c4420f804f0e2101460398656807300e45cc8051090a116c718405199ce004c670800d00e6181c7068051162101ce0098ce10d5218bc3588ce3097a005467440518072010e7568b988073004c0138bdd0072010c025818d0326083c63d4043890a08b47184039812e021c0138bdd001a000458880f30072064c63d8043091a0fcc25e84c5155e33a461782bb023e071c35684831faa33aa021cb11002633840138bdd001a338c7d286b70c0e1aa43178ec3019a23040f2890680732c44079802717ba004c6708049001a012c01c8fa50086014201cc04b004e2f740098ce10092188c25e844719d200e404e40138bce004c5cc406f803a0c8c7a280b68097339c0138bdd00820004025807319c601bc03b8ce080df11cc0374073804e2f74020800d097a13146748c2f002a047c3188dbd028501be229841900e5012e673802717ba01040068b1100961154028404b99ce2c4407c840f0fd212f46728ce91ebe00e630b8633002b009c5ee800d098a3e1c61740138fd2004c67384570079004e009806f1621004e07c811519c611cc0138bdd00820fbc006881700f6191c30386110d521b3c2068013024630bc2608ce90072328400a8c7b0386064c0bb4039804e2f740ca851d007100561f78ce3022a03e4006802717ba010403d86110d9e11cc30386a9081a004c0918c2f03a613046748069010e0254000815d092203bc00a82bb0096337a0aecce308e600340138bdd008203e403d860700d2021c675815d19be0b34025415d801a009c5ee804101f201ec30886cf0c161fe466d8a5d100214ec282887c8247003440b8d6508e604940a28c7b19d2377c48d41158936000403b840e8223021c0138bdd001a000408f81c70d5a079415d8631155e380c26f8ca08197009c5ee82390c62380c22784de8143009c5ee845b01422e6430b8e03010e03d43168633022a31ec06584c5022104560138bdd001a093a065c02717ba032c2608111847230ba065cce300d2009c5ee800d000233a446081bd1c52079415d8c2f03a62daa050c02717ba111c22d84df1731026e7068e3d08e10206012815480f3166466d403981e6003433c80390c1a33a432d879c80df000403b406399d60b0c66d40518cf203cc76d40398206003401c86790c121834701865b013a3d7c30784470955013e081800d01010116037882680870004223844d17de233c5b58ce4807f1ac402284530d41009e0218ce7009e010c67384b919c20144006800110ea37c4588803f1c1a181c304862f0d46009c1ff8ce3002614ec25e887d098a33a4282815d185d0146000841f1be22c42027c4b908a23382021c00d0002149425c80431d6a12c465f8ce90cd63f9c7d286690f69010e292803d80023642006c04f162200f46508001001a080c0e68c2f02d62f7410284b71e71003601e8ca1001a339c02181a91d65010e01e8ca1001a339c0278b1117ba05ac617868d009e2c445ee816b185e010c27c81b10ef234d2027c00d19ce00f465080011a963f9c38a8203045a2fba021c03d1942010c0d5800d1d66339a021c03d194200041018ead1622018c0068ce70cc2338401e8ca1036a072c0e881cf039a31ec6748cdf185e02240b58bdd1de20a1466d844708b603f41608ce507ca11ec31082dc801b013c0218ce300d2003401e8ca10002080c10281b5039607440e783bb18f633a466f808900a2198c76b829b05ae336a028c03d194200040278203039a30bc0e78205001a2c440b58bdd09c6375a027c04319c611cc006849b007a328400081a7034206ac5ee8c7b009e2c44207816b007630bc0e6820900a2070c2608ce880a32c44044842107b2337c66d82c120b1013e756800c80870034756800d093600f46508b11009e010c5ee87e9050a12dc233404380862c42006c00d19c201446178287007a32840068e8d19c1014603c8051007a32840e68d3502ce00cc00e87f915a101e602885bf007a32843fc86ec80a30034670803d19423a34028407381f2380404e4051801a338413f805f162201445cc803d1942000425c8bdd02d630bc0e689490072410c3048e0301f214b404e40518936000403b8b11081e013e25c8bdd008705ac099400d973203e40008453001a106420f8ce3162209d46ab827b199a008466d82a10f0a3f5430d8ceb0cfa0b0c175400d9732114c022804f00a20034021809519ca0f941ff40439622114c07c803d1942010c7848256801b013c5888b990d4e0032028c04f1622336c5cc86ff08a6185c35f86c90c4e) (ReplayFast.packedGroup 6 0x17ac69c818700d225041588f0d03121d542798eb30802119a034c4f300a23bea031c05109e617ac69c8063030e02b41458efb01dd014617e8051086602543aa82b9056202cc146803680a310dc0288433085e139404a84f300620074191872b1ae60e045658941051602b415c88a100d217bc2f589850b7e0daa034c01d0f49014627989f500a22f3a031c4f3030e2bbc3bd896d095d01460538025027d013e02a812d034a0552025c3af1029011e02585bd076a011c39a85e305ee157c4274047808e012e42982f5109d011e2c782e30bd60e947e58853108e0e142a24043870a0e2c41b8844807b0ed470d83b711ad00ee2d886050a8500e601a80210495005627a85dc80273064198400d874e244a000c039162200f40098ce5011a009c5ee800d000233840218ce908f6005420f8ce7098a30bc08f81c700c6165c35680fd19b500560218ce9004e2f7401c8b11007600f4006807f0029010e25e803c8003009c5ee8039162200ec01e800d0002339c07f84bd19d2399c00a4001807a000475a803d088e04cc000803d00862e64243801319ca0324675847d00e600e458880f3004e2f7401d800d038e04440f28c7b0c62064c7ba404388c63ad201cc043007232840138bdd00023ab45cc804b032631ec1b3876e808700f401c8ca1004e3a341168622807b00f402185931ddd010e671801319ca009c5ee800d19ce011c59e86b30c22010c588803b0711010e01e818d0096010a023c03d007232840c6804b173206ac0d0840f0bfa356201ec039194200f40e68001040500f6027803d004e2f74617811f0026339467183e708f201a401c8ca1011a011c31886bd1c061b8421584cf0a8e014467484d118f601d40c681a11732010404e80f7014617d466d829b041a0a0c5428cd880eb00e465081cb208a062a028cce3002633941f38479185e00f403a8415008e18c435e842b0a56151c37084cf0c6e1a3c7018039194200040e88079002e336403d80510106337c04b8c7b031600740198b4c812f0eec2b5801319ca134c74785b9067a168a041c4970bc234ba03dc18d010601ec63d4083831a00e4650802717ba02440d083a91732336c02080f7013901ee006875a80f3338c0098ce507ce11e401e80470c621af4215854919d5014601c8ca103a200041034047802633946718c2f007a0f9c23c804f004e2f7408f8069011a00340a281251ee633a463d8cdf04ea3334023805108561afc2fb821112d1014600080910fca004c0284075804e2f7408f801319ca0f9c23c800d00021aac35786bd1aca10ac0a281251ee633a463d8cdf01221f94028c3771f45013e6178ce3002633940138bdd001a2c4401d804f00f22cf2027c04f004e2f74588803b007a30bc08f801319ca338c1f3847900d20234006840f0b1a33ac0288ce9038e051475c86310c72083435e86b3085610542a38fa30ade1ab407e80f319b62e641558a84809f009c5ee8b11185e004c6728ce308f2003403d8ce0807b009c5ee8c2f002633946718479001a00f4673804f19c211345cc8075162201ee7d280491d8601e635786b31aca184405f81e480eb00e40418ca0809f30bc01e8ce7088e338c01c8ca100ea2e6402780f3004e2f7408f801319ca11e4046800d000232fc67481c700c61ab203acc2f007a339c01c8ca11d6e198201ec4470026339401c8ca1089611245cc8ce100b2187c157818d18f600f407f804f9d1a2c4201ec49b004e2f7401c8ca1001a3a34588840f00762b2403d4039801a000401c81bd007a339c02781030a3a2e6403a8ce100f2111c785818d03ee196404d803d009e2e6403a8ce100f2111c02c850e80f301e46178097098a026e01e804f1732338c04d8ead081d026e0098ce507ce37dc01e87dd19cd025e01e803919ce1474081801319ca1b246ad4079804e2f7401e803919ce1474081801319ca11ec25486c90c6608e203ac03d009e2e6401c8ce70a3a004c672800d013601d203bcc53085100f60138bdd00ee3384024803900263394006803d18f604840c784d1012e050a03acead162100f603b8ce1002633940138bdd001a01d40e98bef185e047c01e8b9908ca028408080788143009c5ee811f00c6004c672803908f606f4046800d0d5901d603b80a119c2004c672802717ba00340008b51031608b400e811d017201d2050c1df004e028475683608143018c0138bdd00ee3384024801319ca00e423d81bd011a003458880fb1c5d025e0f9866c80c7165c2c6806280ef025c61780770026339400080cb1732118c67f84b105fa122c03140778072025c617802717ba047c0098ce508f606f4046800d0d5a0f1407a8076812f352c588809718f6074c04880fb004e2f7401d801319ca00e423d81bd011a00340008e2f057603bc2458ceb0586165c66d40979622009c5ee801319ca289c01c40779732336c17e8cfe80eb2e6401ec44d00e900e667484bd007200f40278043081d00f6674801319ca12f4671847900d202340138bdd000212242588447007a165c2c68cdb19d604041618e291c06137c1a18b9880e733a4028c489000208ea01cc03919d1013e0138bdd032a012a01ec1b9120d00e625e8ce3002633940138bdd09822cf403b8c2e8027004c5cc80391942009c5ee81950096028401e4013809e116c67380391942004c674851d08ea)))) (q (q (q (ReplayFast.packedGroup 6 0xa008c36f00060c6c02785bf1f661e9c1a584bb0b920db44fe400f91d21c52001c31b00060cdc02782fd05620ae4612800f16ee23d44f6818b0e59003e2df8fb3044a14cc0108e4f0cfe1c5425d80b90b9204340314003826a0c6c02785bf1f66000c00782210a65003e001831b1f66013c2998011003e16fc18d83691f66000c112841705660ac407680db01d612dc00781250cd23b22008c01f0b7e0c6c1b48fb31c3a000c02784cd096e07742e58eb10bb614cc018822505660ac4169821d0101000e18d8fb3003e048c25c85bf00660f841fa8fbf096e004470e83691d6202042df831b06d20eac266804f0106077478d833b0536063424e846f09123f4c17e82b106ee006471680e900ba0234062800302223a4c57640e981d2322c63c84c9190d0176581805d1bd60afc1618c7e80bb28544df81b901fa319a00ccf1b0fa60cd400c8b03002e26f450a805d0992305a02ecacd0596286200ccc43187a30fc61480191859005e5818deb057e0b0c61b40118636007c2df84b702463ecc1fa8f1b099a3efc25c804f06760a6c0128217031a303c5b18c1900ba2ff400880a9034e03ec1c08fd9197e005c0448e2d167e0d3c6288c1f1876190c626405d80ba0aca07dc4ed1fb21cb428d834f1fa632445738c8f191a31b407d82d0803f12e400f405d8f6e0ae200fc01f09820514799805c828b1d1c2cb87c680bb007c26284c102ca0c6c02785bf1dde110c2c9858b05fa12641588e550939007e027801f02aa051427b805c82ab058c040401f82c60c6c2df84f10982139c7df801f02aa2d841a88ee0803f16fc18d84f109ce3efc2d5804f003e14ca0a9c53306d6007c1884145846a0bc20a1c577034504ee04a8540826b015412f404f8636013a099c9410571048e75686351aad017e7568338809f16fc7d985310a5e013c6118d7b1e8a1fac1488837200217c402f803702462c8202fc01d00be34a438a818a81fb03f415f8d6f11e1049e01b8abd02a9013e2df80251f6614bc027412587a20d8a027cd7b1e8a0a44096804f0c320aca091cd7b1e8a0a44431818303121f845a880c100be1442090c153088103fe2f683051139003607f85bb16b600342c38422823b21044884115806200746c1898a82232bb464c841d1929040e0818825106607bc41d41038c560c5c45240ff81b603842c2800c81ef05fc4158d4700da2d34693855881e719a447a83b501dd011602280510abe151c44385011b32102c38387f70a9208f418d86d4808b15842af887e8087015c0218861002621ea021c87b008608ac07388790ace308c41a40438a7621f42d783bb01ce21e439e8d990e0a1ba434080250086159c5e188350aca0ca442b829110e2167c186883720021e2c29c8385095e0fec79787470089039e2af8056819b13e45fe8f33030603341f78bc915ba02ea066cf4b0ba5011e0238c68807f106401f40cb8a621baa064c09313d102fe09e828080af290c02b80bf13fe29143ea87db0fb216bc6cc87030e1a1c3c6a086e30d3a03242238051146e28ec17688a30ad6175439d83d7070a0e3c17081df03de236c118835e8193015c3c640bf80ae1fdc3c640579486291402b89ff017e29042b087f7145902fe18085ef024e02fc2d48f250ad609cc3978602817f0c047fe8127052217bc7918f45070a09cc30183df0ad606844334057817e1f6c29d83bb148608f414880c902763d1480080d901da15fc179809b04aa0a3c09380570b4a14bc3d18357026235fa064c3bb017e290c11e8a45139e16a418a8f25131215ac7f58258817f0c6c52180c9183602fa064ca45148616bc2e180bf0e0a1c0c1c286d31a823f640ba8a3b148229140d18051146e228c26c854905d902fe52286030e2e15ac05f89ff147613f452285af11463ccc46d81ef1e5d02fe18d85ef06020e744b1881915b60f741458117155e28ec6b48cc5114502b64d5803d00262692051cbf5106d00f64d38981007a26b44d589bb0e0635040518975169e1cfc2b584fd013a08f41488e19134a219409482f51e6604d2051c0a316120bda051c03d135626ec387869d0e0635044d685b51302027414d878f0f26028c3018dab1e5e0efc2b8857318ed028e482809c814319a42f5857b04ba348c16c89410bc500f601e89910aca269201ec9ab0b62170c38286e9013a1e5405084fb016a269417e82b90a520bd4115803c814326044d585b10f2a170c387869d134a04a42de83b50ec2097466085e2807b0ed42de85390abe0fec17b857b04ba178c01e83b70862250204ec90b0ace269204dc2f312d9025e1b287a280ff1c740ce407b888e092203cc0251102011e02882508087214c42787611062010c42a80471091010e009884700861c5c03c884b0a02213203cc013108e010c38b84fd1e82212203ac8ff11d6109c47140738d32226a034c02513190146028802500f201a403a801f06362ba403984e5027d01ce6c384f300e6164c233407980e6361c27985eb1a72039a03acd8700a217bc3fd4069804a01cc0288d870ba601a40af407389e6361c2f58d390802056c012850309fa100c02885ef0ba601cc01b87fb08b2089c5a6838505261c5c4178f2d092901ce0188c0c80d3361c2f585ef00a204fc2798d390a2a10dc21985e5157230042df87f080c7042c6c0405189e6172c031805109e6) (ReplayFast.packedGroup 6 0x3bc19d80890116199c641880f020e042c1a8834f0de901167a2829106460dfc1d9809680371d2c3ff801b03d23e7c3b1401b804a1ffc01f87f30f42021c02288230e4a006c3b188950df61eca022c089011a2c4a020c7870ace202201fc051006b1fb42b28808805b07d43bf40298aca159c09484f905ea00a44a3803509fa3ccc4a28501005900d6094856706620bd401489170b66170c3818d41124e13e439f802d95f6253a014c2f506620022013c29101c6224c693855a80433954257401f819a2d4200ec05114b5006600e8c63074236ec60c85ef1d9a3bbc1018d691e6a0424105801f006200d448a8167082e2d441098577087a2dbc00c401f9b76318c1d085ef1dde080c0848f351ad23b3400e8307079a30641ed8f3909e2162438d8039082e10f42bb82410031007663183a11b76045c7cf8202802f3c643a940098012003c102400980060dc4004800f0006017a004c009002e003c001801d003e015c2b28018803f1f045c6805b00060a6c00f84850962044c3f48338803f007c65c401d802e2e34004800f00b6000c14d8cb7003a32e42258019003f007c65a89b1097232ca00fccb901f2021c00f8cb309c23bdc3098df1098a12f413d8bdb183e32ec6558cb100ca2eb200fc3ed0f2d00765f380088033015c0948a328013005c0078003053608141b8805f17a62e340208009196a006465b847907ce00742678f99004232e4014801e804303e42258077013d0076001805b001e0dc4102805f17a6005c5c68009196a006465b801d07ce11e4020829b004232cc25a8027197203e4225809f0c261a7c2158547003d009e1b8820517de352c2cc816715760ad4148804880432e34226803f19722fbc46783b9031632c45e588590252238a00ec05f06e20814018802b003a00cc75483191966113401f8cb917de233c1dc8cb110b204a416488828033000c007805f040a0dc400b8009196a2e3400c802100663aa416f8cb3007e32e2010c003001e016c00c805f040a0dc400b8009196a2e340108cb3007e32e45f08bef119e2402010cfcd084a03b4075890080330dc410284f1119a2d443938eaf16722d9c029823515762172004c00f040a016c001829b098a12f43f48c1f1976071c5e9811f171a021c65b847b00123ad4078811917b6044c6558cb115760b043564009996e307c65d81c717a6047c0328b8d0082002465c80f90e8a112c15d809f0c2e18cc0f281610032101c394401987220e1c504400997962f4c65c8cbb171a31b40048cb6802f003c026805b0006006409c8055050a09dc14e8bdb004212e402f84e100ae01c4094837b002e0ab46b1402180060dc200cc00306e2003c02d8003009a081400c805f0042015c69b8129118d00862708339021a3ad200cc205009a023c7548eaf0cc2016478585e7006e035c5ed83f107da059c55d8043126a346c2498121105e0704022850c801f3e7c00c8027001e13e40d880b50041006600784f9004e06c405a831d0e2a2ab4754806d005a0062013c1510292003c18e84f900063e7c24f8019004e14bc0e082911e8a2b741f9837f1d362ad2013c00f063a05240a884b91f3e127c00c8035004206bc3a38c0f0dee04ec09f4017808628045258a3d13a220744c6400f85fa003c0a881a500b60ad400b8461052204fa00bc00f034a0ae402e82b51f3e000c777805b05360a441b88377029e05240488037033e069469a84f906f20f24013858b047a0dc4031801718a232f41a08072802f08f41cf83710ada14f400b8cb504ea3acc1f684e0802f019c1b881bb00e63e84625834104ea3acc046847d002d01ce4e5885f03ea27aa031c067188a2ebc68b8d03196234740dc808701ea0afc70f400f9f3e1c5427c80030122018c0398075080a003c68f81b3057101d627c80b510d606cc02e4073847a19fc17840638e2a018c03983ef07e20702039c71509f210140078d1f043d018e27c80b503663ff202fc1210252055a00dc01b1f22003417f805f057204340a5405f85fe035c13985ed07be3a440a5405b9602006c017c00300d623342c1402d87de070200dc003003608f42f68ecd005a08d41d18b0c805b000c00d87250479006e5bb802f003600b42f685bb177a144c28c8517048a066c07780a515e100be01685ed1d9a00bc17c890f177a2a647ee851317d6016c6ba805f096a35aa02fc4bd14c5016e2dd818b00660452017c82d005b16ec0018371040a00b469a805b160217ac0179021025a1ebc0248abb04ea048a02dc01d005f17ac8108b58805b00b4017801b00b601546888669026500be016801b0c820484102800306e216ec12987af196e19a4688873100ea25045b280a5179500b63208121040a000c1b885bb004a00b402f85a91daa2ae419188810f5e012465b8d1100ea059c6fd8bca805b0814017808f005a2f2c3b2405f9616190400185bb004a2c04090820506e21ebc65b891f00ea090c1a5815317963bb402f405d9c560ae2016c02d0056049a027c56514e901261b88205047a01cc0908cb68043000c00fc23d05e1006601b8ab91e75000e00182730b7e013c18d80030f4e00447d9821b1816303c27c836b07ea09d475981428023000c18d804f0b7e00447d9836b0f4e0fd400c8025069609d4102829b04c209bc0008737067232cc57c8bd319560124696401984e6)) (q (ReplayFast.packedGroup 6 0x1a43f1888501ce2922034c069011a17bc5bf8056811b274429d8a4b14021d6402b808b147228f42808c070abe08ac6118a48811701443ef40898052015a043c32115c901161488089056e3ff417d8245010e224c04a8044810f0a4404482b7048a3ff417d8091010d022604780a9015e0114043c17f02fa025a029c01500a5021611a8c091191020e2d28f2681030034178882d1fba0f2c040808303fa0d943604083810220b41e5820303a239e2040c82d07aa045c0a5400d8102020c055808107462b0407f800c81070ba4040c82d04e61fdc11a404780a2011c09f8fbf0b76192203bcfef1f35017e082847500bd01d61cd868f00bd01ce0ed8a82800b00144ca406d800a3c52035c0051f850196002862880c700143124061800a37e202fc0051c4101560028dea809b2aec00b40499186040a021c92910722542020cc3512a6158c539403b8ace2672019c0251346222c53e803b142200cc47685c70e0a1a047cd8040806700ec5088043045629dc2b3895905f21f1c019404394fa00ec508802513462f0c020cc1913c900ee53e80251116268c538803b09f2010411585c702822d0c38281390b3e1ba425d83fb0a7229da020ca770ace171c4ac870f0aca1a745298b6d178900ee53881f511da04f434b85c702821c3c11582a30b6e2562019c56514a5005e42e80170fee21b200bc0170f8a226a00bc85d112e005c1488720802f005c67a87b0802f13dc019888907761ec457d8309073e227c1c28891002e3fdc3fe403380a2217200dcf2305220e141e18394802f21b409083c0800b006c00287050b8d002e138822e800b0104012800b000a1da42b3879880170014327805f0776009401e800f002d0016002806b0016159c2b2877080171df42b487e6800b01ac1928063010e022c002800b080617a446885e704e62e82005c681000a08ac1978139065216840358b510015001627b806300d61a0400284030eba00cc21b800b8da60224046800a806713dc34084030eba1b4c044808d08d601545a8800b80ca159c26d8774800b0214340807100c6001401984350a5e10041fc84c301810016042868100e213dc03586d30dd2018c2a38089011a021c021859f0b420c3c01d800b09760fec06a8049000a0c9c29c8b9517021fbc2a9837709ba2e5c3488b92809313dc01d84bb0112023403a845d17a20c9c63a400b810a018c038803b052e00dc187800b018602240468139029204b4095832f0092375c3318b8f009a31c43e98aed191205b4030404d80c6155409785bf00e501260428063052e00dc096805f077602240438a9f170a155422c837080770c3c2cf8085009a01b40248667025a00ec01b406d80c60214044808d011632142ae812d00d901260318085086201cc01d8037029204b405b868907060364024407380ee006a026c4f7009a01cc22e84ba80ef0bd43d44073811a022c668832717d10136043808b17220c9c002403b8036018c0428031085a14c4265824d0ebe15ac01d40438d02017c1958139010a01c427b806b00c60eec25d8043052e00dc039845d009a01d418f837080eb02140318297006e117402684f706ee04c403a80770b4a1e4203bc0631586155a026c05f011202346488fc106ee05fc068804c80e702140318681003601c4044808d010e01cc5da8b850aa615541bb8bbb0b562ebc25f8bb90b9e116417a8b0b102101ce0428063052e00dc340805f065604e403883bb00e604dc54f855506b20dc2039c08500c60a5c01b868100e20ddc098807500e61e4203ac05f07760dc2039c5a508b1010e27b868100be0cac09c84bb010a01c403580630776021c04580731742199c021817f01ee0d7c1a980c08087018c043808d01162e9c340805f065604e427b84bb010a01c43f480d51a92199c5d0804300da00dc0c5822903aa072c1318ba317160ef45cf40438116021c3338b4516f225845d4805f0d020cac1dd818500ea2e2c100810f12062a9c0b5804280eb022c0438ba1010e022c1aa827d154d01ce031808501120234045845d19fe32142ae8d011f8201b465485f102fe04c467e866318720d545914071861a0cac09c867f04a62ae2035c05f0e1e1a743408063010a0a44035882b0a12018c7668085014e13dc02f801b05220234045822b065e0ca409c830d1e8a3c8c1c283c1077e077c17188031ffa2d1425d845d0ab630e42b585d902d2180c3a7406b80be0eec00440658112023426d87ee80c7018c2af80630036017c1dd823d0ace000c3c14063900a006c03186f10e0e171a031c0630ebe02340458af31021018e3af80410e0a1bbc00d805f077608f4046808b100a14ac1d78c330a99017e00d805f1b5a1d7a02fc05f0e0a0094031822b0d02306400d83310f5231743cc40638bde006c7668eef0469017e02f87c90abe1f0a02fc7bd00be1d5c00d87c30052159c3b5831b028e005479187cd0f720e1458f405f80be1dac2b387c280bf000c0c6801b02521f0a020c5c7003500fe2b38056806b009401e401b80361f2c01a8763011202343ff8f190c9a1b4401f87f300be3cf426c8787104613f42b185eb0b76201c40f4035808200d40428089010e022c05a88090abe207c148821f170620ac690405f8112023479e805b1045014e620806a809b345c65b83bd1a11001e0c18873063a001c4c24049810a) (ReplayFast.packedGroup 6 0xca021c46d0cc615da020c04100a2018a020c041152a00cc00b80251366010c47c8a81008e000c4f88077079d010e0218a1d001e0172021c043009e01840198045008d016e0f3813d00fd013e0208061008a0eec54a8aa1048e3c0400189f0808b0114020ca81002e00944d9804111f204f40328a1d03ce013c02d89648083010462082f080cb27841498301121e1fdc0404063804a018450e801710de0bc46118273003101861dd8051001221ba022c0451529011e54088f912ca21bc3fb8247008e225a027c71d06162cca023c7f7143a04f438e8b330caa1b9c58083cf152901160278045008e0f0434a8d41179a1752023ca8103ea225a022c025071627c418d8385101601144378021052501161c589f106360114178804700c90176072886e809f13f47998aa0808b0e141c5883713e1010e01289b2808301144b2829b188221ba01ec40307a5003676388370522028c3f2880c800f00a40068005004a001c3df89c7130600e42d9830f1426171438287030e1a1b4c6a086e3001e24b46d48139003e00cc2b4805d1406310450f4007800e00342f58eef007d00ee68f888e800f00340128041000e00ec4da8967102600e411e804f17861c1438786810d3a23cc151807100d20efa01dc007001a00941c5803d061e013c5bd8665068e1c0c38781690d0e00ea01ec03d116a2dea003c00d008227cc48e823d13ce366438686e3000e23242b481ef1b2a275c3bf84fd1e8200ca003c9e713e61eac003885b005a00ca020c00d001e00e44f985af0f56232411e8291001213dc11780a71056347c4f380331572024201dc665061e16cc1a4869d16f6267c1c587170446255424182c3037a040474b8060801b0cc401d8041008600347cf8ac4801b00141b78331008200ec0198043001a013c382868100c63e7c2e04063861e16cc0068331009e1c0c34383490e1a1b8c6a087050da601747cf874280bb14046c782ed16fa1dfc26a83930722147c251806d00c61b0c3238e891e7a135c2a484b30855010e0068331009e31cc33280330662279c4bc85010b420c34669403b86620104006803b18e60e5c1158f9f00a208d201dc36f09e200ec09c8b5100a2010c0c180ba809f366480a404389e208d415385808077003c006833100820dbc3a18d9900761c1434085c080771f3c01d4041860e17bc1b7800d066226d44d78dad0e0635040568a8b00771ae4019c03b00822ddc0194041808629a4027805d0082010c50589df162e221a021c0410052013a020c0410076010c2a3831b0abe33dc0328025008d019605a809b09f60c6c76388b902fa0eb41be40418086151c020404380ca013c2d7805d0076019c763831b1a0a159c49489ef00420e140218f2e80d30e1401040678076019402e8ec712a629cc22c85310a5e21ac2b48a4c80cb003c01d4057804a127c60e831b1a8e011c60780b10802015a02ecf9f0075013e02e804f14a1017601d8a750e1230743004057816a13ec55c8057029a011c3bd805c80af0f4c0ac404b8f76067201dc0570076283c50580650ace000c494403b8076012c3808a6c809700ec537805714d201942b385c712a21c1438786e90d3a0a4418d804b169218f4535822b0a520cb4116403b807629d42b3895700ce016c0194067804a2684475800313c61aec444403b8076019c02b803f0066019403488e70ace000c45540698b5e171c387869d0e1a1b8c382868103de362c6028385071a0e3c41b800505de149c25180690ee60152034c56705461a0c44340678082015c001823c807700945988025117607bc0328025028e00cc3cd8385106e00ea032c057007204a44ef403b8076242202bcc1900ae019400681290066277c47385af061e372c443406594ea17bc76687d080af00944d081291339012e01f82350b8e1c3437180090b7e223c6948049000a23cc470877f18de09942b38944807f00fc1d78e1b08b2016c399804a807f17ac76680390252275c02d8a0c806314c401882970642021c0c08bc6807300e419d8129004a260c18788d30b66372c4344039807e2c0401f805b046a00fc0128039017a08ac19d8129047a17ac2bd82730fae00141538ee7178609d445e890d13260264465403f867604a401f88fb1a7e1c143408057004a26d202bcf9b113100fe19d823d0a8e16cc1c5803f0b86180c38b8f2f0e061c3c24181bd0d0e1a741df82c3020215d434986db00ca01ac0338344807f0cec094838b0b6608f42e187170e0a1c0c38786811a821a7401f8d2b0a02239c0f68085004a22f201fc5b30b861c3c34e838b0c0615c42b988ef1f520efc0f581e10fea16cc2e187050d0200d4342805480370afc3dd40158832001602b80050036239400183e8800b006c044803f002a01a404580570aca006c2d785c70e1e1a7438686e30e063504001876d12722494453878d1b1630140f78051071e24dc17680050a45022e29d803f0006250a034c01b0026015a00ac03f002a006c29d80570b8e1c0c6a0801306360ec40118021070a0eb41d584af0bf22c940648cf5128624e449e87fd126d00861be837b0bfe05f401040158036171c3818d4100ae1e342b288a91456004c41b8015070a28bc3fe8a28803701a460c806914020c6c0458a39147a023446e87590a76015c5258501052a006c2da839e8123140400d408d8eb2))) (q (q (ReplayFast.packedGroup 6 0x3401f80ab00d22c942fc8a8d019203dc0434021801a00440248043004614040228021007a1cfc38f86e30a4607d400b4021801a00fc055801100d201240218023063601b42da8021070a16b2016c5670091008e0238011005a008c04a80d301ba037c0708b5d0065008e016800d015600bc011803100a100be72a838106fe16a47c44023805a0034055802f010e013c0d682d5157200dc1c0802300a2155425f812e809f0034055804f03fa07fa017c02f00a1013e55e84f9008e0144043831d005e2a32019c047005a00ca014c04f005101562b380728097012c034400588360012029c41d000900ce275803280a313b4019404f886e00ca018c439006500be21d8032805b13d40194019804a006200ec00d002600e2008c01d07760044620802f00a600b200ec031003a004c022401d80620044620805f00a60072018c72500230044017c5eb1d9a01a2013c3fd0009004601a80831f262bec050802e801f018c1198064801b00d4007801100963b34415804f001a009c60e871b00620254059845d006e08b4096806e809f0c0c79f404b80220022020c4a1000900ae191859080230dbc00b8019005617bc1488010805709cc74f400f80560a440074035801e00ae2af8000803b1584007c04f00c2001c007805b0082000c02a400f801e00d4027806100a2001c033802b00b2012c0a6801d00ae0bdc1158c0700a9013e2b280008083013c0158059001e00d42bc805100cd0006000804080e7000408e404d8002013200bc001002d01c6000812080db00041cf406b80022142034c00110dd019e0008b1a80cb00044a640638002265a030c00114c9017e0008a0680bb0004459405b800223fa02cc0011449015600089fa809f0004544404b80022082024c00112bd01160008930808700044b7403f80021e2201ec001124100e60008910806b000454e402d80020bc2015c0010fee0bc200fc13d032d006e18f8175017d004e0008567008100460008ecd05e1003e000804116022fc2003c2930003003c0158235000a13dc0088045004a004c4408157040a001c00f840300022be400d84091a9e3f1c06d80c68037004c007804502ae001c0158235003e164c22b859700590006007802b193601ec00886630e4609ac5c68cab0036000200fc00f005608d40228205004a220400284f7002208b46d280431fce0ce2003c00f005608d4012888109ee001c6d2800f005608d40038045040a004c0ab85c70e1e1a7438686e30e0a0014008827d04f221dc1f5849b045a04e4293801f0546256a003c00f008a08140158235004a22040038403006a025422b85e704fa09e408d84b901e616fc01c843708621eb40b1831f030a35fa01cc00f005601e411a403584f2003c0158235008a0094440800709ee004401f831b00a200b42c988bf01ae036c6098d4f0b7e35fc5908e0f0a9500b6009800f005608d40288045007e00cc0ab85c70e1a1b8c3818d410e0a193c27b8011004a012401684690936149c056895b1426016c477402d801e00ac11a80510806009444080070022023c06780c70b3633ec6098fd501962c8401b402b800e08ac13982610b8e1c34371804500260044007802b11a622bc477856911be00fc02888fb006600b4414402b8b8e1c14387869d003e0004340801300560ca409e859d007200d444640398022004c41e4035827a171c3828681042a1c3c34e870d0dc6193c00780450072004c4348d8b180a07bc6ca82a505ce149c23a8db9033100ae2e3870f0d3a1c3437180450026004400780251306243439c8035135e31942b483c11c7208fc4c98385136a01f430a803c803f1a043278045002600440078025065e22f44c1890d0e7200d42e88b328023003c0088006801f007c00740239a7a00ca00fc0070b7e001c00f80230806100412d802b008a2a32015c01f09f2024c0158fd70b1a1c2a011c01f000e13e411685bf029e05240078da70045003e00780aa80470c6c060401f803e012c0a38006803f012c0228023003e00cc00388850b8e1c3437184f90b7e116412d852f151a053c25d88e111e60164575877e803f001c022801e8097003c52d4049802622345458898808f060c01940459832001a01ec5010065004e009803d000604a201ec00f0025007627b87c70b961be4146801d0b321d1a00ec4010079003676382910146003441585f1086215f425684988027004c00e402989ce00ca00fc31b003e05240a785bf11a900760148567003a0114023803300a208d401285bf17b1011e02485c70e1e1a7438686e30c7e0cec01f877f1266011c4214045803a01242b285c70e1e1a74382864f0ace24ac456883b07820f1c1608025013a04f402586b4803b159400e80290b8e1c3c34e8567008a00cc027894712561ddc41d814700e601741c283c1077e1c5c30181e303e2141c161805480bb3b1c18d8020809f011401980291d8e007418d8567009e3bd40a3884300d22c7a027c045006600a4763801d0b8e1c3c34e870d0dc618fc19d8567008e25dc0a3893316fa2c7c24d83850bfd011e79b8fb7178a07d4016810505822c1c0b881c909fe01d2022c0290ba614fc2a8897716ea3bd200ec0290b8e1c3c34e870d0dc61c0c6a0833b0ace157c0558049116220fc497878112ba0f041e384ef1e6e0b040e4805f0d1e39141cd82ed003a) (ReplayFast.packedGroup 3 0x140038fe715f1001e1b8820500e232e2001c025000e13dc0018068800f007400381390006008c00984b9042e004403585bf00760cec79c8205193a32cc134827904fa328c65680fd15f900460018049002e008c035805d0b7e00ec000802700ca1fdc10285370d6a369431d86df193e05cc0298d30800f00042b38021000600440218039009200fc02e806b0036010403280070cfe094c00b87ad063e05d400f80bf0052195427e86e70a41006e001802500ba00e4024803f002e34c400380690dbe094c33f864f00361eb2011c01300433e7c00680ab007e008424d802300962c942fc80c9005622da011c0210936)) (q (ReplayFast.packedGroup 2 0x9d402584f70076008c1628205098e0132000c011004a001c0018371004608140388c9b000200240058034800300040018371040a01c4009800f09ee2204002805517a5001625c8da50009004e020802c800f012c27b8eb3000d00463fb804a800f012c3fb80030046001a002c371040a01c46598cb5002a) (ReplayFast.packedGroup 0 0xd0006000400883708003000401280170032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27860 : (runProg 6 (evenMask 217) (s27860,get4 s27860 0) p27860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h84 h93 h94 h108 h112 h116 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u107 := (R (R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112) u124 124)
  have u106 := (R (R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112) u124 124)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have good : Claims4 f s27860 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4670 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z805 u76 76),(R (R Z5596 u100 100) u124 124),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u106 Z1743 106),Z7145,(R u106 Z1743 106),(R u106 Z1743 106)⟩,Z3337⟩,⟨⟨(R Z166 u20 20),(R Z4855 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1023,(R (R (R Z5841 u112 112) u114 114) u124 124),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z7332,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3564⟩,⟨⟨(R u7 Z342 7),Z5053,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1223 120),Z6787,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2404,Z7673,Z2404,Z2404⟩,Z3854⟩,⟨⟨Z632,(R Z5345 u112 112),Z632,Z632⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6918,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R u120 Z2859 120),Z4237⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4716 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R Z5643 u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1839 u44 44) u52 52),Z7194,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z3384⟩,⟨⟨Z271,Z4921,Z271,Z271⟩,⟨Z1088,Z6714,Z1088,Z1088⟩,⟨Z2041,(R Z7413 u28 28),Z2041,Z2041⟩,Z3632⟩,⟨⟨(R u1 Z392 1),(R Z5220 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6822,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7742 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3886⟩,⟨⟨Z680,(R Z5395 u124 124),Z680,Z680⟩,⟨(R u93 Z1582 93),(R Z6972 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u57 Z2947 57),(R Z4307 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4782 u76 76) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z895,(R (R Z5694 u100 100) u114 114),Z895,Z895⟩,⟨Z1921,Z7243,Z1921,Z1921⟩,Z3441⟩,⟨⟨(R u7 Z306 7),Z4951,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),Z6741,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7458,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3668⟩,⟨⟨Z461,(R (R Z5256 u100 100) u124 124),Z461,Z461⟩,⟨Z1358,Z6853,Z1358,Z1358⟩,(R Z2634 u52 52),(R Z4018 u76 76)⟩,⟨⟨(R u7 Z719 7),Z5432,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7043 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4446 u114 114)⟩⟩,⟨⟨⟨Z88,(R (R Z4826 u76 76) u100 100),Z88,Z88⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5745 u115 115) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1961,Z7275,Z1961,Z1961⟩,Z3491⟩,⟨⟨(R u71 Z326 71),Z5008,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z6764,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2325,(R Z7589 u28 28),Z2325,Z2325⟩,Z3760⟩,⟨⟨(R Z519 u43 43),(R Z5297 u112 112),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1389,Z6887,Z1389,Z1389⟩,(R u62 (R u54 Z2780 54) 62),(R Z4114 u124 124)⟩,⟨⟨Z761,Z5484,Z761,Z761⟩,⟨Z1659,Z7100,Z1659,Z1659⟩,Z3257,(R (R Z4506 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4687 u114 114) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z809 u76 76) u112 112),Z5607,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1768,Z7152,Z1768,Z1768⟩,Z3352⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4881 u76 76) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u29 29),(R (R Z5848 u112 112) u124 124),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2012 71),Z7347,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3579⟩,⟨⟨(R u71 Z362 71),Z5200,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z6796 u28 28),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2417,(R Z7691 u28 28),Z2417,Z2417⟩,Z3861⟩,⟨⟨(R u93 Z644 93),(R (R Z5357 u100 100) u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1559,Z6926,Z1559,Z1559⟩,(R Z2877 u115 115),(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4745 u76 76) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z859,(R Z5655 u100 100),Z859,Z859⟩,⟨Z1893,Z7204,Z1893,Z1893⟩,Z3390⟩,⟨⟨Z287,Z4926,Z287,Z287⟩,⟨Z1103,(R Z6721 u28 28),Z1103,Z1103⟩,⟨(R Z2054 u56 56),Z7428,(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3642⟩,⟨⟨(R u1 Z402 1),Z5239,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6832,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2509 57),(R Z7751 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z3927 u100 100)⟩,⟨⟨Z691,(R Z5399 u112 112),Z691,Z691⟩,⟨Z1589,Z6977,Z1589,Z1589⟩,(R u121 Z2962 121),(R Z4347 u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4788 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z907,(R (R Z5703 u100 100) u124 124),Z907,Z907⟩,⟨Z1925,(R Z7250 u28 28),Z1925,Z1925⟩,Z3447⟩,⟨⟨(R u7 Z312 7),(R Z4960 u114 114),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1146 7),Z6747,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2233 107),Z7471,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3691⟩,⟨⟨(R u106 Z473 106),(R Z5262 u114 114),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1365 u28 28),Z6862,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u54 Z2722 54),(R (R Z4042 u76 76) u124 124)⟩,⟨⟨(R u7 Z725 7),Z5439,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1637,Z7050,Z1637,Z1637⟩,(R u126 Z3202 126),Z4455⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4832 u76 76) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5817 u112 112) u114 114),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1974 u118 118),Z7294,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3503⟩,⟨⟨(R u71 Z330 71),Z5032,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1203 u20 20),Z6771,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2344 u105 105) u125 125),(R Z7594 u28 28),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3776⟩,⟨⟨Z547,(R (R Z5305 u115 115) u124 124),Z547,Z547⟩,⟨Z1393,(R Z6891 u28 28),Z1393,Z1393⟩,(R u62 (R u54 Z2792 54) 62),Z4191⟩,⟨⟨Z771,(R Z5490 u112 112),Z771,Z771⟩,⟨(R u1 Z1674 1),Z7112,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R Z3261 u125 125),(R Z4535 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4691 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z5631,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1789 u43 43),Z7166,(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z3359⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4887 u76 76) u112 112) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1058 93),(R (R Z5858 u114 114) u124 124),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2019 71),(R Z7356 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3612⟩,⟨⟨(R u71 Z366 71),(R Z5206 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),(R Z6808 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2438 107),Z7707,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3866⟩,⟨⟨Z654,(R Z5366 u112 112),Z654,Z654⟩,⟨Z1571,Z6947,Z1571,Z1571⟩,(R u120 Z2913 120),(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4768 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z881,(R Z5659 u100 100),Z881,Z881⟩,⟨Z1900,Z7219,Z1900,Z1900⟩,Z3424⟩,⟨⟨Z291,Z4933,Z291,Z291⟩,⟨(R (R Z1124 u94 94) u118 118),Z6732,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z7444 u28 28),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3649⟩,⟨⟨(R u65 Z424 65),(R Z5245 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1317,(R Z6841 u28 28),Z1317,Z1317⟩,⟨(R u121 Z2551 121),Z7776,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z3982 u76 76)⟩,⟨⟨(R Z703 u94 94),(R Z5404 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u93 Z1594 93),(R Z6993 u28 28),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u57 Z3020 57),Z4355⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4795 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,(R Z5730 u124 124),Z935,Z935⟩,⟨(R u54 Z1936 54),(R Z7256 u28 28),(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z3454⟩,⟨⟨(R u7 Z317 7),Z4983,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z6753,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2310,Z7506,Z2310,Z2310⟩,Z3733⟩,⟨⟨(R u106 Z485 106),(R Z5285 u112 112),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1373,Z6868,Z1373,Z1373⟩,Z2758,Z4058⟩,⟨⟨(R u71 Z740 71),(R (R Z5452 u100 100) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1641,Z7062,Z1641,Z1641⟩,(R (R Z3232 u61 61) u64 64),(R Z4482 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4838 u76 76) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5822 u112 112),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1981 7),Z7301,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3519⟩,⟨⟨Z334,(R Z5038 u112 112),Z334,Z334⟩,⟨(R u84 Z1209 84),Z6778,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u126 (R u106 Z2380 106) 126),Z7607,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,Z3805⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5314,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z1443 u76 76) u124 124),Z6895,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,Z2842,Z4211⟩,⟨⟨Z775,(R (R Z5497 u114 114) u124 124),Z775,Z775⟩,⟨(R u65 Z1695 65),Z7123,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3317,(R Z4631 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4703 u115 115) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R Z5637 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,Z7182,Z1819,Z1819⟩,Z3376⟩,⟨⟨Z267,(R (R Z4893 u76 76) u114 114),Z267,Z267⟩,⟨Z1072,(R Z5865 u115 115),Z1072,Z1072⟩,⟨Z2024,Z7383,Z2024,Z2024⟩,Z3616⟩,⟨⟨(R u71 Z370 71),Z5214,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1271 121),Z6813,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2446 107),(R Z7736 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3881⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5372,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1578,(R Z6961 u28 28),Z1578,Z1578⟩,(R u120 Z2924 120),(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4776 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),(R (R Z5685 u100 100) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1911,Z7232,Z1911,Z1911⟩,Z3430⟩,⟨⟨Z295,Z4941,Z295,Z295⟩,⟨(R (R Z1128 u94 94) u118 118),Z6737,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z7448 u28 28),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3658⟩,⟨⟨Z440,(R (R Z5251 u100 100) u112 112),Z440,Z440⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z6847 u28 28),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7822,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z3998 u76 76)⟩,⟨⟨(R u7 Z710 7),(R (R Z5410 u115 115) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1604,(R Z6998 u28 28),Z1604,Z1604⟩,(R u57 Z3033 57),Z4439⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4806 u76 76) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R (R Z5738 u114 114) u115 115),Z943,Z943⟩,⟨Z1952,Z7267,Z1952,Z1952⟩,Z3471⟩,⟨⟨(R u71 Z321 71),Z4990,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z6758,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7568 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3753⟩,⟨⟨Z499,Z5291,Z499,Z499⟩,⟨Z1377,Z6882,Z1377,Z1377⟩,(R (R Z2767 u118 118) u125 125),(R Z4074 u100 100)⟩,⟨⟨(R u71 Z748 71),(R Z5459 u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1652,Z7088,Z1652,Z1652⟩,Z3246,(R (R Z4491 u100 100) u114 114)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4845 u76 76) u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5830 u115 115) u124 124),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1990 7),Z7321,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3546⟩,⟨⟨(R u7 Z338 7),(R (R Z5045 u114 114) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1219 84),(R Z6783 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u126 (R u106 Z2393 106) 126),(R Z7644 u28 28),(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,Z3825⟩,⟨⟨Z621,Z5323,Z621,Z621⟩,⟨(R u93 Z1490 93),Z6905,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2850 u56 56),(R Z4227 u112 112)⟩,⟨⟨Z782,(R Z5502 u115 115),Z782,Z782⟩,⟨(R Z1706 u105 105),(R Z7132 u28 28),(R Z1706 u105 105),(R Z1706 u105 105)⟩,Z3323,(R (R Z4654 u112 112) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4675 u114 114) u115 115),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R Z5602 u114 114),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u106 Z1756 106),Z7146,(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z3339⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4857 u76 76) u124 124),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1030,(R (R Z5842 u112 112) u114 114),Z1030,Z1030⟩,⟨(R u7 Z1997 7),(R Z7333 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3566⟩,⟨⟨(R u7 Z343 7),Z5193,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1224 120),Z6788,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2409,(R Z7688 u28 28),Z2409,Z2409⟩,Z3858⟩,⟨⟨(R u93 Z635 93),(R Z5346 u114 114),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6920,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u120 Z2860 120),Z4239⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4731 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z853 65),(R (R Z5645 u115 115) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1844 u44 44) u52 52),Z7195,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z3385⟩,⟨⟨Z272,Z4922,Z272,Z272⟩,⟨(R u54 Z1089 54),Z6715,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2048,Z7415,Z2048,Z2048⟩,Z3633⟩,⟨⟨(R u1 Z395 1),Z5221,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6823,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7743 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,(R Z3895 u76 76)⟩,⟨⟨Z682,Z5396,Z682,Z682⟩,⟨(R u93 Z1583 93),Z6973,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4783 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1922,Z7247,Z1922,Z1922⟩,Z3443⟩,⟨⟨(R u7 Z308 7),Z4955,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),Z6742,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7461,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3670⟩,⟨⟨(R Z462 u42 42),(R Z5257 u100 100),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1361,Z6856,Z1361,Z1361⟩,(R Z2635 u52 52),(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R u7 Z720 7),Z5435,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z7045,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4827 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5746 u115 115),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1963,Z7278,Z1963,Z1963⟩,Z3498⟩,⟨⟨(R u71 Z327 71),(R Z5010 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,Z6766,Z1182,Z1182⟩,⟨Z2330,(R Z7590 u28 28),Z2330,Z2330⟩,Z3762⟩,⟨⟨(R u107 Z535 107),(R Z5299 u114 114),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1390,Z6888,Z1390,Z1390⟩,(R u62 (R u54 Z2781 54) 62),(R Z4115 u124 124)⟩,⟨⟨Z764,(R Z5486 u124 124),Z764,Z764⟩,⟨(R u1 Z1663 1),Z7102,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z3258 u125 125),(R (R Z4508 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4688 u114 114) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z5626 u114 114),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1771,Z7153,Z1771,Z1771⟩,Z3353⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4882 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1051 93),(R Z5849 u112 112),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2013 71),Z7352,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3609⟩,⟨⟨(R u71 Z363 71),(R Z5201 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1228 120),Z6799,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2423 u43 43),(R Z7692 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3862⟩,⟨⟨Z647,(R Z5359 u100 100),Z647,Z647⟩,⟨Z1560,Z6934,Z1560,Z1560⟩,(R u120 (R u116 Z2909 116) 120),Z4262⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4747 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z864,(R (R Z5656 u100 100) u112 112),Z864,Z864⟩,⟨Z1894,Z7208,Z1894,Z1894⟩,Z3413⟩,⟨⟨Z288,Z4929,Z288,Z288⟩,⟨Z1105,Z6724,Z1105,Z1105⟩,⟨(R Z2055 u56 56),(R Z7434 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3644⟩,⟨⟨(R u65 Z415 65),(R Z5240 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6834,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2518 57),(R Z7753 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z3947 u112 112)⟩,⟨⟨Z693,(R (R Z5401 u112 112) u124 124),Z693,Z693⟩,⟨(R u93 Z1590 93),(R Z6982 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z4348 u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4791 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z915 u114 114),(R (R Z5707 u100 100) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1928,(R Z7251 u28 28),Z1928,Z1928⟩,Z3449⟩,⟨⟨(R u7 Z314 7),(R Z4961 u115 115),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),Z6748,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2234 107),Z7480,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3692⟩,⟨⟨(R u106 Z476 106),Z5264,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1366 u28 28),Z6863,(R Z1366 u28 28),(R Z1366 u28 28)⟩,Z2735,(R (R Z4043 u76 76) u124 124)⟩,⟨⟨(R u71 Z733 71),(R Z5441 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1638,(R Z7058 u28 28),Z1638,Z1638⟩,(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R Z4463 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4834 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5818 u112 112) u115 115),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1975 u118 118),Z7295,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3505⟩,⟨⟨(R u71 Z331 71),(R Z5034 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z6772,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2345 u125 125),(R Z7596 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3784⟩,⟨⟨Z548,(R Z5308 u124 124),Z548,Z548⟩,⟨(R u84 Z1422 84),Z6892,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2825,Z4203⟩,⟨⟨Z772,(R (R Z5492 u112 112) u124 124),Z772,Z772⟩,⟨(R u1 Z1675 1),(R Z7118 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u126 (R u120 Z3292 120) 126),Z4537⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4692 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R (R Z5632 u112 112) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u43 43),Z7175,(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z3372⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4888 u76 76) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1060 93),(R Z5859 u114 114),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2021 71),Z7370,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3613⟩,⟨⟨(R u71 Z367 71),Z5207,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1265 121),Z6810,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2439 107),Z7713,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3868⟩,⟨⟨Z657,(R Z5367 u114 114),Z657,Z657⟩,⟨Z1572,Z6950,Z1572,Z1572⟩,(R u120 (R u116 Z2921 116) 120),(R Z4287 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4771 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R (R Z5661 u100 100) u124 124),Z882,Z882⟩,⟨Z1902,Z7220,Z1902,Z1902⟩,Z3425⟩,⟨⟨Z292,(R Z4935 u124 124),Z292,Z292⟩,⟨(R Z1125 u118 118),Z6733,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2100 57),(R Z7445 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3651⟩,⟨⟨(R u65 Z427 65),Z5246,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z6842 u28 28),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2556 u114 114) u115 115),Z7777,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,(R Z3986 u76 76)⟩,⟨⟨(R Z704 u94 94),(R (R Z5406 u114 114) u124 124),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u93 Z1595 93),(R Z6994 u28 28),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u57 Z3022 57),(R Z4363 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4797 u76 76) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z938 u20 20),Z5731,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1937,Z7258,Z1937,Z1937⟩,Z3456⟩,⟨⟨(R u71 Z318 71),(R Z4985 u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R Z6754 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2313,Z7532,Z2313,Z2313⟩,Z3735⟩,⟨⟨(R u106 Z486 106),(R Z5286 u114 114),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1374,Z6869,Z1374,Z1374⟩,Z2761,Z4059⟩,⟨⟨(R u71 Z742 71),Z5456,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1642,(R Z7072 u28 28),Z1642,Z1642⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4486 u100 100) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z4841 u76 76) u100 100),Z141,Z141⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5824 u114 114),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1984 7),Z7306,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3521⟩,⟨⟨(R u7 Z335 7),(R (R Z5040 u112 112) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1212 120),Z6779,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u126 Z2382 126),Z7612,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3818⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5316,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u93 Z1484 93),Z6896,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2843,Z4221⟩,⟨⟨Z776,(R Z5498 u114 114),Z776,Z776⟩,⟨(R u65 Z1698 65),(R Z7128 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3318,(R Z4643 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4704 u115 115) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R Z5639 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,Z7187,Z1822,Z1822⟩,Z3378⟩,⟨⟨Z268,(R (R Z4899 u76 76) u124 124),Z268,Z268⟩,⟨Z1076,(R (R Z5868 u115 115) u124 124),Z1076,Z1076⟩,⟨Z2030,(R Z7401 u28 28),Z2030,Z2030⟩,Z3618⟩,⟨⟨Z386,(R Z5215 u112 112),Z386,Z386⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6815,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2451 u112 112),(R Z7738 u28 28),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3882⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5390 u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1579 u29 29),Z6964,(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R u120 (R Z2928 u118 118) 120),Z4298⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4777 u76 76) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z888 u20 20),(R (R (R Z5687 u100 100) u112 112) u114 114),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1914,(R Z7238 u28 28),Z1914,Z1914⟩,Z3433⟩,⟨⟨Z296,Z4944,Z296,Z296⟩,⟨Z1129,(R Z6738 u28 28),Z1129,Z1129⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),(R Z7450 u28 28),(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,Z3661⟩,⟨⟨Z446,(R (R Z5252 u100 100) u114 114),Z446,Z446⟩,⟨Z1341,Z6848,Z1341,Z1341⟩,Z2629,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u7 Z713 7),(R Z5411 u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,(R Z7000 u28 28),Z1606,Z1606⟩,(R u121 (R u107 Z3056 107) 121),(R Z4442 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4807 u76 76) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z945 84),(R Z5739 u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1954,Z7271,Z1954,Z1954⟩,Z3472⟩,⟨⟨(R u71 Z322 71),(R (R Z4996 u100 100) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z6759,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7578 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3756⟩,⟨⟨Z514,(R (R Z5292 u112 112) u114 114),Z514,Z514⟩,⟨Z1379,Z6884,Z1379,Z1379⟩,(R (R Z2769 u118 118) u125 125),(R Z4094 u112 112)⟩,⟨⟨(R u71 Z749 71),Z5460,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1654 u94 94),Z7090,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z3247,(R (R Z4492 u100 100) u114 114)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4847 u76 76) u100 100) u124 124),Z163,Z163⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5833 u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1992 7),(R Z7322 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3547⟩,⟨⟨(R u7 Z339 7),(R Z5046 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1220 84),Z6784,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u126 Z2394 126),(R Z7645 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3830⟩,⟨⟨(R Z625 u29 29),Z5326,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z6907 u28 28),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R u120 Z2853 120),(R Z4229 u114 114)⟩,⟨⟨Z783,(R Z5504 u124 124),Z783,Z783⟩,⟨Z1712,(R Z7134 u28 28),Z1712,Z1712⟩,Z3326,(R (R Z4655 u112 112) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4679 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z807 u76 76) u112 112),Z5604,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨(R (R Z1761 u100 100) u114 114),Z7147,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z3341⟩,⟨⟨Z194,(R Z4858 u76 76),Z194,Z194⟩,⟨(R Z1044 u29 29),(R (R Z5843 u112 112) u115 115),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2007 71),Z7337,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3570⟩,⟨⟨(R u7 Z344 7),Z5195,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1225 84),Z6790,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2411,(R Z7689 u28 28),Z2411,Z2411⟩,Z3859⟩,⟨⟨(R u93 Z637 93),Z5348,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1553,(R Z6922 u28 28),Z1553,Z1553⟩,Z2865,(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4734 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z5648 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z7197,Z1871,Z1871⟩,Z3386⟩,⟨⟨Z285,Z4924,Z285,Z285⟩,⟨(R u54 Z1092 54),Z6716,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2052,Z7416,Z2052,Z2052⟩,Z3635⟩,⟨⟨(R u1 Z398 1),(R Z5235 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R Z6829 u28 28),Z1288,Z1288⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7747 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3899⟩,⟨⟨Z683,(R (R Z5397 u112 112) u114 114),Z683,Z683⟩,⟨Z1586,Z6975,Z1586,Z1586⟩,(R u121 Z2955 121),(R Z4342 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4784 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),(R (R Z5697 u100 100) u114 114),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1923,(R Z7248 u28 28),Z1923,Z1923⟩,Z3445⟩,⟨⟨(R u7 Z309 7),Z4958,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),Z6743,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z7463,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3689⟩,⟨⟨(R Z464 u42 42),Z5260,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1362 u28 28),Z6858,(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R Z2637 u52 52),(R (R Z4026 u76 76) u114 114)⟩,⟨⟨(R u7 Z722 7),(R Z5436 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z7046,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4448 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4830 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5748 u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1965,Z7284,Z1965,Z1965⟩,Z3500⟩,⟨⟨(R u71 Z328 71),Z5011,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1184,Z6767,Z1184,Z1184⟩,⟨Z2336,(R Z7591 u28 28),Z2336,Z2336⟩,Z3763⟩,⟨⟨(R u107 Z538 107),(R (R Z5301 u114 114) u124 124),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1391,Z6889,Z1391,Z1391⟩,(R u62 (R u54 Z2789 54) 62),(R Z4116 u124 124)⟩,⟨⟨Z768,Z5487,Z768,Z768⟩,⟨(R u1 Z1666 1),Z7106,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z3259 u125 125),(R Z4510 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4689 u114 114),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,Z5628,Z811,Z811⟩,⟨(R Z1787 u43 43),Z7158,(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z3355⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4883 u76 76) u112 112) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1054 93),(R (R Z5853 u114 114) u115 115),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2016 71),(R Z7354 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3610⟩,⟨⟨(R u71 Z364 71),(R Z5202 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1235,Z6801,Z1235,Z1235⟩,⟨(R Z2426 u43 43),Z7698,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3863⟩,⟨⟨Z652,(R (R Z5361 u100 100) u124 124),Z652,Z652⟩,⟨Z1562,(R Z6936 u28 28),Z1562,Z1562⟩,(R u120 (R u116 Z2910 116) 120),(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4749 u76 76) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z869,(R (R Z5657 u100 100) u114 114),Z869,Z869⟩,⟨Z1897,Z7216,Z1897,Z1897⟩,Z3415⟩,⟨⟨Z289,(R Z4930 u112 112),Z289,Z289⟩,⟨Z1108,Z6726,Z1108,Z1108⟩,⟨(R u120 Z2059 120),Z7436,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3645⟩,⟨⟨(R u65 Z418 65),(R Z5241 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6839 u28 28),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2521 57),(R Z7754 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R Z3955 u115 115)⟩,⟨⟨(R Z701 u94 94),(R Z5402 u112 112),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u93 Z1591 93),Z6985,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z3018,(R Z4350 u115 115)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4792 u76 76) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,(R Z5726 u114 114),Z917,Z917⟩,⟨Z1931,(R Z7252 u28 28),Z1931,Z1931⟩,Z3451⟩,⟨⟨(R u7 Z315 7),Z4962,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),Z6749,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R Z2241 u105 105) 107),(R Z7491 u28 28),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3694⟩,⟨⟨Z483,(R Z5266 u124 124),Z483,Z483⟩,⟨Z1369,Z6864,Z1369,Z1369⟩,(R Z2745 u61 61),(R Z4046 u76 76)⟩,⟨⟨(R u71 Z736 71),Z5442,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1639,Z7060,Z1639,Z1639⟩,Z3211,Z4467⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4836 u76 76) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5819 u112 112),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1976 u118 118),(R Z7297 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3506⟩,⟨⟨(R u71 Z332 71),Z5035,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1206 u56 56),Z6773,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2346 u105 105) u125 125),Z7598,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3789⟩,⟨⟨Z551,Z5309,Z551,Z551⟩,⟨(R u84 Z1425 84),Z6893,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2836,(R Z4205 u100 100)⟩,⟨⟨Z773,(R (R Z5494 u114 114) u115 115),Z773,Z773⟩,⟨(R u65 Z1689 65),Z7120,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z3294 126),(R Z4547 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4695 u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z825 1),(R Z5634 u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1791 u43 43),Z7176,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z3373⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4890 u76 76) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1064 93),(R (R Z5862 u114 114) u124 124),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2022 71),Z7377,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3614⟩,⟨⟨(R u71 Z368 71),Z5209,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z6811,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u107 Z2440 107),(R Z7734 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3875⟩,⟨⟨Z663,Z5369,Z663,Z663⟩,⟨(R Z1574 u29 29),Z6953,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u120 (R u116 Z2922 116) 120),(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4772 u76 76) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,(R Z5662 u100 100),Z884,Z884⟩,⟨Z1903,Z7222,Z1903,Z1903⟩,Z3427⟩,⟨⟨Z293,Z4936,Z293,Z293⟩,⟨(R (R Z1126 u94 94) u118 118),Z6734,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z7446 u28 28),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,Z3654⟩,⟨⟨(R u65 Z430 65),(R Z5247 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z6843 u28 28),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u54 Z2567 54),Z7798,(R u54 Z2567 54),(R u54 Z2567 54)⟩,(R Z3988 u76 76)⟩,⟨⟨Z705,(R Z5407 u114 114),Z705,Z705⟩,⟨Z1597,(R Z6995 u28 28),Z1597,Z1597⟩,(R u57 Z3029 57),(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4798 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R (R Z5732 u112 112) u114 114),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u54 Z1940 54),Z7260,(R u54 Z1940 54),(R u54 Z1940 54)⟩,Z3458⟩,⟨⟨(R u71 Z319 71),Z4987,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z6756,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7541,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3737⟩,⟨⟨(R Z487 u76 76),Z5288,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1375,Z6875,Z1375,Z1375⟩,Z2764,Z4062⟩,⟨⟨(R u71 Z745 71),(R Z5457 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1649,Z7075,Z1649,Z1649⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4489 u100 100) u114 114)⟩⟩,⟨⟨⟨Z156,(R (R (R Z4842 u76 76) u100 100) u112 112),Z156,Z156⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5826 u114 114) u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1986 7),Z7314,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3524⟩,⟨⟨(R u7 Z336 7),(R Z5041 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z6780,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u126 Z2384 126),Z7613,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3823⟩,⟨⟨Z599,(R Z5320 u112 112),Z599,Z599⟩,⟨(R u93 Z1485 93),Z6898,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2848 u56 56),Z4223⟩,⟨⟨Z777,(R Z5499 u115 115),Z777,Z777⟩,⟨(R u65 Z1701 65),(R Z7129 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3319,(R (R Z4649 u112 112) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4707 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R (R Z5641 u114 114) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1825,Z7189,Z1825,Z1825⟩,Z3380⟩,⟨⟨Z269,(R Z4900 u76 76),Z269,Z269⟩,⟨Z1077,(R Z5871 u124 124),Z1077,Z1077⟩,⟨Z2031,Z7403,Z2031,Z2031⟩,Z3619⟩,⟨⟨Z387,(R Z5216 u114 114),Z387,Z387⟩,⟨(R u121 Z1276 121),Z6817,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2463,(R Z7740 u28 28),Z2463,Z2463⟩,Z3883⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5391 u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u93 Z1580 93),Z6965,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u57 Z2941 57),Z4300⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4778 u76 76) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z891 84),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1919,Z7240,Z1919,Z1919⟩,Z3434⟩,⟨⟨Z298,(R Z4946 u114 114),Z298,Z298⟩,⟨(R u7 Z1132 7),Z6739,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7452 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3663⟩,⟨⟨Z452,(R (R Z5253 u100 100) u115 115),Z452,Z452⟩,⟨Z1353,Z6849,Z1353,Z1353⟩,Z2632,(R (R Z4004 u76 76) u100 100)⟩,⟨⟨(R u7 Z714 7),(R Z5413 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1614,Z7011,Z1614,Z1614⟩,(R u121 Z3057 121),(R Z4443 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4809 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z969 u115 115),(R (R Z5741 u114 114) u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1957,Z7272,Z1957,Z1957⟩,Z3475⟩,⟨⟨(R u71 Z324 71),(R (R Z5000 u100 100) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z6761,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2321 u61 61),Z7581,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3757⟩,⟨⟨(R Z515 u43 43),(R Z5294 u112 112),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1386,Z6885,Z1386,Z1386⟩,(R (R Z2770 u118 118) u125 125),(R Z4098 u114 114)⟩,⟨⟨(R u71 Z751 71),Z5463,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1656 u94 94),(R Z7097 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z3254,(R (R Z4494 u100 100) u115 115)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4848 u76 76) u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5837 u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1993 7),Z7325,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3550⟩,⟨⟨(R u7 Z340 7),(R (R Z5049 u115 115) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z6785,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2401,Z7667,Z2401,Z2401⟩,Z3833⟩,⟨⟨(R u93 Z628 93),Z5341,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6910,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R u120 Z2854 120),(R Z4231 u114 114)⟩,⟨⟨Z787,Z5505,Z787,Z787⟩,⟨Z1724,(R Z7136 u28 28),Z1724,Z1724⟩,Z3328,(R (R Z4666 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4686 u114 114) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z808 u112 112),(R Z5606 u124 124),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1765,Z7151,Z1765,Z1765⟩,Z3351⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4877 u76 76) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R (R (R Z5845 u112 112) u115 115) u124 124),Z1046,Z1046⟩,⟨(R u71 Z2010 71),Z7346,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3572⟩,⟨⟨(R u71 Z361 71),Z5197,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z6792,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2415,(R Z7690 u28 28),Z2415,Z2415⟩,Z3860⟩,⟨⟨(R u93 Z641 93),Z5351,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1558,Z6925,Z1558,Z1558⟩,Z2866,(R Z4247 u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4739 u76 76) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z5649,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,Z7201,Z1879,Z1879⟩,Z3388⟩,⟨⟨Z286,(R Z4925 u100 100),Z286,Z286⟩,⟨(R u54 Z1095 54),Z6719,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R Z2053 u56 56),Z7427,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3641⟩,⟨⟨(R u1 Z401 1),Z5236,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1296,Z6831,Z1296,Z1296⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7749 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3915⟩,⟨⟨Z689,(R (R Z5398 u112 112) u115 115),Z689,Z689⟩,⟨Z1588,Z6976,Z1588,Z1588⟩,(R u121 Z2957 121),(R Z4345 u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4786 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z904 84),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1924,(R Z7249 u28 28),Z1924,Z1924⟩,Z3446⟩,⟨⟨(R u7 Z310 7),(R Z4959 u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1143 7),Z6745,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z7469,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3690⟩,⟨⟨Z472,(R Z5261 u112 112),Z472,Z472⟩,⟨(R Z1364 u28 28),Z6860,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2719,(R (R Z4030 u76 76) u115 115)⟩,⟨⟨(R u7 Z723 7),(R Z5437 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7048,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4451 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4831 u76 76) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1004 84),Z5749,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1971 u118 118),Z7293,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3501⟩,⟨⟨(R u71 Z329 71),(R Z5030 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1196,(R Z6769 u28 28),Z1196,Z1196⟩,⟨(R (R Z2342 u105 105) u125 125),(R Z7592 u28 28),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3764⟩,⟨⟨(R Z540 u76 76),(R Z5302 u114 114),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1392,Z6890,Z1392,Z1392⟩,(R u62 (R u54 Z2790 54) 62),Z4118⟩,⟨⟨Z770,(R (R Z5488 u112 112) u114 114),Z770,Z770⟩,⟨(R u1 Z1672 1),Z7110,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z3260 u125 125),(R Z4531 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4690 u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z5630 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z7164,Z1788,Z1788⟩,Z3357⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4885 u76 76) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1056,(R (R (R Z5855 u114 114) u115 115) u124 124),Z1056,Z1056⟩,⟨(R u71 Z2018 71),(R Z7355 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3611⟩,⟨⟨(R u71 Z365 71),Z5204,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),Z6807,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2427 u43 43),Z7705,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3864⟩,⟨⟨Z653,Z5365,Z653,Z653⟩,⟨Z1563,Z6939,Z1563,Z1563⟩,(R u120 (R u116 Z2911 116) 120),(R Z4285 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4750 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z873,(R (R Z5658 u100 100) u115 115),Z873,Z873⟩,⟨Z1899,(R Z7217 u28 28),Z1899,Z1899⟩,Z3422⟩,⟨⟨Z290,(R Z4931 u114 114),Z290,Z290⟩,⟨Z1114,Z6731,Z1114,Z1114⟩,⟨(R u120 Z2072 120),Z7437,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3647⟩,⟨⟨(R u65 Z421 65),Z5243,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6840 u28 28),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2550 121),Z7769,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z3974 u76 76)⟩,⟨⟨(R Z702 u94 94),(R (R Z5403 u114 114) u115 115),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u93 Z1592 93),(R Z6992 u28 28),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u57 Z3019 57),Z4353⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4793 u76 76) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,Z5728,Z932,Z932⟩,⟨(R u54 Z1934 54),(R Z7254 u28 28),(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3452⟩,⟨⟨(R u7 Z316 7),Z4965,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),Z6751,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2295,Z7494,Z2295,Z2295⟩,Z3696⟩,⟨⟨(R u106 Z484 106),Z5267,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1372,Z6866,Z1372,Z1372⟩,Z2757,(R Z4047 u76 76)⟩,⟨⟨(R u71 Z739 71),(R (R Z5448 u100 100) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1640,Z7061,Z1640,Z1640⟩,Z3231,(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4837 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5821 u112 112) u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1977,Z7300,Z1977,Z1977⟩,Z3517⟩,⟨⟨(R u71 Z333 71),(R (R Z5036 u112 112) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z6774,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z2347 u105 105) u125 125),Z7605,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3803⟩,⟨⟨Z557,(R Z5312 u124 124),Z557,Z557⟩,⟨(R u84 Z1431 84),Z6894,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2838,(R Z4206 u100 100)⟩,⟨⟨Z774,(R Z5495 u114 114),Z774,Z774⟩,⟨(R u65 Z1692 65),Z7121,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 (R u120 Z3305 120) 126),(R Z4627 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4702 u115 115) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R (R Z5636 u112 112) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1814 u100 100) u115 115),Z7181,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,Z3375⟩,⟨⟨Z247,(R (R (R Z4892 u76 76) u114 114) u124 124),Z247,Z247⟩,⟨(R u93 Z1067 93),(R (R Z5864 u115 115) u124 124),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2023 71),Z7378,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3615⟩,⟨⟨(R u71 Z369 71),Z5211,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1270 121),Z6812,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2444 107),(R Z7735 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3880⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5371 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1577 u29 29),Z6958,(R Z1577 u29 29),(R Z1577 u29 29)⟩,(R u120 (R u116 Z2923 116) 120),(R Z4290 u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4773 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z885 u20 20),(R (R Z5681 u100 100) u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1905,Z7226,Z1905,Z1905⟩,Z3428⟩,⟨⟨Z294,Z4937,Z294,Z294⟩,⟨(R (R Z1127 u94 94) u118 118),Z6735,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z7447 u28 28),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,Z3656⟩,⟨⟨(R Z436 u105 105),(R Z5250 u100 100),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z6845 u28 28),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u54 Z2579 54),Z7800,(R u54 Z2579 54),(R u54 Z2579 54)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u7 Z707 7),(R Z5408 u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1598,(R Z6996 u28 28),Z1598,Z1598⟩,(R u57 Z3031 57),Z4426⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4801 u76 76) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z942 u20 20),(R Z5734 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1951,Z7265,Z1951,Z1951⟩,Z3469⟩,⟨⟨(R u71 Z320 71),(R Z4989 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z6757,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7547,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3750⟩,⟨⟨Z496,(R Z5290 u124 124),Z496,Z496⟩,⟨Z1376,Z6877,Z1376,Z1376⟩,(R (R Z2766 u118 118) u125 125),Z4071⟩,⟨⟨(R u71 Z746 71),(R Z5458 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1651,Z7077,Z1651,Z1651⟩,Z3245,(R (R Z4490 u100 100) u114 114)⟩⟩,⟨⟨⟨Z159,(R (R (R Z4843 u76 76) u100 100) u114 114),Z159,Z159⟩,⟨(R u84 Z1013 84),(R Z5827 u114 114),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1987 7),Z7320,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3545⟩,⟨⟨(R u7 Z337 7),(R Z5043 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1217 120),Z6782,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u126 (R u106 Z2391 106) 126),Z7636,(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,Z3824⟩,⟨⟨(R Z620 u29 29),(R Z5321 u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1487 93),Z6900,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2849 u56 56),(R Z4225 u112 112)⟩,⟨⟨Z780,(R (R Z5501 u115 115) u124 124),Z780,Z780⟩,⟨(R u65 Z1704 65),(R Z7130 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z3321,(R (R Z4650 u112 112) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4715 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R Z5642 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,(R Z7192 u28 28),Z1831,Z1831⟩,Z3382⟩,⟨⟨Z270,(R (R Z4903 u76 76) u124 124),Z270,Z270⟩,⟨Z1079,Z6713,Z1079,Z1079⟩,⟨Z2035,Z7404,Z2035,Z2035⟩,Z3620⟩,⟨⟨(R u1 Z389 1),Z5218,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z6819 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7741 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3885⟩,⟨⟨Z679,Z5393,Z679,Z679⟩,⟨(R u93 Z1581 93),Z6971,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u57 Z2946 57),(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4780 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z892 84),(R (R (R Z5693 u100 100) u114 114) u115 115),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1920,Z7241,Z1920,Z1920⟩,Z3437⟩,⟨⟨(R u7 Z304 7),Z4948,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z6740,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z7454,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3665⟩,⟨⟨Z457,(R Z5254 u100 100),Z457,Z457⟩,⟨Z1355,Z6851,Z1355,Z1355⟩,Z2633,(R Z4006 u76 76)⟩,⟨⟨(R u7 Z716 7),Z5414,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7017,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 (R u107 Z3060 107) 121),(R Z4445 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4811 u76 76) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z998 84),(R Z5742 u114 114),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1959,Z7273,Z1959,Z1959⟩,Z3489⟩,⟨⟨(R u71 Z325 71),(R Z5006 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),Z6763,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2323,(R Z7588 u28 28),Z2323,Z2323⟩,Z3759⟩,⟨⟨(R Z518 u43 43),(R (R Z5296 u112 112) u124 124),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1388,Z6886,Z1388,Z1388⟩,(R u62 (R u54 Z2777 54) 62),(R Z4103 u115 115)⟩,⟨⟨Z758,(R Z5482 u114 114),Z758,Z758⟩,⟨(R Z1658 u94 94),Z7099,(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z3255,(R Z4498 u100 100)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4853 u76 76) u114 114),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1017 84),(R (R Z5839 u112 112) u114 114),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1995 7),Z7331,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3563⟩,⟨⟨(R u7 Z341 7),(R Z5052 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1222,Z6786,Z1222,Z1222⟩,⟨Z2403,Z7668,Z2403,Z2403⟩,Z3839⟩,⟨⟨(R u93 Z631 93),Z5344,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6912,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u120 Z2855 120),(R Z4235 u115 115)⟩,⟨⟨Z798,(R (R Z5592 u100 100) u114 114),Z798,Z798⟩,⟨(R Z1734 u42 42),Z7140,(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z3333,(R (R Z4667 u112 112) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27860 ok27860)
