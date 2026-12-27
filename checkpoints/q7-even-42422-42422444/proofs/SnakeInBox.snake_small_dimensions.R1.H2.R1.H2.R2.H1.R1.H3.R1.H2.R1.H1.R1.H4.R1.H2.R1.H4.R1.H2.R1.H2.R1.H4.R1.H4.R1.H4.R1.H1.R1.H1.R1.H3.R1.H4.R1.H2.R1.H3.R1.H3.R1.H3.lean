import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s40531 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195139) (lf 8781505937789120135176) (lf 90117)) (node (lf 2885984291) (lf 6715389545532692463640) (lf 2885984291) (lf 2885984291)) (node (lf 9224227824150620029082) (lf 1116992771199762486) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311441666201) (lf 1130493675550572552) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 1155211) (lf 3309867) (lf 8191048005539336503318) (lf 1155211)) (node (lf 12416508041) (lf 1116976278525345816) (lf 12416508041) (lf 12416508041)) (node (lf 1663171) (lf 119859250413626) (lf 1663171) (lf 1663171)) (node (lf 7181475939) (lf 1103472078725873686) (lf 7181475939) (lf 7181475939))) (node (node (lf 14161191059) (lf 3514795) (lf 999900283486847014) (lf 14161191059)) (node (lf 7449468967) (lf 963864884029325356) (lf 7449468967) (lf 7449468967)) (node (lf 12175328513094792527882) (lf 1026930672914825288) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1630361895557480490) (lf 1130517866820010022) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12416393365) (lf 981883680853491723) (lf 12416393365) (lf 12416393365)) (node (lf 99517816152213) (lf 963869282075836468) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 8486529212276024311894) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 1130522267282505802) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1204363) (lf 3211529) (lf 7969660049559096819724) (lf 1204363)) (node (lf 1351717) (lf 8264952076524132401176) (lf 1351717) (lf 1351717)) (node (lf 35738356244511) (lf 119858981978166) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909840411) (lf 1103500665089097736) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1417357) (lf 3522869) (lf 7969786155846221561878) (lf 1417357)) (node (lf 58827831877675) (lf 9150593950447406153752) (lf 58827831877675) (lf 58827831877675)) (node (lf 15369576645) (lf 136351925076026) (lf 15369576645) (lf 15369576645)) (node (lf 1876069) (lf 1103512760656707606) (lf 1876069) (lf 1876069))) (node (node (lf 10268876947) (lf 3285391) (lf 7969849220534656024624) (lf 10268876947)) (node (lf 62126769446957) (lf 8265123224305089069100) (lf 62126769446957) (lf 62126769446957)) (node (lf 13624713357) (lf 9150593976835685220424) (lf 13624713357) (lf 13624713357)) (node (lf 16175177957) (lf 1130522265135022122) (lf 16175177957) (lf 16175177957))) (node (node (lf 14698111123) (lf 1008908580441292858) (lf 14698111123) (lf 14698111123)) (node (lf 105015777091751) (lf 9150566944242804670516) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973385285) (lf 9150612001129799385178) (lf 5973385285) (lf 5973385285)) (node (lf 2040053) (lf 5682227753418909384712) (lf 2040053) (lf 2040053)))) (node (node (node (lf 4630683653) (lf 3326223) (lf 5682272796012252938260) (lf 4630683653)) (node (lf 12148121765) (lf 8043618169236979400728) (lf 12148121765) (lf 12148121765)) (node (lf 864796144299327646) (lf 131953610063926) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 52232909938767) (lf 1103478675124649996) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1433739) (lf 3522881) (lf 7969759136447480545306) (lf 1433739)) (node (lf 8633913991695816810634) (lf 810742496564248620) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 126458200178888) (lf 12885590080) (lf 126458200178888) (lf 126458200178888)) (node (lf 1958119) (lf 1130525562596212762) (lf 1958119) (lf 1958119))) (node (node (lf 84023517546404981246148614) (lf 3408249) (lf 1071967774337515594) (lf 84023517546404981246148614)) (node (lf 16174686381) (lf 9150638997438796218412) (lf 16174686381) (lf 16174686381)) (node (lf 7449731147) (lf 1026940568519524436) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090799) (lf 1103512762401538096) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 4228112411) (lf 125353654517844) (lf 4228112411) (lf 4228112411)) (node (lf 12416639157) (lf 7896044233139708969014) (lf 12416639157) (lf 12416639157)) (node (lf 14430134423) (lf 126458870415456) (lf 14430134423) (lf 14430134423)) (node (lf 1117028512710705334) (lf 6272568599774962565128) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 1122313) (lf 3293467) (lf 828753600833699860) (lf 1122313)) (node (lf 10847144912192639614982) (lf 9150449835259330035736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953559225) (lf 1026922976333430842) (lf 12953559225) (lf 12953559225)) (node (lf 1008928926440472734) (lf 1103472078591655956) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 14026940557) (lf 3342673) (lf 7969786163542802956324) (lf 14026940557)) (node (lf 97318390243469) (lf 7896044227642150830124) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270217) (lf 8486511185782886891584) (lf 14564270217) (lf 14564270217)) (node (lf 1892553) (lf 1130517866685792292) (lf 1892553) (lf 1892553))) (node (node (lf 48929945346069) (lf 1080947480969019403) (lf 48929945346069) (lf 48929945346069)) (node (lf 12282405043) (lf 8043618184630142189620) (lf 12282405043) (lf 12282405043)) (node (lf 12396716465226540187664) (lf 1053968763756265556) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16175194321) (lf 1130514569895690302) (lf 16175194321) (lf 16175194321))) (node (node (lf 1581215) (lf 15033524320) (lf 1581215) (lf 1581215)) (node (lf 16711622809) (lf 900819986669961270) (lf 16711622809) (lf 16711622809)) (node (lf 66526426882073) (lf 136354743648356) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105589) (lf 7969687068957837836296) (lf 2105589) (lf 2105589))))) (node (node (node (node (lf 286727) (lf 3260675) (lf 8781623031379431981064) (lf 286727)) (node (lf 6644097059) (lf 7895981166252251250712) (lf 6644097059) (lf 6644097059)) (node (lf 12685107381) (lf 8412679167994082541622) (lf 12685107381) (lf 12685107381)) (node (lf 1117015867454570696) (lf 1130496974085505032) (lf 1117015867454570696) (lf 1117015867454570696))) (node (node (lf 1155085) (lf 3457325) (lf 6494001593950499291158) (lf 1155085)) (node (lf 11879620745) (lf 8412679151501408124952) (lf 11879620745) (lf 11879620745)) (node (lf 15235375299) (lf 9150593969139103825978) (lf 15235375299) (lf 15235375299)) (node (lf 6913024067) (lf 1103478675795738646) (lf 6913024067) (lf 6913024067))) (node (node (lf 12013756563) (lf 3457381) (lf 8781532975879558823974) (lf 12013756563)) (node (lf 12819243183) (lf 1035922479140995116) (lf 12819243183) (lf 12819243183)) (node (lf 14698537163) (lf 13422461000) (lf 14698537163) (lf 14698537163)) (node (lf 131407411962059) (lf 1130525563401519142) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14563877001) (lf 837769590141796359) (lf 14563877001) (lf 14563877001)) (node (lf 9002839869819446395028) (lf 1035926877187506228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839151171) (lf 126458199326806) (lf 5839151171) (lf 5839151171)) (node (lf 2007219) (lf 1130522267685158992) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1597587) (lf 3326217) (lf 828753600296828940) (lf 1597587)) (node (lf 29140078338053) (lf 819738700702728216) (lf 29140078338053) (lf 29140078338053)) (node (lf 34638576148511) (lf 8855446061760190873654) (lf 34638576148511) (lf 34638576148511)) (node (lf 120410684874907) (lf 1103512759717183496) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 647185) (lf 3359035) (lf 972878684648833046) (lf 647185)) (node (lf 96218878664867) (lf 8855464059666025971736) (lf 96218878664867) (lf 96218878664867)) (node (lf 13893181635) (lf 8265042170506912530496) (lf 13893181635) (lf 13893181635)) (node (lf 1603336999258325028) (lf 1103473178505953306) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 12147957909) (lf 3408241) (lf 8781623053369664536624) (lf 12147957909)) (node (lf 11216124835161333678124) (lf 9150566939844758159404) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 15906513037) (lf 126457259802696) (lf 15906513037) (lf 15906513037)) (node (lf 15906676909) (lf 138001058758704) (lf 15906676909) (lf 15906676909))) (node (node (lf 8043618172539877081226) (lf 12482723851) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 135802102669463) (lf 8855446060660679245876) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544182333624451366932) (lf 126458467762266) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8121147495) (lf 8781280757807751200776) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 11074084997) (lf 3277077) (lf 828744804740546580) (lf 11074084997)) (node (lf 15369412773) (lf 8633913979596758794264) (lf 15369412773) (lf 15369412773)) (node (lf 1581121) (lf 8043645209526441345082) (lf 1581121) (lf 1581121)) (node (lf 12913148743045081579550) (lf 1103486371706159116) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1695919) (lf 3195205) (lf 855785094605422618) (lf 1695919)) (node (lf 26941055131685) (lf 6863008545114027376684) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 8634040102376557953088) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911075) (lf 1103475378200330276) (lf 16040911075) (lf 16040911075))) (node (node (lf 118207768879251) (lf 3506553) (lf 999917876880851032) (lf 118207768879251)) (node (lf 12953460881) (lf 136350985551916) (lf 12953460881) (lf 12953460881)) (node (lf 14966989007) (lf 14630469716) (lf 14966989007) (lf 14966989007)) (node (lf 1080995317913796814) (lf 134703329247300) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 6375858207) (lf 688139) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184567) (lf 8633913996089433210934) (lf 136902151184567) (lf 136902151184567)) (node (lf 16577650839) (lf 9150666047623862812768) (lf 16577650839) (lf 16577650839)) (node (lf 206716307161176) (lf 7453160220494521352200) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 9740205138888510980100) (lf 3227941) (lf 7969786154746709934100) (lf 9740205138888510980100)) (node (lf 12282290339) (lf 8043681219631762702360) (lf 12282290339) (lf 12282290339)) (node (lf 17248559281) (lf 1116994970223018042) (lf 17248559281) (lf 17248559281)) (node (lf 6510288977) (lf 1103478675661520916) (lf 6510288977) (lf 6510288977))) (node (node (lf 1450129) (lf 3490133) (lf 1071957877390688292) (lf 1450129)) (node (lf 8707709976289488486540) (lf 8855274919476792344620) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455598217) (lf 123158187999296) (lf 114912455598217) (lf 114912455598217)) (node (lf 2040037) (lf 1130534359360454692) (lf 2040037) (lf 2040037))) (node (node (lf 10330573011789929414664) (lf 837764092583575559) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12550856883) (lf 102266661453876) (lf 12550856883) (lf 12550856883)) (node (lf 15101206735) (lf 1080992560946430036) (lf 15101206735) (lf 15101206735)) (node (lf 16175177937) (lf 1130525565012131902) (lf 16175177937) (lf 16175177937))) (node (node (lf 15101075615) (lf 1053968763756265479) (lf 15101075615) (lf 15101075615)) (node (lf 1414164371814629418) (lf 8486403093894271664182) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426865737) (lf 131957099724906) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007229) (lf 828753600028393480) (lf 2007229) (lf 2007229))))) (node (node (node (node (lf 286739) (lf 3326211) (lf 6124985642184786214924) (lf 286739)) (node (lf 12013838499) (lf 8633850929201975492632) (lf 12013838499) (lf 12013838499)) (node (lf 12953559213) (lf 9150548930943806783542) (lf 12953559213) (lf 12953559213)) (node (lf 9150593986187843141784) (lf 138001058430984) (lf 9150593986187843141784) (lf 9150593986187843141784))) (node (node (lf 1206988890464952330) (lf 3244337) (lf 8781397859094644441110) (lf 1206988890464952330)) (node (lf 1351817) (lf 9150548914451132366872) (lf 1351817) (lf 1351817)) (node (lf 55531042021443) (lf 8855464078357723643962) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789635) (lf 1130507970141470742) (lf 15369789635) (lf 15369789635))) (node (node (lf 29138736029715) (lf 3424615) (lf 972878685991010346) (lf 29138736029715)) (node (lf 16040452267) (lf 11543412780) (lf 16040452267) (lf 16040452267)) (node (lf 15772377291) (lf 117661166649416) (lf 15772377291) (lf 15772377291)) (node (lf 9224444023324234498218) (lf 1130500274902138922) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 50031738740763) (lf 1008906381418037302) (lf 50031738740763) (lf 50031738740763)) (node (lf 30239992635415) (lf 12080283700) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134467) (lf 136353804124246) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 1103503968992739416) (lf 2023603) (lf 2023603)))) (node (node (node (lf 872488965) (lf 3260685) (lf 855785093665898508) (lf 872488965)) (node (lf 10773132750418740527108) (lf 8412535036313332006936) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115691405487) (lf 8634103147273783115830) (lf 106115691405487) (lf 106115691405487)) (node (lf 1126020317460381850) (lf 1103464381473275916) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 647199) (lf 3211583) (lf 8781623039076013375510) (lf 647199)) (node (lf 129204227498147) (lf 126454038577176) (lf 129204227498147) (lf 129204227498147)) (node (lf 15503843529) (lf 963875879145603136) (lf 15503843529) (lf 15503843529)) (node (lf 15369543845) (lf 1130500273828397082) (lf 15369543845) (lf 15369543845))) (node (node (lf 1237015) (lf 3539313) (lf 999903583229689918) (lf 1237015)) (node (lf 11879702701) (lf 8855446056262632734764) (lf 11879702701) (lf 11879702701)) (node (lf 129756332376204) (lf 981902372551442516) (lf 129756332376204) (lf 129756332376204)) (node (lf 62129856929871) (lf 1130511270421233712) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403094669) (lf 1116998270033264704) (lf 10403094669) (lf 10403094669)) (node (lf 135802505322647) (lf 8855464075059188760628) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215151126) (lf 9150666044325327929434) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 6493920521460625080328) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 13221601413) (lf 3227927) (lf 6125012668180596998164) (lf 13221601413)) (node (lf 125905692565637) (lf 864774696976515096) (lf 125905692565637) (lf 125905692565637)) (node (lf 175926223028272) (lf 8633941019886220738618) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025162959) (lf 1103496267310956556) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 3288473613) (lf 3162443) (lf 999900282681540634) (lf 3288473613)) (node (lf 1351106279510458404) (lf 8043600165833586163756) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027399365) (lf 8265123235300205346880) (lf 14027399365) (lf 14027399365)) (node (lf 16577781927) (lf 134702523777060) (lf 16577781927) (lf 16577781927))) (node (node (lf 118209782210711) (lf 3416479) (lf 7969930293024530235454) (lf 118209782210711)) (node (lf 8855301943827497320592) (lf 8264961099116549947444) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16040714443) (lf 1080987063388209236) (lf 16040714443) (lf 16040714443)) (node (lf 1080995317645164718) (lf 138002669437008) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1826975) (lf 1026940568519524363) (lf 1826975) (lf 1826975)) (node (lf 12953526453) (lf 864791189650931766) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603593) (lf 8855473108646722584676) (lf 48934106603593) (lf 48934106603593)) (node (lf 16711884985) (lf 6051225685288554807304) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 10268844169) (lf 3227943) (lf 7969903248337021779988) (lf 10268844169)) (node (lf 1035927981531652258) (lf 109961363914776) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5570601027) (lf 8634040099078023069754) (lf 5570601027) (lf 5570601027)) (node (lf 15101321425) (lf 1130507970007253012) (lf 15101321425) (lf 15101321425))) (node (node (lf 1543675923) (lf 3277145) (lf 8781532974780047196196) (lf 1543675923)) (node (lf 3288719403) (lf 8265006130714777223212) (lf 3288719403) (lf 3288719403)) (node (lf 14564335817) (lf 125357211287616) (lf 14564335817) (lf 14564335817)) (node (lf 2040009) (lf 1130500274633703462) (lf 2040009) (lf 2040009))) (node (node (lf 84122774184073) (lf 1035922481624170540) (lf 84122774184073) (lf 84122774184073)) (node (lf 12550824083) (lf 8265006135112823734324) (lf 12550824083) (lf 12550824083)) (node (lf 16174948553) (lf 16107044948) (lf 16174948553) (lf 16174948553)) (node (lf 141303419117745) (lf 1103496271069052996) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1581201) (lf 1117021359777448042) (lf 1581201) (lf 1581201)) (node (lf 105016045559987) (lf 109963377180726) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332287234073) (lf 1130480481410842632) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249018081) (lf 7969786148149640167432) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 7010429357724455305228) (lf 1138821)) (node (lf 15235080355) (lf 6715425574329711493144) (lf 15235080355) (lf 15235080355)) (node (lf 1548461) (lf 8486484158687564480566) (lf 1548461) (lf 1548461)) (node (lf 6376087579) (lf 1103492968507588616) (lf 6376087579) (lf 6376087579))) (node (node (lf 11611021453) (lf 3391797) (lf 8191120063133374562326) (lf 11611021453)) (node (lf 1515657) (lf 8634058094784834912280) (lf 1515657) (lf 1515657)) (node (lf 11953940559313576148996) (lf 8855491099955487916090) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504007331) (lf 1130517865746268182) (lf 15504007331) (lf 15504007331))) (node (node (lf 10182836929063844724740) (lf 3441003) (lf 855785096081817648) (lf 10182836929063844724740)) (node (lf 8781505959783715651750) (lf 8634040091381441675308) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027415749) (lf 119860189937736) (lf 14027415749) (lf 14027415749)) (node (lf 16175177963) (lf 1130511270018580522) (lf 16175177963) (lf 16175177963))) (node (node (lf 85232590957989897410068490) (lf 12214255627) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11437512784544503578646) (lf 117659824472116) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 981902380672499858) (lf 9150593986731289870426) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1859795) (lf 1103512765488545886) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1409392645) (lf 3211535) (lf 1071957875780075532) (lf 1409392645)) (node (lf 15369281699) (lf 100065759117336) (lf 15369281699) (lf 15369281699)) (node (lf 105015911309487) (lf 126456051843126) (lf 105015911309487) (lf 105015911309487)) (node (lf 794709) (lf 1130493675819008012) (lf 794709) (lf 794709))) (node (node (lf 1302673) (lf 3375425) (lf 7453232287984164061210) (lf 1302673)) (node (lf 129205167055019) (lf 131951596797976) (lf 129205167055019) (lf 129205167055019)) (node (lf 15503909071) (lf 1035933474257272896) (lf 15503909071) (lf 15503909071)) (node (lf 1612353545167495266) (lf 1130511268944838682) (lf 1612353545167495266) (lf 1612353545167495266))) (node (node (lf 47832447000599) (lf 3473779) (lf 972885284000301124) (lf 47832447000599)) (node (lf 16174686383) (lf 8855464070661142249516) (lf 16174686383) (lf 16174686383)) (node (lf 5436465227) (lf 1053959967663112276) (lf 5436465227) (lf 5436465227)) (node (lf 13503521126143666798638) (lf 1103500667773452336) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1548429) (lf 117657073008724) (lf 1548429) (lf 1548429)) (node (lf 9076626847213796245654) (lf 9150666023434607001652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881943) (lf 8855464099248444571744) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130743) (lf 8781316786604770230280) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 7231862348606289805445) (lf 3162395) (lf 7453178241490100633620) (lf 7231862348606289805445)) (node (lf 56628540137507) (lf 8412580072309605793816) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115691389105) (lf 109963645616186) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926708973774) (lf 1103512759985618956) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 5436219409) (lf 3293515) (lf 8781559990880253329434) (lf 5436219409)) (node (lf 97318390292621) (lf 8633895976193365557292) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564335817) (lf 8855419045659984740416) (lf 14564335817) (lf 14564335817)) (node (lf 16712081639) (lf 1103489671851704356) (lf 16712081639) (lf 16712081639))) (node (node (lf 963870386419859607) (lf 864774695634010123) (lf 8781650096957661364312) (lf 963870386419859607)) (node (lf 3557187603) (lf 100067638165556) (lf 3557187603) (lf 3557187603)) (node (lf 1712209) (lf 1053967664244621396) (lf 1712209) (lf 1712209)) (node (lf 202317723713616) (lf 138003608961118) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 12819095703) (lf 14630469639) (lf 12819095703) (lf 12819095703)) (node (lf 136901614280857) (lf 8486367065097252634678) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526963769431) (lf 9150639028225121796196) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056379) (lf 828747002958528520) (lf 2056379) (lf 2056379)))) (node (node (node (lf 106507) (lf 3162411) (lf 6493947550754970746902) (lf 106507)) (node (lf 1368229) (lf 1026904284635758616) (lf 1368229) (lf 1368229)) (node (lf 1614019) (lf 8412697184591615311930) (lf 1614019) (lf 1614019)) (node (lf 17248821457) (lf 1130525562193559572) (lf 17248821457) (lf 17248821457))) (node (node (lf 5570224147) (lf 3277151) (lf 882806693175001126) (lf 5570224147)) (node (lf 3154468903) (lf 7896107278036934131756) (lf 3154468903) (lf 3154468903)) (node (lf 1663051) (lf 131954281152576) (lf 1663051) (lf 1663051)) (node (lf 61030076604459) (lf 1103489671985922086) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14563877015) (lf 1116987274916986924) (lf 14563877015) (lf 14563877015)) (node (lf 169328347856916) (lf 8043681235024925491252) (lf 169328347856916) (lf 169328347856916)) (node (lf 16174948497) (lf 119861129461846) (lf 16174948497) (lf 16174948497)) (node (lf 811091) (lf 1103512763743715396) (lf 811091) (lf 811091))) (node (node (lf 15101075601) (lf 16107044875) (lf 15101075601) (lf 15101075601)) (node (lf 105015911276699) (lf 1026920777310175286) (lf 105015911276699) (lf 105015911276699)) (node (lf 103972048106303450790821912) (lf 1130485978969063432) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 17248821441) (lf 972878683709308936) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 8781532959386884407304) (lf 155653)) (node (lf 3422855203) (lf 6862963498122637312024) (lf 3422855203) (lf 3422855203)) (node (lf 9224227824150619963546) (lf 12214501430) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136903762043033) (lf 1103473177297993736) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 1269899) (lf 3375405) (lf 8781343815899115896854) (lf 1269899)) (node (lf 1515687) (lf 10201235480) (lf 1515687) (lf 1515687)) (node (lf 1728707) (lf 8412724206189379584058) (lf 1728707) (lf 1728707)) (node (lf 6778806339) (lf 1130493676490096662) (lf 6778806339) (lf 6778806339))) (node (node (lf 10403111059) (lf 3375461) (lf 1071957877524906022) (lf 10403111059)) (node (lf 7449600047) (lf 981879282807242796) (lf 7449600047) (lf 7449600047)) (node (lf 12175328519692063694858) (lf 1053952271081701448) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131407546245347) (lf 1103500667102363686) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 14563877013) (lf 1026919677798285323) (lf 14563877013) (lf 14563877013)) (node (lf 101716973625493) (lf 981883680853753908) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 8634103164865969160278) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 1130525565817438282) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1335435) (lf 3227913) (lf 8191020978444014092300) (lf 1335435)) (node (lf 29140078338083) (lf 8486313005409049673752) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738356211759) (lf 8412724203990356328502) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066955) (lf 1130522262853320712) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 139275) (lf 3359031) (lf 855785094336987158) (lf 139275)) (node (lf 90067113590792198824411146) (lf 123155503644696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490495621) (lf 900825484228100160) (lf 13490495621) (lf 13490495621)) (node (lf 55531981545509) (lf 1130534358420930582) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 99516071190675) (lf 3309935) (lf 8781505959779352690736) (lf 99516071190675)) (node (lf 62125695672337) (lf 8412697176895033917484) (lf 62125695672337) (lf 62125695672337)) (node (lf 15906463885) (lf 123158724870216) (lf 15906463885) (lf 15906463885)) (node (lf 1974509) (lf 1130525563669954602) (lf 1974509) (lf 1974509))) (node (node (lf 14698373275) (lf 1026922976333217803) (lf 14698373275) (lf 14698373275)) (node (lf 105015777091735) (lf 119858847760436) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385237) (lf 125358956118106) (lf 5973385237) (lf 5973385237)) (node (lf 2007269) (lf 6272523563778688778248) (lf 2007269) (lf 2007269)))) (node (node (node (lf 4630814725) (lf 3178773) (lf 6051207677487115059220) (lf 4630814725)) (node (lf 11611185285) (lf 8264979098121896673304) (lf 11611185285) (lf 11611185285)) (node (lf 864796144299262110) (lf 136351656640566) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 105784551419033653416149022) (lf 1130500272888872972) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1695883) (lf 3547567) (lf 7231916395095520575514) (lf 1695883)) (node (lf 8633913990596238000266) (lf 7896017206044386557996) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 126458200178882) (lf 8265105220901695832128) (lf 126458200178882) (lf 126458200178882)) (node (lf 16040911015) (lf 1130534358689366042) (lf 16040911015) (lf 16040911015))) (node (node (lf 84023517546408279848181766) (lf 3424633) (lf 972891881070067792) (lf 84023517546408279848181766)) (node (lf 106114751766673) (lf 128654404042796) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449862223) (lf 1053962166686400596) (lf 7449862223) (lf 7449862223)) (node (lf 132507192058031) (lf 1130534360165761072) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6375596059) (lf 128652189450324) (lf 6375596059) (lf 6375596059)) (node (lf 101717107974297) (lf 8043618185729653817398) (lf 101717107974297) (lf 101717107974297)) (node (lf 16577716439) (lf 8855491120846208843872) (lf 16577716439) (lf 16577716439)) (node (lf 2039929) (lf 6493929528659879837704) (lf 2039929) (lf 2039929)))) (node (node (node (lf 40133852274697) (lf 3326235) (lf 7969741118750436147220) (lf 40133852274697)) (node (lf 10847144912193109417990) (lf 105563317338136) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12953559217) (lf 1035930175722389562) (lf 12953559217) (lf 12953559217)) (node (lf 1004422578034032798) (lf 1103473178103300116) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1187977) (lf 3195219) (lf 855785095276511268) (lf 1187977)) (node (lf 6936768500368374268044) (lf 8043618180232095678508) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1646729) (lf 8634085138372831739968) (lf 1646729) (lf 1646729)) (node (lf 16712081637) (lf 1103500666968145956) (lf 16712081637) (lf 16712081637))) (node (node (lf 48929945346057) (lf 10200743947) (lf 48929945346057) (lf 48929945346057)) (node (lf 12550840499) (lf 8264979113515059462196) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461298454544) (lf 1080990361923141716) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194289) (lf 1130517868430622782) (lf 16175194289) (lf 16175194289))) (node (node (lf 1843359) (lf 1080989262411497483) (lf 1843359) (lf 1843359)) (node (lf 9150449853405433594008) (lf 7896107283534492270646) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 53332287332425) (lf 128658296356966) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105581) (lf 8781343808202534502408) (lf 2105581) (lf 2105581))))) (node (node (node (node (lf 548871) (lf 3285391) (lf 5534689831825006821388) (lf 548871)) (node (lf 3422904355) (lf 8264916047727113371672) (lf 3422904355) (lf 3422904355)) (node (lf 12685107373) (lf 8486466144289054965814) (lf 12685107373) (lf 12685107373)) (node (lf 1008925627905540248) (lf 1103478674856214536) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 9887652990688889487364) (lf 3522861) (lf 828753600967917590) (lf 9887652990688889487364)) (node (lf 1450149) (lf 8486466127796380549144) (lf 1450149) (lf 1450149)) (node (lf 1613893) (lf 123157785346106) (lf 1613893) (lf 1613893)) (node (lf 7181459523) (lf 1130500273559961622) (lf 7181459523) (lf 7181459523))) (node (node (lf 14161240211) (lf 3506533) (lf 8781559997477323096102) (lf 14161240211)) (node (lf 16040468655) (lf 1053936877918912556) (lf 16040468655) (lf 16040468655)) (node (lf 15772278987) (lf 8265105225299742343240) (lf 15772278987) (lf 15772278987)) (node (lf 131407411962027) (lf 1103512761730449446) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14564139161) (lf 100061195714567) (lf 14564139161) (lf 14564139161)) (node (lf 9002857884217955877012) (lf 1053941275965423668) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839151123) (lf 128657222615126) (lf 5839151123) (lf 5839151123)) (node (lf 2056439) (lf 1130525566220091472) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597603) (lf 3178765) (lf 828755799320117260) (lf 1597603)) (node (lf 55528894341157) (lf 7896026202248525037592) (lf 55528894341157) (lf 55528894341157)) (node (lf 96111964126363120197550110) (lf 9150593966940080570422) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1126021967331868874) (lf 1130534357481406472) (lf 1126021967331868874) (lf 1126021967331868874))) (node (node (lf 253963) (lf 3391803) (lf 999900282413105174) (lf 253963)) (node (lf 102816082665643) (lf 125354526933016) (lf 102816082665643) (lf 102816082665643)) (node (lf 14430052547) (lf 8855337980866691924032) (lf 14430052547) (lf 14430052547)) (node (lf 195719848296484) (lf 1130494776270176282) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 99516071190661) (lf 3441009) (lf 909831590682116158) (lf 99516071190661)) (node (lf 11216124826914795126800) (lf 119858310889516) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15906414733) (lf 128656283091016) (lf 15906414733) (lf 15906414733)) (node (lf 1941677) (lf 1103486374122078256) (lf 1941677) (lf 1941677))) (node (node (lf 1269909) (lf 105562445086784) (lf 1269909) (lf 1269909)) (node (lf 105015642841255) (lf 9150593965840568942644) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 8855491117547673960538) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 5534689829625983565832) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 13221568645) (lf 3326229) (lf 7453160227091591118868) (lf 13221568645)) (node (lf 15369281669) (lf 8855274908481676066840) (lf 15369281669) (lf 15369281669)) (node (lf 175926223028272) (lf 8265006138411358617658) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195735) (lf 1130507969470382092) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 927837191354318986) (lf 3260741) (lf 882806692369694746) (lf 927837191354318986)) (node (lf 26941055131661) (lf 7379517379178834346028) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166948361) (lf 8855401031261475225664) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007335) (lf 1130496975964553252) (lf 15504007335) (lf 15504007335))) (node (node (lf 118208171548823) (lf 3539321) (lf 1071975470918910040) (lf 118208171548823)) (node (lf 16174817457) (lf 819754093865517108) (lf 16174817457) (lf 16174817457)) (node (lf 16040730831) (lf 1026943867054456916) (lf 16040730831) (lf 16040730831)) (node (lf 1080995317913796782) (lf 134703731900490) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1302683) (lf 1008923973604081750) (lf 1302683) (lf 1302683)) (node (lf 12416639129) (lf 8855274924974350483510) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571222) (lf 131956428636256) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 25233924184) (lf 7674521149379438624776) (lf 25233924184) (lf 25233924184)))) (node (node (node (lf 9740205143286557491204) (lf 3309861) (lf 855785094202769428) (lf 9740205143286557491204)) (node (lf 12282355879) (lf 8265042148516679974936) (lf 12282355879) (lf 12282355879)) (node (lf 9445602264933595545776) (lf 12482936890) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025179345) (lf 1130500273425743892) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1712273) (lf 3539285) (lf 7969849213937586257956) (lf 1712273)) (node (lf 8707709974640019669132) (lf 9150422824656682041388) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564270277) (lf 8486529200181396406336) (lf 14564270277) (lf 14564270277)) (node (lf 1876169) (lf 1103475378334548006) (lf 1876169) (lf 1876169))) (node (node (lf 1261056275853262856) (lf 837764092583575563) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12282388643) (lf 864790090139303988) (lf 12282388643) (lf 12282388643)) (node (lf 16174948559) (lf 1117021358502264916) (lf 16174948559) (lf 16174948559)) (node (lf 132507057660081) (lf 1103512763341062206) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1253521) (lf 15435874315) (lf 1253521) (lf 1253521)) (node (lf 1414164371814629402) (lf 8633977046484216512566) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 48933972287513) (lf 136355146301546) (lf 48933972287513) (lf 48933972287513)) (node (lf 1941693) (lf 8781397851398063046664) (lf 1941693) (lf 1941693))))) (node (node (node (node (lf 548883) (lf 3350935) (lf 6272559594774731063308) (lf 548883)) (node (lf 15235063971) (lf 8855211858086892765208) (lf 15235063971) (lf 15235063971)) (node (lf 1581245) (lf 117659958689846) (lf 1581245) (lf 1581245)) (node (lf 1117015867454455960) (lf 1103486371437723656) (lf 1117015867454455960) (lf 1117015867454455960))) (node (node (lf 9731940485) (lf 3260721) (lf 6494019608349008805910) (lf 9731940485)) (node (lf 12416589961) (lf 117657945423896) (lf 12416589961) (lf 12416589961)) (node (lf 55531042054213) (lf 9150611983537613340730) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789603) (lf 1103489670912180246) (lf 15369789603) (lf 15369789603))) (node (node (lf 46732801122323) (lf 3457383) (lf 1071957877793341482) (lf 46732801122323)) (node (lf 12819226791) (lf 8043744281021662281772) (lf 12819226791) (lf 12819226791)) (node (lf 129207314800843) (lf 8412697192288196706376) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 134702523826218) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10404224882845061103626) (lf 1080963973643681799) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 34638307581975) (lf 8265105214304626065460) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 8412724223781565628506) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 1130525566756962392) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1409359877) (lf 3293453) (lf 909828289194442764) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 8633895965198249279512) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691405471) (lf 8855464076158700388406) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956382669815962) (lf 1130485979237498892) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 647215) (lf 3244351) (lf 6494001596149522546714) (lf 647215)) (node (lf 129205167038635) (lf 8855491081263790243864) (lf 129205167038635) (lf 129205167038635)) (node (lf 15503909065) (lf 981890277923520576) (lf 15503909065) (lf 15503909065)) (node (lf 9003074083391570215076) (lf 134702523695130) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 47830433718291) (lf 3359091) (lf 1071961177267748926) (lf 47830433718291)) (node (lf 106114751783085) (lf 9150593961442522431532) (lf 106114751783085) (lf 106114751783085)) (node (lf 129755929673868) (lf 1008923970718318676) (lf 129755929673868) (lf 129755929673868)) (node (lf 61030076833871) (lf 1130514568956166192) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12684845197) (lf 12885426187) (lf 12684845197) (lf 12684845197)) (node (lf 7010591510958326464662) (lf 125356405981236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104419557713788950) (lf 131956025983066) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986667575) (lf 828743704423596040) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 11074183301) (lf 3277079) (lf 6272586620770541846548) (lf 11074183301)) (node (lf 125906229436549) (lf 7896071238244798824472) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223028272) (lf 8855301948771138011194) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025162911) (lf 1130517865075179532) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 5435957261) (lf 3195211) (lf 8191210137324945391642) (lf 5435957261)) (node (lf 1351106279510458380) (lf 8264961094718503436332) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14564270277) (lf 8412697187890150195264) (lf 14564270277) (lf 14564270277)) (node (lf 16175128805) (lf 138001058660388) (lf 16175128805) (lf 16175128805))) (node (node (lf 819742003801809042) (lf 3383707) (lf 8191327250706466537534) (lf 819742003801809042)) (node (lf 1466419) (lf 8412535051706494795828) (lf 1466419) (lf 1466419)) (node (lf 1827023) (lf 1117015860944044116) (lf 1827023) (lf 1827023)) (node (lf 1076488969238724782) (lf 134704671424600) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10671579287) (lf 1053962166686400519) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184565) (lf 7896071254737473241142) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426882133) (lf 9150621013826612281444) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812229816) (lf 6125012661583527231496) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 13490135177) (lf 3260711) (lf 8781623037976501747732) (lf 13490135177)) (node (lf 11879637157) (lf 963853888913047576) (lf 11879637157) (lf 11879637157)) (node (lf 5570650179) (lf 8855401027962940342330) (lf 5570650179) (lf 5570650179)) (node (lf 17248821471) (lf 1130514567077117972) (lf 17248821471) (lf 17248821471))) (node (node (lf 1812111379) (lf 3342681) (lf 828755801064947750) (lf 1812111379)) (node (lf 3288719399) (lf 8633941012189639344172) (lf 3288719399) (lf 3288719399)) (node (lf 119311039013001) (lf 8634112159970596012096) (lf 119311039013001) (lf 119311039013001)) (node (lf 1117024664420122824) (lf 134702523793446) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 101715094462613) (lf 1053936877918584843) (lf 101715094462613) (lf 101715094462613)) (node (lf 1482805) (lf 8855301945472603127860) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 16643981396) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464107209818288) (lf 1103500669115629636) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1843345) (lf 15704342539) (lf 1843345) (lf 1843345)) (node (lf 105016045559979) (lf 963870381587464246) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526963769369) (lf 1103463281693196296) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249018049) (lf 855785093397463048) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 7231790286609372577804) (lf 1204357)) (node (lf 12013887651) (lf 7379508360984463310872) (lf 12013887651) (lf 12013887651)) (node (lf 1564735) (lf 8634058111277509328950) (lf 1564735) (lf 1564735)) (node (lf 6107586635) (lf 1130514566271811592) (lf 6107586635) (lf 6107586635))) (node (node (lf 11610988677) (lf 3424565) (lf 8781415873493153955862) (lf 11610988677)) (node (lf 828759099600830600) (lf 9150566928849641881624) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 11953940565910645915652) (lf 9150639005135377612858) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772442819) (lf 1103500666028621846) (lf 15772442819) (lf 15772442819))) (node (node (lf 10182981044251920580612) (lf 3457387) (lf 936849889374634032) (lf 10182981044251920580612)) (node (lf 1450033) (lf 8855401020266358947884) (lf 1450033) (lf 1450033)) (node (lf 15906513099) (lf 8412724213885960978504) (lf 15906513099) (lf 15906513099)) (node (lf 15906726117) (lf 1130514568553513002) (lf 15906726117) (lf 15906726117))) (node (node (lf 12550660251) (lf 102260219002891) (lf 12550660251) (lf 12550660251)) (node (lf 11437512780695877238806) (lf 8265123228703135580212) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48933972369429) (lf 123159932829786) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859763) (lf 1130534363252768862) (lf 1859763) (lf 1859763)))) (node (node (node (lf 2483134469) (lf 3244303) (lf 7969849200743446724620) (lf 2483134469)) (node (lf 99517413499043) (lf 7379535382582227583000) (lf 99517413499043) (lf 99517413499043)) (node (lf 105015911309471) (lf 8855491097756464660534) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826911) (lf 1103473177566429196) (lf 1826911) (lf 1826911))) (node (node (lf 1433745) (lf 3408193) (lf 7969741122048971030554) (lf 1433745)) (node (lf 129205167022243) (lf 136349643374616) (lf 129205167022243) (lf 129205167022243)) (node (lf 117661570236610) (lf 1053947873035190336) (lf 117661570236610) (lf 117661570236610)) (node (lf 13208400242012121219110) (lf 1130514567479771162) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 30238650327059) (lf 3539315) (lf 999906881764573252) (lf 30238650327059)) (node (lf 132504104607919) (lf 9150611975841031946284) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376005711) (lf 1080981565829988436) (lf 6376005711) (lf 6376005711)) (node (lf 13503521126143398363182) (lf 1130522265537675312) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 103364428988556) (lf 119856096297044) (lf 103364428988556) (lf 103364428988556)) (node (lf 9076653869361651826838) (lf 131953475846196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577667287) (lf 9150612004428334268512) (lf 16577667287) (lf 16577667287)) (node (lf 16577781975) (lf 5682272789415183171592) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 73735) (lf 3195163) (lf 7969687075554907602964) (lf 73735)) (node (lf 56628540203047) (lf 8486367048604578218008) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575609) (lf 963872580610719802) (lf 12953575609) (lf 12953575609)) (node (lf 8265145767599913156766) (lf 1130534357749841932) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 9731940489) (lf 3342667) (lf 828753601907441700) (lf 9731940489)) (node (lf 130304007577771) (lf 8855256905078282829868) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712329) (lf 9150566950839874437184) (lf 1712329) (lf 1712329)) (node (lf 1974503) (lf 1103492970386636836) (lf 1974503) (lf 1974503))) (node (node (lf 963870386419851410) (lf 981868290979348504) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3959873587) (lf 7084387492795500675124) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434569) (lf 1080989262411497556) (lf 62127843434569) (lf 62127843434569)) (node (lf 202317723713584) (lf 134706147819630) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14966579351) (lf 14630469643) (lf 14966579351) (lf 14966579351)) (node (lf 12953526425) (lf 8633941017687197483062) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348761) (lf 128658162139236) (lf 53332287348761) (lf 53332287348761)) (node (lf 2105595) (lf 7231817306008113594376) (lf 2105595) (lf 2105595)))) (node (node (node (lf 221195) (lf 3195179) (lf 7010456384819777716246) (lf 221195)) (node (lf 12416589991) (lf 1035911484024717336) (lf 12416589991) (lf 12416589991)) (node (lf 13624713411) (lf 8634058113476532584506) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564909264) (lf 1103512760522489876) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 10134659219) (lf 3293535) (lf 909828290939273254) (lf 10134659219)) (node (lf 4228243499) (lf 8043681230626878980140) (lf 4228243499) (lf 4228243499)) (node (lf 58829979639883) (lf 136352327729216) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098570) (lf 1103492970520854566) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 119307280507017) (lf 11543085063) (lf 119307280507017) (lf 119307280507017)) (node (lf 1387137825643986964) (lf 8265042163909842763828) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 132506252353737) (lf 8855446079352376918102) (lf 132506252353737) (lf 132506252353737)) (node (lf 811059) (lf 1130534361507938372) (lf 811059) (lf 811059))) (node (node (lf 1008911880251703440) (lf 16643981323) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 105015911211163) (lf 1035927976699134006) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709622509769) (lf 1103466580228128776) (lf 123709622509769) (lf 123709622509769)) (node (lf 1157561459784024256) (lf 999900281473581064) (lf 1157561459784024256) (lf 1157561459784024256)))))) (node (node (node (node (node (lf 286725) (lf 3227907) (lf 7969903241739952013320) (lf 286725)) (node (lf 2886000675) (lf 7379472332187444281368) (lf 2886000675) (lf 2886000675)) (node (lf 9224218816401005428890) (lf 8043744286519220420662) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136904298930377) (lf 1130494775062216712) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 1400971) (lf 3391789) (lf 6125057705276382412822) (lf 1400971)) (node (lf 1368201) (lf 8043744270026546003992) (lf 1368201) (lf 1368201)) (node (lf 1859779) (lf 8634085135074296856634) (lf 1859779) (lf 1859779)) (node (lf 6778806307) (lf 1130494776001740822) (lf 6778806307) (lf 6778806307))) (node (node (lf 12013723795) (lf 3391845) (lf 7969849215037097885734) (lf 12013723795)) (node (lf 11879702699) (lf 1008900880974118956) (lf 11879702699) (lf 11879702699)) (node (lf 99740291233317385788735498) (lf 1080973869248577608) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407546245291) (lf 1130522264866586662) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 119307280490633) (lf 12080021515) (lf 119307280490633) (lf 119307280490633)) (node (lf 9002857885867424759972) (lf 1008905279020630068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704933443) (lf 8855464093750886432854) (lf 5704933443) (lf 5704933443)) (node (lf 2007267) (lf 1130534361910591562) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1597579) (lf 3260681) (lf 8781316788803793485836) (lf 1597579)) (node (lf 55528357404707) (lf 8855247886883911794712) (lf 55528357404707) (lf 55528357404707)) (node (lf 35738356211743) (lf 8486511180285328752694) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245066907) (lf 1103503963624030216) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 253969) (lf 3408183) (lf 909828289865531414) (lf 253969)) (node (lf 90068884478223274941366282) (lf 8486529178191163850776) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15369543813) (lf 7896107289032050409536) (lf 15369543813) (lf 15369543813)) (node (lf 195719848542276) (lf 1103472078994309146) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 12147925139) (lf 3342703) (lf 7969876242132420296752) (lf 12147925139)) (node (lf 62126769446929) (lf 8634058105779951190060) (lf 62126769446929) (lf 62126769446929)) (node (lf 15906513093) (lf 9150611991234194735176) (lf 15906513093) (lf 15906513093)) (node (lf 16175177901) (lf 1130534359763107882) (lf 16175177901) (lf 16175177901))) (node (node (lf 120409073901723) (lf 1080966174479351866) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107859607) (lf 8412724202890844700724) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 8634112174264247173210) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007221) (lf 6493884492663606050824) (lf 2007221) (lf 2007221)))) (node (node (node (lf 9463472261) (lf 3195157) (lf 6272568606372032331796) (lf 9463472261)) (node (lf 15369347237) (lf 8412553050711841521688) (lf 15369347237) (lf 15369347237)) (node (lf 864796144030826654) (lf 7379562422871689527354) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12913153249393756454942) (lf 134702523580428) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1433759) (lf 3457347) (lf 7453277323980437848090) (lf 1433759)) (node (lf 8633913991695749628042) (lf 8855247897879028072492) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1646665) (lf 8412679173491640680512) (lf 1646665) (lf 1646665)) (node (lf 2023655) (lf 1103473179177041956) (lf 2023655) (lf 2023655))) (node (node (lf 84023517546408279781031942) (lf 3449251) (lf 999913478834339920) (lf 84023517546408279781031942)) (node (lf 132504104607917) (lf 9150666019036560490540) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027448523) (lf 1080983764853276756) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994831) (lf 134702926594110) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 4228112407) (lf 131950724382804) (lf 4228112407) (lf 4228112407)) (node (lf 136901614297269) (lf 8264979114614571089974) (lf 136901614297269) (lf 136901614297269)) (node (lf 14967038103) (lf 9150639026026098540640) (lf 14967038103) (lf 14967038103)) (node (lf 206716307161176) (lf 828744803935240200) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 9739988966106397196292) (lf 3178789) (lf 7969759133148945661972) (lf 9739988966106397196292)) (node (lf 88859811120685952352403462) (lf 900803493995544600) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953526449) (lf 1053944574500307002) (lf 12953526449) (lf 12953526449)) (node (lf 1843297) (lf 1130494775867523092) (lf 1843297) (lf 1843297))) (node (node (lf 11879456905) (lf 3277139) (lf 936849888569327652) (lf 11879456905)) (node (lf 8707709976289488486564) (lf 8486340038001930223660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311039013061) (lf 8855446067257749012544) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175112393) (lf 1103503965503078436) (lf 16175112393) (lf 16175112393))) (node (node (lf 48929945329673) (lf 10201686040) (lf 48929945329673) (lf 48929945329673)) (node (lf 12148170915) (lf 8486340042399976734772) (lf 12148170915) (lf 12148170915)) (node (lf 12396716473473078722576) (lf 1117019159478976596) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419363537) (lf 1103500668712976446) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12953313433) (lf 15301640203) (lf 12953313433) (lf 12953313433)) (node (lf 1531963) (lf 8265042165009354391606) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 131956831289446) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105533) (lf 7969732104954111623176) (lf 2105533) (lf 2105533))))) (node (node (node (node (lf 155659) (lf 3293443) (lf 5682263784414951669772) (lf 155659)) (node (lf 11208532131) (lf 8412490000317058220056) (lf 11208532131) (lf 11208532131)) (node (lf 1548475) (lf 8634040096878999814198) (lf 1548475) (lf 1548475)) (node (lf 1117015867454570648) (lf 1130500272620437512) (lf 1117015867454570648) (lf 1117015867454570648))) (node (node (lf 1206973497100812292) (lf 3178801) (lf 7674593214670058078230) (lf 1206973497100812292)) (node (lf 12416491657) (lf 8634040080386325397528) (lf 12416491657) (lf 12416491657)) (node (lf 46734143692867) (lf 8486529196882861523002) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504023779) (lf 134702523662358) (lf 15504023779) (lf 15504023779))) (node (node (lf 7748434236364146507923) (lf 3539301) (lf 7969786166841337839658) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 1080958476085788716) (lf 11745452199) (lf 11745452199)) (node (lf 14698504387) (lf 8634040106774604464200) (lf 14698504387) (lf 14698504387)) (node (lf 131407411765419) (lf 1130534359494672422) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7969822186296669536392) (lf 100061195714571) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9002857885867424645268) (lf 1080962874132299828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102157552558725185994768402) (lf 9150666042126304673878) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023651) (lf 1103512764549021776) (lf 2023651) (lf 2023651)))) (node (node (node (lf 873787397950750852) (lf 3195149) (lf 7969759128750899150860) (lf 873787397950750852)) (node (lf 55528357404677) (lf 8043600154838469885976) (lf 55528357404677) (lf 55528357404677)) (node (lf 11732417495893667069982) (lf 123157516910646) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1126021967331868826) (lf 1103463281961631756) (lf 1126021967331868826) (lf 1126021967331868826))) (node (node (lf 253959) (lf 3440955) (lf 8191210135125922136086) (lf 253959)) (node (lf 129204361732267) (lf 8634112137980363456536) (lf 129204361732267) (lf 129204361732267)) (node (lf 15503794371) (lf 9150485886046581620800) (lf 15503794371) (lf 15503794371)) (node (lf 15369789637) (lf 1130496975293464602) (lf 15369789637) (lf 15369789637))) (node (node (lf 12147925125) (lf 3457393) (lf 936853188446388286) (lf 12147925125)) (node (lf 91882494649641645491191824) (lf 8412724198492798189612) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 129756332376260) (lf 131954818023496) (lf 129756332376260) (lf 129756332376260)) (node (lf 1957999) (lf 1130507971886301232) (lf 1957999) (lf 1957999))) (node (node (lf 1269901) (lf 1008911878976176192) (lf 1269901) (lf 1269901)) (node (lf 100617327796375) (lf 123157382692916) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232775720983) (lf 9150639022727563657306) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147447) (lf 5682263782215928414216) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 10000375941) (lf 3162391) (lf 7674521155976508391444) (lf 10000375941)) (node (lf 99517413499013) (lf 102264782405656) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223028272) (lf 8412580091001303466042) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195727) (lf 1103489670241091596) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1187857) (lf 3342661) (lf 936849887898239002) (lf 1187857)) (node (lf 24741897609229) (lf 819749695819005996) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852041) (lf 9150548936441364922432) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 1103478676735262756) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782161559) (lf 3187075) (lf 7969876249829001691198) (lf 118209782161559)) (node (lf 16174686353) (lf 7896026217641687826484) (lf 16174686353) (lf 16174686353)) (node (lf 1695947) (lf 1035951066443415636) (lf 1695947) (lf 1695947)) (node (lf 8855513644349823500462) (lf 138002266783818) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1302679) (lf 14362435670) (lf 1302679) (lf 1302679)) (node (lf 16711622839) (lf 102266795671606) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 136354475212896) (lf 1777753) (lf 1777753)) (node (lf 16712130777) (lf 7969669054559328321544) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 9740205143287027277830) (lf 3162407) (lf 936849887495585812) (lf 9740205143287027277830)) (node (lf 15503581351) (lf 8633977029991542095896) (lf 15503581351) (lf 15503581351)) (node (lf 1597507) (lf 8412679170193105797178) (lf 1597507) (lf 1597507)) (node (lf 15101321433) (lf 134702523645972) (lf 15101321433) (lf 15101321433))) (node (node (lf 14027202705) (lf 3359063) (lf 8781505953182282924068) (lf 14027202705)) (node (lf 8707709976289488437388) (lf 102266124582956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119310502109321) (lf 8634103152771341254720) (lf 119310502109321) (lf 119310502109321)) (node (lf 2040049) (lf 1130496976098770982) (lf 2040049) (lf 2040049))) (node (node (lf 1261056275853246472) (lf 94563637493771) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12282388627) (lf 7896071253637961613364) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 15704342612) (lf 123709085573321) (lf 123709085573321)) (node (lf 17248952529) (lf 1130534361105285182) (lf 17248952529) (lf 17248952529))) (node (node (lf 1581209) (lf 1080992560946429959) (lf 1581209) (lf 1581209)) (node (lf 1414164371814563866) (lf 8855337975369133785142) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526426865689) (lf 136355548954736) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058959936815292) (lf 7969759126551875895304) (lf 1153058959936815292) (lf 1153058959936815292))))) (node (node (node (node (lf 548899) (lf 3449251) (lf 6493920523659648335884) (lf 548899)) (node (lf 11476983971) (lf 9150359763266782461976) (lf 11476983971) (lf 11476983971)) (node (lf 12685058221) (lf 8265123229802647207990) (lf 12685058221) (lf 12685058221)) (node (lf 1794139) (lf 1130507969201946632) (lf 1794139) (lf 1794139))) (node (node (lf 11611021453) (lf 3309873) (lf 7674611229068567592982) (lf 11611021453)) (node (lf 1515697) (lf 8412697165899917639704) (lf 1515697) (lf 1515697)) (node (lf 55531042021381) (lf 125356808634426) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772475619) (lf 1130514567211335702) (lf 15772475619) (lf 15772475619))) (node (node (lf 46732801155093) (lf 3359083) (lf 7969849217236121141290) (lf 46732801155093)) (node (lf 16040452263) (lf 8265105209906579554348) (lf 16040452263) (lf 16040452263)) (node (lf 129207314768067) (lf 8634058121173113978952) (lf 129207314768067) (lf 129207314768067)) (node (lf 9224435015574619766954) (lf 138001058709546) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 10404368998033136959498) (lf 1080963973643681803) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 65424633159703) (lf 8412679166894570913844) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698569923) (lf 8634085152666482901082) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 1103512765085892696) (lf 2056403) (lf 2056403)))) (node (node (node (lf 2483101701) (lf 3326221) (lf 936849886958714892) (lf 2483101701)) (node (lf 11611185315) (lf 8855256894083166552088) (lf 11611185315) (lf 11611185315)) (node (lf 106115691372719) (lf 125356540198966) (lf 106115691372719) (lf 106115691372719)) (node (lf 794715) (lf 1130488178260787212) (lf 794715) (lf 794715))) (node (node (lf 81605370723245044590002182) (lf 3277119) (lf 828753601236353050) (lf 81605370723245044590002182)) (node (lf 102816082649251) (lf 128653061865496) (lf 102816082649251) (lf 102816082649251)) (node (lf 15503843523) (lf 1008911876090396736) (lf 15503843523) (lf 15503843523)) (node (lf 1892455) (lf 138001058578458) (lf 1892455) (lf 1892455))) (node (node (lf 30238650343447) (lf 3391859) (lf 909834889216999492) (lf 30238650343447)) (node (lf 132503030849709) (lf 123156845821996) (lf 132503030849709) (lf 132503030849709)) (node (lf 129756332327052) (lf 1026938369496236116) (lf 129756332327052) (lf 129756332327052)) (node (lf 61030076833839) (lf 1103496269726875696) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1220749) (lf 109956800512011) (lf 1220749) (lf 1220749)) (node (lf 9076653869361651925158) (lf 126455917625396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384979) (lf 136354072559706) (lf 14564384979) (lf 14564384979)) (node (lf 16712130791) (lf 7453151213295266594824) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 13221666949) (lf 3293463) (lf 6493947549655459119124) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 8043645190834743672856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 21475369008) (lf 105565599039546) (lf 21475369008) (lf 21475369008)) (node (lf 122610245099727) (lf 1103500665357533196) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 3288473609) (lf 3244363) (lf 8781532969282489057306) (lf 3288473609)) (node (lf 1351104630041640972) (lf 8412535047308448284716) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1646789) (lf 8486484164185122619456) (lf 1646789) (lf 1646789)) (node (lf 15504023753) (lf 1103486373316771876) (lf 15504023753) (lf 15504023753))) (node (node (lf 963857191877664914) (lf 774702701744422923) (lf 8781623061066245931070) (lf 963857191877664914)) (node (lf 3691421747) (lf 8633895980591412068404) (lf 3691421747) (lf 3691421747)) (node (lf 1958095) (lf 15033172052) (lf 1958095) (lf 1958095)) (node (lf 1974385) (lf 138003206307928) (lf 1974385) (lf 1974385))) (node (node (lf 12819095707) (lf 1053962168901124186) (lf 12819095707) (lf 12819095707)) (node (lf 12416622745) (lf 8265006136212335362102) (lf 12416622745) (lf 12416622745)) (node (lf 48934106603545) (lf 126459138850916) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056427) (lf 6272586614173472079880) (lf 2056427) (lf 2056427)))) (node (node (node (lf 900803498022609028) (lf 3309863) (lf 6125012669280108625942) (lf 900803498022609028)) (node (lf 12416508069) (lf 981868287690965016) (lf 12416508069) (lf 12416508069)) (node (lf 6644392003) (lf 117660227125306) (lf 6644392003) (lf 6644392003)) (node (lf 15101272273) (lf 1103496267847827476) (lf 15101272273) (lf 15101272273))) (node (node (lf 5570207763) (lf 3211615) (lf 828759099599880230) (lf 5570207763)) (node (lf 4228259887) (lf 105564659515436) (lf 4228259887) (lf 4228259887)) (node (lf 14027399305) (lf 126456722931776) (lf 14027399305) (lf 14027399305)) (node (lf 1925227) (lf 138001058676774) (lf 1925227) (lf 1925227))) (node (node (lf 10268893321) (lf 1053936880133685292) (lf 10268893321) (lf 10268893321)) (node (lf 29140480991253) (lf 105565196386356) (lf 29140480991253) (lf 29140480991253)) (node (lf 16175079633) (lf 8634058128869695373398) (lf 16175079633) (lf 16175079633)) (node (lf 974947) (lf 1103503967650562116) (lf 974947) (lf 974947))) (node (node (lf 1843393) (lf 15704612970) (lf 1843393) (lf 1843393)) (node (lf 103916399583387) (lf 981884780365381686) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426767385) (lf 1130484879457419272) (lf 66526426767385) (lf 66526426767385)) (node (lf 17248952545) (lf 909828288926007304) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 7453151215494289850380) (lf 1335429)) (node (lf 15235113123) (lf 810731501447970840) (lf 15235113123) (lf 15235113123)) (node (lf 35738356244535) (lf 8855419040162426601526) (lf 35738356244535) (lf 35738356244535)) (node (lf 6107586587) (lf 1103496267042521096) (lf 6107586587) (lf 6107586587))) (node (node (lf 1155205) (lf 3473717) (lf 7231916392896497319958) (lf 1155205)) (node (lf 1400875) (lf 119856968712216) (lf 1400875) (lf 1400875)) (node (lf 13490495683) (lf 128655343566906) (lf 13490495683) (lf 13490495683)) (node (lf 15772442787) (lf 1130522263792844822) (lf 15772442787) (lf 15772442787))) (node (node (lf 83418980840614172431630340) (lf 3244399) (lf 972878686393663536) (lf 83418980840614172431630340)) (node (lf 62126769446959) (lf 9150548925446248644652) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027415693) (lf 8634085142770878251080) (lf 14027415693) (lf 14027415693)) (node (lf 1941739) (lf 1130517867088445482) (lf 1941739) (lf 1941739))) (node (node (lf 14698143899) (lf 102263910203450) (lf 14698143899) (lf 14698143899)) (node (lf 101717107957927) (lf 8634058110177997701172) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704933445) (lf 8634103167064992415834) (lf 5704933445) (lf 5704933445)) (node (lf 1728691) (lf 5460866824533992112136) (lf 1728691) (lf 1728691)))) (node (node (node (lf 4630618117) (lf 3260687) (lf 7969876222341210996748) (lf 4630618117)) (node (lf 125905692565667) (lf 837753099212242968) (lf 125905692565667) (lf 125905692565667)) (node (lf 7084410014100092207262) (lf 128655075131446) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690034775) (lf 1130494775330652172) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1695889) (lf 3440961) (lf 6494019610548032061466) (lf 1695889)) (node (lf 6862972516324592599178) (lf 6715425585324827770924) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 126457663258818) (lf 1080969471202066496) (lf 126457663258818) (lf 126457663258818)) (node (lf 1612353544697692198) (lf 1130517866014703642) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 84022336846697872777953286) (lf 3252619) (lf 1071964475802632260) (lf 84022336846697872777953286)) (node (lf 12953460909) (lf 125355869110316) (lf 12953460909) (lf 12953460909)) (node (lf 7449747535) (lf 1117010363385823316) (lf 7449747535) (lf 7449747535)) (node (lf 13503516619794991923246) (lf 1103503966308384816) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302559) (lf 123154631229524) (lf 1302559) (lf 1302559)) (node (lf 9076653868811560468630) (lf 136351522422836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384919) (lf 125359358771296) (lf 14564384919) (lf 14564384919)) (node (lf 16577781943) (lf 6051207670890045292552) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 188423) (lf 3244315) (lf 8781343814799604269076) (lf 188423)) (node (lf 10846928735012479320070) (lf 8633941001194523066392) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575601) (lf 981886979388637242) (lf 12953575601) (lf 12953575601)) (node (lf 1008928926708973726) (lf 1130485979774369812) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 1187981) (lf 3178833) (lf 8781397866791225835556) (lf 1187981)) (node (lf 103915460059301) (lf 100067101294636) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027399305) (lf 119859653066816) (lf 14027399305) (lf 14027399305)) (node (lf 16711999689) (lf 1130514568150859812) (lf 16711999689) (lf 16711999689))) (node (node (lf 1253401) (lf 1026904284635267083) (lf 1253401) (lf 1253401)) (node (lf 3959840803) (lf 837768492375031860) (lf 3959840803) (lf 3959840803)) (node (lf 62128917192777) (lf 1117018059967332436) (lf 62128917192777) (lf 62128917192777)) (node (lf 202317723467824) (lf 138004682702958) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14966841503) (lf 14630871130) (lf 14966841503) (lf 14966841503)) (node (lf 16711688377) (lf 8855301946572114755638) (lf 16711688377) (lf 16711688377)) (node (lf 66526426882121) (lf 9150666049822886068324) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056429) (lf 7453178234893030866952) (lf 2056429) (lf 2056429)))) (node (node (node (lf 352267) (lf 3244331) (lf 7453178242589612261398) (lf 352267)) (node (lf 11879637129) (lf 1053925882802634776) (lf 11879637129) (lf 11879637129)) (node (lf 14161584323) (lf 8855419042361449857082) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 1130534358286712852) (lf 1859683) (lf 1859683))) (node (node (lf 10403094675) (lf 3318163) (lf 936849888703545382) (lf 10403094675)) (node (lf 7449468971) (lf 8633977040986658373676) (lf 7449468971) (lf 7449468971)) (node (lf 58829979607107) (lf 963880277192114248) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545429098538) (lf 1130514568285077542) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 119309428007063) (lf 11543863340) (lf 119309428007063) (lf 119309428007063)) (node (lf 169328347742228) (lf 9150485879449511854132) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085524113) (lf 9150593984532266614870) (lf 123709085524113) (lf 123709085524113)) (node (lf 679987) (lf 1130517869235929162) (lf 679987) (lf 679987))) (node (node (lf 1335331) (lf 16644137080) (lf 1335331) (lf 1335331)) (node (lf 102816351084699) (lf 1053942375477051446) (lf 102816351084699) (lf 102816351084699)) (node (lf 136904298930391) (lf 1130488177992351752) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162371) (lf 1071957875511640072) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 8781559980984648679432) (lf 548869)) (node (lf 3422871587) (lf 774702704428941336) (lf 3422871587) (lf 3422871587)) (node (lf 12953559227) (lf 8265105215404137693238) (lf 12953559227) (lf 12953559227)) (node (lf 136904298930329) (lf 1103475376321282056) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 1663115) (lf 3440941) (lf 7969732112650693017622) (lf 1663115)) (node (lf 12416589989) (lf 8265105198911463276568) (lf 12416589989) (lf 12416589989)) (node (lf 14161633475) (lf 8855446063959214129210) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 1130496975025029142) (lf 7181492323) (lf 7181492323))) (node (node (lf 14161207443) (lf 3424613) (lf 8781505954281794551846) (lf 14161207443)) (node (lf 11879702695) (lf 1026915279752036396) (lf 11879702695) (lf 11879702695)) (node (lf 13893198019) (lf 1117002666804412488) (lf 13893198019) (lf 13893198019)) (node (lf 130307900137643) (lf 1103503965637296166) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 12416393353) (lf 12080734260) (lf 12416393353) (lf 12416393353)) (node (lf 9002857885867424759956) (lf 1026919677798547508) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6107619411) (lf 8634112172065223917654) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 1103500669920936016) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1335443) (lf 3293449) (lf 7969732107153134878732) (lf 1335443)) (node (lf 55528894275619) (lf 98966247473176) (lf 55528894275619) (lf 55528894275619)) (node (lf 34638576148527) (lf 8634085132875273601078) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245001371) (lf 1130525561388253192) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 385041) (lf 3522871) (lf 936849887629803542) (lf 385041)) (node (lf 90068884532267569981440010) (lf 8634103130781108699160) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1026930679425286276) (lf 8043681241621995257920) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 195719848542244) (lf 1130493676758532122) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 10268876933) (lf 3375473) (lf 8191327243009885143088) (lf 10268876933)) (node (lf 11215908654132681342992) (lf 8855419034664868462636) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027366541) (lf 125357748158536) (lf 14027366541) (lf 14027366541)) (node (lf 1941733) (lf 134702523875376) (lf 1941733) (lf 1941733))) (node (node (lf 120409073868947) (lf 1116994971498381370) (lf 120409073868947) (lf 120409073868947)) (node (lf 135802102669479) (lf 8486511179185817124916) (lf 135802102669479) (lf 135802102669479)) (node (lf 5704818709) (lf 9150621008329054142554) (lf 5704818709) (lf 5704818709)) (node (lf 2023543) (lf 7674476113383164837896) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000343173) (lf 3227925) (lf 6493929535256949604372) (lf 10000343173)) (node (lf 12148056197) (lf 8486340027006813945880) (lf 12148056197) (lf 12148056197)) (node (lf 860289795624386718) (lf 864793388674187322) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12913153249393488019486) (lf 138001058463756) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1695903) (lf 3178821) (lf 7969786158045244817434) (lf 1695903)) (node (lf 1417261) (lf 98967589650476) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 8486466149786613104704) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892519) (lf 1130494776941264932) (lf 1892519) (lf 1892519))) (node (node (lf 100615582834835) (lf 3473785) (lf 1071971072872398928) (lf 100615582834835)) (node (lf 132503030833297) (lf 131952938975276) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712335) (lf 1117012562409111636) (lf 1712335) (lf 1712335)) (node (lf 131407411994799) (lf 138001461477438) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 6375596055) (lf 136348770959444) (lf 6375596055) (lf 6375596055)) (node (lf 12953526455) (lf 8412553067204515938358) (lf 12953526455) (lf 12953526455)) (node (lf 135804653068439) (lf 128657893703776) (lf 135804653068439) (lf 135804653068439)) (node (lf 25233924214) (lf 7231799291609604079624) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 79791760533807327459983364) (lf 3195173) (lf 7674638249566820237332) (lf 79791760533807327459983364)) (node (lf 11745419427) (lf 7896107267041817853976) (lf 11745419427) (lf 11745419427)) (node (lf 17248559289) (lf 1080966172667183162) (lf 17248559289) (lf 17248559289)) (node (lf 53332690018385) (lf 1130496974890811412) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 14026940553) (lf 3391829) (lf 972878685588357156) (lf 14026940553)) (node (lf 8707655931444491223180) (lf 8633913990591875072044) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399365) (lf 9150593972437638709312) (lf 14027399365) (lf 14027399365)) (node (lf 1974501) (lf 1103512761596231716) (lf 1974501) (lf 1974501))) (node (node (lf 1261056275853262868) (lf 810742494416699403) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12148170899) (lf 8855274923874838855732) (lf 12148170899) (lf 12148170899)) (node (lf 14027448521) (lf 15435874388) (lf 14027448521) (lf 14027448521)) (node (lf 132507191877809) (lf 1130522266477199422) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 15100797081) (lf 15301959780) (lf 15100797081) (lf 15100797081)) (node (lf 34638576050203) (lf 8412616117599299239990) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332377) (lf 136354877866086) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007277) (lf 8781388844198808289288) (lf 2007277) (lf 2007277))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 6051198665889813790732) (lf 286731)) (node (lf 11476967587) (lf 8486276976612030644248) (lf 11476967587) (lf 11476967587)) (node (lf 12953559221) (lf 8855401025763917086774) (lf 12953559221) (lf 12953559221)) (node (lf 1117012018962432152) (lf 134702523547656) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 9887652990688889487364) (lf 3211569) (lf 7969741119849947774998) (lf 9887652990688889487364)) (node (lf 1515685) (lf 8855401009271242670104) (lf 1515685) (lf 1515685)) (node (lf 55530236715075) (lf 8634103149472806371386) (lf 55530236715075) (lf 55530236715075)) (node (lf 15772459235) (lf 138001058545686) (lf 15772459235) (lf 15772459235))) (node (node (lf 1220629) (lf 3359079) (lf 855785095679164458) (lf 1220629)) (node (lf 12819226795) (lf 1116987273641623596) (lf 12819226795) (lf 12819226795)) (node (lf 15772246211) (lf 9150548940839411433544) (lf 15772246211) (lf 15772246211)) (node (lf 9224444023324234498250) (lf 1103478677137915946) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1269787) (lf 100064886947894) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 1116991671688134708) (lf 1499191) (lf 1499191)) (node (lf 14698602707) (lf 131955757547606) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 1130534362313244752) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1089541) (lf 3244301) (lf 7969786150348663422988) (lf 1089541)) (node (lf 55528894275589) (lf 8264961083723387158552) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115691405495) (lf 8486529194683838267446) (lf 106115691405495) (lf 106115691405495)) (node (lf 1126021967331803290) (lf 1130484879725854732) (lf 1126021967331803290) (lf 1126021967331803290))) (node (node (lf 385055) (lf 3473723) (lf 7969903249436533407766) (lf 385055)) (node (lf 102815948431523) (lf 8855473066865280729112) (lf 102815948431523) (lf 102815948431523)) (node (lf 14430101705) (lf 109964048269376) (lf 14430101705) (lf 14430101705)) (node (lf 15369789605) (lf 1103478676064174106) (lf 15369789605) (lf 15369789605))) (node (node (lf 810731505810817156) (lf 3482023) (lf 972881985465417790) (lf 810731505810817156)) (node (lf 11216124835161333678096) (lf 8634085127377715462188) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 114362766885004) (lf 136352864600136) (lf 114362766885004) (lf 114362766885004)) (node (lf 62129856929895) (lf 1103489672657010736) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1548443) (lf 1053947875249963072) (lf 1548443) (lf 1548443)) (node (lf 105015642742935) (lf 8486529193584326639668) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104422856315822162) (lf 128657491050586) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 7986798679) (lf 6272559592575707807752) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 11074117765) (lf 3211543) (lf 8781325800401094754324) (lf 11074117765)) (node (lf 125906229502117) (lf 7379562404179991855128) (lf 125906229502117) (lf 125906229502117)) (node (lf 21475369022) (lf 8486367067296275890234) (lf 21475369022) (lf 21475369022)) (node (lf 123710025195679) (lf 1130514566540247052) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1140957193) (lf 3457353) (lf 972878684917268506) (lf 1140957193)) (node (lf 26941055082509) (lf 7896026213243641315372) (lf 26941055082509) (lf 26941055082509)) (node (lf 1477229061658452036) (lf 117660629778496) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 16040911015) (lf 1130500274499485732) (lf 16040911015) (lf 16040911015))) (node (node (lf 118209782145171) (lf 3219847) (lf 7969903271426765963326) (lf 118209782145171)) (node (lf 132504104607889) (lf 8043600170231632674868) (lf 132504104607889) (lf 132504104607889)) (node (lf 14966972619) (lf 1053965465221333076) (lf 14966972619) (lf 14966972619)) (node (lf 1080995317913600174) (lf 134704134553680) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1564831) (lf 1008926172627337306) (lf 1564831) (lf 1564831)) (node (lf 136901614297241) (lf 7379562420672666271798) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332287348821) (lf 8634112179761805312100) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018073) (lf 8781325793804024987656) (lf 17249018073) (lf 17249018073)))) (node (node (node (lf 10268778629) (lf 3211559) (lf 972878684514615316) (lf 10268778629)) (node (lf 15503646887) (lf 9150485864056349065240) (lf 15503646887) (lf 15503646887)) (node (lf 5033730115) (lf 8486466146488078221370) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490641) (lf 138001058529300) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1204243) (lf 3178841) (lf 7969876235535350530084) (lf 1204243)) (node (lf 1433647) (lf 864785692092792876) (lf 1433647) (lf 1433647)) (node (lf 13490495625) (lf 8855464081656258527296) (lf 13490495625) (lf 13490495625)) (node (lf 1974473) (lf 1103478676869480486) (lf 1974473) (lf 1974473))) (node (node (lf 10268893333) (lf 981879282806915083) (lf 10268893333) (lf 10268893333)) (node (lf 12550824099) (lf 8043645206227906461748) (lf 12550824099) (lf 12550824099)) (node (lf 15101206729) (lf 1117024657037197396) (lf 15101206729) (lf 15101206729)) (node (lf 16174948529) (lf 1130514570298343492) (lf 16174948529) (lf 16174948529))) (node (node (lf 1843353) (lf 1080992562758418538) (lf 1843353) (lf 1843353)) (node (lf 1414162721943142426) (lf 9150485880549023481910) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769417) (lf 1103458883646619656) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018097) (lf 7231916385199915925512) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 828743704692031500) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 94568200896536) (lf 12013854883) (lf 12013854883)) (node (lf 1548469) (lf 8412697182392592056374) (lf 1548469) (lf 1548469)) (node (lf 6376087627) (lf 1103489669972656136) (lf 6376087627) (lf 6376087627))) (node (node (lf 1187981) (lf 3375413) (lf 7969759134248457289750) (lf 1187981)) (node (lf 1450121) (lf 8486484142194890063896) (lf 1450121) (lf 1450121)) (node (lf 11953868501719538221060) (lf 126456320278586) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504007363) (lf 1103496267982045206) (lf 15504007363) (lf 15504007363))) (node (node (lf 46732801122309) (lf 3391851) (lf 8191327239711350259754) (lf 46732801122309)) (node (lf 16040583343) (lf 8412679162496524402732) (lf 16040583343) (lf 16040583343)) (node (lf 8634058124478159274122) (lf 9150566955237920948296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444022773874507946) (lf 1130507971483648042) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10404369013426501148682) (lf 1116992772475125814) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 11437512784544503578662) (lf 8855401024664405458996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569875) (lf 8855446081551400173658) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 1130534362850115672) (lf 2056371) (lf 2056371)))) (node (node (node (lf 4630585349) (lf 3162383) (lf 972878683977744396) (lf 4630585349)) (node (lf 12148056227) (lf 9150404799263056248856) (lf 12148056227) (lf 12148056227)) (node (lf 106115691372703) (lf 8855473083357955145782) (lf 106115691372703) (lf 106115691372703)) (node (lf 745557) (lf 1103472078054785036) (lf 745557) (lf 745557))) (node (node (lf 1187979) (lf 3350935) (lf 7231871359099246788634) (lf 1187979)) (node (lf 129204361715875) (lf 9150666008041444212760) (lf 129204361715875) (lf 129204361715875)) (node (lf 15503909059) (lf 1026926274868314176) (lf 15503909059) (lf 15503909059)) (node (lf 65428391780391) (lf 1130507970409906202) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 47830836387863) (lf 3424627) (lf 936856486981271620) (lf 47830836387863)) (node (lf 12953460911) (lf 8634103141776224976940) (lf 12953460911) (lf 12953460911)) (node (lf 1695823) (lf 1035945568885194836) (lf 1695823) (lf 1695823)) (node (lf 110620845065368920025317422) (lf 1130517867491098672) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1548437) (lf 13422362635) (lf 1548437) (lf 1548437)) (node (lf 9076653869361651925142) (lf 128654940913716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967054551) (lf 8634103170363527299168) (lf 14967054551) (lf 14967054551)) (node (lf 16712130775) (lf 7674512142180183867400) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 13221798021) (lf 3490073) (lf 7231817312605183361044) (lf 13221798021)) (node (lf 1368103) (lf 8265006119719660945432) (lf 1368103) (lf 1368103)) (node (lf 12953575613) (lf 900822185693216826) (lf 12953575613) (lf 12953575613)) (node (lf 122610245099679) (lf 1130525561656688652) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 5435957257) (lf 3260747) (lf 7969903251635556663322) (lf 5435957257)) (node (lf 97318390292645) (lf 8486322023603420708908) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490495625) (lf 8634058116775067467840) (lf 13490495625) (lf 13490495625)) (node (lf 1892581) (lf 1130507971080994852) (lf 1892581) (lf 1892581))) (node (node (lf 963870386017198226) (lf 837753097467133963) (lf 8191327257303536304202) (lf 963870386017198226)) (node (lf 3959857203) (lf 8855256909476329340980) (lf 3959857203) (lf 3959857203)) (node (lf 16040845519) (lf 1035953265466703956) (lf 16040845519) (lf 16040845519)) (node (lf 62129856716849) (lf 134705074077790) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14966579355) (lf 1117012563684425818) (lf 14966579355) (lf 14966579355)) (node (lf 16711622837) (lf 8412580088802280210486) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348809) (lf 8855491123045232099428) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056411) (lf 6493947543058389352456) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1138699) (lf 3326247) (lf 6272586621870053474326) (lf 1138699)) (node (lf 11208532105) (lf 1008889885857841176) (lf 11208532105) (lf 11208532105)) (node (lf 11880144581317376901187) (lf 8265123232001670463546) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 17248821465) (lf 1130517865612050452) (lf 17248821465) (lf 17248821465))) (node (node (lf 1812127763) (lf 3244383) (lf 855785095410728998) (lf 1812127763)) (node (lf 7449485359) (lf 900814489111822380) (lf 7449485359) (lf 7449485359)) (node (lf 14564270217) (lf 128655746220096) (lf 14564270217) (lf 14564270217)) (node (lf 61030076801067) (lf 1130507971215212582) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 12416393367) (lf 1080958477897957420) (lf 12416393367) (lf 12416393367)) (node (lf 169328347856932) (lf 900818887158333492) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101206673) (lf 9150566962934502342742) (lf 15101206673) (lf 15101206673)) (node (lf 974899) (lf 1130525565414785092) (lf 974899) (lf 974899))) (node (node (lf 15101075609) (lf 16107044871) (lf 15101075609) (lf 15101075609)) (node (lf 105015911276715) (lf 1008906378532257846) (lf 105015911276715) (lf 105015911276715)) (node (lf 103971162662587912732344344) (lf 1103464381204840456) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17248952513) (lf 936849886690279432) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 7674512144379207122956) (lf 1597573)) (node (lf 8338730055520019054755) (lf 7896017195049270280216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738356244527) (lf 9150566945342316298294) (lf 35738356244527) (lf 35738356244527)) (node (lf 6107521051) (lf 1130517864806744072) (lf 6107521051) (lf 6107521051))) (node (node (lf 11610988677) (lf 3506485) (lf 7674638250666331865110) (lf 11610988677)) (node (lf 32438747504683) (lf 8412724187497681911832) (lf 32438747504683) (lf 32438747504683)) (node (lf 15369543875) (lf 131953878499386) (lf 15369543875) (lf 15369543875)) (node (lf 8634112179769926238370) (lf 1130525562327777302) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 10182981059645083369476) (lf 3260783) (lf 1071957878195994672) (lf 10182981059645083369476)) (node (lf 35737416605713) (lf 117659287601196) (lf 35737416605713) (lf 35737416605713)) (node (lf 15906463941) (lf 8855446071655795523656) (lf 15906463941) (lf 15906463941)) (node (lf 15906726061) (lf 1103500667370799146) (lf 15906726061) (lf 15906726061))) (node (node (lf 12550627475) (lf 981886979388424203) (lf 12550627475) (lf 12550627475)) (node (lf 101717107957911) (lf 8855419039062914973748) (lf 101717107957911) (lf 101717107957911)) (node (lf 5704933397) (lf 8855464095949909688410) (lf 5704933397) (lf 5704933397)) (node (lf 9224480056518695862450) (lf 5534653800828964536328) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 2483200005) (lf 3293455) (lf 8191327223218675843084) (lf 2483200005)) (node (lf 125906229436579) (lf 7896044216647034552344) (lf 125906229436579) (lf 125906229436579)) (node (lf 864796144299327662) (lf 9150666024534118629430) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332690034767) (lf 1130496974353940492) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1302667) (lf 3473729) (lf 7231889373497756303386) (lf 1302667)) (node (lf 8633859947400709554314) (lf 7379508371979579588652) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 126458200129730) (lf 1116998268757901376) (lf 126458200129730) (lf 126458200129730)) (node (lf 1892579) (lf 1130522264061280282) (lf 1892579) (lf 1892579))) (node (node (lf 84023517438318590189256710) (lf 3375481) (lf 936859785516154954) (lf 84023517438318590189256710)) (node (lf 11879686289) (lf 126455380754476) (lf 11879686289) (lf 11879686289)) (node (lf 6375989323) (lf 14362001492) (lf 6375989323) (lf 6375989323)) (node (lf 132507192090831) (lf 1130525564072607792) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2080595991) (lf 125351037141003) (lf 2080595991) (lf 2080595991)) (node (lf 106115288719541) (lf 837769591886659638) (lf 106115288719541) (lf 106115288719541)) (node (lf 14967038163) (lf 8634112177562782056544) (lf 14967038163) (lf 14967038163)) (node (lf 16577650871) (lf 6124994647185017716744) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 319495) (lf 3277083) (lf 7969732111551181389844) (lf 319495)) (node (lf 10847144907794593103878) (lf 8855301930079440338968) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17248559295) (lf 1008908577555513402) (lf 17248559295) (lf 17248559295)) (node (lf 1008928926708908190) (lf 1130488178797658132) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 11879456909) (lf 3244369) (lf 7969759141945038684196) (lf 11879456909)) (node (lf 95119232770189) (lf 837764094328520748) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777865) (lf 8412724209487914467392) (lf 1777865) (lf 1777865)) (node (lf 2040039) (lf 1103496268921569316) (lf 2040039) (lf 2040039))) (node (node (lf 13745439023113) (lf 1026904287253135384) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959840787) (lf 7896044232040197341236) (lf 3959840787) (lf 3959840787)) (node (lf 12396644407632502259728) (lf 15301640276) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17248952559) (lf 1130511271360757822) (lf 17248952559) (lf 17248952559))) (node (node (lf 1302681) (lf 1080987065200279648) (lf 1302681) (lf 1302681)) (node (lf 136902151184537) (lf 105565330604086) (lf 136902151184537) (lf 136902151184537)) (node (lf 48934106505241) (lf 131956697071716) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056381) (lf 7674539163777948139528) (lf 2056381) (lf 2056381)))) (node (node (node (lf 614411) (lf 3260715) (lf 7969687076654419230742) (lf 614411)) (node (lf 1450151) (lf 1080947480969510936) (lf 1450151) (lf 1450151)) (node (lf 15235326147) (lf 9150566947541339553850) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 1130488178931875862) (lf 6913040483) (lf 6913040483))) (node (node (lf 12013707411) (lf 3342687) (lf 972878685722574886) (lf 12013707411)) (node (lf 4228243495) (lf 109962706092076) (lf 4228243495) (lf 4228243495)) (node (lf 12175256455500754599946) (lf 1008916274136907848) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1630363545428901930) (lf 1103496269055787046) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10268876937) (lf 98961684070411) (lf 10268876937) (lf 10268876937)) (node (lf 101716973740181) (lf 109963242962996) (lf 101716973740181) (lf 101716973740181)) (node (lf 8855446076609906933904) (lf 123159664394326) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1666396739890462770) (lf 1103500669518282826) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2617548835) (lf 6641602569237720039448) (lf 2617548835) (lf 2617548835)) (node (lf 9224227824150620029098) (lf 1080963973643927606) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709622509721) (lf 1103472077786349576) (lf 123709622509721) (lf 123709622509721)) (node (lf 3187075) (lf 7969849198544423469064) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p40531 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a1c43c91b9054a1be474a526580f601f4756526381b2035470f525d8626020492880ad0fb2073c221844708920e841d780dd019606b492e8f151d1e3ca475a82fd037e01ec29b805d240e03642a38f50a4c33ac40df8e8aa4bf3ab40df8e86a4bb3ca476982c91e29496e4698500a4b32534426525780ca480605a9201103d49561418f14a4a7248442f52518fb21f5410a82c485c30e3c224924c815b02b491b8f42815b0b8405687df0fba0c6c172830f24623d72927c2f300be1f6405a920710761124403843f10e20e3c12e42e1839e0b82924d20b08920e3c21f4b23964621b22bec1bf02790b86928838f249202b41708f43249e38ac06a805b05be3c9417887d90afa110c18981b51e1a39f4905803310da1ffc40f80651eba057c1d18ea2a4a31f642be843ea49f0a347ae524d864e46d412e524b929a21b2924c0ad248f48dc91f5245929e216a921c0f70c42065291fc7df0fba1f643ea82e905da0214187923ea4830bb491fc20f058948660e787d90fae198c90c8658a47b065491dc0b52473216c46bc94f1071002e0ca885b10be200c405883911ae02d400584fea46f073c3ec8309246b117422140ad9eba02b491852338ffe207c03252318fb2073c917c45b088548ae0ea91f6815b1f6405692109cb703ec0a940ada43e3c9405683091e860b2477482cb1cb60c4c786838f07463a8c0d681b5245548b6429892110e548ae76180f7037e017c73e828d1c56057c01980d5244f04f403291fd909a2c8e4a6881e960f253c42240ad8fae02b4595481d89ba01d2056c0ad0afb116c7ae40ad8fb210fc59187d9243e3c949138443062610fc3ea8b4315da02b440e8b070f2e1e2c75183b923fa0f341e083cb0b0e2d245638a170f5645a41ab857d127e48a64a98932a44f1f5c3ea81dd03aa3e6c76192258c42243a90fc7d90faa48560429214a3fb487c07780f723f9488e8c08f8ea44306b472d521f80ba1f6421f8443071e0bbc18981451e1a487642a820504ba486e4078874a43303240fa8442922f254448b521790ea02d4407883ea4131f643eb9208a42b0c3c1605213a3023e6a056c0ad1d8606fc7518f5d0fb20e8c908c45b087d02b605580a5035606b473e8e5b0072022c4168803111e06f405780a50fb202b4221844908ba0c9c7a1520f81064822905c20504b902b60de80af015a1f643eb80c101920c4c187920b1e1a3c947cd82050cc6197c2d581f5087e0e3c12e88731016214c9078ec3035203bc08180fd1d4639f40a081610cda3e5a907c1bf16463a8a906c1f50cbd482e3ec87d7038e070c7518ec32413040c0d45207864e481605a9203911a48064a68836a3ff1f5c3ea80d9064e22343ff8837016a14e448751f1839e111a496c7d70faa14fc487d1b91f092076374881c902f205c496481d969220743d491fe903b47c42e687c5127e207448791ff8dae2cfa487c90f0faa2d0c34386b8a3e31ba48f88b48a3fb47dc76151fb8c6e2ca28fcc249236d47de3ec87d723eb020c0d451f18faa2d0c8f88aff0daa2cfc34387a90f8e47ce49f881d121e1ae28f8cf970bd22c42591c3a31eb92c1e3eb8441964618dc583443f8882031421f48a78fb21f5418b8753018e110a40dc81b114d474e8e988a88433085c10c879e903320644a451ef829a0ee28f6c0970a6947ae2458534a3d31ea43e251cba39622a28f3c35723cb1f248f1c37923c3250444cc9511131476e3d291da902b250c40a88bd0899477e18d844ca3bb105c3f645af8f5e16ba8edc361070d47663dc87a10fe60f243e948b9903a22e21ecc40d02520f628ebc81d1172113a8eac44f073222e4451c95311450f663d0836307b20e1a44dc89b089e205445e51d392a6225a8e8c35506f1473e09c8398926f24dc3bf51cd8272059a42bc81910ad472e4a9893e91db254c47651c98fb21004201836f057d0d3e4a2889a86770d3c19d80caa38f009c014869ea38b1e4c3c29170a3870c3c15e51c1864a11528dfc30d057d449638e85110a5940f681e82cf22490846108820f236146f620091b1010a083c18782be85bb083c16e82bca37717142df810ca373021c2a684810a2d46de3d283d1081e0e128dac86d2367253444644058fb2102c20251b18fb210128d7c4bd0f7612ea8d6c0e302fe01d28d5c92110a546a625e91a78d7e1b143cf51a588120d8c1c251a3818600b2109c21104261e7a8d0c7bb0a9a12f28cfc54d097546763e8818b0c25466e075818909e601d28ccc5570195465e3c687990b9513b6071818909da01d20c1c1830c25465633891938a9215fa8c8c7d50fb232728c7c0e906a146361858750a30b1e2c2e59184a31719e43f651898cde1fb28c3ce1b0c42389a8c2c7d50fb231c28c1c54709a2197623c84bc8cb319740638658a2f3151c8bc518183a219c42a4865ea2ff151c26e84bca2fb039c2748074a2f7151c26e84baa2f313742bf423f84a608fc01651778e561e543c3917588321fb28b9c7950f0e45c620987eca2df1f1c353916d928224164a88904a2d71e743c783cb04de0ee22bec6810efd15b62b6857d019545a63d585e10f9135ee8b48d510ba635ea8b4c5d90bca34ea8b3c7ad0f9145963e491638eee0dda8b0c3210eb9457e1ad841d07d1457610a830d04e12f8e8ae8be30bde301a8aec5d90bba2f928adc32105a1) (ReplayFast.packedGroup 6 0x3ae423685bd006e3afc28084cb11b601a4409882893a71f543aa875706423af467b84db01c2151c0fa857e86530764904820500be0bdc3ec87d5054a21e443d87ff10062234437920b071e10fc2248329064e1d5c06a8ebd168637f426d89d2a53b1f5c06c91811e014a660568d150df2187c94c529b906e21e405a8191054d4a663eb87d51b5d4a3690c8f8aa4531dfc91489029a2b07649049265064602b405182f703f21f643eb87d51dda3ab402f91b92432345478d8f230a82070c31080b5106e20e441d87ff1006201c44688d310e24a3412e838f087e112419792978e5e36ba946c7d50fae46e478d854124fd0c8e0ec9209015a028c17b81f90fae1f548dc9219064648fc7768f231d5a3c6c2a1928c9a2b033406c80d501a23c747048d151c7d4a360ec92191e4618840e1807f00be482494680b5019a036406a8f1d1c121374947528d80fe017c41c883b1006201c469887104be49fe00a84fea47f1f643ea8085061e0b0493f84e313a748fc022928c8647076490c9209015a028c17b81f9064627a437c92851d56274c784528580fa017c102880b24bb0a94437925b929e21ea4e9c0ad03f2028c0ec832313d21be42a0829d00fa0bdc3ef87dd0fae1f540e1862113a62c94172828f0522496c05a883b100e3bd4438880aa4b7035470849e980fa076490c87d50fae46e49048ebb1dfa3e0c0e182050a86493c06680d901aa03447be8e1b1a2a393a48ec04510390c8e03e92190faa1f5c8dc920905ee0b2c4f487550eae0c84191891d1d763bf47c181c300be202c2a192169dc34974438491d8fae1f542a086f91dc2247402f929713a524762a086f91dc21f5c3ea9285123a201c438880b1e023aac07085470c42136c92d857e923b247439e525b83ea335a770c07d1cae3c247c5805f1016149c4378f77100611bc92d49e9a432482417b8ee10a821be439b891d100e21c44f48f0913db017c40549e98fae1f544f686db13d24a646d249ed8fae1f544f68dab2533202c94bc6211d553b86165807d24321f543eb91b924120bdc7278ebb1dfa3e0c02f880b0a86070c43788711006201c42d883b123a02d439b80d905423df43ea87d72372482475d85471dc23e0c0e19295832603cc0da8e72a50b01f471e8e351cae4a144055291906e2534415527f8fb21f54042830f058249fc91f528d81b64a32947d289251b05d403a52898fbe011402381baa50b21c40e18807250720ec05a527f810207643ec87d5061e0b0422382df07460a6a930c54f0cc522560fe82c49017081412f40a383f202b444a9261019a202c05180452519345602281751039028e77881d9251e3c4410292091d62028c040830100be1f643eb87d51c1a035c79b91811e7e4a0c401886f24fe097c1c786b5088e03248dc84db23063ccc2608f310df218842de8d1509963cea941d28311a6147479992778df21884281480ba4c2029444a80ad03f23bc4180805f1d16073c9478f11040a4a1470681ad24ee3ac412e80f710e6202c429813d02be06d4735528585323ca2930c1cf112a02040fc8ef1015a4a249478f112522032494a926125094a563eb87d524123ac48dc8f330df23b8479f86211b5d4a4e37784bca52307e477880ad112a4a3c788820501024a24941830100be1f643cb878b0886111c1e3838f01ba0ee412e80cb241221c47588807107602d40e185531e7d4a3e04087d90faa1e5c3c5830f05820b7c2218447058a0f1c00e80dd07720a6c946c1752517138c03a52898fb21f5403d807d1d623c448fb830f250f009c1625285a5060c0402f80b51076201c438927724ff017c3ec87d504ba482c0fe8f11061e0b1293bc7d9071e49da930c1ad24c1225644a87d924ef10fc22d8f28912b07e405681cf24ee3cdc778923f243e3c44102830100be0e3c12e88731016214c43888071076390c03c92830f2e1e2c44a80b5019e383493f829907714a0e3eb87d50a824a068dc8f32a4ff390c03c87d723023cfc2a180b5019e383490487df0376011c26e91ac912b1f5c44a92091d62070c8c08f3ea4ef3bc491f921f1e220814180805f071e0974439880b10a621c4403883b1c8601e4069853d016a06f444a92091d62070c93b8f3ea413020c904527780be01e429e830110e2201c41d80d3016a06f490cc5531dc31f5c4bec5c50cc522560de838f1de2017c3ec87970f160ee4745926107960f1c0e391f708863cfc07780fd243202ec73585ab03f6050433681611e7507e605687d90626225491f927f03f206f42218447078e0ebc7948449037a029417e807d0fae391c165897d064e223444787ff100621e44168ee1230203ac93380cb03561514045800500720a9437c8e729dc31f743ed8773168e1d5c13c92771dc107e6056927f112a48fc90f83130fb2073c9188443088e0ebc7948e4708921f5c16580090a6e14f42a1897d019603ac0fc865f1f15002603e82cb01a2002293fc895247e487c92a527d8fae14f42a18f1d23023c8a915c0ef01ee48ac756527ba3723aea93cc065000604f2196c32d016949de068803b24eb022c1939273905a49c64a7888ea4df021c936c545019549ae49e8850a4d3214492ec93d1075225613c925c865b20fc196880f901e2252933d2671d82071c73f5267837e070c74f400985ee1f5c3ea8327240e2234004805d0ffe)) (q (ReplayFast.packedGroup 6 0x1f6475b92d323e10fb616387df0fb61f543ec841b25aa0fb41c7841d13ea33dc46c8ead05860b040138215018a0c14755846b07260f6c0a98e7e91b31f544fa82c70fb2482446c8b5585860b0401380c523ed2366743839324aa3bb21f6d2d508360b1c3ea87d913ea2d549048ead11b207f4161435d87da106c96a83ef06ba0d6c46c920916a9236616387d70fb61f743ea87d91d5a021416182c10056083c10a80c905de0c1418885171d4e3aac7588ec31d760b3c02f825d00fe150471a887511fa2364280846f1d72149c75e87730eae37a296ad2d525ca4b7a973c27f07694b961478eb4a5c7397c970c1151ad94b7e75382c91d620a5475a52d58faa4b5420e8cf70fae1f546d781f50c6a371a96ad20908362d563cb878b0faa30f41db828307790fb61f583ed06be0d6c1ab829f108b0a744228b5525aa37f475a8293051a3ac41648ea696ab3adc70a8b5525bb06b47254b55859a0b2c76b82891e5921163eb87d916aa3adc04192091d22072c0d481ad01fa392c73880cf02be2112904c1d32411211696c805b00ca207c410894d129e21b4422920b1dee4b6c72582cd05963b5c1398f2ca5b706c408c8e70a5b300c40198e4b036239c25aac29d0fb24b4c96a8b5525af073c2214b558faa3ad41e383d116a94b5696981d5259e48bc91b8f28a5a70c5c1848008a5a306b472152cf83aa48243cb878b0fb20c6c0048317245e111c1dc81ad04f2497a966c7d5062e152c965c7610e9d4b26422894f10414b1e1ab83eb1152254c49f87c6a58b3ab437c8ebaa30f461c6fe52c386360024960c3170faa155495a52bf8faa4ad295ec54b01954aee18d8009062e1f543ec81cf088e09bc2aa8752a57314fc90252b7818e4ad63a986db0e9d48be3ec922ea56707641d181528d6f0d5c35b52b1816a235c43d52a3929a21e292fd25f254638fa957c7d70faa46e478d524f810a0c3c3ec87d505820b1416381fd249d4ab6224832ea55724f443852a79d0e399c70492a182be04f294dc0d501a237c292fc2cf05963b2a411c93d1045484602f92a0900f1f5c3ea85412409028e02e80b524d20512004c1f90fae1f5400492050fae1f548dc80a28fff036405a40a3814600247a640a3851e028a35bc37723a60faa191c9531151028e92f805f0d6e002419180ad01460bdc3eb87d5053246e474a8edd1c3607fc06a80352536201c908832b064e1cbc224825f10da1ffc40f806502c63e040e79248a423017c3ec888d0ffe21b412e838f2421201e06a805f05ee1f743ed87731efa14f43ab832b111a22443ff8807106e21b4411825d00ca04d44fc80b4a5370b1c164921f1e354926075922b8cea07ea906c47b0a6938e603c82cf011d1ade00483230fae1f5435b8803a3723a5235bc1f90f161f543eb80ad014600243ec86b7087e0e3c3cb8323077238e402e91b900fa0bdc77e8205241621bc401887b054a0b241478edc9c731f5c3ea91b91c713b1e06384469c734a6c78d46b78012116c4e98f4c8013002422d86b71d8e48ac10280ad0df2017c03f80a305ee1f643ea843f071e482c437880310f60a9418f8cf68d6f02b491586f9241a0024763854100fe028c17b86b7037e492416482cb051e3a9c0d68e38a54b1f5467b5249840a017c3ec82a510f221ec3ff8803111a21bc9248326a4bf1f641ed83cb087d1ade102805f05ee1f643ea924f016a0b2441d880710e2202c90586b7071e0e4421f83dd07a22edc6f58377247b47843e3522b815a028c191807f0a823b1c004920d247a4aac952921f2456017c17b87d9039e48c422d80c9087e0e3c92f81ad1c7e0b3c953525f80fe1f5c92f8ead016a20e441d8803100e216c4288195028a18842d586631e454aae90f80cd01b203540688f1d1c1238fc0e7845b030e0114954c0750ade07ea952d21f25524a9492f52a9a49e07fc953c28f1d954a9690f81d523ee03f4733805f05ee1f643ea845b035a10fc71f838f0072022c415882d0ffe200c436888f04c60cac3978b42a47b00243ef87dd247a4a7e14782e4a47b0c8c0fc929aa41b00240568323014607e4906929b1d0d48363ef87dd0faa0a7437c828f1d060b9494f481390f649c4195400986463a3c0fc8323247e03240e787d90f161e5c1dc843f0012071c3eb920d1eb100260fc8323247e0c3c3ec878b0f2e0ee421f84491d8e02b42a0807f01460bdc3eb87d50f2a3c5437c80091c8e06b475a80f7102646047ac8621247a0354708804523363d542e58d758b5a35d291ec05f2479204e05681f9064648fc1878f150df23b1c2a0807f01460bdc3ee87db0ee63d4406c875710254a8e1648e38a35b011c8d64ec783f23b1c77a52a180660192763c0ad03f2028c191929b1dda1be43ef87dd0faa0a3c1728ec7253f0b245a151e3a3c61f1a94dc30f247d4a6614c8e04a47f1f643cb878b039e48c41dc8446864707e491f8322a40b46e477e4d15929e20b24f4d2050655274e3ea87d723710c8e05681f90646345405187d70faa46e44f482c91dba0a3c7a64813840a017c3ec87d70faa36ac64c929b03221ffc05a888d10760cbc403844910e210fc194c38f24150c8e68a81d92412499419186b5014607e405687dd0fb61f542a086f925323aac02f832905920b2c7538e35052237f406a89d310261dcc6f4481389b6151c8c184bd0982) (q (ReplayFast.packedGroup 6 0x304c05185cb01ae018c8dc8bf109b23df2196c131039603143eb87970f161f54755923f03a20ef477b8f09065a48149a0c7d70fb24c8420e8c80865b074478492b9018a04c491f8ef703963aac03d81bd018e02fc02d87d70faa1f649a08f0d0e9e1d549a18eed058a0b0401582c70a2e3bf43109345068a3bc406a82f506594d163eb8cdca6870314098923f1dee072c75587d907ce078462a534183a23c240628131247e3bdc0e58eab0fae1f543ec93411dda0f9c64092058c4248129a0c1d11e120314098923f1dee0c0c95c81cb1d5601ec0de80c7017e016c3eb87d50fb20b14160802b058e145c77e862119ba3bd42328ef101aa481a99cc05b267110ae1f3842aa67f208c448520185820b1c99b406da40201b299ec031006e4cf4725525d818a02fc3ea87d903fa081492e533d8a4e3d7a99dc05b00d94ce601a8064a66f00c404553359e4a4bfc774533380b6495a998c2fb05e23cb2919c05b246538f601880331c7a06c473252b98fae1f5495c532f86063c92996c7d70faa4cae8dc8f60a653031c06293278faa4c963618752a44f016c93c88fd10ea09740088005244d49e602d882710aa49e2991c54312593b867708262a6431f5c6105233a46620da98fd30f1c65200e3eb87d50a7e200a98ec2c70116392a98dcf2d07263a2a98cc7d906124b5298bd26b10b9235e00b80b511ae200298ac83f0546220647e8880a6234c4476152ff841e4bfa989c1db0b720552988c3e71e494c3e04087d50fb20b64160530d86164c2e3b1874ea6134a4405a5307907202d291cc3e7016a48e40c953059e220f9c7965303810a4b42980d2e908a94bfe3ea87d9010a0b5c16152fd80b6033c045806725f7208c41752f987ce0a8a97bc7d903aa4bd61848442a5e701f415152f182ca058c72e52ef860a0b12968c7d50fb24b42455c95111554bb644088fd10654bae91b8eb0a5d3250c45e52d1842a0c3416252bb9102005c94fc8fd1019475e3b3874e9033206447448a9a3ae22a24a1c945128548be41f80b4935f3adc9048e9091cf482475a487992a2239a1f6c35706f10a1e14383ed245e21e44d752518532385276bc6db0ea521e6975925124123a4402e8f2d0fae1f543ec81cb035206b4013802901fa392c738807901a200e4045882d1056253c4a68839111e21e476b82c501920bbc188851706563db47b087570a823d8c05a9181038e3da276bce4b00f23cb478b82f1054a08141008ef71dae09d47a3525d858a3c5a928d2090fbe1f6c3ee925d24a24b4494f846b035a0a3c1765251a5d61f7c3cb878b0fba0ef41db826b24a209d417292d0a4bb4bac3ef87970f161f7496892e3077a0edc1359251257526be9178eb724ba26bc971c449259f4b3c8c849af850e48bc75b925d25a20fb475882f50fbe1f6c3ee929f08d626bc756926525de0b94755828d040a37f415280d5236721e48d98326935f1f6c3ef83ed245e3adc92e929f08d60f6c1e889af018a1f541868eab176e2ad461e83931cfe054c07d92e2a53f1f543ec92eca4bb26bc1f68eb1245e3adc17a82870f2e1e2c1c7826b1d560ed41e083cb24ba0a7494f9190a5c31d5c64c529f8faa2edc55a835707de22a44a9889725c20de292ec05f1d5a4994102925d241526be9178eb707da0a1c3ef87db25e23aac4d7929f08d60f1c97452f1a5d64944977c7df0fba4b4417282751d694bb69678c50a53f0a1c1f692eb245e1f7c3ed8257135e11ac1e383db253d4bae3ef87dd0faa021404082e912e94ba63ea81cd1cfe0e4c61e529f8faa30f41f6922f1d6e0a1c3ef87dd0faa1f641c98b431cfe054c01382c5253d26be4d7919093eb028417649afa5d648bc9748eab07da3ac475b82870f2e1e2c96783b5079626bc06680d501b203440fd8dfd1d7a38d494780810ad926be967838f00be0bd43ea89af084227d444a887510da23f44a6883f111a0cac3aa92ed13e602d2976c7d50a6e032c3a780eb1d8614f475e489580be1f543ec8894935f017c3ea87d9135e0c9c448893d10e22256905825d112a3ab2975d22f039a4ba67558eb70f2e1e2c3ea87d91cfe0ef41c992cf179148be1f6922f25863ac296fc87104b94aee13a82e4a45f4b4c3cb878b24124b7c0ea922f07724aec79452e788b23ad21f6c287246e0fb2972c29507710fb68c887970f160fb475b92d1067a4b3c14a92e6a5bb0a541da52d18faa2d0a967c7d5259e107467b52cf8faa30f21f6c29507d948c660d863717f922e62268845917222a21f6d2090faa0fb419e8b4287db1f5467b87970f160edc8c887d51e8e107461e4287850e46421aed1e106ed0a7e2ba8772850f0b1c3cb878b050e487c14f835d24124b7c96783b904fe4b4478882cd04f23b3a1aeceb5053f0a1c9699230850f0fb41438f2d052a0fb47a34287850e0fb475b92091d220b1c5aa8f17053e0d744548953112e0b241658e4b036239c4078884511b30d5c1bb428787da0d744548953112e0b1c1c7835b11b24b7c5aa8f17050e3bdc7a3827504f63b5c1648f2c850f0e3c96f82c716aa3c5c14382cd25b94b6e7b085411ed92d5604187d50fb22d52143cf4701060b1c3ea87d91dae0ddc14682871c2a3cb496d8e4b05963c5c10782c2a5b7035496c92091d2206c473880f102be484496492daa5bf1f6496992d583aa111a46cc38f07da) (ReplayFast.packedGroup 6 0x4b441628efd005607f410783011dba02d401a8837112a253435a84748c331f5c3ea91b90c314c9e411887c8c33186430f8f82a36b0cbc8da920aa63f03540678e4299371f7c3ee87d50fb2021416082c50196083c64d53098eaa0cba8c2d309011535d606e80ca99370384176492d8d6a2252196c54b0faa0c4496540638faa031406381cb125a035406780d700c63ac471a8ebd0a3a475c98f4063865a031c06287d70faa1f640e781d113a6326c99380631aea3da47c18f9b07ce112a6bacc9b0fae1f646408063018a031c19693271936274c0e881cf039a1f5c3c587d50f2a0f9c7488f6d1ec21be48c285cb1aea3d9a8c2c1cf018e0cb449680d501ae018c1f38f6326064d749824063818e0cb449680d7193607440e693030fae3a1c7918f1d00c635e42d68f2109b223de36384c080c70cb449680d72606074479181cd1d0e03dc78e8c9b015206f402d87d70f161e542d585cb0c92136447b8d19127a018c428813e993724b406780d713a607440e781cd065a4c0c3c587d90f2a4cf4997935907ce326c7c191850b963e042d68c74a30b031c49680d501ae274c64d8f7d26ba3cca64dc1d1018a031c196892d019e035c993934926064cbc0e7933d07ce07349ac87970f161f543ec87950c421be49af8f93230a058c52481e503ce314464292e30bb20edc1e78c9aa6bf24b406b81d11f16035479f80c726bb02e426c86750c814d6e1f38c80a6b34d2c719851d1d314aee02d803504024aec15353579d223a549aac4fd0a094d4e27f92aea6a346e47b0934f8df2140a9a6c84101694d2e74f86211d294d267cd8621121d4d1e75185411d294d0e9a182fb05fa4c9c7b65343a6063c5c9939276a65b49dc996490f8fae1f54487533d8fae1f547b491b90c423d82997d2af0c423c8a996cf1705fa3db2994c0b5106e253440f8068925b0cb413f892ca63f0cb498181cb24fb0a1c9628ec28a0b1be4282527785f64cba912c94d11ba15828c8c82311bd13f617d83e7002600540cc84fd054d24b6496832d05063ca2496c32d26520cb498181f9254a072c93281bd00b61f5c3ea927723223b0c98881cd03a23a8c7cd80f7125a02d441c894f10b648940cc519180b6072c19681f926064a9493b87d70faa464493e86f9263e4cb493d531f8fae1f542a1931ea65b0f9c0e5832d260649940de805b016a20e44a7885b039a4cb407b8192a65b274c74a527da4ca06f4756927d039a074405a8e871e4620e44a7885b24864aba8c8c7d70faa0a1c8c881d11e4636bc31092aea3230f9c8c8531f83a21d9a93bd30324ca06f40e88eb71eda3c5c7b49205016a20e44a788d324ee4cb2985c83701694a9699882f51e2d497690180b4865b073419652178fae1f5429f927aa407480c19752058fae1f5429f932a9007200c18083031ded200e78682ff1ed91d9e8dc8f8288eb207c23a46418ede15fa225c6f918f50cb60e8832d039606f406280bf00b61f543ec8e7f1d0a3a7c03d844b1006190474382c500561d9c7518301240a225406a80cf263e3a2a902c0c70f161e5435a8999898612f426f85ca8ecf0cb40e58e7f03a23a7c05f80c70faa1f6406286411d0e3a141608803089601ec0de805b0ea61d3c35a8767112a0bcc1a08e8a912b485c12f4641865a074474f88031d0a112c0e58e7f00f606f406380c500b61f5417c86411d461d4c3a786b504be21d447e883f016a1d9e06a80d71d161d9c74c4641865a074474f81cb1cfe1f5c3ea89d31d2a188437c8dae8897031405f87d50fb207f410282c51d0d0cb63cb878b02620cb4225864108360ef41c981e117bd19060e589991d6e0cb492e81310f2e1e2c1de80c503a21904225805b240a07849528f6d26164c6c06a8894a617031c3ea80c526154a967a381cb1d6e01ec92e8131037a150c952829526354b7e37c8f16a54b0c0402d80d5016a20dc41d894d127a2234438832f04be1cbc952489585e6031c06287d50ea61d3c35a875504be46d4197463f8e5a0022225c1310396031431f81d1089648fc75b444b818a04c431f8641065a031c05f87970f161f543ec8999077a481422582f305f20c0444a931a8897497403d81bd018e016c3eb87d508963d8c06b853b016a20dc41c883b129a253c49e881f11a621c412f86b523723d8431084ff08da001c23ac4bd098a01a2225d2051e8e0e541c8925d01ee04c402d847504be21d447e89d31ec214fc2254475818e1e2c3ca86b509b613042e586752339112e03d81bd00b620fc40680b501aa4cf42258017117611cc23a893592a224d43bf52058fae1f548dc8f610c42308244acf171eda225416049998262031491f489586821d3a320d23f1ed118fe1968131039606f406280bf0fbe1e5c3c587dd0faa1f6420d82ff07260ef431f864103a2225479f80d5244e057c73c8bcd07ce3c8c16282c1036a083c1764895852a3d62320c1d11d8118fe971839326420bfc31f81cb037a031405f805b13324b7c2d686411d7e481405a883b127a21c444a52df933218ec09881cb037a016c3eb878b0faa1e5460985cb23723aec29f9205016a028c41d8011127a4b7a902c7d50fae46e40e580c70172031406a80cf01ae3ac471a8ebd261e19d426c92c50afe1d9c761463f826218ec99081bd0fae1e2c3ea879500f603dc31081df03c628e4616863d0c7e)))) (q (q (ReplayFast.packedGroup 6 0x20dc4a6881f00da1f5c3ec8f6726b61f543eb91b9038201ec03192010c824abc1828474a4033e2c79180ed26a519060e0806d00c61f5c4ee86450cca03a406583051e3a48042628640a40301b403d863e9ecf070403d805b016a20e44a788d310f6216c036933509fa243a496c1c1096201b403d805b0fae1f543ec80c30192155440180b5106e2534415854719020f9c78e9201270d13f627e84fe89634d5c49684b100f6018c02d87d70aa6198c98685ab10063d9a9b8c94f11a524b649693578a6e14f429c930d121d24b60e084b100da01ec031805b0fae1f5449686630b564c3440180b5107220ec4a7893d10b621ec469885126fe4de48dc921926b24d5c9b880e926a7021418280ca925b154c258463fa6f613fa258c06d00f6016c3eb87d509624c7431f8f691dee070c8dc8f61261a200c05a8837107225344a7881f11a613fc236801526f61314496531d8fae1f5429d85390ecd18fe258806d00c61f5c3ec930d100618fc64089dd07ce3bb418293728c7f1f543eb91b900f6070402d80b500da1f6498e935326b620e44a788d300da01ec31f5353898a01ec0e0805b08da0054496c92d09794c7641c894f10b60704036807b271a4c749a7c3e7032d4c763ea87d7237220e44a788d3038201b403d933526a60c1427f84749f13016c05a8837129a207c03480051129394e1a380ca896301b403d805b0fae1f5406180c90a6e12c47b481c3237215547b08803015a02d441b8839129a253c41588d309fe001c7298f05a69e3c5a729c7d50fb24c3c98e82c0896314dc036807b00b61f5c3ea87d90382155440180b51072253c46991b909624d6c31fc5590fba13fc72992ae8963016c03685550a6e01ec0e08803016a018c41c894f10b620f449088f90faa1f5c8dc8f0509621334262883b127a21c423680150c7e16ac25f86b504bd18fe0e0853726b2192474f8f930b7a18fa782c1c10a6e01ec7848efd0c9219142d586650cce490c7828e8502f23e22258c7d50fae01b49c693911b5e34642588da90e5e1bbc6d953919072253c469853700da01ec27f890ea71b20dc4a6881f26f54d0e725930f1e2d3e2605e87970f1605640fd84650769394e98785308c7f1e5c3c5863f02b605540be83b48c7f070403d861981de0652036c6191ca601b406a80d7272a48dc9c6406d8faa3e2431f806d26860c4c99281f88c7f4e8c9d0863f00db01b430c8e5327214e869d1872d1ca61f5c3ea93a125b746e496d53a39f12394c056939b26854e7e3eb9180a6871864729939500db3e24729806d270a02b429e934303f23cb417b939ea68701b418392371ca63e240369385015a14f49a1939e80db394c03680ad0a7a4e8491b8008a743200c9cfc6190fae018c7c486630b56394c03d805b1ecf48642db8e911ece03dc0df8163273b02d4934813e80db3e243ea806d05de4ad2036ce531f121f5c3ea939b00da46e429c8f60a7371f549ccc317256901b630c87d700c63e243318e5300f6016c90c85b71d223d9c0df8163099a01b29bad375272f020429853958fae46047b15393875e111a9c8c7d7230248dc7b1538b8fae1f54946c0870a2d3e262a986189ca7186403187d71f12033406a80cf01ae4e349c583e71ca602042a9938f13a646042a9841b0c761e5c3c587d50fb23df494693831e020ef41c9930d17921be47c7538f860e032a729c7d72302394a9c6c7d723023cda9c5c7d723024e1e729930f1e393e264e98f88a6d31f5429e9369121d4dae264855e9f134dac1f381c10c3201ec031805b0fae4e1c29b86630b563e2490c85b71d2a3e0407b8163027e4e26428893d10ba064a7c4c61926d64e1c3eb853707ce150429c84fb1f124e149114f898fae018c29b865f0cc6106c31d80630fae1e5c3c587d50fb248642db83bd25c631440fb918114924e0c0b18f88a70f4dac17d81c10c3201ec031805b0fae02d441d893d10a2187c90c85531d2a198c07b85ab0b6e04fc0b18f80a70b1f549b4537f8fae018c2a986630b56016c9bf85b701ee04fc0b18f96a7074a3474c538180b624b29bfd2191d454d660e0807b26b14df63ab8560a6f7016c0038068a6db15242ab8f8ea6d71f5c3ea91b90c321f5c9b6936b0a7a15048c08f7ca6d74db418181c10c3201ec031805b0fae02d441d893d10a24dac98192190aa63a1c33180f70b5616dc09f81631e414dae9b6830300f6070402d80b5107624f4428861900c61f5c9bc861f2432154c9b58e94a6f3018c02d87d72432154c742866301ee16ac2db813f02c63c129bbc05b26363cec745816302854dd62a9937381d2032a9b8c30300f6070403187d71dda48642a9936b1d0d4dbe2a48662a6db18649b387d71f0a4db429c9222a6db3c9404292d11e1a106c40181c100f6018c3eb92190aa63a8c9b5c66301ee0e4c2d580a2a66b20ec49e8871106e253440f8f25010a4b44786841b1006018c02d87d50fb24cd418281ff26720b1412e815d004e0e3c1c981531d454d9e3ea855726ce4da618a9324a6cf1f5c03185570cc607049ae9361243216dc9af8eed1e423a1c9b2c16326c70e4c913536185ea0bfc778535f8faa0c4495a535d8aae4c363ea930ca6b303dc1c980a2a61f0c149874f6d810e3db29a4c47b01be14d27b6c54501da032a056c0ad1ed94cf6332864688eb016c3ea87d9010a) (q (ReplayFast.packedGroup 6 0x4a0440180b5107e23f4491883d124223e441d893d10a211d403680630c7e3c3477693791e02151c7848c9b0c92191405d85ab0cca3c6231fc619260a01ec02d928110060cb423a806d0fae1f543ec9297263a021431f930901921ad44878daf0e5e36cc4f486ef058e12f401582c2921f01ec02d80b5106e253440f890f274e460c0348f7b098a132c26093ab1f2d4c76940861908ea01b403187d7063219044ee80eb01954a5e3eb87db0fba1f5478e87731f1e4c2494b9356a613021405a8837129a22343ea87d9100e22541c781fd26820b0c16383268c7f021419687d50fb218fa965c2c3058e27a231fc2c50c7e0b02940c619260a11d403d87d50aaa4a049989309263a3bdc102938125954c7603d805b016a20e44a7885b00da4d3a984c619260a01ec02d847525024cc405a883b127a21c441b894d111a1554196806d0faa3c047b1820524164e041c7874926824c22940c55525024d7c78b5281a50218649828555065a0bd49af92af1dda1d8403d805b016a20e44a788d30aaa01b43ea874924fe4e02982c1c1272a3b82965c7610e914a0619686190faa1f647808f1d1ec60bfc0428311058a0b040e0863f83fa0b1c9d4432d88ea0cb4004832d0c3211d49668f36865b186423a8f3700da01ec02d8f2d03820cb47a18303016a20e441d883d107e253c49e892111fa216c43d88d310a223e4491863f25024c0c9aa8f10a503151c7968f430606070403680631de24ddc79f93510c923c442d586451936199405d8f199e321d5439d84db0d6a130278cc54709b615fa196c4750c323cdc3ea854b065a0c54965432d88ea3cb40e0807b00b64d8405a8839129e216c23a8f2d0382186479b806d00f60cb498281968c3301b403187d70f2e1e2c3ea87d90c3214dc29e8539263a243c9b4939b237248647b08efd26ce0ef474a897d87ce0e4c5e1463f8fae1f54940461988ea3c64004855908ea1f6c3ee8f190ee601b431f93a31e321864981932d00f6016c036855908ea1f6c3ee87730c7e4e440e080b51072253c469887b10b64e3230cc61900c61f5c4be8f190c7e156423a87db0fba1dcc03693a51e3218fc2ac84750fb61f743b9806d0fae4dec78c880300f6016c05a8837129a207c30c890f1e1a4e9c03484c5099a13247cb8f7b08f212ec9d5c5ab0b7a4d6475153a780f6016c05a8839129e234c036800709fd186631f855908ea1f6c3ee8f190ee601b49d39303265a4e440e08618a7231f5c3ea80ad1e2e1d5c8dc93908c3301ec02d80b5107a248447c8839129e216c9818f1900da018c2a9861908954e9e2a98ee10faa1f5c0368f190ab211d43ed87dd0ee618fc8dc88030192030c03d805b0fb24e9c0568f610eae36ac4f486f9058e0b0478b53a780da3c642ac84750fb61f743b980c901861f543ec93a7058a0b040fe82c727524e8c78653a980f6016c05a883b127a21c4036920704ba0e3c9a053a780f6016c05a8839129e234c43d885b0ab211d43ed87dd1e321dcc03693a3271b243c27e8f248c7f156423a87db0fba3c643b9806d00f6016c3eb87d51e5a3d0c9c681c123720c0c04292d11e6602d4778883b127a21449d493771e7e4e9c31f537780c61f5c33185c50b5616dc9bb463f838201ec02d8303016a20fc47e8923107a248447c8839129e234c41b894d103e01b4322873b0aba18fa9d4c475010a4b447788303038201b403d805b0fae1f543ec80c9058a07f444a93a79b5e4e863978db29e334b0478c937f8aaa4e1278cc0630fae155478c897d838206fc770897d1d213c669bf855500da01ec02d87d70faa3c6477b91b926be0bcc7b08f17016a081441c9381129e1d2442d88d30eaa27a428182a1032d3c6603687d70fb24d6c9bf82f50aaa4d7c9d086c1098a132425e84791e314dfe23a806d0fae1f642aa935f26fd4e9605693a38eae4d5a9d0c07b00b602d441d893d10e220e44a7885b106e2534446881f00da1f547768f171f1201a435a8003000a1d240cc825d0eaa107419753919ec21be46d5538d8fae1f649bfd30519014dee3ab8db2a6af1f5c6d953519e0a3cb29a3c0c901861f543ec82c5058207f4163924c8c834d1c7828640a68f151c78e53358aae152c7c552df8b56016c2e285b71d0e3c8407b8163027d112e3eb87d50fb23c8c7cd91b907ce112c7c152db8102021c2984475a46e11d2921c7d70fb23202900d35101591866981807b0fae1f643248c810c8a16ac1f38667255e490c7908e8702f218640aa4ee18382070c7b444759dc211d49818f151e8e475e0368f058fae1f649ad4ee184f611d691b8474900f3b8405a44b185f2482a23ac7d70faa12c423a8f63100e14dc49692da900f12c423a880713ab4e547b44807896211d47b180ed00da01ec031805b0fae1f540e18807125a200c05680b51072253c46991b91ec2275406583051e0927563eb87d5010a4b7c4ea492d8faa0c2c8eb4807896211d4320c5471ec511d6258806d00c61f5c3cb878b0faa11d429b8641261a46e490c83bd268e24b44038f6787263082496c7d7244519063eb87d50c824c8c7cd85410ecd190629b930c88eb070403d805b08ea154c9868803016a20ec49e885126f211d4258855300c64c3440187d70cc616ac31d935923024e0a23ac1c100f6016c258892d261a200c05a883d124223e441c894f11a6) (ReplayFast.packedGroup 6 0x3a7c73c88fd0726057c93c4e359cce38d47434f63a6c201b403187d71d623aec75580d51ec6198c2e285b71cfe3afc0e293649ec701b49af8ead040a0a1c03f8eb101aa016c3eb87d50fb2029c760921727021d243aa89e90542185c6404e999dfa39de74a8e731c6b0e4c0af922699af06b498f4475a6624a94788419788ea3c0474c8e7702be4842030c06d050e1f5c3ea8c9b00c202b40cb86f92655065e0308197060a3c5a030cc9b00c61f5c3ee87d500c23d8c981830719ae38d478e8559010e145c9a4938e9ec71f5c3ea91b91936200c030806d050e018c02d87d70f2e1e2c3ec8f97010648240d48cd7077a00a407780fd060a3d8c33185ab23ae480437c8efd1d2a39cc10285b7072600cc0af8f8102822134429894d1242210c439811b04ca169435a8f6f240b135425e5201a4123c6c74381c52369475e02d8ea31e4a3c340e28393243a0cb27b1c3050fae1f640418063035203f4077920900da0a1c02d80a71ec646d49578efd1d2a39cc102839302be2f3409e82a110a62b74490833510e631043978264a36b1f5c3ec808300c606a407e80ef241201b4143805b00fe150437c8eed1cce3a1c0af8393027a214c490883d016a033c8b0c1ad1c7d3d8e03680a70fae1f640418063035203f4077920900b63c947cd832d00fa4c8c4298921107a3d8c05a4f9780c61f543ec8f1d010a0c141608f7b867e032a7b1c0cf24413c76036927c80c309fc0304e3580da0a1c0318ebd1d863db4962406180da38d478e80a70192030c64d80630fae1f543ec88031ec648240d4802701de03f416291b900c2151c23a4f638a8e3af278ec0c9018601b414380630fae1f543ec854926da153c75e8f7d03521be401382c51e3938d613f806d0aa6029c64d880301ae032406180630fae1f543ec8e35241206a401380ef01fa0b148dc80618a6e01b4143805b00c201f405a883b127a214419686f91dfa3a547968e72865b016c7518e7d1e5a3c32030c5370192030c02d8061065a3bb4743807f072602d493492a69c6b035c29b80c9018601b4143805b0fae1f543ec8ec323724b1475d92ff261e0b0403f8ea71c6a0b1c05a80352522023a7afc1c51d463a5479bc6f91d0d3cb61c992a09e331f7496d4dab85fe3bb266bc08326e5326e2aa930c948302d49128836925b00cc30cc15f00c9112e2a5892c832f01b403187d70faa1f6475b8f170106065a196c06d00c61f5c3ea87d91d763c6c0cbd2870351029e0e281c91d3e4824760406d80c60cb406680d501ae01b4053931f1e6e020400483172579029e91b806d865a0354036844b26a2112c031806d065a035406780d7014e065c06687d70faa186472580ad010214747b086f90a8e032c1988339066e2c946d58cd71263114446088c3126245824eac931121f230c46084548c3301b4782844b80da0cb406a80cf01ae029c0cb87d70faa112c7a18daf0c32460c6d48f310e5e36cc26d86e71a32368c47bc4931a9118663eb832d01aa112c06b806d019e065c98f8547019a136c36d857f1a3219d42938f3b09963cc2225c32d019e4d0c13f832d00c601b406687d70f2e1e2c22589dd01960cdc96e8640889701b419680d5019e035c2a381978fae1f6479b8f6326b64e1a053c32d01ae0354066806d00c61f7c3eb87db0fb218642a5892d08964c7c796808107ce032c18a8ef1014e19045e1846b26360f6c0ac8a4102a616f407d8f3b02ca39aa053c0630c32152c496832d01ae03542258f2d07ce01b4066931f0102032c18a8ef1014a029c0cb4619865a11d606b80d51e6e0a547a8432d88ea186419680088c7f016c8da432d865a18643ea85372731186619686190c7e48144ea463fa3ae18fa0cbc07b00b60e3c905887511fa21840cb476785962b8a320d341268918fe19687d70c7e4c8c320886d0a8246043eb87d50ecd21b63eb9212907f0f2c1da4641865a18643eb87d51f1e15048dc8f7c8c7f0cb431f8f17255e14fc9b38f228c7f14dc9af444b9e6e3c441888c9a865b11d4225832d0011141602d9346865b112c30c80630faa1f6418b84470c7e19042a5875304de1f5422583170c32018c3ec832d0a0a0bc431f86410a961d3c3aa8443089201ec02d939f1e12070c92e4641a6fe3c0231fc32d0a0a0bc4031844b0fb20c5c223838f0886112430c807b00b61f54905887510da23f44a6883f111a02d419781c30eaa4cd43a7450588960c5c1968619259a018c3ec8447071e110c224805b0faa3c7404292d1243e0b1478082c703fa0bcc926444b865a186423a806d00f6016c3eb87d5260a141498192a5016a20e44a7885b11a618fc2259201260a3c62225c63f0c324c1403d805b065a11d42829303254a02d441e892111f220ec49e885100da3c5c78e86410896136c47b444b80da16ac96f8649089518fe30c930500f6016c19684750a0a4c0c95280b51072253c42d87d5062a243c7af863f1ec53d7e0368f1980f64d3a487c31526061f5478e863f8a964c92282c619260a01b403d805b0fae1f549408803016a20e441d894f127a234c438863f23ae3d8c77b80ad23723d8440585050d6a11bc8c18f5e8c7f1864982807b00b64a0440180b51072253c469806d0fae1f5431f8f631dee46e47b0890f23063d7c23784fe921f02d441c894f11a61ad493f88948c7f1864982807b00b6))) (q (ReplayFast.packedGroup 6 0x3b82036d26500c2023c072927d00da018c3cb878b077a1f641f380fd1dfa3a541c98bcc81fb0f9c3cb878b077a1f5c3ea87d901fa187c63d880b0df20e4c78642898c424d2c1c98f0881fb0f9c3eb87d50fb226245e18bc90c42202c37c80f71f36154c33185ab27120512036c0e524fa1e5c3c5808f077a01b403087d71c123c5c7768e8700be03dc1c980fd0aa6198c2d5814510a6248443982891d9607fc12e40fd8fae4cbc61040e580c20c2c22582e11bfa03942aa80fc85c3112c185808f0fba13f42aa937508960c2c3ee850501ca0b82282c7970f160ef403087d70fb238146fc8e15230e25f227ec44b061601843ee8e0901ca1554170d3970195023e0478c9b05c249f21d7c33701950ce619c80ca85c30a5c0fcc0610fae1f543ec8e151c3638ac1f386f918f648648c3419791a621ec42d862100c213f470a40fd9e32032a056c83d124223e405692191e4502b60308e0902ea3c6c79285411d5a1f5c31086450c922a742ed8f2109c24a3a047c0611c120a4c78a406d80da0bec17c8ef680db36ac78b4063852e3852030c061246e018c036819700c1018e03092c300da018430c81f900c6023c04183130fb2110c22381f10196155c1d780ad1d16071c79f408f80c201b403187d90626111c1d79303015a499c4268f1c80db018403187d70faa1f6407e808700da48240d480290a2e032491f406d81fa021c04780ad014a02bc030806d00c61f5c3ea87d91d563ac41708ead061e110c22382c508920e3c01585050a2d0b86047806d1d623aac07e8061001202b405280af00c2018c3ea87d9062e154422184470e9e11241c787550c7d03f6170808f00c203f4004480392422122170c08f015a0294057806100da018c02d87d50fb23aac7588803010a487c18782c5058e110c22381fd05c1200e03680ad014a02bc03080630faa1f6478e8ead062e110c2238449071e18fc3aa85550e9d065e0cb81f8815b274c03080ad0c3207e496080608c3348dc03040ad80c21e5c3c580ad0c32482466b92f7263211641dc461981aa018403692ea815b018405682ef0c32482491f46198fb2018403182ef088601b475582f325ce3ac207ec06124120c5c91f40ad80c202b49699209247e0182056c08f00da3ac475d8eab015a14fc29c8ec1273e3af2056c06d1d7601fc030806300b61f6405a924f10763c74756893d062e21c41948446811f018403680630f2e1e2c3ec83090886111c22c88e7077101863eb87d5011e4cac036808f135e3adc3eb87d90106018c0d480fd1ce2057c0308cd725b20a1c03f86191dee4c0c78b84750df202b44019333038e3da4426c5572709200e29b93848c3301fc036808f135e3adc3eb87d90106018c0d480fd1ce2057c0308cd725b24844410894f105a06b40468e4a811f1f5c3ea91b9011d065e2a89384811f01b41438197011e4c0c78e92091ebe065c04793031e3a1f5c3ec808300c606a407e806119ae482493b805b0c323a547398f1b0066057c03e9233016a14dc9b493231efa46047c14619832e023c9818f1d0fae1f640418063035203f40308cd7241249dc02d807f0c3202d429f85410a72488c7cd461980da0a1c981880b00b620dc4a6881f0c321be44968e668c3320dc4a6881f00b624b473e408f832e018403687d70fba200c426808f014e4604196c1ad0a61023e0308197100621343eb87d90106018c0d480fd19ae482474c8197100601844268999011e14fc2a0853910da3e3a047cb5500fe1f5c3ec808300c606a407e80ef19ae482402d80b5106e20ec4a6893d103e21441968e35011e38f474286191cc9023e03f805b016a20ec49e8871106e2534446882b058e01b4143832b0e5e2254131800503fe0e4c0478e8305be38ca71ac05b1d1639ac7968ef093331f5c3ec808300c606a407e80ef241246d48eb484d80da018c7618f1d1d623aec755807f0a8221340e280a7243239fa426c0d5010a01b4143805b0faa1f6405a8837107620f44a6893d1242207c446887111f2213473f8393100e097439781fd2595213606a808500da018c3ea87d9109a009c07d82c3058a397c16380bb24220cac193815d02ca1d5c2248ebf24563af2426c08500da016c426933900ca3a9c0178037041e00b423c8eb8909b01b403192191d82016c0ae815302aa0e3c2d585bd04ba191c75f80050be201a2405cf371d45065e2aa93850aaa018403680630fae1f647b18083241206a407e92bf0622065c05581c50392029c7458e5d1d0e198c2db8033035a460474e8e3327064bc416584cd25f9065e03085551ec6020c904806319ae1f5c3ec81a901fa4afc18880ef26c2016c4cc86630b56202c7768e851cca3bf403e815f027e2134429894d1242207c41e81970169202e2aa87d700c601847b180830fb206a401487d510164a4c3a4480b8aaa1f5c03189990cc616ac0308f630106482466b87d9035203f495f831101de4d8402d86b51c6a202c03e820510ea4e0447e882710aa065c74a83930289065e3eb85392302065a4ccc0610aaa3d8c041920900c6335c3eb87d9035203f495f831126c2016c4cc8eed1c7a3a147328f0900fa057c95c9256933301842aa8f63010648240318cd70fae1f640d480fd257e0c4401493611c6a266474f8e7693331e2c3ca89989d3f081403e805b0d6a4e04405853f10ea) (q (ReplayFast.packedGroup 6 0x12c8be406380c6061e0368f46815b0c443a9406d80c24942031c07b00c601843eb81c126c2065c03681d1230202b470d8efd1e663e147be805f0a7a03643ab80b5106e253444688dd030e13f407181fb251219941514187a55a3cca056c063015a187c30c40ad80c6065c03681d10fae4604056831f03f215043ed87dd0ee64d840e0807b00c20ca4702929d1e02038c0c3875703f64a243328075098a158c47088b7108227dc3ff432980c6065c3eb806d23021f6c3ee8773063e07e414c87d7230201843cb878b1c3e1d5c19483bd1bf20e4c620432983a248620fcc1f91e510c7e40e8f5c854701d42628562815b1f6c3eb918126c2070403d87df089211ac056854103f20a640308e0524c6387c02f80b50eae480a144c0610faa1f647048e1f07ce1be497040ad88921f5c8c081d100c238ac7a18f0d1f1e0a3429c80d91dd2202c1648f2503ea0ca432f406d80c20c7c056819700c60184216828900da0a8c71382991eb10a8e2a0936103821e5c3c586210c3219041de81cd02ee0a6403d8061054603740fd81b50cca37d432280f311fe065445b886285471f5c4ec82a3253602ec05a81fb107a1994047c92111f21912036c063032e0a24056842d0fae1e5c3c587d50fb2145c0478f091e4621241f386f90ece141463d92e30c9201b2047c063015a1e5c3c586211e0a18643208eed011e19260e683bc8a2f018470491871e0910b69b081c100f601843cb878b1c563c347cd80e300be4c8c31086190c82061c146838f077a3ba40e681ff03f60974332887511fa218447d81950c8603bc2d58154815b018c03087df0fb611ac05682991c3502b63ed80630fbe11ac0cb8061015a4a6440e844900be10b414c8061230e0f1c28b8177039a1f5c54e808500c21f7c3c187970faa1f640a9802701f60b0c6fa82df1a920e2c08a8ba2885b15040fc9361038201ec15180c5053201848c38e27253602d441e8921116a23e42168649071e16ac28b817702b1207603082991c5507e603082991c1902b63ed80630fbe11ac0f0886d011f018c0cb881d10b61e5c3c5808f077a0a6428b408f8a82023c06e8081032e018c18c87d70faa1f6406580ad03f20f9c37c884900da31ea056c0611c12151c424408f80be018c40e819726c2070403d8061011e1d9c71f8e0901a2038c05680b490b701843ef87d70fba1f647158f2526223e6c146862105ca3ba441dc2c915c520760308e0d1de23c444be884890173c3402f92068a0b1f5c3ea87d91892314431086f91f350ca602f80850faa1f64064936d05820b1c8ff425f80be097a151c0850fbe1f743ea87d924820b020cbc19705450c7e70d82991e99065e3ea819706224ada151c7dd0fbe018c3ea8197010a0c443ec82c1058a083c17680dd0aaa032a144c06110763832047c06305121d9c4be808e85131f7c3ee82e90f2e1e2c1de80610fae38247888eed1e463a1c31083930c322b44146925e832f065c06387d5018a4ad20cbc06300c21f5c0cb8e1b1e360f9c14482a30aae197c8c088d28547018470d804507ce3bf402f8f3326c2070403d8f830546253c41c831f1efa0ca427ec1871e990ca6071881c863f036429d80b4854701ec42d929485133c6c79987df0fba1f641748e4f05962bb20cbc0630fae13f48c080eb123a25f43b38197008a01b4194861880db01144be83e70fae46049b081c100f61f7c3ee87d90c423c2402f806d129e20e445882a3016a1414144831f125a3d62144c0eb0fae46040e0842b051205d4954450581d61f7c3ed846b0653061c40e42a3808a466c3eb91811f261f543ec84fb09ba149c8d68f771cf21694632406d80f601b20cbc7d72302018c9b081c100f601847028505230e389c02f82050c3214fc0cb8177129e21bc45882a306521902151c3e7038201ec030844908560e3c0a980ef0332217c490887f05460b241478e008ecf0f9c0319361038201ec3ef87d70fba1f543ec82e90ece202c16580d115c625a4573862109f63c2405a820526291d9e03087d70fb2461c3b38df092fb0f9c3eb918100c21f7c3ee87d91c1a3cfc3108619030e0a341728ecf15c60b347218045036a45f48cd8e6b1e623cec2d28c5c923b03ac3eb918126c207040308e091e223bb4791805f0a7e188430c8187123a0184704807b1c7e034405a8837107225344a7882b10b6034403d8195051a000c92f808a925b2bb414682e491cf20f405a483b90763cfa27ec0630fae13f449688e710db3bb41f3886d1e1124b603184fd0fae2124473c5570cbe234c04747ff8a721ffa469c04501c61f740f7852d10a313bc03a484980be4d840e0808f10920f9c4368f8b0a722142436c6212485214603d8f3f01b202d441c894f00db216c0da806d1cf12126791883b8c420a6430c480b8fbe1f7417487d70fb2390c72b862115c6497c14686198fbe1e5c3c587db076a11ac32044fda6c2070403d80611c0a387c7048e0d00be036429c83e7040a02d441c894f10b621ec15182cb1be206d46fa806d81e6064a031c06300da07443cb878b09fa0ef414b851780c21f5c7028df9230e3d9a27ec1cd00d9018e030806280db01b40428305261e023c225c0ed0a8e032a170c0ed01fb152406540e5889614c2047c7dd0a6101b6036808f24fa07040df8ee124323a42047c08f1d6e4d74053408fa6ba) (ReplayFast.packedGroup 6 0xc5c8cc4e338d1e1c52715c7190e29389e8c8855e9c471ac44a84e1f8aa612ea70dc0a70329385648980649c230d5c1f44e0d894e1c9c2984e098a8e12ea702c377113222ec22649018ed2037448047698eda1da43f64e018c62198a6fec0bb0172110a6fcc4cd267537d692c88429be3009c12a4dab824a08dc0164cd78b4a046a64dc3170ea131ee08d8c4990062022608c7150d1e1a7412a4be388f2130a5e1c0d505962382571c20524964a8c12e82a7071e0f9421e49f78b561ad426149d9842609524e9c82300d1237646e88f0935f155432e492f81aa133449748ff81aa0bc416488fe93331e943d083e29313212444b4925874624924bec44903f525a6013815485cf1c7c17242e385ce1fac171481385e2204c1524953862e110a4a8c47909aa129a4a7c71d0fd925360138105070e09524a2c3e5089210f247fc201006a0a9499380648fff0b2c178807d11fe00143ff493d8e3e0ba249dd1fd00c924e69938068926f11fc23e879e9267070c466492f8eae14f42b0492d862e1112492d2b3020a46c421f492390d221f2490c2f3123b034401d82cf11fd0eee1dd815492370e0c48ac053025d244e41089119a2a0232484c4df0981241e06882f3007607fc167825d10de3454045490189f615fa1ddc7bf07690ece1d987910775002e03f800a8fff0bc43ff48ff80f249d244ac05f1129201e02f880691fb1eb496348fb80fa4aea31fc2f30c7d23e68d085ca91e701f497c48f181ae4daa474c2ff26b1239603c92fc91c71f648de48e180f24cda46dc2f9250901a602d806880cb016c032406b80b601aa033c05b00cd064e03d819284bb017c12e42a580fa0a920cac07b0329066603d8198811701e4045450180fe1402130c05f04c1099602f826484c7017c131414580ba051209fc05d027d050602e8140828701740a1413d80ba04f227fc07f09fd140e03f8502811b01e4046409180f20242153c07d054d145e0bb851691a7251449b48d1928a2442467c945120d22164a88884900b24f44024869927a21a2423c93d108d23364a6930a8ffb25343fe48c3929a2342460c8c31181228646188a09117230c44548c9920223a223bc92f08ed2316497891a916f24bc48948b5925e233a459c92f121121264a988489163254c48a4889916e249243dc8b711fd21d645b88f290e322dc470486d916e2332435c8fd1245219e47e886a8b1b24842c6485f924223e242dc92111e120464a788109003253c4004859929e2322429c94f10cd1dfe49d877e909b24e43bf484992661dfa2c6c8e50b192046471858c88ef231423b40179022005a406c80d002d20264048016900b201400b48019002005a3fec7fd002d12c602f84b08afb03dc02e857c908302148df483d810a470a16ec08505b920ee0739178907303ac8ca43898f4a0e221c5c7a507151c463ea8710858b021416242bd810a0af215fc085057d0b0604282c08587021416144018fb21002316c7d70c591c563ea87148c5f1f5c31746318fae18c2315c7d70c551ace3d186b28e271f5438947178faa1c5a387c7d50e1d0e1e3d28386871b1e941c643858f4a0e123e9c7a10fa5100e3ec840287ff1f641ff46338fae18ca0d4c4f9035120de3d291a4905b12048cf44ed809613b2030c0611c4520760308e0c9017018470a47ffa3660a923efc7270fd91f760e6817702a51e5607d812e8ecf07340b78e5a8c931a6c0164645913a190649788888c33035490844fb8a52462a274c4150e560b9223ad27110f510ae3b0831f8cea15fa170c1d10cc50a2632f86610b1e18c2143c2ff00be0704215920b10e224f44594281a1f60e4c852427d916e236a0d4d23700c5039641580a7929a2162031c2811e9a018c1408f4680c7018c0d581ad00fe063c3cb878b24120a041db82870fb603943ef846b05c2190427d80a7260611d4747805d038a06a413b925f1da639bc723803f01a246120d4c0e505023ca205ac54b0a61029e031818f0f2e1e2c9048281076e0a1c3ed80e50fbe11ac32084fb05c21f5c3ec8083039606a4077801b035a01fc3c187dd0f2a09f414493610a6214cc8c0919b032e13a405387d30b9605740f78e8f027a214c490883d016a0c7c0688e46863f3cfc79d85ad17c63042140c0e500c64824030831f1c363d847998e9505020a349b0805d1dfa3b741c981ff04ba21d447e8833035a393c27ec07901a20b3c01d808a863f0a6418f4329802e4a7c43a431f80c23854170c07f035606b490480610fae38346fc929b1be237d417a805d038a00e4170808b105a253c41c87ff016a387c29f91811c4d0b8603082c705962d5470442938106075c17040e580c6020c3eb87d9039606a40138329035a063c14380e5052e0c7a072c29301c90ca63ea87d925dd0a261448e8e863f018470840e580c21f7470d8e090df20394715428987263bd213ec05d00be3a12031c06100c609f46fe82811d6909f60318061063e018c142832907ce09f4031930300c20a2427e861904ea384230cc0611c1a1f7c3eb87dd0fb23804172883a8a2f0734282c3a502a513f6030884d230d0a260308e0d1c361f5c3ed87dd1c56145c8c0877305110ca6031930324a909f6031827d065110b60e680ca8653018413d8e10863f38541408f46854711e425341f9a5620a9a031c0631d6a018414c8dfc832f))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac06e8f9f1f4a3e8c7d3805d037e3f6c178925311ce14f44968fa89f57116c1f185ab039e17f42e58553125a192c338828f0de21b7c3d88717097a007c2368479025e3ec47d78fc11f963f1c7e68fcf1f923eac2d284c70df2340a7d7c0f722fa3f6c4308863110209f47df81611f5e3ee47da8fb70a7a3f0e37c85009f7f40247f28fed200a1be48384fb19f863fc47d880f702c245f2048c4730f361e443ce845b039e0e3c0448fd1031e024421f83f707e20d8c49283e30bfa172c2a9892d0c9619c437886df0f6212f47dec4790a5d02461c784731fa20a6422d81cf03f602ec06680e9087a0f941fb83f106c60dc43ee8fd31fae02447e18fef1fb600f4929887f90620232048c0cd05960bc4048887f25e6434c4158205014e3f6c7de82751f7d3f5e066838f017610f41f28fd31fae00bc02b808d10564a8c0538fdb1f863ef417890d29fb706fc07b81929faf063c0448fd5825e06ea7e9cfc1037e03dc0c99253106202340178039025e3eba43fc0cd10fe22049298833011600bc0018039032606fc0978faa9fa30a647e8845b039e07ec05d80cd01d210f41f283f707f23f547eb82cb05e2024497691869fa31e443ce845b039e10fc1fb83f106c60fe47ea892507c617f42e5892d0ce20a541478fe31fbe3f5c7e882fd1d7b034c3ab803b2065335e84d904f0232424247fd2fb011522960208cd69037021418780ca8f6346e437bc71d0e21186606a80648b37020402e90bd1fae42cc82a90c7218601f410280f1099601ac40f87fd08de4694862458580ba3eb47ee8fd51fc23f4c7ed80f100fe081402085a508de31ea1cac0d500ba0e5482b905b20ba414c82c9051006e132c237807d040a019c40f8ebf02761ff21cac0d501e200cc2cd861910422c1c1ca90bf02361694860439581aa03c42cd8619103e00cc02e807d040a16141ca87fd21b211bc86a459b806642ec85b8477899616943d88066872b01f401980f100ba1bdc37c90b921ae18641ca8205103e20843fe8b07023616942cd84768f634b2408d468980fa081402f8065103e492c3fe89ed08da1a2435a87b1097a0e6445284d5126a11c484e477f839e411c80583091d7911ce1c7845b212a10fa08cc03300b61864102881f10424a8c9258b0713da1ec41cc88a510362264455847311fe0a9c46c811901e60faa239c07d0dea1a1c8dc907d0df2420c3bf80f308e61ff283ed07d215e1dfc079859b023542561b7837107f20fc43c8879d031605dc2e585530302073c8d080c1236a06ea738d0970cca19c484a84cd0eae14f4738908d8c32019c84684cd211d46d63c8879d0b96154c3cb91a503de0a228d9c80110414696240809d005946860e78ebd0375467e05d8444a32b01944108d1511c1461e86992f31fa2081413a8fd2a30b01749ce517d837e064c98b813ea2f3015c01650d384020b3497950ad81c6062403a50a58d2e1ef43cf5081817a02ec3a7447585e20c9c23a92f2a0f71c9c359507185e2080416482a4a0670b3c7cdc08b24e60caa7cbc1d30206056a7c9c5b71f1f154c2604f598a9a3d627c5c361082e0e1a7c2c1d507f60c3c21e4f8387f620f27c0c7b9078a1f4a7bec34f11793dde217836907fd3dbe33f86a69ed304a41c34f6784820e127b1c7f30fd93d862c7862c9ebf0c3c2224e5b8f421fbc72d4f5d8e321fb27acc48109793d3646789189e8f1fbc3f64f4391420dda79fc79b0d653cee2888eaa9e6f0d8c8d84f3380f201f41694f31849e0e2a796c36307153ca605081a303753c963fa87ec9e47103c3f6438986c20e22790c40f070d3c760d18f1b8a2218c278cc8ad069e0fb278bc2b308093c56347870e9e2314443154f0d834618b2784c30f08853c163d187de9e031fdc3f64efd89161a92729c6930d2200b237fc07f00fa1bfa19ac3351ca53bde20587ec9de34ba42274eed83e6078c06542d386420b4a774c2b30e213b8615983fe9dbb0d5c1f74ed380fe01f47614ecf92862462765c33d08d53b0e34087009d830c3c1fd92d49d7f01fc2a088cc9d7b02046ba4ebb88f2134c25d4eb9a41a4a3232dceb9037e196a75cceb920f6071c8694eb9838a07040e490808cb7070c0e090ac8c4b154c0e585bf0c4a07cc32d40fd83a203ac07e4eb7a4b220aa75ac6950e1d3ac632a8ead8b1e18aa469c72b0a651ade0e283930279161647f82f9040a016c03e80330c3203c440f88210ffa492c9518b07096227b415387b107220e4c34486b707d60474456858511a53aae2c7864b0c55387e23c85c51c3d38ce38d8e3290270b2410088129d4f073422e81fa9d4700d403446498d3a192274fc6c90d9a1e7a74ece9d02be05948574e9da096058c8384e9986120d4274ac48509061e7a748c07d05f648e2747c417070907e603e82fb07ce07e2745cb2304bd3a1e14a903285030a04895446388d2118c3f64e858a8e12f2741c361070939fe27080749cfb0f942234e798aa6130a73bc031011939ce01884c91226019a738c82910e2158a735c71d0e2939762218445081a39723b8c82b01191dae3b8876b0fd9399e33f86a89ccb033c01880649cbf0f9c0e081929cbb0da48d84e5b8e461fb271ac1dd1c69248e10082a5124608ca72bc7510e9e392e34a87149c8f1cfc0654e4382aa00a425d4e3d926e129a426c557193511de23b884c9c6b) (q (ReplayFast.packedGroup 6 0x434e44c8378a1a310243f650c78e52093c79fcf3f070943161798894a18706fc0e091d4a183102c20050bf83a616f40bd8154a17b07fc180825ea177157c4e9c9d311bd036e02280db00e942e68d184bca16f155425e47178d2a1c5a7d0c0c7017a05e40fd486186264e4a0c9c0f30329000e1f382cb10c2064c00180111f4121864309253110220c44798005011542ce20687eca16318840cc4fa185e23e82857c1bf01ee051284fc05d038e48ba84ec591213712243cf416f82de055284cc2f904c9425e0e28144a12b142475850939de21f2a848c5fb0ada19ea7bbc4071eed42364a089050d4942263ec84070fd942163df879ea1071ee483fc3cd0fa541f624990798d021a921e1c3c31f1541de83b88b30d4e1dd43bd87c723c20dea83bc89d128e0dec3bb87c6a0eb073c40d50738a2214ca834c7e30a1614c2833c72f0d0e1bea7a1c4190e5602841744e4b810e02147254e8ba1e643ec37c9102939f1a0435389cb9e8624324d0c081010a1ca412782ea933b0904171498f931e26740fa89a0937b3a2c034499d8c7226724c7c1f5131d26ee0438081004a0064706852e9373103c1c2498f931e26ac4dc89cf137926e64c789ab0c7218d44dd498f931e272c31c89b8931f263c31d90651fab021c041862e931f263c2d58fd50262030c06080bf088e19840f680850106434489883e712ca04e484c506593ba18f44f0498f83ea263a831c5fd2011415e04380851c66020401280190e3a415a4e7c637139d417e39087eca0bb1c5438b87190ea1416e4a0889907d941662f6811523c9411e3919046a0af14cc298856f094d41563d6916ea0a71a9c828c8b31139413e04080830375264606180bf010e020c4d586610c5d263e4c88639131d413639d886b245d412e115916ea08f021c04085750a61411615086fca0871ecc8e74fd588260204010801901060f6c1e88fd491d722844755033882a40ca1f0c3e12011231646288aea0831a04353503384820baa791c7a51e4526c62bf85309357021c04189978b1e18c2098d033004202fc0a9813102f205dc4cb89ab004202fc0a980c103da10f24d5c1ed135526b63d291dc9357410482189b1135617940f789aca087263c2f281ef132141060428083219e44441f3912e93631eb41ad841d23a9265e01080bf02a605dc0bc903302b6030482087eb0fca10642098417087a021c0408019010a40244cb89b112f21074887903105420b344f88c1121c5410604080830ece06ea819c021017e054c4ce81ef0c722682804c7b70fa540163db86030fe61f4a7f8d1fd02793fbe10d821d0f3d3fb63cf821d23613f9603e82f1245d3f8e23c92049fc303dc8c24fdf9ec24a327eec07f0a7e23327ebc2ff03924a0a7e9c1ff04613f460b181429f9f199c3234fcb81d2073c065451f8a3e1fb27e4d1390992450a7e3c55509813f0610782bc9f7f113c45d88bd1132250c8b24fbb809201d2516ca2d1ad53ee66b386371b513ede7d88d729f6b18dc6d84fb18c6e36d27d6c6371a2d3ea63558f9fa2da1f1a74ec58f1e1939c634086a899af015c71e43f19036032c04191b0823304641f183f1039e105c21f828f071606ac7af91b0945b18dc6d649259d9e1bf247dc75b1027205c4a347b19de2459a1f8c363087d04660e781fb0f6e17f43f8843f0fa610341f881190f3a1e6c048836307f20dc449282950de21b7c2e58f590aa624b43258717097a007c09781bb0112204c47d87b1246123ee1fc82991f3e3f847dd81611f59204e5168637145104661f8843f0fb2073c20691b1033e111406481188f633a743d8815f02ca42c437c90968f631ec40b190450df2413a3d8d0650df241ca344d02102c6402a08cc7b703f617f43f887d30fba1a2433d85bf0231005e13e80168d1307ec3db85fd0ce2136c2e5859108e71b7c25e43f1839e3d7a1cac0eb01ba407a08cc7b70f421e7c24286f1235102462d5845b039e0e3c20d879d06a61e443cd8473087e0f941fb83f106c60fe41b883e30fba3e9c04883951f6207ec2fe85cb0aa624b432586710f620a3c14186f10dbe111425e82ef003e11b409781bb01121a2408c80f71fb645f47d4886102c64194831905f1102081416492f2823303543388119209a4114827904320961d5c3bfc6f91025046603d80f302323a740b290972162421c37c88fa823300cc06a867100b6423466b8e71103e04643fe820121091a2620d8fb501ae3edc849877f2112428401980f302ca1a227dbc0f722fa3ea40b190689f6b427c7d490669f63116c7d7c1cf233d3eae31084fe9f430b2c7d04fa981e6057c8be4395871e116c23981cf072a467c0fd4fa181164bb4979459b922601a22c2c6cf04e10e56048838f08b61e743c88473087e0d8c1f183710fba3e9c1b783f907e20fdc14c879b06a6073c20d85fd0b96154c496864b05061bc436f87b1088a12f4177801f08f204bc0dd839520fe410483b907920ea059408c43958b0a416c82a8163072916160af8033072a166a048c38f08b61e743c88473087e0d8c1f183710fba3e9c1fc83f107ee0a643cd87890f2e073c0488f9f1f423eec06e81b503f63eb42fe87f10fda3f842e5852b02c224b432582830f6216127d3c1cf1f4b0c242224fa3817607ea7cfc07b05321e6c3c8879d08b6073c1f283f706c60dc47d581fb019a) (ReplayFast.packedGroup 6 0x4bac20053ab80ae129a9d4d3a50fea0d1c977c0a125de0d049aa520186aa48026ccc6390c6e36629d3c57123792e6e31b863917354e961a393a38c6e4e7e31c8d9aa73b18dc5d143478e460d1a7bbc3691eee10bc3dc83c910820ed29cdc7b907920ed28f9c5dd23e61f22829d05326c94e6611593978cfe1ea48b753958bca2e9a8efc41b23bd4e4e4a0889906ee1dec8b75165972235b45888d5f1ae608ac820890d116622844a39164a7230d2c235538da0a20df29bdc40d26a214240d192af0c5a1e643ce88e308021acc252937aa7131ef41dc53878c72339a9c2c6391b894e0e115934fa69e459a9c0c22b06bb0d541ae87c8a6ff18e466f4347868e4dfa9afc7d926bd4dfe284935103464abc316879d081a100418782bf003a4dee9879074a6bf10340d1935ea6f33b0c7679166a61f025c98781baa6ef1efc0a685caa6eb15d433d4339869a0ce29b6c26f107d4dae115867f06aa272c35453698f521f1a9b3c22b26cb0d541bb52af881a4aba84dc48721354d86115837ca6bf18b43c387eca6bb101c1b4842f08010d1e20592af0a1214340438346a6b741441bd535986360b92244c4890d3d4d5e20d844ca6ab15142a88772a6a3165c0d3862ca69f0d541ae534b862e1dca77bc7d91ded4d262a2857e978f0fb41bc8355178d4b8620892e0a68f1f2c4a0889907da0de41aa8bc8a5f34be43e45345a3c21f2a9a1d28d0a8a14d29a0c0c708894cde1e383b2a66b10447b153319232233c83c532f883a1ec2996c02700520b14064928ca6170314063930aa657063c76e53278052007c09753258c6a32d2991c57301954c7e8de831b0ab2204a98ec7a10fe21fb298dc59100594c6618d8454a62f4c043e2531586820bb2493c8b1124d4c460ef80caa61f07ac09752638d0e1ea4931530d9192242a985c2c500564a32984c5e50bd2347268fc5e50bd2347a982c0eb0afd4c0e1ae87caa5ff427494652fd869e0df2963c5e7258d4bee2ec85ef19f9493e9278454a5f3475c4a052f7805a0dc4978c5930f3d3d363408f4d20f93df67be84549f933f247fc4d938c6e364a7a3c7a11e8d4bbe2ba8eb8a5d70c3c77652e9822a29227b1c7a11ec54b9e06281faa3a73b748e988d89e9b3d3438043478832068c1578f290c5a04043ce834720ea4302971c72f1acd4b8619e82eca5bf15bc302867aa5b3015c29a52d5894614d2902d20522cd4b4625282510d650d1e04c834700594b360e580caa597129429a43478af20d1c29a805705d934962f185e51a49085610a830d05894b262f185e50b9e343a963c5e30b9e299a962c5d914e54b0619f82ec9daf0c4476b474f86221d3a95fc7ad16b14aee2f185e516f942ee06b90ba80070bd400150b38fb242ca849c5f3212536ae1238daa9d23070474841f9838207e24a6c0fb12994a6e020929a9faf017c7eb4fcf8a763f3a3ffc0d10ffd18fe06a863ea5131eac94452698e3e49a2753c0e91d4d48ae079922aa467017c91950b1838642c27e9c0351fa54ae6069808c9f970c247e54f29881a3ca2739c0d31ce523ce17d88f291cb00c447252778a7249da8dfc1d7237d3da620b8f6882df07340b7486183b2218285fc103217d4ade18a8584a53b077449648e1819e238293dc07b0faa1f5c03f927aa0c70d8c94e4f158e363c5216ec30f05b9268620a89a0a00b1fc483143c382520f0a1efc3df2009013e0278254a5271b6c94952b5a55a268a958c1a30c5d4abe0d1862d0f3a46c2956c07b00fa3b72954c557254f0c4406552a58aa616dc75d52a184560b5294fc369076926064c0863712fd4a7620483fea537169408e5299803600a425352979d2a3a12409c75d10261f2a94acb2300c9046622d8118a5230d8c2048400a51f1544188870d0e9942661029098a513174c2c185b2a50f1ebc3d58de6a50b34a43978d2aa32b00c48ca5281a45a050a93fc1ff05fe097293ec699005949e623c8e08a4ef11bc27f5275888e111420391b0a4e71b0485b527183de3bb43288154908308544205195819e46528dfc54f237d431e20a90c6a4231c7434d850f0e1d1d2e20c87f5242118660198618841b083413847498e9203243a5526985660b92933c85310dd49962ea85db0bc2354a428c04b10a142363d4867f211a1f1a931d1ff0f8d497e316928ca4bb21bc12e42dd87e60b7292ac38f1f0949463c7879d077924060dc890088a7114c927d2e90f9549360678e14a4871b9c3fd4e39859e07fc179891d1c721124417886925563f4c12e8373071e0f8a920c1c702793cb62068f2ca47f0c8422a523983721fb291bc1c523b948ce03e8205100148ae01c811a90bb211c42e5225928e1f2a911c1ff04b94886150915e903320643e5521f858e2382230c57f08c21da290ec20511294866115837d242f414435549ed85f227b2909c38f0889484639287eca41b4aac12f520b8f5a48f48e8520983460da42005205928222648e852038dae129a900c7c523ff212449f51dd85fe4d8a844c7f72111475e44c837ca3ab00c492b51cfa11a1f2a8e1c5110e1d46fe313865ea37b1cac0508534a36b07fc8624fe1837e3f828d2c67f0d49416e82d87caa34308ac355519f8e521fb28c3d339103e096c4664e0586aa38128bec98906ed443e4e58f6ea1c74cfc19550d990b2125a86bc265245a051286ac41303f5))) (q (ReplayFast.packedGroup 6 0x50a47d094530bb60dbc31c8d5e8bb7176c7d08f7728b218d45958c2104560d5488786df1b5151667d094470f3a10340d191b1080210cc0f8881b28af14242a992b08bb7176ca2ac6391721176e7d0840d0bb6068ca1454538fe610340d189ab1d3a195432b945183e2032c218840326a60f74235544f83560e1a6f8c0531be10f8630183e0a89b08841c25449917648faa16c48b0d515026460923ea7ff18e45fa4fed8c6a18e45814fa19f4250a2443c6810df90b56115888705a93e8ea2690409f43068c3d0840d07b21edc4d58e9d0b1e195c318850d16fa0da49ef91c928963e8a5bec7d91fda4eea1ecc6f103460dbc20694470f1e1e742ca93bb2362007442084a716fa0f64a0486611ebe4ffc1e794491f420ee21ecc40d0346511c3ce93bb003a165c5be83d9261e10048d8862f0a1241d25bec40d0346511c3ce93bb003a238c2cb942d16f951263ce878f0fc651241e787d2a89b222c486544b824e02740dd5449834610340ef8f5ea88f068c20686311e1a1424a048660a88b073c7af4d9f9b3e18dc6ad4d139a2618dc6804d418c7235026a2c6391a89510e9b29441a0a24102a1fc355287b08ac4e749d593aa1d72498c32112614736467904097b733245ed91cd14b92e0e31c8b82a8774a342975425881a50949dd4d418c6a3502991c567264516663ec93bb2362009c2cc542f9d2a130a2ccc02b0b323fbaa16c3d7106d176e1b183d3285d0136026812e8baf175c67e85db14c9342ea168d0b0baa29aa97dc7ab25f550e605e8660a86f4f246a754358be2341a45fc817117d490e1b191f987aa3da21b7c6e906de0d8c8fc9242a86716443cf543183620e2a921c6e9248550be4718384a85b17442f58a868baf175c2f88a72a85701440dd54298c6a18e46a44f5fa3623d7c200542786421d6aa12c01d004e2df2a11c72f1b81508618283fea39311148e4541f928e22dc35d541d879647baa0bc49f0d653486690937aa3ff17942f485ed14d5249649287c6982b18dc31c8c14a1131ea434391ff23d10fe63d687a917f50dbe3759243282e07c43d1872721120fe49e693a30b1e4254318857f0a1a4b2c22f836ea83717942f48d22a5971c9c04e92caa8331c9c00f809d094a4d0aa0bc1a327454ec69ce8b909b3336646b953a3a7464ec2690c5e70bd63482a0acd550bde3422a09cd550be62a0a9f3cc2b0bc62fba40cc8190b514aeea098cb486df103420093f706de4f9a5bec12f27e12dee5bd8b7d1756178c5c74b7b96f64aec2f78b7696f72dec2f48b84a82717bc651541197ee17a45f24cd18c7218dc668537b954229bc2f18a8087f30fe49bd840d034650242a98660a81f35cca06c6391b99502e66785af19e9502605f93cea7ff1524284852ca6f71c9c9bd92b0a7fb153c33049b18102021c05b80c313612e6e9ff8b9b170718d45c152fb8d0e1cbc8f943f987f2129424f93cd24864beca0453f781064fba97dc40d08be06ac9f752c9a7fa4b2497d93f69a8b18d46a25409a4864f3423383f90d62103482787a30e4e490c25084a5093e4f343ec81ed08c607c422f807505362104a03d3df07fd501610f82b50195500e9fe92c927d62a049328d3ca7fb5014a0193fca80b34cc6a985dd19fd500e2e985e91a15490e92193cca803020c01193baa7ff2e6c5c253fd9a4217446be43f98dd60fe29fcc35524c54fde69e85d71a0d0ff63d687a918710fe632c93f727f24f343fd8727081a1e8c3ec93fd004a00a434886b30dae0a3c13c828b0e924ffca0087c10f3e0fe422f91c9019213021fcc02503360fe41fe831903e206b406585070a6550069ae842f033605541d953ff805610343ce8487277606b429953fd8e4e4d0c040809d27ce4fee34982390d654fe69e681ed0ff54fde393840d0f461f641a387690a594f4e05f93d2a7eb1a1c39786fca7e70ecc3e053f1881a4f6c0e78400a7df1004201808527bd4fb6041808508054fae2f985d90bde299a9f4c0b7017e07ea9f3c40d27be4f9601693e3833e4eea9f0d3e10bc217d468553e194d6177454353df86de0dc401653dd8f5a1eac5e953db837603740fd53d986422b3a9a1d3430a654f5e190844ca7ab0c1415f53d383ae4f3a9b6c7bd26d94f462aa84baa79f03140ee91c8a79b1e8c39390b2a53f1ee41b4840d07fe1004420819b033e4a7a45ec8bd08a9221e97e8886a6af0c842068887117a456c14e935707fd41de11593c30b4e41da9e5cdc70c7235b29e3d3c7279318e431a8d42a78f36546a753c58f5a30f2702c321045638129a2d34506f94f0e1158fa923424f063bb89caa77f1c9477b529f877a4a7c1e78154a77b2ca49b38c1e8d331ef434c879ea77746c4200830f057d4ee63cd83fea76f45b43e253b58f761e7a9d2d38d1ce10d1e3768346a5df1e843ec83690f721e7a5facbf50c6a2fda40ac8150f8d0d1e3738346a2cb11141ff4347a76a1fd41a38575274a19ec2e6872325de45929dad3a5068e4ec29d9cf9f20f14ec69d88d48a64b4c9465953b18c6a35529d7cd410c6a352a66dc63719b5367631b8d9ca74b1c8c9d2834727514eb608a92f8a75318dc6d74d958c6e18e46ca53a58dce0d1c9d2857527524ebc3fa93ad26aa0c6c31b8da316561a0411581f50d4e3374487c90f12194ebe1a3939ca75b021c75c81b9216606b43c492eba362) (q (ReplayFast.packedGroup 6 0x7d41bd8d6d13964ea43c4835d0fe2516420687d9263a0da41a9879d034618c429181bb021e07bc1bc889f1132215c45d8bdb08aa37a41908b4293970d8c5db48cf8c6e2e721bdc35d03ea1e241ae87f128b20d8c1a98db106f618dc5d1927d0a3f2cac11589cb1a310dee3c487f1081a1f6498e836306e21e441a9879d03463c34318851f0a4606ec08781ef0cda24543e986f1052a0dec56388cf113a0de2467c8b320fa2bfa1bdc8cf09262dfc115944106f53a7639786b89cb71a0467e91c917c136c61b48363162217f65c8943f180511463258e9c87e311442fe83f0968b2d141158bb887e30fc40fa835c87e30fc47db4c1f99b618dc6b983f11b622e841158ba106ba07bc54d9357022a4bf22fec35d03ea0d7480283cd0bf9233e81e90ee8bfb0fc42cc88cf07e20d743db90050fb2103472d87a103de07cc0f181190de23d7c1ff86df035a0a742fe865123024bfc297848b28c218dc9d08da8919f35b41ae9005079a103494b840107e20d743db87d91cb61e840d686f10dbe17f4328918125fe14bc2459079119e35c46608b11183e4d5a94bd29f06b917f63db85fd0fe21e8494b867a9397124c4e5529fa00a07bc0f98118a39b0f041c2445188a222f27d8c40d27a5243e391835d0fea243a45ec8bd1ae5306e2a78eb8921f10340d1935f080246c40f9864d0c9e206a45ecfb10cab0d7420681a3080246c418781e3183511461ae81f508a116666d786371ad9114648786371ada18dc69f85870fb210341ae8e5b1ae2330458883211a7e2df43d0940103c619543dc929f0872166420d836f035a114445d890520f2122c3d9d1b90a5d1956660840d18063d7c3d9865503562e4445e91cd0715243e1ae840d0fb22df472d8daf1656352466e8db3064249f468c890f20f949f66d98b2b19ba0c843f8860525be07440f986630192155c1a891290e5e1b746d44b7d881a068c5be8401244b10e46e3c43b1835307e110822b17220f5c1c24c1b881a50041ae81f30196142432692b096fb0d7420681a303c63d7a581d2291edd0f6660f8b7d27790dbe2bb856901950d761ae836f07b236f21f8c40d0fb2068c2c7946f07e24eec8d887bf0f4a3fba1ecc63906ba0dbc6af435d86ba371c1ae944b1606306ca36835d07b20da41a992250456518c5fb8e718b42168c738522587b21e740d18631288e26ac60d946d06ba10c49ff4c1b960651b41ae83d906d22cd4115934f18592c0e1ae83d906c62eb24e1cc1b27062c921aec35d07b21e74a368b030be6179453e89c32792068c218863096070f641b4946d06ba4f14581863917fa4e045854e7184564d6c738435d86ba50a2698cad10c6e2b321aec1a307b21e74318835d135651b45818d310be617942188a829a630da46988fbf8c722c42698c22b0c724d3c6014b0387b20d8ca2a435d9f7e0f643ce944728da1a041b4835d28ea18d4581435d8c6a514c698835c9f7f0f643ce944706c62e0a471d3c10d4d16063dd879f08671a5c93e43d9a6f2371c987858107b251b49bc843303da4e422c0d30f07b210cca23858128da4de40d1935d0d0248949008c2c87b34de4a2583d928da48941b99379081a068c1f888e3080246c4a129473083610e44208fbf25920f2c039829b0dde463a6bfc5d31afd3efe59a8ce904563efaa3bc1a308010fc61f8946ea7ff2c142f68a0aa7232a1c69985e114ed4896912946d26f235545d685ed23f22a8a912d2250c2a4c3e9bc944aa44b51b49bc840d175a366c0d188e308020e1420d91b7078233a43d88c2c96274894353435d84560d749ff4b0396062b445898583240145f63fb93908cab08ac340917c87e34f8c20681a31d3a10049dd86570caa10e400e930f07e134c62ec85e51a6151d62ec85e5160151be20681a328de3a72a39c40d0346511420049cb939639c24c4c22b06aa2622219c40d2802068c47193bb23622104219546f8cae3d7aa29c7ab0f5a3012a27c237048e00b29e7d44f11c54de631c94291ada1a049bc946d081a50040d1935d2362238c9dd8c03108210cca238d3f0b02176490091b717214de6a14946d0c7210340d191b12776087400e88410802238c9f1940126f2300c21d946f261e514a9bccd6d081a068c8d8829d28020e3c7af93cf1d3a18bc69f84f90bb24de2a36c3d928da3732219c40d034646c410e840108663a7432a81f1280950763df941ca8e31c8c29a546d8c7251b2852c591214951be1e08836a8db0f646b9546b9b7618e46ae54698eee273a7d1cfa322b5519e461882aa39b08848e654658c6e2c92912c8b32449518e3409054a8c34cc4443545ba8b61f2a900c7ad24014e962d085a32749517e11587ab22dd51763e2945ba2da4102543c5ed0ba62a1aa2cc7232165515e0f880caa8a3239c42f86429b2f365c31b8d50a2fb0d548be53e3881a009c9f14b21964218dc58245db84f20ee21ecc5db07b2512e6cd86371aa9472611583550b0e26263d9898926c92df63d9835513110f6620681a307b226ac74e86550cae2df43f9945096fb3a7420687a10b1e068c3db8b7d06d2195432b87d9051226ac8e480bb03f610343d0858f03461edc5be89ab0863068c206850d28964f7a1ecc1a3081a0f64a23879d03e2500420084330862515c0655453a8ae5012a11d4231b953e8631c8d589eef0d5408a83788bb7) (ReplayFast.packedGroup 6 0x4f8262bc5ef18ad47ee89090eb059244528c6c3b9020e1e7a841cdeb0542328283fc7bf25e141de38a87410579412e092802c9f630d941b3802c9ce30dac738498993121c42738c36d005929ae5358a650be633fa535c5ed0bca29aa690cd2126f650d46a945fd834218c22c3c5870bf9396e3df859306da1e7a60dcc1b1aef506ca0a4d478f7e47ba687cc6b11b22e42673c0a10a6133360a683b2995b04a41c64ca98f3a0ed260fd3e71801178e60f8cad197e178c6734c1fa57617a42f28ca8983734bc6b985e31b99293620e8a4c8baf4b1c2eb4bab980631ac8af8cc0971f06743184b4f8f722a6207fc0ff02021e7a57ec0bd018e07ea54cc36d07692a360e8866094df07ac9884a5386ae0d545e249898d1e1c7c38a8551083209141728763131107e610281f8945b165c31649cb8bd22e424e1c7a91b11262620c82e50dae4632467cb8f0c722eaa45ec71f05661064050824505d517f64e58cbe8b0f2d3c2e98b4f0bda294a1ecc35d03ea03942e6835d081a0f641b4940127c619542fe87f50e4615d4a2c867b0f0207cc0f18587035a46c49dd840110820ad471a927125ca1dca2fec3d90caa22f457e80e507b222f42fe8d6d131219544e188ce931335b42f68655078618dc54c48bd87b203942fe88bd1622195493e48bd8caa22f44c4939d138716849e149898caa0f0c53948bd917a1a045c8822b28d245ba45ec369081a0f0453745fd87b222f43df80e50b9a19541ae85fd131247ec3df8a2c9313262458745fd938603941ec85fd117a1efc32a836906ba307c516c5cd1311270e07283d9117a1efc2e6835d1ae626263f8907e917b03941ec865506ba22f44e18a2d03de262245ec0e507b2306c32a835d117a2a340f7864e951b2a3431b85d31af12a363408b9128be34fa45ec3d9138622f24c4c9890ba617b4546465586d2195260dc3c30bfa2e665cc85d30bda2a4a5d0c5e114fd2e6654185e11a7d2d3e65885e114a1270e07285cd13860f62537d3cf070929866a38a6f0bd6175468749cb999a175453045fd8b9a0d742fe88bd86d222f22fec7f11f01161e60d853087b30f640728b4f0b0e17f44e54afda8ca2c2a4e5d27d162117f61ae845103de272a2c3cb4f07b203941ae81ef06ba161c22885fd15f92df650e85f516ed2bf66b685ed156917f653985fc95f316849d94a738bda18dc54e4a0594e617a42f68a0494e72bdc2fa8a06941317a42fa8a728a3f008428f49cb8b0e193e32785d30bda2822327cb010bc2281a2c3c64f0b0e1a044c4cd390bc229f22c3c58717022fcc11590548c9f174c2f68a8d143e50fc51545878f5617848258a1c87b303945a7858716920d7432783d913960f6420687d913122df43ce8789173a2a6e28d87ec87b337ac3408ba107b235ca4e5c35d081a068c4e58f5f0f3a19cc78649cb83c60d724c4c5cd06ba19ec7d881ef13122a6c31b8d72931337ac20681a31ebe0d4c5de8e711ae5161e2c3835d169e03944c48b0b13961144a3249cb8b0e03945a7898916162c6437885d115f926261ae898908a249f45608acd06aa272a4c4c35d0de22c440f78af88b0f0d745a780e50b0e11444c493a906ba11449ce822b274926262fe8d6c8b0f0d745a780e50b0e262437881ef1aed26262c386f113120d4ca1e8b7f0ba22e624c4c5870de20d745be81ef0c6e34642e885eb1509161e6b6858706a650f45c845878de235b41ae8b7d1a922e440f786811cb634fc2c385df131228a26bbcd77151a17445364af995f228242e88a0495f317ac2ea8af89aef17ac2ea8d0c9a8f34f454085df1a0d29be53785d115212d3e1ae8363081a2d3c1c3828f07152c765878b1d0baa285254dcd471aee175454d4db1a42e0dda5edc7ad1881243e14e890e973b068c3184b8b859e46525a7c40d15a3078c0d58f5e93870d743f89082921f13e438046fb88f212fa218c6810df50fc61f8835c86f70ff43e240e586ba07d41bd843106c60da448780e513862b4431b929e95a318dc5c5490f921e10c41b4836306a60dec5ce8ad10c6e2d3a568d43d0c6e1a0456887ad240216749d94b4f8d022d3c3d69167276625042ce8934973b10c4072837a964b04e4854490f88620dec1b1907681cb1f0c1ae845101c910c6218837b173a35b494b890f16492e762188b9d121e49f45ce863706f610c448792970d022f6c5d14b9d88624a5c5888db106f5270e4e18b9ca53f2c2c9c18bfca52f0d748e6c7f50f4a51628e4c6371b6510c632a837b0862472459291cd24fb18dc59551cd8d022f6c9ce51c99ada41de5888db18d022f6c5c84b278c6e2c9a5cfc637173d2c9631b8b9d20ee2c925edc22b162510c61bd865517b618dc66e84311b651666a2783848863166431b8b2b0d0218dc20684311b623082877c7c5207b50244a54bdb9ada2c44340840d17b636c6589822123992f6e6608d71180610c6190930122cd0fc63fa945886f70fc41bd835d0862193e2288fb688630d740fa836906c62ef46b980e507b21a046f540e586d20d8c1b8879d06ba0f940d18f0d0c62193c043850d02b610c49ef83e3005e02743368671206e450c85490cf257203947ed43d98c6e35dc2c183d897432e8431b8b8e8a3f0064097904e86f70d741bd84510b320d74228836306a61bc44e5939d0c6e147a4e5cb91139e08ac588437b86ba)))) (q (q (ReplayFast.packedGroup 6 0x12cc30084c502ba117c035882510b617e41fc81ef0f8e24fc4518821160e207c92c842511fa03c40a088ef112523f626d86691d2d23be0e2937891270d541cc80f10235117e039810f0b9a5434a8785c5031a18046dd84c502ba37dc26a84db05060a3c14a80f11c2e38747018dff1c16036444988032356216c94d86b708be05042fc8e1311fa37ec7788f8508ea381a449c0d903fe0bcc3d187a510e6224c12e83931c264a7471487571ab62e34115832a884b1e843d18bf71aa635346a58cb50bee3bc484688ef10b610940209259104a4de40358df6aa1f54342e68073098a05743c087870b9605dca878e0f1eae136c019806b1e9e2094333885b0bed543e2d284d51e9154362d18d3eaa17035ca364dbb83de1bbc6dd4ef18f5a3bc26ddc7a1183534966ae8d251b7554262f49508a9d30f2ca744d1b9a36349468055098bde352aa83c7a3054554161e383b4aa071e043c381d1039a172a848c651212154063d087a507c63d22300c3cb0c0153fe08787e9209d2a262f68a88956f045455b54fd86ae0a841f754fb8e3e1a5438849258d0e1cbc4924ecb87ba3b2a9acc41d22be113414e9358a9f302541764fa385423e8a311c5b71059121e2438623251953de20b8e82a9eb08ac47154f381aa4ce2a0dd41b005953c628892b0a1bf075c86f54ef80624ca2a63d4c7267153b63eb87eca9d741f42f493b6a9d305340c654e7800e035c034882910e2539629e937ca9c721bc68a84fca9c30f0474154df8aea14b2a6ec08506224c22a6dc2ff04c532a63c78ca8a9b3033c03454d786220b12a6ac547098122e68af841d1171534e3be85b2a9a300d403354cf81ee04faa66c0f70329532e7f782bca99321c42af54c7a67e0c9aa62c4d124f1530e0188066a9830d6c1f554bf83b6056223ac201059211d23ffc6f90ffd481e03e82f10592481aa5ec2f1065d52ee35a94b983fe097aa5bc86d106952d620c871f263952ce07181cd03f552c60e693daa70f040c9c354af81c607eaa56c54d0902130aa44c71b291152ae2a1873ca953017402f839a8ffb036c14d4397a4b20e6c1cb805d0b121ff2a53d26b100a16249bc54a581f6055aa51c1d902b14e4e08a90d291c74e4c3ba88e2a7274e4c3e350e381aa438c03454a18a721582a4fc05704a952767d8802d02460e1a1cbc3970736071409f4f478fae3d1a505cb1d141617945034b33961e2ccc2f38a14963b17cc2f68b0491eb193c58e46438c86065492288f4a9371f5438e8f62a92b103ca4a5499881e0924a4a54978a2a18aa1dfc3bf23b552561df8e82a927015c8704cdf99be18e465b549185720aac1ae526d8396020c075926ca6fb03649be5235839e48d2994c05b2651523e3638fe2a91b071c2d69378a917021418680ca843b0b0415e821d0e1d11de019847688bf06fc09f445788be115c3f6474f8e1a1d3aa44c68f0e2151eea3d88baa90f43fc1c9912ea90b0354034441f883e1132a41c82500cd096e12d86baa903068ca3fc40d080151ee455947aa8fb08ac7b7547b86ae0faaa3cc6f50e9951ce1ab8848a36746cc034544186b610741cb4ee188163b82774c71f1dd10ca60ff832924fd234e05088d2995b105c65652d18e564b42934c40b24d141ce38e9072a70710249c1416f81f605ba1e7c7b90fe20f3ca204e39819e38e28c3c05f230d2b8e17c8ae2a8db132401b8066a8d321cc4128065000a097a7f0c07b1fc151969e7835ca8c73df41f6546186860ccc065545f88324c72a29c60f1ea5512e02380749ecf10547b35447882a1fb2a20c6070fa54c2607592bca2eb1cac8ba4ef19de21f1a300c073029a18040c64d03a612340c2f78d4ea87f41bc7fc815f2151248688e90e7206e248487f54358102021c29954338106021c3185425876e09d41de541b9ce241fa0a3c14707714fde2068083010a02fc0608e5d27ed000e0688002a82b09ec1de54118f361e341db46938d2608e4a00c269043d3ac631586311d62075c0654c1f9a1218dc68c4bef97de307a973c0bb25cd4ffe0e591f4a7d7015409753e7834204840dd52ffa5fe33ea9f1c02d033e4fba943c3691a8d270e3df943284a74a1c4e1423f84a608fa822c68720894f863a093a10ee50b4615082d0a7a706bc961c64b1ec12076961881ca79f1f642068f24a7930b2422652f18f764bc29bdc083010a46c2886d111223a0b2c81b50e1810e4dea86fc1dd080140be20b819f024a06ea816c7d72791409e813910d205e0b348705027a04e0b24167902ca04f409c16590dea79339c484253c3903a4b0c03153c1932e18bc9dec5490cc14e9620e8b58945b068451650858b1e42129d0c30506161c429cec30505794e468739037059e44729c3c1d302a94ae601e92b8a7070d8c1c3538183a6040c0a9537b88f600b262bc5e518ad4de6078813e868b0d141764a439486179451e535f861e0b129add38b00c54d5e1dc83b503b205524c4c68f13112fbea0885ef17dd226e44d8376847f105c11f5311a7fa18c23a9c3170ea54c3e2a984bca107420c5a452ff9942107462143bb87860d841dd52fd8a1a14b21ddc3bb07654b7e0ce862c97df2f845f285e517dd08fe11f8fb125bd4b963de8e710f3d4b7e0928386a58f4e1c65f4c9d883a327295dc6391a454a7e45886fca4fb11e47d8527198aa0a8467b5217a7d6) (q (ReplayFast.packedGroup 6 0x1efc2e5529590e215824e9c0d713a6528291ec1cd02a93dc67b882eaa4530144a83520f88f6129a8f5c40503aa0ffa848cb5115a608ac611506b8f361c2c93a4dbd8c7236f232fc65f1322032a073c0e72895333e6018c6b083a330263acc7518261074667479580aa1e5282ec129209d415604380851c5540ce19088b89f1b459c8e5915e93830204042903292bf257c2f689c09ee30064011834104a93bde3958ef6931f26944c74717810e021438b488385a20a8494f88829caf395c3894f4b82be41aa4d8c72713621284a1a4f3786d24dea72cc08501060da420249d78fee3c8a4e3c9d70c6e271a4f7c0c30182021c042905c934b021404184091e6d25de4bb89ef054226926fdcf591d0a14c26ddc24119593596175935305d9354e9db90789a9b1424326862a9a0702140438e329a03105412082e498af142c2964bb9862e1c4255bc7a10f4a2ee455b8d6e963b038c7dd49f58f121fa44dad37b131d24be8fe8140910f03c40e3813e90b7116c94e481181ae035479a46a383fe081c1bb46018f5a17c691e93648b0f1dec1bb442383464d7208ec5a30f4a2e443008423023a1e8c3f487a10fce17c453c8a810bde29943708a7b29ea4e5c2c38a068be31e8421181650be217cc68386a309c6383a351c7a10f46357430084230cca04743f487e705320a3c6ff822b13ea2cca300c4230cca04743d187a10fce0c6c30086a30be217cc6838d5d1ade1b846b2867f10222ccc19e8cbf08aa275445d8559120a1a9405091ea902308ac7b78905125219a43ae46a3823a108c3d187a114f22a042f78a650dc229ec18d94f526d2281c4a5833d1182115452846018f461e841a0860114f22a04a7a8a068c031e842f885f30dde341a211c11d0f461e842118a771aa6352c2fa8a6b0dc23534300831b26d225044a589051182115465a833d28fa282a300c423023a1e846a98a770bea29ac3708d4d0f46352c9b494f512822c7408789050f46352c3f487e701423d0c0dd82ed053a063c11091d32082317c1598d4e884704742118a830f4235cc2fa8d088b0f08844fa44238846161c3708d368b0f04743d08d3d0f4634d4a7a864f26d2252c460860106360cf422a85868c031e8c69a87a11a7a4e5c110811d29ea193c3f487e713e9108e2e694ff0dde1e8c3d086e11ae2357c6b3845f1ae64e5ca7a822108462c4222fd50303e60e5a211c7a90fd21f9c19882e5053a0ab44928d6c87f348a435243978fc2424406543758456443a104c27f08d504760f68209023a01bca83820905321e8408e8dbb041201c403783750f461bcc1488285052e3b441cb8f490f461fa43f387a50b4a34d45c0822b13ea2c021cbc03f0d6a1e143c487e71e92131c7a78ef31e4e12e425b883b00be07fc17981e7286a097c437921b1a2a13f4722851d1e963aac03f846f101a03bc07880f3005a3a347599405241d0dd6104837505323d221bac209023a36ec0ae87a30f121e843d285a519fa341c5bb8d0111c6089c351837505321bcc14282970d6a3bcc6a38f2717c20bcc3d6825f0f8e21bc439894110b624d42fb863501ea11c4408420982ba117c6dd811d07f2108c30082090bf201ac412885b103e492c1e587a30fd21e843f387a50de60a0c14782950d6a24bc2d28d0716ee328c68089b517c217dc3d683550cca1f1c47194f5128224fc4a582270d462bdc4558917114623041729359053a315c9348d03110e24d485e80f5072d24be35a8ef91db21b0447e94b88bf3132c2668f708413047422f84230c0236ec0ae87a30f42082426586f30d8e1b0414782950d6a3be47bc8ed91e5e42f459186188413057422f8dbb023a0fe4035882510b6207c9258547084618043d187e90f421f9c37986c70d820a3c14a86b504123be477785a51a0a328c2fb83210cca17e2104c7a30f4223f412f8263041207fc76c85a51a0e415468048fd86020bcc7a048ef83fe224e179825e8c0336ec2e687810f0e18040bb88390b9649e2429c1ef259118061fc87e72a0e014402b85311eb205740bb8601099a01ac40f8821105249649258d1510e2214c74093790d820a540588ee726fa3b32429c6c70d6a1b0414a88531dde42f47a0485389fa24bc72c46018d6a3b7c72886c70d820a5477f8f8d1e6a538c85e442388be36ec08e83f902ba108c3d187a11e921bcc35a95070d821b1c02880571eb63bcc7228ed1217a033c94a4423821e173422f8dbb023a0fe40ae87a30f421e942d284cb19fa341c5bb8ca31a0201aca74881f0de62f84471924b0d6a3bc4113842304be1b1c779445f823a109422f8e0f1c2e16946ff8dbb0f461e8437986b507f2057414182951c06382c02f82f303fe097c43788731a2a216c30084c71c3a214c27e8dee90a7147470c807f08de200407881771bed18063d187a10de61b047148e0b0fd21f9c3d28d0519fa341c5bb8d010bee1d5c25c94f50cca38742fccaf729f215fa22fc4251bfe36ec08e87a30f421bcc35a8e0f05060a547018e0b05e607fc12f886f1a2a13f46f7805112a110961478e0e87f31e8c01780330082254470b423184e20a6a08ec5a308be00cc22f810f2a1a12cc3008dbb098a05743d187a500d620844128b0710a6216c2fc83f90f8e25044a58905118210945c48b8d16d604745c38f6f247e0044118442580e6043ca86950f0b8a) (ReplayFast.packedGroup 6 0x3a7ca564e098ada040c80681c100f60be41d2901100be1b44473802103a614dc1ca80ca8e7b14ec1ca46d18042074c0668fbd0196152c80f456d8042074c2b680cd1f7a032c2a3901e8adb4094081900d03820e94808805f00f60be42b686cb11ce217c36885ab020640340e080290042074c2e285bd204640847e7901f26463a12368c103201a01ec17c81c1074a404402f86cb269a09f401486d1204652b425f9513203a135480f862124ee406a368c0291cf11b2e08281030a861504811901d237652b22b6d025074a404402f8103005200840e986b50da21eec365873d0a6e150c29e9023203e19842b68e088e7b1bd435a9025201a070403d82f9245e21ac39e46cb820640340e0841b074a404408282f9004e1b2a368c6b5204a040c80681c108360e948088107020a0be40138e2f1c5a1e7c34a86cb857e404c90e8105020600a401081d30a8614f4811901f264646ec70442bf858a430415f43a5874a041c08280271c5e38b413885858d961b443cf42f985de536c812802705f2161417c827b202a0bd4a7c507f8052009c95b86cf0e120db483f54dbaa4e0be283fd07f2a510d3638e8eb486870d343a642f985de008401381d320220c0417982f9204a405480994db01960d0c15f833521010d0e80882f920260bfc80c834307f600a4010801b27be536c1809025004e074c7178e2d0e1654cc811951d0b264bdc2e3810caa3b54742cb8662aa67404417c901306024094386901d0dea0bfc80c834307f640341f280b301de1884858886304fa140a1a1d01105e640540e9802105de536c17f901901960be48098027107a0d0c78454dba0220c042aa90249cfb39f48584fdf8aa21c247ef54c983923ebc1d19018a57b1314333853b1f7a532246ec05b0cce14ec7de88cd11b942ee01b90ba9edb14f42a0901f1eda4072940c53d06064a0a474c30b25791cee0bc924888570e4c94094da83a724240e984c50856407c7de94052022031c26684c92042406c7f18ebb254a1ad436085ab0b7a408c812900b11d21cec18094fb1fc240640ea900c83a710ac80f81d30a76074481151dd803e01d20e9c42b203e3ef40e99405202206f499e81cb039e3e74806901900f60bfc7c44fbd81ae24220e9c6b503a63e74271842b018e12f47ac8fbc83a71ad40de80c723ba074c25e8f5908f2407480d807f2a654776a02901105fe47720e9c6b5018e137c0e995379fc6406a0e9c03703a554ce01b9328aa570e4c93f442b921210ac8eec1cf203123a62a1853f204a40742409272885710ac0e6900a8857031c05c91dd0e7623a481284f108554776a029011072654ac42a921b280a40441c981bd23ba49fc06a900f051640528fed1fd2675074e47494052022017c0de925700f640340e981d52a6554d67f782c4aa674d8c80c552f81aa2422a95c1cd0396402c2be900ca9f353e480c4909a67a3e7239dc73b11d30734344473baa66016c0e681cb039e402c8069019280a405c808952f052a54ac39d48898b7a183a39dc30300f606f4063934d11d222242d5873b0d6a2422a99c5432a62408c0ed8688aa63150c29e85412046407c80e84d90c4554be06380b90eaa0a5480a8757203e54b6278831eaa57035480a552785ee549a13dc27b202d54a62aa84c2885b03a4216552784fe4052a92d0152a470a5480b491fa04a1d5c29e80d90d6a0bbc06485ab0966247c805805d038a53ec808830d20263f94435873aa9f7071402e839321ae4a0c05192ab0022099286bc00d001e435a48fc4b7123d534603e82052189528681280bb0a7a150c2a0901f204640742db902129421a5437b54a1896646e432591930db2306aa44d00b038e408c0df900d0d6a16ac102902129a240641849015062e40943dd80c9018238bc71684b729123e0c80e86f92942403c109802d021246a2a68c2ef017607141c9826510e646ac0a18fd102ba01d47ce54898d6a0a740608e2f1c5a1bd43a3869529f65284a44879f201e3ec44ec54b98d6a4084177804b00ae3e74807868901ae1334a68881f2496548c809830d29724042a91d00f0d6a548c1369010aa47080417c825eaa4338bc71685390a76407481182192959531e0a9900a928b0bc416494c7128a4bcaa8fc5c5204554760ee870d1c01546e3ab832aaa33405c13a900e851b0a34807417782ee405a591cb2304c5545e1ca95158a7214f480e90250d8252b2a89c4db1c11544612e8b2326754c4e0bc9312a2f324dc8bc550f83b60552a86c01104b9541e06b80688a9f0b2419543a5874a405a243c54f090d53e61d09016a43b01f490e54e99f0a4032a50c2c911b53e0e31391b885bb0bcc02f8895245e46d44f481fd040a21ac80782c720261cdc16e8f83107a1bd41fb93ba851b0a3480b49bd8002003c4de5363a0161a249b1547d84ea405aa02c283202d3ebe0de87dd02ee040c0ac900d0382406422d8faf02314cf614c9016923f0c0c29e84bb097a16ac2e285bd0d6a408c81081c90e763f3c42f891ea3ff16ac2e29293204615fc2a181c92679348626a927294d7348453591ff0bea17bc53b4d4b8bda17cc6a553b78e4a0d04680529f99ea325c20e8c38a3d730d4678841d192916ee2dd85b50f3d170e57a8add083a2bb210cc5bf0b860862526ca39149a298a599c40b23d5282e5058b32a53b17243cf529b82a2))) (q (ReplayFast.packedGroup 6 0x154c2a6854704e2408c80e901f2022071c03f8fbd0726406480b813d230a05742168119097d04f62a3901f1f7a0664805805d0a6e154c81181c705f2153480e807f119a207c05180290b5604e42d684bf2042134c270901b28da3e72051c19920160be40778029027a14dc2a9854d0a8e408c80e901f038e01fc7de80a30b5616b4810814109be12fa0a0c13d0aa6408c0cc900b0a6e071c2a3901f1f7a0be42a6901d00fe0174917921b0d6a1b1c1319010827b2424146901504ca407c014813d0976164c2d584bd0332402c07781d31c5e38b40a085b72046071c0a291ab07ce057480b83950cea118492443e7aa5e1ad40cc900b05f238bc7169469202216143678109204a40342a18fe082830a3480a952f005204f425e86b50976164c8d7819905f2172c3448141068746aca34833b8d8e4042146c265203e00a409e84bd097600840e9828d01da112c474935329410996014813d097a1ad425d819905f23ef41a190230b6e408499e8f9d07ce050434484cd202a21548d5833b243620948088067000a09921f3c029027a12ec1a190230b6e40840cc814123561a2426688250c490d0e7de8029027a12f435a84bb0b2616ac0cc900b05f203bc7178e2d038e14ec051807b21ae403480881090b0904f60cc84c5027a46ac412933d1f3a0d0c808833b202a0f9c312d52f26750cee01081d31c5e38b41468307271e112c7b6833b203d0d0e99e8f9d027a46ac41288552436131417c85c906864054054828c8687131417c834300d11726a428343800a097209ec4c50332402c2e49019027a029405881c7037e408c806933d0212042c7ce83432022050431286cb89b6407a0a0c199201603bc2d585b70d120502312c28d202a0be401481d31c5e38b426186b51d3e098c81288770eae21c42b186650cc10d0e0528313068504f60cc900b01de04f22e4c199201603bc0e2813d827a10b699e8f9d07cf137c344428d8332402c02e82f901de00a41f3830706120c1480890192026071403e828d25063ef480f84db097612f42d586b5212e48b484c43e78042074c9b943438042074c0658199201603bc0148e2f1c5a071c0df9023201a4cf431281091f3a161426184bd0b5616dc2628689125e4cea19dc539204a4074367907f06850a3693592ab028a27dc84c426d84e2130c1c785ab215d07e61c9825c83330be407780291c5e38b40818105020e403403d81f906760664812830b062e0c4418a90152032404c808952f07ce017c1368e09204639e480e90b10a7e48ea136c1991cfa40920ccc1f904da40541828307202640440cc886f051a1ad44f6428d83f209b480a83072022017c19d8103201a01ec17c81990d964c1c7de901f019200a426d84bc8333040c80681f904da40541849019060a404c1f383072022081419d80c905f203bc014925b248a0a9c0cc86f50df21854946901c84db0a34808933d1f3a016c081900d03f20c4c80c830d202654bc077826d0d963a42146d52f067607e40648103201a01ec014842d2046150c2e48f9d051a1ad4368c4e309790a36a9791b50519172619d8103201a01ec17c81f90192041c08280291c5e38b42b685c7898a46a22b6cf8926521ad401b9536885b00a4216853d203e1714a89442daa5e242419d8103201a01ec17c81f9019200a42e284c309761ad41d2c4c51f110cee0fc80c90206403408381050052070c8118e2f1c5a0cea0fcc103201a041c08280291c5e38b42b681f90386408c19dc5c5234e130a0fcc02103a615b406583950676409421690150eae14f406681f920320e948088103201a01ec16e85c7203a15b4081900d00f6041417c80290d6a52b425e85bd23763f8c26d84e32042408c80d901f11ba3e722e3c33b204a150401081d30ada032c06681f920320e94808805f0206403403d810505f203bc2e3814f2376111c81183e5038648ec85845c7867640942a084f90042074c2b680cb019a07e480c83a52022040c806810705f203bc01484c30d6a239c70090228677074c0fc90190206041c08280291c5e38b43a9833b0f3e41ac0a786d0867715b473e87510eaa38b471781d30206041408381f920321d4c384901d0042032c066900d05f203bc1d885c9088e11141f2844906764054197888f248a42c481185c72a3939f67168e2f020a041c74f47098e121c342e4879e8ea715b40fc9019020e04147178e2d1d3e1d4a473c05f00f6070c40388e7071e494c73e473d87ca42c2368c6952a5117261d892748adb0e9480886d10b92404c29b805f0206403403d82f90aa615342aa9023203a40940e186210df24d3413e856c8da34cf47ce80d52a4917260fc90190b92405c1d18fae8b931534081900d00f60be429b83a52022017c473925301de009c80e86d1058a0f9485885c88da3407429b807b05f2017c9a6827d0dea15b431085c98aa6408a2b6c5370a0507e62b685550ada041c0828e2f1c5a3a7c014856d1c1215b43688103201a0e948088029020a041c7ef873d24a6106c07780271c5e38b481181f9203a42c41f39013057e1c2c3cf85c92a5107e6806925f00be1bd438681f920253f7e7178e2d1c12408c29f901d1cf354a47ef929c9c131714a94473d8ada1b44081900d03820e94808805f00f6041c08282f90042074c7178e2d11ce14dc065873d2046382429c901d0b8a) (q (ReplayFast.packedGroup 6 0x48741368140851b5494a02901105e654bc0a9901d00fe4cf47ce805b01524d3413e90251d7e22342a3856d09b6074c35a9183097a0d0c80d846d204200dc92b815d073909b60549525280a4044179933d1f3a54bc02d800103a622544038005071e0e4c92b826d201505de80c854703a607140e4900b20461714338866082a70a3435a84db204a05dc80c882d01525494a97940520220bcc2d594fb201617042408547267a3e747178e2d2352054ca34885f23fd054e00081d302ba054c1cf901682ef12042a380a9267a3e74a929405202254bc0e9881b2026136ca898f590d6a14644f694d12036492c01b881f290a132c81085bd0c46402c0e39022815305dc80f80a9075a40942a0901d051b136c7ac4177863e408ca92940520220bcca97933d1f3a05dc14683a9203214f429c9025203a021c71a43ad83a602a48128541203a49bc29b9525280a4044179952f267a3e740bb828d0752406440d94a109b620b2054c31f20465494a02901105e654bc99e8f9d02ee0a341d49019015238d218fd525280a4044179952f267a3e740bb828d075240640e9853b0a8614fc80f9025203a0c5c937428d8a6e074ca989025051a408c29d853f203e407426c926f1eb21d0c18f428daa62409495285b720360a3480f84d907431b047e3428da67a3e7401b80b12a4a501480885390992541c80e881f051a52b20bbc00103a605dc0aa85c5204614ec2a183a1203d0e9e0bb8154826b0e3c00081d302ba04d4a6343a582f205521d0c2fb20490e7617b924908920cbc3978500862b405ca6481c720150c3626489d308de541c397881f1186140213dc867104d09d60658025097909b60ae81528433547c805420d84f609d481084cd0aa6016c0e98e2f1c5a40541ce84c30b8a086480586890c4a207c4119259061a09b48068083041a032a186cfbd06260c3418a9019202640940e2807d25010e7623c901b006e120480e8275204213342a98fbd00d2274c3ab9025062a0e9213ac4df1f2508361d685cd0002074c80a9017041a05742828688841b000410685172015083640f92a304ea406492c80bd1c5e38b40e2820d071e0e9c1ce81430b5650ba106c0cd017608341389521072909d605d8275201e03340e983a104e245740fe894520250eb6a8c8035019a01a210bc217075a09c2216c5cd0002057434492b3202d0f9e179952f0002074c41192ab267617240ae8689071e054a146c2f32a5e016c35a89bd119a14f436090248277406c01b84cd07ce274c80e882910e2209c407881f24b213342e682f32a5e074c2a68f59295a3f8c2d5901b257a408c2e2900b075240641f3832f089204ec14692131fa10a36058828c827700dc40f924b10421334179952f00b60c3c18b9013204a01f4258853d119a539c09d92328753402c0e29362874b20a4438881f118614e47f1901b006e274c237937d0a021d54a3c90248687132c8c1901a86771a3c35942fbaa46405480b83a9204203aca9787610a960cec1d29013103e4a8c1a19011062a0bea1d4c0eb0ec2152ca9643a5a67a3e742a580011c5e38b42e683a5267601a4344802f006e00d43ee901b201e0ea41cf84e70d6238f21d2c4cb20361b047f143438002074c92589ed09621ad41c787dd20160e4c80c831708b61d3437a8ae28677074ca6e42fb83a61b0ca4582790e9a404c80786f520e10be623c8d20841b016c8ae820d2026403c03e82fb006a495a132c71f05d906668fa900c815300040118019004a1b0426d90b8814b189c8c040a3a80a4042000c00106764cf47ce80010d6a028c1c78199201600a47178e2d072602a480c9017014a071c0df8135204640342a9845b0212042c7c2901313da492c40f85c7267502a60cc900b01460e4c80c82f900021ad40548265071e074c80b8343202a116422243438332402c05190170726406422d800106861b24366855505f254bc05486b5267a3e7490e90130332402c0518393203209941c780290036008401381d31c5e38b421e8f8525ee403425d807b07490d0e17c952f0152000435a921d2026066480580a307264064132838f204a10b416e834300f61124a74442d80021b1435f902501460e3c014801b0042009c0e98e2f1c5a1d5c80f951325ee111a1a1d52f05ba0cbc007920d11210996184830f202a404ca97921c8153242429b800101460e3c0cc900b0052006c010802703a638bc71680a90d1254c480b9025256e1b3436490110726406418b845b019610f497b95168153099405480b10a6e000435a819920160be407780292676131425d85ab068604fa132c0b10332402c077881f24b204fc2d582652a2a407a132c0290a6e03bc05881992016207c92c813f0b56136c25d4141a032206c809413da35620940354001805204f425e86cb005204f425e84c50986066480580211f7a000481185b702823e7434482650162071480c8fcb202a135480d946d105221c42b083e78eaa1d5c4269024851b3ef42b04265805204f42618001204616dc0cc81411f3a1a247de84bd098a16ac80580ef23fa04fa0a0c029027a1b42000cfbd005204f425e81992016071c29d800109c63e72000c029027a12f426284c30b56066480582f901de050409f918523560004a414141805204f425e8199085904f6051838f0332402c17c80ef0052009c06480bd0a6e) (ReplayFast.packedGroup 6 0x93479643e7a4ca0f9c2f685f31a6511663f187eb08d50f9e93283e71af910b62b7853487cf49942f38d3c876f429c836815f1fed0eb631e8d8e873f0e7c5508a810b9e2a421d4c1f527450e9ea1f83a7209205947e243a782c605847d9439f873e2a1c53b439f8bca4b121cec78f0f3a0eda1cac2f712390d0e8be86f284131fcc104939a859701e417882cb13d10c7e20a8367024a3cc218ac7d705f50c36322837685f71e94a2342dd8e5e1d62153c7d925a6110a146c7290d650836206820c84fb122c9d3420d9e1a08345ce426d8d02480210cc355272625048b4420da1be4ff20e9c1dd0cc1066638f82b30e2905de2888e6a82831cac67341358e5e1a1c44140b18a76072446640ab88263c02054c0471cfd028e393931c800f14ec0698621032a218c929827d106213fc003808c8123103c1df401188de3f0a006c7490ea2154438a40058a160d32000c0a3202e00041798295202900060548005019a4cf47ce800100220e54a8a853b0a7a00348119025202216dc1d4901710b64062008c001071e004480881770a76408c05880a920160014066933d1f3a545491385b70d1100460028395001b4cf47ce853b0a7a408c81286cf041900060518001202e116c99e8f9d03a6050480781ff000a033405d80010022207c925825d071e02449519523202a2514809825f0152402c0068f85230e06fc80640918282403c0ff8011103e492c12e901700020014066933d1f3a016c09a88cd08b602aa008c141201e07fc99e8f9d006a0004054900b000a033405e8e2f1c5a01940348689098a405c1ca80e902a6405480d80111d7611e47f185ab0b6a1ad48d490c50122435a0a0c28f202d02ae03e807b001e404c806925504b9004600280a920160e540e39023267a3e7426484cd20364a94810400d8152402c00280cd267a3e7403e807b0156404c8069255244d000600280cd267a3e7402d80a9201640640e2800125064aac93588cd103e02f40a0901b001a40441c9880703f21ad400890970b562f8a006c0a9201640640e2933d1f3a016c00280cd0002233440f81410332406a000d0190152402c000807d00fe003c809901d001a403c10794932036050440f924b03f251f48084141800a4cf47ce81530729003603f901d001a02a48059019038a0014066933d1f3a0e54a029011072649fc1d4814110e6406c8d584eb212e16ac4164199800a02f4a474177872a00120a0c03702a61324994881f001e492c12e40a9800a03a405485bd20424cf47ce8005028213341ca41418152171481185bd20424cf47ce90150282404400280cd07ce237c0bb901f0a76199c2af417781d600120a0c0010a2e405a09dc5d90bca32c2054c00103a60e9a002c177000a154c18a9022800b05dc0a0901f280a4044a92933d1f3a074c002900b038a06fc0e39019201a408c40d80831c6a404c81287570152057409a86890c7e19b44be40a9aa4a50148088177000a402c0e2901903a606fc8068083038e408c71a90250282407c3ab881b20260bcca978199104e203c2a79017051e403a002c13b0282407c0549525280a4044179933d1f3a00040e9815b02aa0e3c0ae8199103e492c258825d04c6404c00286b5010a52b45f180cb203a406c188830d2049066609d8141203e4cf47ce95252a5e054c99d901b098a064623c84ba8277050480f933d1f3a5494a0290112a5e074c0c890191036404c09d86b513da492c40f81990b7a40842168df883334cf47ce94052022050480f81d30322406440d901302761ad44f6924b103e054c80d84b302ee402c0df81c7201a408c04185bf0b6e032ca5c94888277064480c81770282407c99e8f9d2a4a5014808952f0332402c0e390230b6e408434484cd26763f8c09d41998282407c054940520225494a97933d1f3a16f42e290212046133433383e711be157a0c8c177038a072410c41778282407c0549525280a4044179933d1f3a54bc00081d30322404c0bb901b006e13240a99329103e01fc007924b203a09742a6838f103640641c990170fba402a0bbc191202602140a0901f01525494a02901105e64cf47ce952f00b6074c23c8177250601fc80e854d1036032c80c831103321ad448f89bd040b1314416419980fe40742a68fe282ef064480980850282407ca9281d302ee066425e881b019612ec80c8311123d06660bb8141203e02a4a929405202254bc2aa854d204a40743ab807f033212fc35a826d05ba40620ccc5ab2a4a501480882f32a5e4cf47ce805b0152153480e807f269a21ec2a990231fba22340a0901f0aaa40943ab832f08923f3c3239017204219940c58afc8323050480f80a92a4a501480882f3267a3e74a97805b00fa48747f292830d6a21ac4118153203611e40bb8f59216e407481286f90eae1ce20bbd33d1f3a5494a0290110282407c41181532036131426983e682a700dc264950682830bec2a3933d1f3a5494a0290112a5e074c0a081771036404c0c886b52306406c01b815311aa208c9558065026a12c20a9c4db0a8e064435a84bd08da054c80e902503a605040bb881b20261be405485008323054c80e90250a8e074c0a081771036404c37c940520220814054952505e600044f6886f24b64dc415383e50a0618540c881988283054c80e807f0a8e02a4a92940520220bcca9781d3051a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d0a92bc6811aa649562ce88c49de31074778524984424b8291dc1ed14d548d6209949aa4671cac99a42d185a24102917c2210b8d48b639580a105d50b46168890c87f73c6c0d38f110a221c641fd88630e2638d42bc8093812614c2913c2b32772066206fd3a101be0d42504ca092249487690e83fb1e350a262ab8288a43b1c7428881770e261a544265213a0be525c0164201849a0802835c237289e1a6c83548bfa47e22fca134095812a40828b9c71d22e63c42479c71f0fd908069578f0d055e417a045c03b059a080404592ed11e5412e096904aa41b009c15793fea41303ec0aa51ff8d0e3a720b3c5e102cd41ee245907aa3fb093c17651ef822a479a4ebc72313ad47560c78f9aa39f1cbca1351cb881a48228e1d24b103e52128ddc31d22f946a61478f2ca33f0a5486b5197883a4f248af518d8e4626b28bec7a922f9461e1a090d6a2fb1cbc47d51698e5a509a88cc31b21af1064050872b05d9434e0d59290a18b107422750b9a90e42a2858c36328ed0fe633f85830f5e124c1fc47b58f6a1f4a17dc72505f542be33f941ea133191c3cc8f10a12f122c2d4508580aa50aa58ac70f0e2a0c44a65430f861e3c02223c0c9088d05b698b80d502d92c16a3a8b150ba62c126e4c0291f1636aca70408381064b32168c88b05a135466e48d1f1aa13eb67d68d06a0ff02fc4d28442a0ef102c1ff4c138f56304a1f3c9c328350e7e1f3839ea0d71f5c3cf905f8b2e1654016504da2961d5c88e50498e5610b22b1c53d0eae158a812c1d10cf53ad675a89bc88eb1ea43979369124a4e5c47d894708ea205c06c8758924b1ea44924551833215447744d8d8f5223ea2e7cd7b1b9236342e78d6ea047134c7ac4f4b9e963fca810c40b056624f24f4c15f13d12e862e98ba0821b165c086501f810a4aa2499c07b126540762d68d3ca03702e4063857ea03318f46884ecfa3d23b3c9fa5017a61e465a80ac58f0b95404628990108bcf35cc2f38dcca02710fc9ef8f5ea0231934317500f893a4bf2806c2910719402e076857e9f170f047c54fe581421cac9a1428d848a0a327efc2b10d3a50027e8c51106993f0e0c78fc29f9f1cb432347778eee434a7e2cedd23961f127e1d47b089d194e329929a9f7b110c184934a9d6b1d1c75a4e2380ae388a7d9c07b0c4214fca284faf846a090c0164fab8182110a7ced3a516d13e6e20e94c0885707142154f89a25a44643ab91329f0b0d5c4e74f6d879a40227aec331067e197a798c2f112453c063c887890f2e1e74a9a4c138f5a304a5f1c8d517c507e617f81f89d97104476540038382000a3c9c7850f250c5633284c2830b1cac18a40a9830a02a239dc1cd0e750e960e683a49b770f546dd4eb18e46537a741c7d5296939fe06794c29cfb00c4a6c4e7982ea52ca723c30924691d3e2a8874e9c5f0584a464db1804a36c2129c7c304a50d1639283448b9313cc2e44e2d881a4f8a715c58f1d6138261b6918c9c031c6483b4df98f5647ca4a6c01b129936c600c93f69afb1f5c8424a618e324f821a2c4110689177e2ef8a608d330dac34c4d47905a49e4298485d8e1e1c542aa92a68327064c42e922a9a7b06fca674d338fc614b2690d26b2556543435b4d0b80ba07149174cff81a23e6a0e4c1c920991e4e3c6879b0f261b2a67ec7f526e923763f988dc89df13d427791bc99cf0c6c2ac875c995b06cc2984c89883a2a825f1cef706b9059e09c8166964b137c9394ae38f46417a550c35b20852a462b7852c91f723ec3e34a8784de4cda09bc1370266235a53bc7a3233d299e2f08b249413129c028853093ef379c6f6872f1bd527b6393850d093e14ca4f4c07900b6033c8ea49dd9d62144c06589d38cae4b7a2bdc60d0af6183a4dec7150e1e25f618887508bbf177c4a2c5dd1411177e2ef85e10bda33f22efca650ba6299a2ebc5d71a1633fc53b85df1a6524be02a84a6923f03a40fd48ffa9b2033c47f49098576087a47bc40d03464eea474c29b11cf0c4c13843c5878a3a0a46fc1f50c15237620783d3070a1e443e948d58e3a42ca19dc71b067523161ad8934910700f424b94b70119161e11589051132161c353487b82ee1e6478d48678c064022431c6491c55217e635885b8c72322a42acc690c723222418cd6f0c723722403cdcb0c7235c23f5c5b9297d1f761ab8db080231504008475380aa4c9c253474d9d2a12ea3a1c12d024a10ca39cc0511c791c2620e8cae88ef03cc23b46fd8a7e3eaa368c2a127e90406080931a8d9f1bf446283e88d9b394c127828c8d973a5425f46c98fea153a344c7a51f624d6c3cf45058f7609bc8f78ccd029a4a1c3ce87970f121e6c2e58dfd0aa6077425b80cb25ca0c2403785050535194638c871f06a1191e38e91c28c8b00ac15e82c306224842312c69d02ed17260c280e68b8f0f5465645bf8e3e0acc20582ea8b271c8c792424d825a09322c2c72504864c522b6c12d1e59153e3ea8f5c8a2f1d047234503882a3ec41c543bf881e525402983be89871eac3d487ad1b3635e46108da913ba130c54e814d0bfe09bc8b583cb26ee351c1d98651096e39c403785051f960a6a261c5030f5236a437084c31b461dd468c88f7239d059e3e5816710ae2522282c05300920632281c5ed1a9114062f48d4889871ea436b8da888c3105412094e0849b) (q (ReplayFast.packedGroup 6 0xd7420b86e10f86184c53587bb23aa1e949f4861f0fae274c2c788f925a604341a9836506ce12dc9b98fb1289e063c8df809d0f9620e40fd8941128e14bc07488ab116a122c81384cf0b8615741f5410d8fae105c9f487a50f3e1a5c3a1838b25360434a274f8d8afe14ba63cc4172699317612380550719187e62e8bf516421eb43e28941129624144558917118231e49e3907d0c3e48fc6234c7999be3e3463c4433934a10ca63ccc830c6a31e2858c4171abe33c431b83212162368a659cc1321dd32761908c9d0899187e1ad922105420fbc30f8cb29b2b2f4491f8acc98bf2bbc56f8b011912281a62ecb2118ba36541508c7698bb50dc1508c1598ba18d462f4bf5982a2fd2597c321165d410e09c94d320852ec683c88b3128e300c2f687ca97430f547d88ba0843308645d8547b97fa2d2c56694fd177d51e6611863917f151de088868b914604e4821839b03fe0bfc12f886f10021a2c2c48848a69f35b46358cc124422c42545ca7b06aa27ac3d68a8b269e48143e4803f128224fc45194a91a6e044409c9043073607fc17f825f10de20043458589126942c6858844ca8eb30a431c8bfe974352740138598951f2e8469d85ed151d08666198d5b155208646c24c07a8ea301c5fb54758bca17645f9529196a217945a54b938bca174c5c94ff3a146058c7f9512b85e6438a831d29120c6066ca4880caa06344b489591312192001c8184c078ba6301a2c2c419013616125b6c1a516da18bc3ce90de96db06943184b5f976e2db45af8ac324422d3260bcc1717f150be3d4942ea8db357c2f68aaaa8d3359c2f68ab0a8b7359c2f28dc0a72b4e545c453fd984a17945fd4d7fa442322a6a5d3fd18692a7e6a58a9e81571c843d180aa9987330c31c8d7ea4e349c457a543fa88e091c11b943e984f309c31c8bfca5ab027496a5451985a17946015447882e3a3c1c6812d1f6150fe20b904b1f620e1a0e4c543039150e63e1872328ca1b9c655542f8f561eb4605542b8682375e12290d699232fec31c8c249673375c6198b3919224fdc677541f8492171aa0dc1d70cc12cc61ae8dc319ca30a459893f7190d50163d291f9082e1e5c2c95401887e47ac89753fd99e2376c59e8c9527ef0a847c653e396a628c45fc8115178d4c568b392a9269d41663d6835520b136e66ad86391b7110ce1ea87a50fb20d8c41b9383046e091c091843326293fb62fa85e914f1305e31b8c1696433fb459053e18ff245c29edc24929c131f6633863718f947f612582390059354639491fc8bdf17bc6a853c9882e3c929dcd04b1f15396e3d187d50d1e396a661cd550bb234fa09dc13b1986174c65a51c78af215ac0654a89a38e03fa1b6c36d151234d29daccb70c6e334a545ca8b1a6e178453d4a8b8bda174c5454a9f953e179453c530da61a1aa29d3cdc10c72359a5d3cba70c722e229d2cce10c7232e29cdc16f0765274e2c789d2843b0874389538fa69a0ee29bec0b928714dd615782e4a6e7412c9ed5363887210ec06543eb87d6322a9a6c3610746055407d83868e7314b439c853098ef18dc31c8c76943717b42f48a1aa697330431c8ce8974b2e9450e85e117012e962e985ed143d2e1e5c38ba48a0b0f2c2824ba9971a18e45d45343997a18e4672436d8bc2174c53c414786da051a086c1a102194cf620d91ca970f18e45c3533786c2024499a80fb077138267049356a66b513ca4a531b8aea435c0a091bd00ae483a8dbc3d127060d8c8db8237048e1e943ec8743262b04049da45918b2216025bccb770c6e2de2826d04d228542c620d90b0a3ab47547b08d2717e21eb498a8b7f06aa53d457f88e323c6088419e92691a564ecc2d38d08a62b3d843d28d2723aa342431c8d230ff23bda976d1d1176d4aee12090d6a3ab2fc47b08d2725da250444c8d0923aa2dfca7a91d10c6e2bfc0878f291a3147566848db1081a0d8c31b8d19034642c4100946f1ebe47540ee94f101c9446611091188403068c2068363216208040ee8f5e9ec332ac697464b8c964052791c7231e452f965f0863917c923e67b0858f11f23ab28c6c4f91d5532ae5f8918d1955226e115889a91f3184c9c088f9096e3d628c6cc591a124aec8c68b7f0f5a47bc92bc1ef14e147be2f691eea31b1fd431b8d190fae4632655cd2f1a1232ac62c8bf116fe1eb41ad91e3022a18e453881ef1a4532ae6558d2ea3ab4b240f785de995732ac98a8c1f195631645f88d09195e306c2e992ed1a22250496188ab23a932ae62c8c1f1956349c20b87a50fae2fc468487ad0f8a250431c8d230ff2253c92b8d2a99573164384931b17da1ec4655531b97e232bc1ad91671282252c45588c107d2113414e831b06423d0c57f531583ea48ea983c241233d4bb63e387ad17e14b963a2874701951c269728bcf25ca1c2462252e598b210745f852d39fde0b0a30fc61f1d85005e00b84fea59b0a847614f7b86623dea962c1cd02b14af69ff81ba99cf339c8de52b7a6ca4ace11092a2a553252c11092a791824a8a493c2a10e5e4fd44939426a5474c6486b529da8b62eda916c41924594a6e9c094b09607160c58143af86920eba946c221230d49e614587729def3bdc46a83d88a9f1e9420b854ea4eb08848204b038cfe1ebc581526b8746528a932c0a1237a234c93681baa4bf113492dc29d0636) (ReplayFast.packedGroup 6 0x3314373921688534f743e2893f11da251c45b842914a2296c23ac58307231a1c93186bd07224a22214d3dd02721f1449f88ed25123302105c6e108522f4c5e88583098a4f743e28947102e22dc5ec86870d72498c3778bdd124a1cbc8be82dd05e2082c35d80d904ba21dc43886390abd10a637093dd0f8a251c45b86ef0852331c8ff8cca88533c8437793dd0dd61f144a08429197233ac2c186811aa623142458c4f0ade46f41ec44298f8a24fc4768941122e1a1c399813919de2494833829d085232dc2c185b1118a18ec62692af0c2e334a214c7c5128e22dc343872f0d76017c40b82dd22fa036449286b9127e228ca2e8475240e10a45504cef8f8a250465e8cef0b06354c462848b18a615bc921d1bd01c9489e12084e89e431bbc79093a4a42f3a746654f218d0e4f743e28947116e3a749a147338d0e294452f8a590b061cca533d2c514cd34fe3d293c898db34fc3e24b17962e48846364b379e422cda399c8c508e91ae634387330d71096e343873504b548161718bec98e7278c83c4b978916243a58dcb1b244231ca561c817116e2e5c8e78ac2a3f32c5c8e78d84a3ab249492d917c8dff250444c893f26ca1bfc8e84c8d954a36046448c8c8ffb0b94176915d0ff92b1695b8bb6943f28943d78a1e95872b0c3d78ac485c71a1c492872f22fa0a7435d831b05c6095c3fe51bf986630bc61887af181146de3e191d499571f0c6554dc9882e37222b1c0d90ac53b2e2ba947087ef102c91343c98fe63b2a187c3f7061d04de02e813681f303e4a534209879208228d9c7d925ed0ca602f8328a31b016c8d94e39806238e2165c0d10595190e0e1864293bb163c4ee447782ca11da8b2c2ff29f5001e0e1800688bf17ec22f49898e3e2622366c9a10d9943be9f694068f5f1ebc8ff423f847e511a799c10d0dae3ccc1aa87cb128243bc6bd9315196e4e4c52c50ef86aa1f2c4a0931520ff32ec9c98a5c9e671f2c4a08917120a2edc56c8bb29e43465c6474af38f9624fc45194f518f22bca6bdc7cb1a7f250448b890515b31a0483c904113c7122c345c221121d044661894f515b1003e35a800f1296230449f8941110a04443458aab0dff00fc4518355295251da345cf3313c5044691f8d84801f283458b803f127e228c1aa94a91282245c08881390d160e6c00786ff217a499c119490fa45a243c4694c799422039456c8b1919122b9a247c48f0d061a9261dcbb70f96250444c890518f24d149028379044230c461d877b01ca1a94245931f21ad328e91f8b6e98f34d1c5db4bdb8fea4efa3d8c40b0f612ce6a52815706ce3c82527cb390bda17a45274b3994a217d46514a8f97fa059c53e4a3f99c6277e31c8cba8d2f067ca2745e18bc2174c2f68a3e8bc328f42f08c5a821b04341208697138b467c41b494d8e56026496047b19666459234bc10d0482467c2f7c2411ece0d9422142c585da0b141754443a45a435c162c3310589043636b86db021910ce2518059813a01621c4d1eb0f6104361c483c3071207b408643eb8f8617ba086c389021a0fac0f7835d1af625321f5c389021a1f0c2198bdb0dc247546b885e91a7e2ce21c4c10d07d61ef41b0826f07820ed41dc81d90712103c9a681f50886271431c89de87130fac1b087bd078209bc1da83b903b231e4370838887d704341f586971ae218e40fa8dca8d2f2a3c34b80e51bbd1a5e5ed8a8f18821f1449f88a30d2d36f634093b3182716744244697957233e46c78c89193d0fae1f5810d0f86304c1ae86e108a2475434b80e51b3d304e5ed87c31ae2304c59c84b323aa34fea758de8982717b42d08ab327662aa25d8c0430d152cc61ae894d966218e465e8bff1ad22c349fb8c668d2f17a42fa8a7e821b04341e18696928b030483f48f991f234442e98d088d2f0434370869688871ef41e0826f096e4cda1c4c3610f7a0f0413783b50772076415387a5029e42941c489a5081216621c4c3610f7a0f0413783b50772076415392f51bfa110c1c480c10c3d1a5e1b087bd078209bc1da83b903b21e9434b840f292a0efc9a6894d075216063eb89ab0b1e160234bc3610f7a0f0413783b5077207641538697134a102441b861f26991a5e1b087bd078209bc1da83b903b20a9c97a8dfd088603041c48c790c3f0d843de83c104de0ee43d2814f214a513a1c4c3c10712512c14d410d8dc21f0c8ea810d0d2e304c921861f11f21f144a0890503ee22d49e585c7a4ea171a30fcc1311f2352c30f8c0329d630f247cc5dd0bd234fa34bc10d0dc21a5c47c87c323aa25140fa90ee91f31f0c8ea894511f11a5e08686e10f86475490b861106ba304c3e28941120a1a5c20783d1116a4f2c83e8c0318261f144a0890520fa517469f8a830442299ca52838c916b36f46af410d8dc21f0c8ea810d176246dc0fb84331a96463430f88b5187946de2f4918d886631ac6b68b1118060a8481981f719812ec608686e10f8647545d889a5236e133c877d0ef01ca30d2877c0e521631eb43e2894b118242c459e4bb1899e23e60fa8696916b2f3456e8637054230848c68f4c8d2f352c30f8c03187a28e42498bb08c3f1eb43e289411296187c4608b43193a33da30fc8ab120a41f49a744cf8bd217d4541410d821a105c8fc81290b8e0d9c82784b7289d043608683eb87a2263c25b943e821b))) (q (ReplayFast.packedGroup 6 0x459c49f88ed128e22dc4a088790722124423a8c968923459c49f88a327ee322450744758b0626942b68f2d021e04942d48e5320f50e462c187ad072110a6007816b05bb0b74124919e85bb092412dc8370bdd05ae007810d02ce1f0c00b86f2801f1f0c00b860f0416003c36b8167023e05ac12d87c307c62ed48b38947116e287c5338ac284b7459c4a0889906aa47447bb859f21122ac20b5c20b001e459c4a588c1048a4a8a007c7c3002e082c0b3811f22ce250444c87ad0de646dca75816b17664d9400791d082d7059c00b87c31e661bca0b3c6e702d6059c08687a5023e082c8b3893f11da228c4a388b7128222ac3d680170e4650e4a3294eb191a11d458b416b82d2059e08f87ad0f86005c30783e31ea61b9c0b3872328ca3d84a75940082cf1f0c00b860f07c61b9c7a98f550b0a10643b491bd241e050208fc20b22ce252c4608947102e1eb43e180170c1e047c086825b02ce05ac09c8a67051e0a6414a82830de60b742148d63247e2c22214c4291ae10b761b982c70e52340414e82dd06bf055c0ac8f972946041401380c5057d0b7684390a1211e3f340ff82f31fa6035443288692496224412f89250655096e08f825b0f4a082c8b3893f11da228c4a088ab0f5a1c8ca328c5f2442316c51e8ccf2085096e08f81698482461a08fc01704161f0c1f1816905ba459c4a38817128222ac3d6825b023e1b5c1af84298d0e473c3978af723e62c0208fc11f073703949a7425b802e1f0c1f1816905ba459c4a388b70f5a096c36b824505c60d7e5458b8885bb1f0c3078a7f14ce34ea12dc7c3002e0f8c8b38941122e241456c811e82d3005c10586e70f860f8c08f9167127e228c4a0891711561eb413683d918be4884a7a8b5c823f1f0c3078a7914ce34d200bc6ef05ba082c12d810d023e0e6c375942f0f8a251c40b8203002e05a2101cc0f1816473c567416998662b548e78c2e802f50bc3e28637128e205c45b8941122e24fc262945d0d02354c7698491092a03946de82030b4e05a400b8cb3186d005e35c91cf13262f2c150835f002e1c020b4c7c5129623044a388b714022b6c56b8ac923821ae48dd835f231a05a21cdc25b0dde0434a1787c51282245c08f82410dd648b4136829d18664fd46174169929623044a48857238204dc0b442dd8416096c086811f17f650bc3e28947102e1bbc5ff91cf23aa2b3212dc11f04161f2c4a08879122e1bbc12d8a2b169a2fcc60781150c6e1ddc8f292f923ce30143bd877d06a608845e085a92902122c20d890f27b2205212dc7ab023e096c50c82dd0dd628c216ec7cb1282245c13694f51401096e375825b0b061eac377820b0f96252c460811f05ba0e6c6198405a47e2b521cdc3d907362af46598b56873747bca7a8ac885bb1f2c4a0891710f2028431c826d16a6308c08a9097209109b6a2e868113c6354a12dc7ab023e2d2c12c86eb17f109663e58941122e51743408d5329ea0884245890f1599047e08f8a930416459c4a38817023e096408686ef02ce1bac8b38947102e096c6c28d8123aa47e212dd167128e205c4a08917115624fc3d6945d0d02354c110848b121e039458d8dbd06b631bc8e78ae082cf34ec69b91cf124a45f40b38b0084b3047c8b3894111321eb412c8f7704b61bac5ca425b922e22aca2e86811aa60884245890f01ca2d7a12cc11f22ce250448b889917024d9412c86eb1a69096611087ad0d02354ca7a848b121e2c0208fc20b22ce251c40b825b021a047c377816b0b061bac8b38941122e1eb412c8aa528ba1a046a988c50916291c34583d884b3105c8b38947102e25043d6868724c623141a98259155229148e7892522fa283414e831b04822674a18840484b31a1c8b38947102e250448b87ad28ba354c245868b01ca292c8e78a0282d729ec53f91cf124a45f45038167853a0c6c913411f8dde047c12d84c50dd6082c8b3893f114604340b58259191a059c08791a9270505ae105816b1bbe09663d68d530b4e059a08fc20b04b6043426286ef0dd6459c4a38817127e228c644826d023e0962136c41508122b7c63391cf18c509668b3893f114632243d6826d18c6355c1b1825884db1eb40b592631ab60d4c12cd45d04420e2c0878166823f0dcc8b3893f11461eb43be858b2952047c4f58d5728ba2ec46a9411f82d6356c3d6813922ce24fc451877d07360964a5485890b16250448b945d1aa63b4c02181671012200c08f425b8416096c2c186ef08521b8437585b122ce251c40b826d05ba156430b426d944609b45524617a2ce251c40b8941122e1a1c8e79067240213e40a089fe8b632abc9fc8a2488531bbc12d87c307c6082c3709167128222647bb893f1146322426286eb14ce13ac278842902d62d949218bae88532d9c921821884b71b841059167128e22dc3d684c50dde096c53d91ff14fd096e8b387ad1ae205ac4f586ff171105ae09c9167127e228c644894910ae251c40b88b70f5a1a1c12d91cf124a1cbc16e86bb04b24bcc43e816702d6208c019950684174f743e28941120a082c2148bd1179e41f45eb86d717a64f743e28947116e2f643d786e717b910a63e193dd0f8a2504105860f120a10a408683e30dae46dc2d88a67196241f466245b194a241f452c4429a7ba1f144a0820b128e22dc4828429194a32c4663907d0d0e) (q (ReplayFast.packedGroup 6 0x1eb43e2894b11822504455872913824d641af89c523aa325a1afcd710c6e327c1008db284b70864112813304b61b5c3d687c5128e205c4a0889906be0e241c88bb5239e2b1a1c8c35523a23ddc2cf926315610e2658891cf1acd0d7e5dd91d11ae23ddc2cf85b084b71f0c1f182190f5a08943e2894b1182251c45b8941113204cc12286d70dd64adc3d68bbb05c62ed210cc2250266003c10c810d04b64d2c660831f19f233d49388ece863f114431b8cdc85bb2bbc65e8cb90da2311a12dc249082e1eb43e28941122e1f0c39489c104b6330418f829505b90c7e18f8729082e3544680809b053a1b3429086371d5633649fa8cd484b71ca44e086eb0492105c3fd861304b60b7679f8479047d096e20b829900c229da10cc2250266003c10c86d70f5a1f144a089171132330412d84511d5613e416e906719e90b7652f8b7323de314a10cc7ad0f8a250444c82191981096e31b8b6f1eee295210cc63904322dc2116c6d719710896373813284333ddc52b4133826608b410c87ad04b61f144a088ab19e2089459e8ddf244242c464a42258f5a1f144a088990449096e099822d04321eb434080e504b6459c6a98941128e22dc40b82dd021a1674462835f193e473c64b435f95ca3a7457442dda2ce25043d68d5304460394340859d118a2da212dc13301ca1a0410c87ad0f8a354c4a0859d118a315212cc35b16b508b60998259045a33c412d91cd1a95096e1ae8388845b0864099822c84b304cc10c87ad0f8a250444c8225045b1eb43e28941120a41f407286ef195504ce099822d021a09646ef91d51ba909660b4822d8266459c4a08899043208965d98f771555088e8b3893f0f5a088a088c3e30dde0442111c3551b7908666af821922ce2504455839a843304cc6af420b972e41e2103c4ab1f6104e69b38138840732dc577936716d505b65069221148904e60218ed30d021eb41aa91d1044e4804a54847101ea203440488810b1a186c30e84311d863e6c17e92f282671eb4636411186821c943fe4017a1ae0a5412d400f802e003c61e4017801e362c0078017021a50bc3e2893f114604441248133156a04e43e2413394fa32ec69c8c8918ca3cb40878a8e8223005c086942f001e1f144a588c1127e228c4a08111026605b41058207040650bc3e28941129623041058139927e23b409c9288841722ac6c38b191b0619fc589919701ca31c2103c00f002e0434a1781110f8a250449f88a30266160c1038aad154e19fc46280e51491081e0078017021a50bc3e2893f11460444099816d0dde376ca1787c5127e228c644894b118231e4072923f193105b63e2894119e63324676867f0b0623140728c508267356453e8cbb1a7232240728c648223005c086800f022235b40998d871a1a05b46c14133801e005c08681111ada04cc101ca6d155a2a9c0b6c493211904ce00b81110f86183c09c81328223003c6c5800f156a005c09c81110267090491690d706be0a5485441118f86183439580a1011f13ac2164017801e2edc00b808f02222ff45198c0d022a1eac2c1923123ca479c40c872706a62f24245840d03464fec9dd4111801e2edc04780170f860f8c3d683550f8a25044a5889920fe230408886e702663ddc559923f142104ce3e1860f14fa299c69c41118dd6005a047c00f011e30f200bc00f176e005c0888bb70f5a1f144a0889915e6047e6ac8f77154d005e0078bb7002e023c5fe8a33022a30ea047c00f0f96252c4608941176e0d5483f92b32605005e0078bb70dde1b6ca1787c5128221e400b8bfd17d628cc6068c31022a160c24985a8802f1f0c1f186ef0db61c941a0800f176e0d54981822107e1003e1058017001e047c086942f0f8a251c40b813302da1b9c10c8391285e1f144a38817040630e42c187c5127e23b44a388b70d0e1ae46fc92630b5e1cd435e9289040e071c12e863910e618dc047416d82660b7408f4137853a3402099c11f021a50bc3e2893f11da251c45b8941120a003c3e180170c1e04dc0b4816b026641f46048c2f0b0616bc31d8cfd28f104cea1787c5127e23b44a388b712822414514898b131a2fcc5fc8bfb159a5174340848f1bf208b411287350d7a097443788010b1604cc2d94137a85e46dc8df94eb0431047e00787c3002e082c1f187cb128e205c08f86d70dce50bc10c825904060e440b68b57146a04dc9d6416d8f96251c45b87af187104de2c187cb1292215c49f88ed128e22dc4a0887916ae28d44ca8c3715b6045434386b91bf2088c114816d0b521cd4944848d026d0e465f48acb239e2fb212cc6d7285e1b9c35087cb128e22dc122872904b2303c1718c0a84b31f2c4a388b7285e09643e1860f21ce0b1c1c883f188321ff21c8c29704fe3fe487f803503fe08cc432924b04c2488c34387351bf109669028be884332f845f98bfb25f62ffa08fc20b0f96252c4608941120a003c00b811f02ce09648db907d080a086212cc00f023e059c3e58941113224143e180170c1e0f8c7a9816b20fa0fc49f1416b995603945f3416796962fe4a7a8acc823f1f2c4a08917120a1f0c00b860f07c6003c8db811f20fa2d4c5188c09022a4e4c3d592f920de1dec1108753121d047e5f98b4b17f21eac12c400f8416459c4a3811f02ce003c086816b049210a41c88d8f1b12205c8e78b1e8723) (ReplayFast.packedGroup 6 0x23044a08899256e4ec209cc6e7027105b6042808105d504e609c8417001e04a40f780f5025605b43d687c7128222ac12c827d0c7209b213ec7ad0f8e24fc4a08905208208841c583531b7904e600780f5025605b40f787ad0f8e2504455815d04b218e409c826d9906488459641398f5a2be409c4259801e04ac0b6822d8f5a1f1c4a088ab269d05b60f7835c825703d400787ad0f8e252c4608941113207bc95b831f1b762e1a07ac12b040603d2095c00f03de003c07a87ad0f8e250448285c719bd048e4d0816d0256048c366849f174105b6127872b071605b43cd941682db093c4d0838b0a061e6c96840f5880a003c13e816d02ba0d7412c80f50f5a1f1c4a08917045a18e45788ce518961b5c3688ce0845b1eb43e38941122e1b5c16e40f58f5a03d43e3893f1b7a337a0b6c00f03de1f0c13e816d045a334420c87d70ff629da116ccbd23aa08b20b6c00f03de003c3d6815d0f8e250448b80f526fe2be413640f596d60d543d687c7127e228ca54894111322dac65b8cb523c64d9407a816c84fb1b9c13e458999a24c9213ec27d0f5a003c0f7835d0f8e096449f8cdf1b7a330213ec6e7001e1eb40f787c71282337c48b89050f8609b483c827d0bc51616392808501023dc4174456d86c651ba24ad3af1a82364a0b4ce2d02d200b2248c7ad207a1f1a247cb93170217645c2413982721eb43e38941122e24fc13683d904460d6c9fb8dbd1581088e5ae863916c504e63d6945d1aa6010c3e38941122e3b4c340893f114622ac44c835523a2089c9008223295204e42c4858b18f511d648b890e88e30ce43b94451816e03041a8443186a65132214c02b06823ebc392840b26e910160f7800e8433386c4214203a83e003a0b6c7ad0f8a250448b889904da18e4101400f82da2ad400785ed1ada05b610c816d1471086600785ed180605b610c84050f5a003c23887c7128222ac214843102da2a0c2f48a17244218dc3758a3b08a229a20b6c00f080a0864238843108521eb43e389411156241423a85a10c6e41e454a845102d911d6202821908e21eb43e389411156281c53c922107b228f2218c7ad0f8e250445587c314160d749108a428853003c218842906d910c600784710f5a1f1c4a088ab080a1f0c47a9221086111c65318219801e17b42fa8d090dd6003c20285ed04323bc463583d91abd10c61ec85e088531f0c37585de880b003c214840515061bac2f48a70880b10a42028aaa8853003c2fa85ed08521bac6844429801e17b46af84058f5a0c7a07ac03f0f8e250448b86811da64ecc113893501ea11c462488a486f728742f28a20863f1f1c4a089170d024ecc4f1916e84b30d5412c4219801e17b4660416b8a1a18c20b4c19f039e404a08fd1bd21c20502088cce721ad003e08f800f1879005e95988e2801f047c0078111021a05a410c801706f625044a38917102e300c0b58c41179a2b743688c3882d7114418f8d310c6e30740b59426802f04441208016863f0c7c5e84219823e04440b48c030c6e105c3d293210b2505a6088810d023e05a420281330f96251c4a588171182086431c8ad31852473c6124405823e044420b800f04820b8e5fa80a10e5642544a689d31ac905a608f816906ba04cc171863918590b8e5148bf7199e424a0b4c1690223047c0078111080a2d646018bcd05c628e2202c451180618dc610416b983a1cbc60c4111823e04440b5835d0f96252c46082190c7228bc5e28b5105c7045482d42199b2a2ffa0b5c6e7001e047c08887cb1282241417186ef1132059c0b5907d04310b8e088811f0dce08ce3e58941120a51e40b39041030f18e484841118f860f8c08f87cb128e22dc0888187048a1b5c3758c4107fa0b8c61c4187830e003c08f87cb128222646bd821997f22d4c5188115178e114460b4187823e061c3e5894108320b1c3e183e304321a8412287290dae1bac3fe86130636439c14b827f1ff243fc01a81ff04662194925826124fe0fc63d488148433245c4828ad928f104461a086e702221bbc98d41118dce10640889478830f047c5ef413397aa18e45e841118d021f0c0888b12823f061c099811f0f5a1f144a588c1001e08641f88d6d1bd2101464e8b42880b11449d443f18f5a1f144a588c106ba10141f8932f19311016585923f1ad10fc61f8841d0c722cbc22643f1a47e2b9a1c8c35d071331941afc6391909086610c818704821eb43e28225a54e252a10cc18702661eb43e2894b1182250444c8ac4830f04cc67b411f8dce003c09987ad0f8a25044558219023e08949e581871ab247346478f9b031e4b0c6ce4187882e1e940728593087e4b3c0c3425b9616358463291971edd089608f810d026633cc10c8cbb0dce1eb43e28941120a33b4072867f234a4954628411f84321eb409987c5129623044a088ab11322edc1aa8377044a096c9b39197023e1e8c390946514923ddc632425b94223ddc5854225976e29747bb8cba84330d0495d84190f5a04cc3e2894111321f0c5db93650223088436d8110826704cc3d6800f044a1f144a089471156245c40b821904b604341af8391071218e431b839b07e2114475592c309f2063c8338f9b192d0fc659591cf1b510e6e1ae8d7f16690e460078133044a086412d810d06be35c45988391193e4fdc5a3439188a247221afc249082e)))) (q (q (ReplayFast.packedGroup 6 0x1cce13c83b48e4b1a6c1f591a30ea11c862878e6a8e2317b455146b9a72e51a20b5c6b904b6263c11b904b048e4e8c0b5905f0356179a37fd12722ae40fc8ac87ff222d176634d85d88d7f1cbc6ea45d98e1e1c5418885d88d77368431b8d5c8d73096c4c78dab095604022f3d3110c590efe2f38aba870b37947b78dde82d716540ce816a869351747b78aac85f73ed46b7426d9b9a36d431e8d9084b70404271810107a226e43789495131e0d943ce840f071a096c14d86e111ce4574138845905ca04b406280c9035606d4103860d073e1984813862d1641096e08083d1292a263c19b8349288e12a40f080ca849f2c9c586422d87fa1f1a10ccfbb00ea011c1c6410187a2040420791ad201904060fa810107a2525410c828b0fb6103c12d421993ae0404a4c8101045a1efc1b083bf0f4a38f435c8218847f1c74223421982020d8411687bf07a21e9474a943e820307d41e881010f2e103c1c287db0516096a108c6130c2d04061e881010432084412790c7134211e4a2342198fee0bea108c98f02020f44207943f04820cf4015826c8203263c1e88101047e103c12483988203275c4c783d1045a103c35d8387070a0494096821906ba1924080822d07a2103c1c38125025a1b92080c12d081e1e943db879f035608440804219881e0f4435d8387025a04941c286bf131e08b43d286e50fe61edc2358e3d03c207c40da82191b56427429746e58f4a1bcc2c8943e8d77263c1e8822d287e1aec3f990090f3a12042db862b274509b6136829b0d8e1bca35fc28b0d7d1b367a590a28d7f0f44116898f288e0cdc1a484811c564e8a35dc4b70de51ae60408087016e030c7c6468b8d8e0a6a325d0a7225a0e4c87e461794d601822a7c54f06b917be8a884c9229916ee35f85ba8baf1f5434a85afa5e21644016458d9eb242dc78a4503940a0f4e58785eb14290eb658e83ac845b08b48d683d1045a103c1c681ed163908b62f7850307a607d420787f31f0223742c687a5051611ac5f1822c8a0716bc2eb83d103ea185c358849f1362511a23fc47f08fa00a401587a52422140c74f83630c89185e2d783d1081e31744a842e38f4a0494096837f0e9a0b8c06482c1043d16be2d783d10e4e103c1248f3e8b5f07b42eb85af0fc6185c416852c8c2f1bcc1e8835f131e185ca1f461d980218e461546178ff21f8c30b8533012e186e2a3857e8c2f141c98245af83ea1e945f181ed0bbe175c37983d106be3d842d78fc88baf175c2f7c1ed11bd175e3fb81ed03ea175c0308f228bc342f412f82f3225117667e0871523e211622e3d35d085e4e1c1d9435f84de0d7a2d9c2a1124916c6416852e8b5f151c982458d8fe61ed22c5d0ff02c6422a136c7f30dbe09b2281d0e11cd509ee13d8fd2888f0034388440586220af21f5c7110e26021c32443ada35a0e32116c22d09810e6e89890ab072644021ccc727093e3cfa1c4c54720150d7e20783610f7a0ed421b83610f7a4e3a18fc6c505c73a548d1874c85bb346480c8d22854b00cc018800084fb4a14696426d91d211aa12dc81d08d509660ff94e3112508ce6e583ad1b6508b60648ec68433111c2bf42039b8618e46b441679a3e059a0c3c7bf0bfe0534325416787d6341209cc7d714ed04ae3fa8cfd0aea3ac481292608253368c31b8d5e8247435c91683052a6903d628681a1005900fe86b8f43237a0504107808500ae11eca498e2d145a4cb2007c405007e309c2028123001e507c091803f0f8604a45f780f50daa1b949fe947523aa45f41908acd0c722b4a094c123007e003c3e58941113204e41ae812902ce18e40954167969623645df4129807e048c007813906ba2fd430a87cb128222ac44c815d025218e45a88bc514a60fb42cf86d724c63092094cacd17a22d2c5df947b04520d5c1f682a107d203cc094413997ea1b9c20c80a1136227b409c8251047a4f9c01641398dce51d43e5894b1182251c40b90d702220c6c250881317ca157422a8bd482572d4446c8bc4824700fca28800f007e048ca3c8681245e2c4a091c03f024604aca3c929102ce061c471412b824600fc11941298236108410c4123807e048ca3c9291180e1064471822105c5048e3e58941122e2414a3c868118e62c4a07cc22111c503d65ea85e517a100fe20280f5040600fa07ac0f901ea2edc01f86a1147e0e243d687c7128222649b2894b118222ac8cb812a81f304a41ae403f880a1eb409187c71296230409480f506ba00fc8628c8e807f04a407a812306ba00fc3d687c71296230407c8639218a321207cc7ad0f8e252c460894111562414086825a807f003c0f7800f02ba03d40948123176e0d7430087ad0f8e252c460894111562cdc3d687c7128222ac49f88a306aa478c300803f295253d4113897315ce10747cd915f288220541cc90c305e20a9446d887d0cfe03e4a39412b8f5a1f1c4a588c1128222ac300835523c600fc20e915f1e621132094c0f50f5a003c20c81230f8e250444c88ab025202840dd818f1f3607bc20c80a1037604ac9e38f2906bd04ae6a7863518ca068c6a14129821e04a4976412381ea003c09181ef19c5048e4ef80f5880a048c07a87ad0f8e2504455812b06ba08b2095c6390735048e0958419001e048c07a800f025604e412c81ef08321f5c53b87c30ff509663d687c71296) (q (ReplayFast.packedGroup 6 0x12b497f880b0e861b141718e95097216040da943a856f0adc031828f082e0e2c827805902d50ade096806306fe0b0c3d282b70d8220b41a642b78faa1a5436084b90e2e1bdc2d782b71dd90c7e1e985eb1ade24c465f42c380c60a641614317882e05ac02892bc8587018c1eb809107aa0a5414782830f4a1754535861300c21fec3d2843f1ec2105c4d683d1001e4bfc882912121d63ffc71c903b0a5214ac161425b8a2e11c211fcf5904b600ac11f4063882e018a140c69d0171087e9d0835084331c8401642078e9e0034133821e82af38f4253878d0e4104c69a4853281731924381808507d5018e18b80b9239a024418b87a5017250143fa843f02621c8c2c9904729da018ca1f86ed08f604ac377860e826302e43778091062e1e9405c86c9001e401497f843f280a1fd43918593208e15d4a768063101650fc28380db1d7102e605c836327060244568831681730c7c048843f0732003c3a480b90de20d7a05cc317017250fc827810f026207bc05b83990122003c21f831f0432081c374900502ae26ec4b286750bdd081e97f843f069102e60488399001e02e437892ff087e0c7c1a440b9862e1b0c3f880b90b2a081c1c387910a1a1f4c336862a840f02e42ca850d035618c20abc58308621b9205cc31703de0c5c36190050dd200a4048843f063e055c05c838d070e4af4110879706a6036c98e82790dca148c2608f8f018e47d43668a3921920a041cd8621150a2a5454b8b0314e902e6048843f062e1b0c80287f1075a0c7c37480b9021e3a3c110858310161e947c78e9529aa1f3433d40b9862e1b0c80287f1075a00a40ab86e900560c7c1cc8091087e0d4c3c883810fa6110c05c91f503e6081c06486630dca06d433a87b308f6196a372cccf23d64a7c63a83f90e11196e32d90a3219203dc81846c3863e0e643a48091001e10fc1af4399862e1f541cc871d2639160e66791eb0e12124c2c1439987320c7c18b86c30dca1f043ea87a5126e426c40a46c3862e1b0c372d057287d1b0e18b84a907323a3c1238387024a00943ea82490dc90e6618f879b13de50fc00f86c3063e1e6c4f7943f003e0c5c1cc8e8302d50e6618f879b13de50fc1cc8317063e1e6c4f7943f09521bca361c24102d50c7e18b8091063e0d8c56893828953127438e850f15210c7e2548387024a215c7478f69048e08dc36f87a50dc20a442ef860f00c20c7a254c31701221b7c0f784a9287e415c25644a990ae024436f86e1087e177c30786c32422003c25446c38dbe215c370860f0bbe0d9c0ab8091087e1b0c85c8747001e420497f8a37043217ba3a3c025062e1d143a38eec90af1b040488317200a12dca1f8717095b003c4fe4317895a26941b1943f1ece0d7418b92108dff068c2ca85150c61153e0649340862f12b42a786ed06c63d9c1ae9383134a02443d286df0e160c5c20090630362152c8348be2862f326c18b93408a9f12b41b18f6701221e942ea875f0a9d17563fd8be2895b024442b85d5095a02443769211001e503a2eac4ad2422175437f8091087e44cc40ec7350c72508c9e544438482110a37fc091199e18e439245d58dae02442569211001e10fc36f86e11ec24bfc40e8479096e234c96486090c8a51ac207914d092635aa2c1cccf18ea29342ea8582895b024421f881d00c61ddca1f8479102a12b439189ad0eca14b2256c091001e120c21f8749095a12dc36f92ff0dfd215ea1f8777a0ba4fa237fc7770dfd20f6124833a903b021c240943e902b1c74a1a88d30fff50fc3dac69b0e43191439047778c5618c42ab941a8b0747ac667929f18ea160c33f930d0b511c966458ce9083a30b2385c0bb017a1d42381c7490c921c2c38180c10e4908fe34d823e8e9b346ca848d248e6b35c49718d6c8dff1824964865904da454a202c71d1cd6101438746f992f20a844d343498e920d222f7cff3225d17662b7871d0a6902e606280b9040d12a697f912e881f453c88a86f922a90f463ea894e86bf4bfc1a4c9f722650b0e2f78ffe857b1bb4309416b86c63ec4322816a84b712f485b8f590192087211fc7191c021c3a118c0c501720d42103c351046105ae3cd87211f6102460f6809082030af4223409183ea0404377810107a2103c0b583870de2096c1208091131e091c7d8879b2706092411b8207167208fc41e86e10e420e7c306822105220e9c55183490c722a0211fc3d102d602441038101081e0e1c12d8241131e091c7d89383046e1b84145845903c208fc1618749095209e418c423f8a1e1762103c40f07a205ac1c3825b0122263c1238207020105ae08086ef02d608fc21790d2847f04040b586f10e6a0e7c30683d106be049412d8241046e1d3441e823f0e921ddc2248081010e030c0e98fd505161bfc83289cc8eef096c0b581250e6a0f441af81010e9a10dc21a93350953127499194ad095235d4297434984a61f144a0890506922aaa11fc241046e20f421a82470eee090411b883d086a08fa3a6c3d104f24e6a39ac10104b608dc37082490ffe1cd4255869e8e6b096c39a816b020208dc12386e10e9a0e043da47ff84b61cd40808237048e05ac09284350dc21d34120883d07021e943bb87fd93de0f9a2edc5bd0bb51ed63d28d7d07ce50a44f047778e3a1c923a6c7d50e920a2c004473582d61efc12d838107a2) (ReplayFast.packedGroup 6 0x9061209054825300b428a8862821b02fc4a289ef02aa504205cc05106c204dc3d280b90f7a09bc9c4810d0faa1a543cf83c30b82382205cc051026e04a40ec8b9901720d843d28e8f046e0adc1618fed12be50fc2558d128587014409481d906c204dc74782210d710ade6be84850d3d02e6094805106c204dc3d287d50172269441b8237048e07645cc87fd0d3650fa05cc051026e02e213dc05106c204dc74741d987860142094c05106c204dc04883c3082e3a3c09487bd04de4e2408683b503b24d343ea89450c3d04a60288361026e3a3c11b82211f1604b4092841701221e9413d89a527720adc07288f702510ade3e187d90c921bfc1f382530f8a25044a38817056e367c9da844122d2484215bc9050d56122c1e8850f0e3a1fec2968569137909ee0288361026e3a3c11082b7017209ec09440b986c23a3c11b8f8b025a0494103871d20ae02e416142b780a20d8409b8e8f056e0b8c18c91e91ba90c664a089171baa377c64a8b3d0da2376a171c05106c204dc74782371f1604b409283c305c61e3c3c6943305850b8e1b080910f4a41ac05f894513560554a1242b784420b8c15b83178f8a51744a089051ede378a171c23704423e2c096812506c21e9417187a704a626ac83542e38f8a250448286a70cfa27bc161c721277109ee13d82b78eea2c4a13dc7c528ba25044828f6f1b4a18dc6b04271a5ca1bda133c557137909063cc9432840f105c04887770ffd08067cd820722bd04de1e0805080db18e46414063990e18e463340599a8a365a028c09100da04dc028805900c60f5c10092fe80db018c09b8059012210fc028872300da34fa100c00f0faa1c6469f40598122018c1eb813700b2003c97f80510482080414e93b721050906048806307ae016400792c68403328462188a922bd01661008051068209040508058840301443778200840f0a740c7887a8403014409b816b8db61c6411f413780c60f5c09b83490122003c4d28200826f014494b8091081201441b1813702d61d040ea82bb0e1a014438c8409134a02442b8852d094612740b4413782d60244204836300a21d040ea870d0f4a1c6409b94590eca26bc296416b8f4a10243ec80510e323c941b189a500c60f54048921104ce3cb434b93f0826f1b6c028c06307ae02440b5800f1bda024403183d702d6003c13892ff00a2081c4fb8ca11bd60b8c6218de706b61a1c39486cf052a04da138c271134a02440b5800f00c60f5c10389f71bce09ec5a4820184023eda13dc00f1bd6509c4958fb711a215b43d78d9084e30244031816b001e0f5c67d42078dae01420b5c0510dd61b5c41e868f0e3609c2088d0950a2226f2028c09100c60f5c088800f1bda024403183d70222003c0b592ff087e0c644fb874900a213141b982e3058e09048768cfb052a0a0c14c9123220e4004192803504f601a20b5c09100c60f5c028811102d6081c15782411e5a2694007820120960c5c6cc420784820d8c04887b1066213a20b5c3d905850446028806307ae05ac0888d731f6e18e46e685110ade0502088c16b0e3e105412082b7063202441fe87c71282251c49f894b120a22ac40b88c106be0d941b3820726b230d4088848b23490d9e6788cc106ce19fc60991a486cb327c67c93591881081e64a820721190d7e67a8c9726b230e2103c48b022105ae03183d7056e0144048816b25fe27f46508b491bda33ec6218931064215647db88b9053a449443d817709460684324416b856e0c64028809107fa1f1c4a0893f1296241445588c102d6081c1b2835f23d6333c84686390e3a14442458a910e490d961c28b47193e33e48cb8c4086bf22ac1af93970cfe42341b2859d10920d9c226832115ba2314576436798aa0d6c5ef436598d62c44601919719810d7e67893d71679081e67a8b3f1bca4a7c9eb416b81220adc18c83fd00a21f1c4a088ab082e4e8c09490570ade12a438e8fb9272e19fc846822109161764296809d02d60e2c092904b0c92081c37b829d175618dc2ce8c81118a3082133c363081226940318091070604b4092904b0c92099a15bc7a50122018c1eb8051056e0d8c20489a500a2024403183d70f4a0e0c09681250c92099c82584a90ff623521a4c36301220904159926906621ec2133c9090576099c0ea43198dc2014218bc0a1093a4122171c00f169232846f68cfb1886420c81942c3801e378215bc417134a3cb411b824711aa05a425487fa83ab0ffc22283ff03aa46c2028c06307ae014437942719eb226bc3874265819209c2028c0630532014202cc41504c901460288241233e018a028c0590586105c03183d507ae024414a828f05060adc796838b0f221e5c3ce843f0f4a0b8c96983670f3a105c827927d209e014495e81e303e6353406586c106310b8e1b383650f36105c82784050a220c5a15bc4170f4a0dfc0968125125e009423e847b2786164423f8e9f0c1e177c0078ad1087e191497f840f23f62d0202cc063260e0b0c1718091056e018c14a828f05061e94796841707161e743cb879125a610fc82786c1063201647d884b51dd90c7e0768e9928420d42171c06306fe024415b800f07ae0b0c20b83d5052a0a0c17185591a5e2aec568843f25fe0c7c33a838321d644848828fff1c7206d481d42e3824a04b41bf8383001e105c3d28ad1087e))) (q (ReplayFast.packedGroup 6 0x1c3c7358097203d0c960cf91b084cf144438e8a08849f1bfc3da415782ae129a0d8c1ef007504ae12794f50255062e324839919360d92093c2670e1d00ee010812708120c9405087c3001e00ec2889073028206c4273818a807700ec19283f7078100ee0938409064a003c3e1803b03170f8c3ea86131ea61fec8ba403b8dc210243e18325024e0f8c01d8221082900ee26280a1058e0f1427790e7206e3fe401d88fe824f062c09381b188121f0c00783f70f8e0f040d88511135642544e98ead132e3d740d090d7183612ac7d74429a0420a2c2df43c18f8e10245fa8b9b129623044a08899256e482c2d193248363252c4608941113204ec24792b7180d049e0c58d7700e61b842048363081e0fec4a088990782003c2888997034226447cf8d770362044411081270c910f062478c0726ce2c120c5c15d0812003c3ea87c30ff60c9416380a122ea0f04214818b1c8a4654707806f215910a67a98e550532465471043c181420b1c0ae84c500e60f141e04289881a3c743cc8288824f049c2194415a72e238c5d3440f964253d45cd440980420b8a13dca2d04f50436086941287d71c74285854b0a590f5e4e99095075d044638e81108737036406a8ff685c71a840fa839b07ae104c0f6872b01420cf49708f4304420a741fd8941120a41045db91d7021e4f140dd818f07d65244171848b1f510fee3e587c707ef1eb4a2843eb920a22ac8208bb723ae3b749748c6487af104c0f6851f07ab07c40f0872b01420cf49708f43055a032c28588d30282159c984921127550f4e00e82c4878b13ac27891bc878338844728e54875b1c8c3fb91c4873707d4192c3250c72081e1038b108733484437b82bb00590e3614d88510a6614b41c5c4f501b50e1e3e18a0b29ea0dee1bd85ed0be62e12144c7d50a22191ca7881a316da0a221c2c71d0a22191c0bb92e5203e53744de91730c5e0e060d6906886ff1c74288864706da4b944de436d8a2206743174325864a2eb21b2c3651c590d26110834886cf027c2534365857643ba1b1c7ad257e53d456e4277813e128c83941998a2206641fb879904ed0d86410806a86bf0da41a4cee123be49a2192d4f516690c6650d8b7c862f193c1b694f517490bee011842885c71064932424987260922161c7d516290ade01089d8854f070c7d941c98606072213dcfd5242509de1fd921d29e1092617f8d20848f19d47a942378f5a300a108c71f05663ba459992e5088d081ea7a8b9083633dbca2d4139883204e20a3c78d028e394a0abc01914dd053e1348908826f10bc9af4009867a0022095cb9f171904969d0918e821b179438840b9899e34242f68a70812312748c940518f321c3a010c10d0dbe043401087bb01221e9402883c106c209bc9c483b502a20a9c05c858f0d32251408683610f4a02443dd83c104de0ed49c48151054e42949dc40b9821a01441b087a5004202443dd83c104de0ed49c48151054e429405c89c7287d008602883c3021a01443de8361026e09bc9ab80211b91043608683d70122049480284170eee50fc3db87a500a20d840958f6d0fb63a52095c10d07ae04943db841700a20d842ed83c4824b04341eb841700a20d843dc83c31f160f14092812a826b129ca1a412d86de14c2086c10d081201441e091db08c20d8c4d287a5025a47343919459287e0d74908850f0e7e1d9429881b1012e0ada096c10d08120144a708247046e0f048ed93db08c20d8c4d280b90f4a3724a1f812d07b223dc35d412d8e3a235432492110a1e26f42a581b520d1043604887a5082e043402883c106c20f0c7c594e10f7e04b411b8135029e1ddc9dc86ef0c26081c30b8e94829f1c8c20b94e106c20f040488d3f0aea1fd41084135826a105c02894e104424f6c23080b901220924a068091017204d420b805129c2088423093db049208dc1b0810d0f4a055c13b413580a20f040a7810d882e02e4048805108c20f041e18f8b27b653840968125044208dc08681350e4609ec3bb943f1b32417c28686310c562e3c0d893bd0a6109ee3918f8b024a105ca7083c306c20f0469f82790f164d5a09acded19f604d48418de71ede2434445915b169104d66498dd3167604d46ec427799b60bec31b8da718fe2ca46d68135864204d2124cc69049232fa0a7c14f29ed09265878d5d1ade3e8c6b54219894a1aca103c277040e01d20ecc0b700e904ae13c9356820309a41358100817302e42308050817302e4124827a817302e436d812b03b24a5c05c42079bfa0ed20ecc137017201440ec82070f7e1c8c1b080910fea15d47478d3f042349e44538732840f01440ec87bf01721c8c1b081370f8602443d283c31f16105c0928e8f27d216643778211135a1db4103421185220842103d09d0e71076605c87c303b2081c0f78b98840f1bbc96441d981721c8c0288361026e1f0c04881d9040e183c10c87f50aea40947de8f8b024a3a3c13c83ba843304ac028813706c23a3c11088b504a60c5a103c6ef0171055e6be84891d5504ae05c812b026e26943d29459287e1d7c908412b84f6014409b812b029f09e40a7410d821a0862095c1d904f6091c05c87d500a20d8409b87c30f4a1bbc0ab860f040e15d4892812a829f091c11b87d506c202443d287bf0ffa0ee41da869b029e2514a2742b7a6c6100210cc6490431) (q (ReplayFast.packedGroup 6 0x9a414d839f0c1a44747fc80af24122454854802703a502be1e38ff9223a10bc21a8449015e41bc1d88033024a521499f834285e31e3c20a426984c610bc21b8435026a1bc426283c7089209a4430839f0c1a44747fc90a9015e074e06a8f53098a06ac0da81f1219e40dc065845700f606fc018853726520bdc178914b22221c14a6b40af9ff2447406a90a9080e0e9c05781c72676452441381d30a92155c407904d065d098e1e3834519520ecc9c381cd04c50d161e381350de213141358345073e1834897911d1ff242a406a82f5038a101c0f881ab219e078406581b500f614dca779036880f42a47fc838f074e41bc30c80f11fe10d169c381cd02aa041c131c5e7274504d60fa81348423009c00d8254826b101c1e386112806104c09a82110de61ad43de826f024a0f1c87f842f086a11241c7845d223a0bcc13192ab11220d0c06d8b1d12410d0e87f911d05e63fe414d80d5064e0b1c7e0804f2219084621b8435078e11241a581f1223a032c1a18ff901b62c7481b90e7068a247410882f122210d0e29b911d0fee1d542178f5308920d0c888917504231fdc217821124290d0e06a805b071e01f431f82f1297a43fc447888d10c2345446690a9178606fc81b81ad219d04d61e38343078e04d2203c1f5080d12b637c89f089573c2497a82e8895314649e044a3a95a535437d852c88ff1f5438d93e088fb471c29844618e5a111c40e44418a1a1102226c7b5005a47f4252833a888f1a3c3234443893e129473844418b2a4bf49de862a887f122c839421da70a35aa108c1e1082611ac0f88435043902561b48ee11e2e10e421f8211067e025221fc69b033e19247d7809b0b7d03d67a180a121ae234c10781bb048603d2219c6f1080f182c8ec420986d210bc2038208826f0ba4176820f026d10a620983b308b208540d682e8843b1c64065851726aa08721e0c36b07810a069c385e683af1c74214828103ad10c6251809d20e50eb638e8511003a027420285310f320eb441c8f1088531c7408882819e36068414044158f321e7470443fba34a0fec48542678f6a099a207caff04562dfa1fdc8c90b510fde4168d470a650f1634d901685f70bec01643c1846a3f7a0ebcf110c8e05dc78d937d03ae407a1c6c71d1e221444093438784de4e221b1c7c316f612cc9ca416b93a605aa18ccfbf16690c5ea2a8bac86070da40a742b18ed614c212dc2b104f508fe2b984a683ab021404082e883631f54479418ba6be08541da414d84de17fc0a68ccd250e45ac3298fab0a0904d613787bd150e2a6491e40258032009409a416b895e032a0b4c43501950496013836b04d24d5a01dc12501421064163803b0812003c3ea834121ae408421f81690eaa1d843b4828f05223d6c7938e0f1c8a3d14181803119fd05a6092803b0812003c0a0850b0a1e4a4a092c409001e00ec092857507f6250448281690a221f543b086470f3219f43c286310ed206cc77e907282d3008401d81250aea103a095c1e303e606c2092c4090042062c3e1800f007604941f186ef0d4204ac3fa871d0db605ac20693cf0f121e147a98a6103aa457415d8169003e484428782550ec63ac4276829a82d31c7412d871d279e1e2420687f50f0a29840ea82bb208e05a20b5c409001e00ec377816a831707bc09241578c92191a092c15700420e1c204815715fa1f0c01083e30076003c38e81250c263d4c36d818b1dee08fa0c5c4090076003c3af92112525055e01d86db0812003c0f581df0d421c7437781570a2e4844010818b04b702746fd4157804a030406181572869087e90884be83631c743f281b90a62021c285825a83171024007803b0a2e484435084a70812003c892840e824b1bbc01d408f813a4b6201dc1250142023c01d8409001e1a840d880df0ade46dc52785e90bea28a42148ef11479037e82b81410a16078c06f412b940a53d418c41258362008401d86a1011e0c5c204800f1e7629cc103408f824a023c0508419004200ec204800f0e3a1f543e1905703620f8c7a9917503c6462c83480de824b023c01d8409001e415c0f186750282142c06fceed1ef60ab47a1408f88121f0c01081b107c6062c7a9800f0076023c35091b701be1c743ea8125081a462c204800f0e3a1f0c01081b107c6062c7a9803b011e1a848db80df024a42cc34a8e4b03c607cc33992e5043e53c4826812a824b1a5438e86a10f6a10fc8978ccf0b86124c89c84a72756027409293908317102400787c3007606c404780df0d2a1c74725802107c6183c79d836302561f244a588c103c619d40f992e5043e0d3437b850b20ea3bb47c482b9199e170c31b94f51945037e35086f2811f1b843508409001e1c74010808f0a2200ec2b791250946062c0d88531012e122c3e183e30f96250448286a50cfa05dc06f915d0719062e12a820f1821023e370803b0812003c38e808f03721354216408f8076078c20487c3004206c41f1808f1ea6003c82b856f09521c743ea87ed0782062c7af92d527bd062e2b784a90e3a06b40cf842d20d2128c0c543c188121f2c4a588c1128222ac482843f225e333c2e1929f0c6e53d47b78b6f16b2465c5b0408f8812008401d856f0f8606c41f18665001e1c743ea86770cda0f0491c808e878313147a78f570a7613ac27b95012176383a1ccc71d0a62) (ReplayFast.packedGroup 6 0xc640928009116a1024a07406d80da3182004c319007e48d491986df0dda0f243a4800880b306ec14e932a807f00fca07810d007e0c6410a80a10042016408f928d11c604c45c1411fa51a238c9cb813a80b308540508059023e08844719397026204ee1b1848e82631f2c8b68234823f085431c803b00b21cac20c816d245a435c18d8305023e4d0c4a681310f96204c4a08559120a46f40a0848b0a2241e465d41318bc605ac09d411fa45a435c182831b0e5610640b6863903ae27545c6894d023e173c0b58166823f07ac229933d00c501662c48b9b00b2238c88c81de821b00fc18c8215021a00ec963861d026218749638d99042a00841448f29119e3714087944323a2088444c90d711764c62086c03f281e00fc18c811f021a4d2a08fc2151cb20da408f8021049a088486b87fb22ee4e8c8e5820d212a3f2a08fc11f251a09364718bac823f3964050902f049a09cc08f823b057648b2139c56b0af24d8c831410d821a322a12dc0210445043601f810d063108d6355843f09d1043610a8d55046a250444c810d03d600845d6410d821a168c2d08cc307860fb48468362846b1f2c9b48c1b28b612cc6614215824222d20f5c3570f964aa498141df93aa075e334924e8343435c18d9462826321540988021119d04c620e8592805b417c2fe802c81fb075c469403f807e0c6207ac1a10b2e3c6a04dc28906b900fe9d186ed13221b7c04d8215004210643eb87a102421cac050813101ea403c8de81410a12075c7bd8f4321ae03f478482351f5e00fc34f81a10cc206ec3db80fe83af028420c819d13a606ec54681df145a4faa07ac0a11322008420c856701ea03140ce89d30376073c54681df264e28b43168faf025e1e74916801d057d03d62b393231ef63d0c86b82a901ea12a424e81a11f5d03d686b824320be048420c87d70f42234c07a850d09123ebc0d080ff0f6e179a098c0a10e56264404d84190f42075c0f5901b277a28b411e813108823ebc4a6423d81421cac09084190fae1464958862b0f1e1e7466b83d31c7907ae0908419237a050494c847b0a123ebc253922d21ae253484281cb26a5075e0908991013608543eb87a113a6163c84a87b71ef63d0c86b80fd1fde54d412180bb0afe46f494c811e81fb10640d180fd1e1a1e741cf40fd85560abc0d1899108321cac0e8839f01fa07ac1b8808f023d026e36f81d7047a026c121823504f5026e38f841905da0b9c04d825a847b264419f823d0f32144484c837f0a96050211ec62b25be144c7bd41d78e3e14440a081270a921e640eb82772609085610a83c1132208f4121905f0dbe075a11ec2150832264404a871f0142435c4a6851105d627740a092d70dbe098c3239099077e076c9de4215847a091411a824308321cac050899120be085413984ab018a4b5a139d2ef173a1b7c2444215a3960a3410a82731e850a3611a82431322417c1e68b4f1f5e047c28688d30c56127441c423d879a1ee43eb87a1047a435c91681230662085496b8ca8847b10640d191cb06d210ec8d881eb8832435c4a693530a124f040a0419f98ee305205ac50b016a3c5209cc141052618aa090c419024204e437387a307a2049437487fa8273048468187a308320f443ea80a10e52462c4c49069055a3bb2090c7290272077c0f5828d259604841228419014206ec298922d21ae4d4c284920d058a067c08f4121827207ac0508729051a14c48de849f25b6048411e922d03be435c2a69352851b04e40f786e713620a340ef84a1245a435c182844a8943028420c86b1047a4f9c7f2428d893e1a4414641398142106439487a302720084250802b0052007c4f6811f23161f642df44a18272028420c87290f4612842b4918b248e4d6a250c0a10e5214c409c92db0a9a07cc0f184190e521e8c75c94ed0ce628b411e8d64827350ac0928afd0942028420c87a30dd200843fd8be322ea04e49c59419005216fe09792bc8943050407584a08b5f1f6498591f68943050446984a10afd1666324838c85770abc15d83d88b27164c08783ed112e226419188bb24be38422c9c0a108323f0c0dd459185560ba20d3d323028104a60d3812888ff1e8c23f458da5fe00ec8f545839c964b922c0c46f0dfa519c04645738f5242bc9b445718c2a1962226c1250dd6340c01083a90faa07b40e98e5b089a1b5c015858c8adb03cc31086428a1f07b40e9437b86f62a7ca7a8a0a8753108c1d441358f4604d20ecc01903b109463e387a91a5108f6128823d0059141e0789240877f1e343cd94152821043608683be8a0b2d4431c8b4a854b0a9403244ef85e6488a274c8e32539139e1ae82c0899f102400744b59fea3fec3108fd884db09b42048494895f0a241ccc40d0fae1c742888f1d29e22db43c3879923120e62251c22b1ccd10de20d8458882b1eb411085f0880f14e447843b182ca39921d3c8c324ed0bae15682ea873f5114860434595fa4c121a1c4c1097e02f48ee432f871e036c14b8291206e447448390e6850f073414042698fca06ec0e594ae84c7152c3a841d3815e1bac05787270dae128a09ac4130fbd049619e8dd6815f07d409a84e3026a1bc41e380af067a04941cf860d0b8e112422e90ff071e0ecc8979387219e0a1c888939d039a25a2092c27f015f04d437884c5078e098c21a8437085e))))) (q (q (q (ReplayFast.packedGroup 6 0x740668e7d0062244a00ec0eb21fa007487f84cd00ad007607580bd007e1b04071801c807f02f47798ef5007e018c87c8fe31d761ad42dd85bd211601b407490f480db01b406e902880db03ac87e91030eae0bdc88081c700ba14f40668079213e072443590f70e6e1bd418782cb21e5018e07590fd0992015e0718fe8807f03ac87e84c5017a4a942db90f90976132400f90ad1fd100b628c90fa803b3fa487e84c91fc643e2004c02d011e00741c7803f00ae003c004809704050026055806d00c6023c0048057003a0e3c01f800f244222b41a79367012236e2055c06d003a018c1ad803f00ae0024055943d19bd025e376821c81231bb4a35406d8dce023c00e838f007e015c00786e91061018e0478009058e015c1ae801d071e00fc007806310aa0244371806c8123007400482c700ae0d740cf808f00c61c8c1c7803f001e21547a3841704460d54a1e8090811f0024163805706ba023c12d8009007e0b1c02b835d011e00741c7800f10aa1ba400e835500120b1c02b835d011e0244a1e806c811f002402b801d011e0c8445c82a12795023e01f934a80af0024163805701364e8a02bc01d007e002402b93a3011e4d2c45a8201088e22bc3968817284e1b9c403408fa746015c01f806d0dce1b5c05a4057807e007400480570b12067c20e835b0042226c5cd4057803a00fc004885f26960804456834f26ce00b60108316803b007409b8009012e007402b947506422fd401f802d0c3a003c01d851128f23c5436b872d1b1a023a016c02d0dbe023a016c01d17ea0024163809b005a0d5c1ba86e928f1025e00e803f0265023e00e8c9080af0074373947900761bb430e401d811e201c9d1899100120b1c04d80570e3a093c28880af04de1a5436b8177080a007410d80fd012e14c411f907281fb3f443a286950f7a1c742c1837f03b607741de40afa74602bc02b40f58a221c74323838d024e26f43c3862f0a9632b41e840b58a221c743d1868f0dd2049c4de87fb0c5e02d40d983d0815f0024163809b004200fc9a5885f062e4e9c190835706ea22d434784610dd20444a07825311f5015e00482c72746026c01f934b2796217c02b8927274d015e36f80210dae015a055c03f147d023e37686e70042015e004940f116a53d418b403f80ae1b6c05580f5274626443eb8021007e07b4057403f81ea4e8c4c889d3212a0f5c04787e1007d023e1e3841303e205a4235403f80ae03d437093a313220f5c84a858f13a609bc1e3802101561ef401f8009058e1f0c3eb81ed06f6184c0f890ff019615fc19784350536116404782b681eb00fc20480570dae22d2055c6d700af4e8c02b87f708261c8ca76803f0fae275c0558009058e1f0c0f686ef06f6184c7a983c70219015e9d1899100120b1c04d803f024a047c01080f500ae088ca7a806c80af00fc0048057174e53d445a405780121ea43e38941122e4114004805727322eda07ac125024600849d1899100120b1c04d87d701ea03f432481110a1d049601f81250f5a4e8c230800900420c5c09887c70c02251c40b86eb02720b243ad880682731eb43e38947102e201c9e589250eb237042ae8d2882634e8c39389910a221a3c22381270e160db41c24125824a04c409bc0210a0904c69d18009058e026c01f844d00422ea45d382230b662eda092d3a308c200fc3e18125089a1d241e386eb2476452c0f68612824b4e8c23087270f461f5c20987df00120b1c04d803f005a51d409881250012309c1508925187104c601687a327461f5c00482c70f321e3434792d30e92309c15084672225049628883fd022205dc093862f180e0a740c78fc4824700fc20488b4823f4e8c00482c701361cb440e80f501fa055a086c03f05c622d201fc021062e00fca0793a30fae1e8c20987f30fbd00fe01f88b480af3e846db403f807e015a07ec4310759015e9d184130fae3d8ca07403f801208ac9d182c7007e026c38e88551f0a087201fd235007e00241158057113a22cc82086ab01fa1b7c6b040fd8c72124c6df86dd1a39024600482c70721015e00482c706ba0dcc46c885b1a1d00fe0048723058e0d749e583dd001208ac7b78903064600fc031835705420b441f4831b086d00fe1ee81f1001208ac7b7890512522434450890311620dcc9d184130e5e1b44833875b09f20c6c22c81ed0a3e4d9c0168433086a38aa016cbbf0c722f12004c021001200b46cc803f0632049424a80a10e562e6c92488e2805b047c086803f0632264401687870fc20f1c050872b0826078402b833328c2425428481390bcd015e09b846a805b047c086803f08461f5c18c872b082653b4233802d0f321e6c3c681230426062c2348f42805b00fc18c872b082653b44c8811f0fee00b406480bd018e14240d3814111a6464c11e402d807e0c64395810d0fae104ca7684671322108c08f802d0a1a015c04887bf205a090c09140918e56108c3eb81ed03c2115c23182870852179a02bc72b082653b43eb80a10b1e18a40dd845708ce05bc1ce402d9322047c0868319007e00b43c7879d0b2e015ca4a90d701fa518202bc31911a61f5c01f91790476083c07e94611e8500b646981410e56104ca7687f71322108c3eb862b171e1984a3087bf1afa3d0c86b8fef1e02015c05d80910059047e01f8319024a26441ea410d807e) (q (ReplayFast.packedGroup 6 0x40c7f44057898a3d6423d9101011a040c02b408d898a20b42d58f590a9a11ec28c852121fa40a4069853b011a422c04b81038096480a046c079005a4184001801d01e2071c8c282ef0105015e7f484c5105a16ac01690610066000c85a85190a4243f404b902901a6422c02b808c8153131431190ff099a02a207ec621032903ee713806681cf542c8c88406819b073487f84c7005a41842d2800303de055453280ef114a200c412950b09c63fa2055c56f001102a628c90fc805b00b40da9028807b1b5c151402d81523fa4018803d21f2002400181ab03c607d485a802d211605bc2d592c30156022c04bd0fd1fd2133404b40ab83de033c02d8665000619c428c910121f60a9c31082ef12b6151c776402d800606fc05586710cea440487f901d109e4914a668621005902ae07b81bf1fd2033c02d8079000643f40669259015604fc29c85ab21f6135441640cd9fd200c40678770815706fc0019259014e23342be8fdb05de109c1c783e5087a43da054c03d21f2002400e81ef10a1011e88182f721e900f6004803d01a6033c87e8fe90ade46b201ec009003a00f487f80a900063fa4739867521f900f6055908b007a011c7f4403d807a000c05ac4cb011502ae05585ab0b5a44040d58553007a42d40df80f7011a20ac05381950c2a0b82055c03d10fe000c8d58d3d035642d2045ce7f019e244a02bceb71a79011e07d804702e2015a036c6ed2325018e7458a6c801716ac2d684bb0aa64402003d0db00063fa43b78b8b21e9000e00e815d00da3fa403190ff0b1605940e690610ece000c00381fb23b229aa003c0211dea001c87e806300da3fa42c590ff02ca41840ae80fb036e3bcc0d58671220219e485a800b205200c406793eb21f2160454d90fa8007001c87e856f003a057400390fd001640a40368fe900c6162c0e690ff02ca418404590f50ece03ec0fd81ab089242d405590f70776000c87994dd220624541ca90da815701b47f4806321fe0594830801d02ba162c0e681ab216a07ec3b3800b205200c4067800721fa3bcc77a843508ae49bc9e090fb230244042c0852521f1022e00390fd0ade01b47f480630b1643fc0b290610ece03ec0e6800b2052033c00390fd02ba007475381ab21ee0eec85a854726a643cc045891521b5018e00390fd0cea002c814806d1fd200c4067815d1de63bd405581ab036e42d405a90f90ed2018c262859a80c7002c814806d1fd200c4067800721fa00748c9857f2202151403140b5804219d4272875303060af43938f63068902be01081d302b102ae0368fe920c2057c845800721fa002c0ae801d1de613c439d84130cea184c0478103037501b6005800721fa057400e8ef300da13cc2e486752336006c309808f8cea0af41a291930afe406c20987f30a8a06ec5f191f51d5a182a036c00721fa05740cb90f900da023c83080ab003a3eec86d90ff02c2422c0f180750036055480285a50cf2002c8148ef31dea0a5c87a9175059e140c57b40ab800e13d487e408f800e43f4036815d0ade039a036c00721fa0574036906109ea039a036c00721fa057408790ff02c2422c00e81cd21aa39e400581bb2702476426e8a6a8017001c87e815d00160e2c7f4400b800e43f428e90fb0a5202ac0d690b5036a4184079815d1de63bd40af8165211643fc39d808f00da115c231910121ee43d429f862105ea035400540ab8372001c87e8ef31dea13ea036c1cd00d9023e0ae81cd03864404036d3130b72041c1408658809313dc06d4007800e057402484e301b501260038049036a4182024cfe9009243e40ae815f02ca422c87f81cd0b7a137c9c390b51de6056477a82f1099220b472190fb0aa6440431986211a310126003815d1de63bd40da906102be059484590ff039a16f401f84d302b20bc48d386fa800f05747798ef5009243e4047908b000e02fc06381cf00da3fa42c5815f20c2015423c84d31d7624bc8d784bd0b6a1a3434480ff27d501b602480ab21f1001e047804921f2057400e80b5009243e4036808f015e422c02e902901a6057400e8ef31dea21447f4815f20c2015406690f701fa247c0d581b70cda19dc85a87ed220203dc29d80071d2243ec879847b0e0e0c1416d93ef058103f60fa806d08d2023c8458ef3003a057402490f9015e21447f4815f20c2033487b805d2052034c77a81ab22e242d407b92a5220214ec0038e9121f643cc383830505b6139a066c30908ba111205ac58b10a23fa2057c3b3211602bc87f858b02c23fa483084d7235902be0ae801d08ba391c206891f1de600841848ef510a219dc7f487ed02be194483081ab27d6397401382db27a902ae0ae801d10a1023e047816f20c240a40ae9387216a07340aa80ef009243e405784d309ae02ac87f40af9c3e20b4880800721f502ae0b28fe8811f012487c808f20c2057400e88511fd2059404bc5bd21fd023e02490f902ba00843ca406d809243e40ae801d10a2388c14d4049a052034c0ae801d009213142648fe9052201d414b90db003e43d416784fd24e620cc881880f05ee546a024d02900923fa40a988211a2a4ae2024d02900da007c024808f21b502461d2908a811f138c14b90f509fa20d443894e524e6440a036c15d003a4a2a031c58121f5015e010812e807f04142de83a4803b038c06e90291fd2) (ReplayFast.packedGroup 6 0x15fc07881c7008e1dbc8c280d521e900f601c9101002600b4830800b1fd200cc001803d027a023201ec003005a001c83090f921fe1694005801b21f600e4880846f1fd200cc24b88c710da230c41486fd1cfe029485a40398026001c87c800b1fd200b483080030b8a16dc0c6808f21fd004e00e80130976120c01e90fd008200fc88081d10ce200e40364041807a43f400984c1000e43e40058fe9003a132c87f8675012e15fa01fc02d20c2002c7f48033000601ac00d90fb0a7e001c87c846f0006207c46184ff0c2a495c16e403d803643ec00390f900163fa400184c92a16039c40f88210cca230c044927720324402009c00721f2002c7f4801b21f6000c2a3855321fa4404264950b01ce344440f863d074d001e0058fe908f2001c2d594c5097643f429b85532202004c87f84cd0cce0332009c479000e16ac25d93d10df63bcc77a8057002600fc0bc92c505e2469a009c5532202002c7f485ab298a43f406b91030a6e1ad401690610066006c87d807f0006422c0e3803d002643d417b9332807b002c7f480d72206006c87d807f21e63a2c17e909f10d652aa009c5532202422c0e3800b1fd2035c88180c70192016c00d90fb00fe00b483080030026207c4119259014e4a0428390f7071e1174760843d0e7a42d2009c00b1fd2035c01690610066000c03240078026002c7f4800721fa035c00d90fb05f2440c2a08479005a41840198003003a00f487f84cd00ce20a443894e50abe43d4333910103a217142a9930f031a4d4c1a68062807b002c7f490fd01ae00b4830803300064a94880893b0119004e009800721fa002c7f486fb1a22133487f86df0c11004e003803d002640a201ec02d0cca006c87d82f9220615048308ef31dea14ac91c81ad0ce642d42b69100800f3bd4779801d0a4e40a42a3801b21f60be48818541005a4184292803d2116387c8808e23000e15fc332918b0ada0242003c00b000d00f62939029003643ec17c91030a82002c7f4803d016a440201ec00b1fd2033c01690610066000c0e380a926f1002e07d90ff0082135c23c801d009601d40ba908b001600b483080f1003643ec01e90fd0a7201fc00182f905220a5c88190db21ea0bdc06c8757230a1dfc0e381c521e6440487b855320e90106271802d20c243e4020801b21f611bc01e90fd01f643fc2d284c7092e232c401800314ca05d484580f1114903ee01e801b09c2062427680db0a5d00f626e803d0cea062415e883a807b137407d9183009600f207dc01b09ba151c7798ef501f607bc41d8723120214ca07dc02d20c243fc87c85a509ba006c001801d00ea07647dd8a65003e511c7428a1d0dbe1b5c5408a7911a653d428140cd805a4184001803301ae03ea036d0ff003a4b240368659002602942f340b580063bcc77a88390a4e1da40239029019e3f84048c1af2169023e2d284cb14c9011e3b78761008d02269b8857124ed01262db86088073154c33584d90afe1b6c7c9401b803640a428e803921fa012426f882c80af00b483080ef01e20242024c05721f200e40018089103e542c7f481890091022601c92590b6e02348804049803640a40248038803700e400d80130312151433a84f3057a4c1200dcfe9019e006c016906100ae43e402081030071006e1028ef3003a00b401c805701124184009801b1fd243e4020810c803719d48cd818909e6006c047861080af14840929028807300e48148057016a42d40829101005a41840798039205243fc00185a5114a210c425925910ea38bc845851d21fa131c33385f70b5603346aa4105807240a42918ef31dea48e43398008816b00e4052c1ad2051015e29090f8807313e405a803922023fa487f8057216a02940094057819e00b48308477023e015c87c40b5a1fe00b48308003003a3bcc240812321f2169400984dd22f645fc05a81050b56422c08490b5245637d469e4109a3721a5404381cb24da042413882b927fd0426240854d235e3d644168087004e006c08581090b96175c7c141258a32004a082c17521fe00b48308003003a3bcc77a8f5900ea3eec02590db00421b5c36f90f914d616945328a1d14f2131c11590fd0a36281c20c918a816b00b483090ff1dea3bcc00e851921f2169428d84810a9a46bc7ac882d0112163c05a9015020a15fc9e9918a80733fa40678038820b00b483090ff21f2169476586d90da629ac3a693770076341c26581751fd102d630a802d20c2000c2e28627211642d40df8192807343fc87d802d20c23fa40198003007243f426686670a7603ea01cd0ff005a41847f480330006147428c9029016a43e2009c013005a418401c8003020a015c092808b1fd1049600981050247012c26b803d1eb104160828013000600b4830803921fa43fc0918fe90096022423c84d71c19048e266808a820b43f4069802d20c200e400181051c2a3fa2082c4ed002743f401690610072000c87c8e7325723fa441788470026131c87f81230b4e046a009d0fd21f2000c7398fe9005a4184044801321fe138408285b0824700b483080f101e6422c85f90b480274ae4417884701a6169445280131105047e016906100720436001808a820b034c01690610072040e2db9101011a02a6488884e812f1b64304408d805a418400185ab0b7a221c8454057898a11ec7ac80570152))) (q (ReplayFast.packedGroup 6 0x238c11094f51656002418a811fa1ae1f1c18d9300821b00845d186f1021904660108ba2821b3464249810d044208ac595872b083248b486b829d0c72366c741931d1b5e06a47a6410d8f421f7464080090fe23bda051c11d1cd9022636086f280ff246c1c18df080fb05f42de938680f7043c00d407793962dfa020c07b008225043e387a913d61f2c4e485e90dc226da020c02100ee088402089c880ef01dc44c807b0f8e458c4c240418c6e010403f89da80f31c7428583eb0e1d01de455812500ee010403c80891336066403e88bd137d0226956808880fb01e4020894b1182022403d80f9021901e6020894b1182049403c807d014604640918021023e0acc0508f43052a40aa091c221024600844c24123824a01dc0cc851111562264482837306ee048c3bd942d11a5046631b807f13a204340108980821b049403d810d06e6047c1af803a80ff049403f80790a22028474390d681470484020c119110a01e403e89e5024e27944428125021a01e403e80a300124a84169802113022eec02085750dde099a051c0a30c6e25bc4558125255a12bc4b54119915601ec010811900f20434442807d05a61b9c4fc412792da4a840444125824a01ec0868449001e27cc769891912861f1c3e580cf0012272431b85ed062a061c4b1412593e601ec092891912861f1c3e589e50f5227ac03d86d5136e17a44e44125824e04944f5412780fe01f43438700824b1b5c4f24123a56a260a08fc8ab1302048c956811e824722ac4cd92ad1301047e31b899e8233259c4b692ad0c6e25ac01e896e821b00b44d940a38042259a044c02112fd01ee4fd80090f421fc403d8e8322ea01fc03c807d0fb21f5c93d80a11c7e0224727407b80f201f403d927b16aa458203dc02d0042261408687f10f4201ec0518ef713c901ee08687f103de047c08c807a821b07bc206810d081a01ea086c985023e045408689a8823f01e403e895912aa255c95688af0c824a84169895d0dce258208cc115021a25ac782811880f701ec03e896d1336474c11586e9137d046603c807d022a0b5408689a281134cb4044410d9e324ab2085ce751cd21d5c73d41098c2629ac7a941058e460a7a081c085010e03040618e5681f739b473787ec81eb07448cc40e7a0a24692015c4bf098200ac13240d380422eea067c0b5173103360fa800e816b07bc00440ad844211d2054d041176d02961d1811924d5027e2c39448813310640d8409780420f8a049c35506ea1ba469340918dda34b2047d38d094500f6257803c811700c404540898fae16ba036c0d31ced019e38f82ea80cb1a541e240598d3a0c0a002c745000901160ff85e0802b1314281400b97e2349c00580650dd2019c252849f06d21b9c0908d2d002a3eb402286930dae0a7402c8d2a808b10349bd93e4802b04841b488f729021a4c15a8dc68017349c3738d2717e2019c036868d0dd234b413e87490d5e0224005828505063ff489e90e901aa010c034882110b212642378f592281002e693868d002a023c14c800b21d213bca7190390102036c0228146811f3f9c8018feb09de010c4378859093211bc7ac9006802b035400a910921ba010c034882110b212642378f5922150056179808d21e200dc00a9484811b00d48e184ee8113349c346875b1256250c1288d2e80db349c39386e70d661b5c145828f04f20a4413e874900063ff488f913d006e52141798015903e2084925885904ba005424c40678dd2019400480671a0e18dc1cc8d1680cf340c34783690fb21e8c0338d110f7e396c4e191fd029e0cec25291b280cf0ea437388bd1a5a1eac03387c680cb1ba40048d2f0dce048403286d70dce34b4128806792962304657923f15fd0196090847f1a5a316457f8d2b0dae0a8402cc9251a51012e19e935d085e0f1c22c81ad25c1011e34780f48083012c0208059008d018e3f6878907fd01663918511048221ec3128713025206943a08517238e024a023c0470e4601043eb8067068e189ca2c87e90f1246c2020c041008e1444284872300ca018c243806d0fd20fcc04486db0a12144439180ad00b1022637686db108202143eb93d506720a547f781db0cae4fca036c7d70e46011c288804100ca1fb403185090f124eec15a808521be471c3918ed708e1019e3d290d080cb1f5c1fa86270fda1e941a340638fae18b41a3878721a1011e39190b30f0e2e72020c7230fae102c020804716da012c57181850b0a0d0403182ed05ca0264155901f238e1dca031c0470e46102c3eb804b0fda2b8c0c2858516da010403182ab05be11f2031c3410f12102c2c2872305d241dc04c8e3500b31dcc02bc5750011012e3fa8008808f0104284808703a20cd47a182ab1dda0022020cfd500824d447ea862b0f0e1654023809f05f5011e2058b6d0e461f5c29882b10b22471a020c19900420d1a01fc021144d00f639387d70f46048404d93e10caa003a01cd225239500b60fa8008803b15dc8f6401b8832028402c922c8027035483880351271001e3f790088007001c00184d521f1000e00384c5005a41840058fe90066000c1b0802d20c2004c87f85a500163fa400d90fb08de001c01984c521b1004e26f800780163fa400d90fb00fe00b48308003003a001c87c80130b5600e4880853f007a132c26490ff21fa16f42a386752116) (q (ReplayFast.packedGroup 6 0x3c3f383f7245220b44698019001e1f9c41683f7245214b400780190f420a5413f876f0712018c0ae85df28a5018e0fa80ed0f420d4404f81ef1575008e01b80351db100663f487e700c60064145816c80330a5403180850fce1e1404387150fd21e249bd80810032008c18d87a30f421e9412a8f131c8a3b4437786e1095a0b344bb897122fa25d2031c06301360574262800f0f021e243f487a1052a1bbc03986e104fe0a2c70780031da207fc01a806b103e492c0568f45107e07e4746817902de3e5c7a980a30802333c2e992fe815b03a43c283091f963e9c96b8e99071e1544911874906023d6a031c09b03ee07943c0845d08ca0574262800f0f121e1c7a284e31c1e09fc145883f00063b440ff803500d6207c92581f91d1a3e5c2f3865900c63d5a04dc00f0f420a5c14a8e0f09be3d4c04d8b991575026e3f487e10fce058c0b28e8d02de03ea031c7a30f4209b2007c00f0f021e24031809b2a0a1174007409b80c609bc04d406384fe026c25c800f0f121fa403189b5075d018e04d86e1052e018c00780ad02ba0f6c0fb901b01ae3d3a056c09b0dc2003c0f487a1052a0422049c11d1cc1018e1a5800f81361b6c05687a30f121fa43d0800f052a018c076831f1d32024a06bc28b0d6a383c0018ed101ae4ce440f86c1249642f47ad406381361b84005829704fe0a5400780ad0d6a16ac7a78e0f0006035c26680631ea63d1436085bd1eb63a3429e916480c708c47d2400f801e02b40e783310889003e14a809b015a3d1416387e90f061f843d087e7001e4bfc03182d705b2391414b827f1c1e3b4435a800305fe07fc12f886f1a2a2382007c7a30f121e840078ee1012502b608f815101361e24056411f8f021e2408f8309060e4b7208fc09b0f121fa43d280e904de507428f84b9019502b614a8386813702b4091829504fe04c408f809b0011047e3c287810f121fa43d087e706120c149d0830b076a0ffc97f89f71ed5026e3d087a3015a0a2c091809b023e1bca098c7a10f4602b41458123013609fc14a86f3013e002408fc5fb2a06047c8c7409f8f0a1e043c487e70612027a091c7a10f4602b437987e90f4a0cdc0f680090a3e117a08fc33f06620e5a08ccddb0e5e377a072cdcf0d7e3742056c297052a1f9c707876f0dde3d3c00584cd09923d4c7a49023245214c204fd3a1076a003a04dc7e90fce05b422840938b1a3d12048c2ad274224f2005c0ad00161b7c694400b8016307c04880ad0fae517c004400b81260244056800b18b2027c04d400b95fe00840058b7e81372bfc0108b7f1a4618d4025809b18b2002e1ab838f06ea002a049cbf115fe00845bf80930159027e3ec81228123062c07280ad01221cac57f802d013e32ba072c7271a4d02b601080ad16fd033e06780e4815b34bc08c811f1a4e133c00b8941120a34ac83c848b0d02008447180ad081d047e697811900121a840fa8131001d046600481f500422dfc697811f1a4e53d40c68aff236e349c4718221002e25044558899032e0464622419791c608841128016831b047c697818d236d064e416885d0d2a1e4a0c6c369002e252c46080211a4e06346608b7729ea238c1a48af6831b0da400b894b1182349c0108637095e2de465394f511c60d2457d411f823e0e3c350800a831700845bf411f8dce062c696811f1a5e12445f8411f95fe34bc010818b17e206343d6811e831b08841228601157d062e004847f195d034606882cf064d0616125821882ef02140438e6a826707fc099414d802e08b2002c0051dd902e620683648073026c1cc8038802f1f2c00b88f90f8e1eac3d486e11b11005e3e387a90f96005c0c2945a802f00b43e5818d002e053405c4017831a005c0c58182802f1b540168cc1031a05dc3e387751abe1cac050842d09161a9448688c10042005c5c8418d8f961f0c2598c1a82ef002401687cb030a062c02586371622053405c86d528da53d40bb418b8f96061c25980b8830b1f1c3d487cb28d2359c0c381838c6e012a0bbc021172105361e5814c82eb04fc92e40418082342a058c041016105c6020928082d7010419441698082235a0b3c04123690566020909e82af01047eb414f808229020a3c041101104fe0208800827b0104466413b80824a0a09cc041101904de02088048267010444a40a381463d4a098c38f001504a63a482630a96146475a41278456414a092c0312255046603d83ec8037043c00d884525450436186915a8097012c0988db4809704640868d1900961bac6d1404b809653d4595404b809604846d1404b824a238c110810d1a32102402586e1190236a41ab87a926d2478c4a0810f1156006a091c40d263904360938db50252049c6da86df024e36d40108ba31b5204cc610812319ba04341048357190104ce6d4802117460d54092810d824e36d408683df1af20fe46a44127824e36cc0998cdd0dce04da093c1270f96252c460813319ba48fc5958121026f048c6d1413383da043602081311b6a008454e8ba3024e352408a813319ba043431c8da320b2130c373812125f21f248f28db31656251c3bd877d06b208a419086d7116e20642298da9091a0ca435e413383ea4e7a098c131005a3372098cd49021a04a63748da2824f049c6d185010dd236d2093c02d024b3374091cd49021b00840868db51746) (ReplayFast.packedGroup 6 0x38da01bc7a30f421e94163805300aa37745a2803680ab1e945dd87a329ea377a029c7a51776003c40887a31dfe3b14751822b1052356c43886390ac9013e1478018806f1e843d28bbb0f4637740278037290a018c40f812724961a144494037806600dc90c404f8f461e846ee87a5177619fc7b78127121a30fc45083cb156e0df200cc7a10f4a2eec0078011004a2044000800b002a00343d1829b04421b8400182f3009e057499d881f104e492c407832b058e014c6ee8de7003219fc0fe81272a21014e300825d029a4784351404f8f4a2eec3f487e10fce013c02280fa809f1e8c3d28053025e08440da82c7024a3912022cab9022a35c2020c6e10015009602080110fce14b4000800b00221b8402087e70a6a137ca568e210b560092020c00109aa002a012c11d036a37ca000c015001a1e8c3d084c50002380c0128e17008237fc37986b504b248a46f7404180021092012c001084a00440008e1d0f461e8426286f30d8238a429e86b5098e388400a80d9001a380c007829b1bfe01040b38df7038e3894336919c8003131400a800d0022003c3d187a11022000477f80250bf23e1c37986b51e9e0a3c0208edf1d2e23bc12c924b1ca2207c99c815f036a39d2012c001098a1e8c008800d1dfe00543f3847924524eac6fd8e511dbe1ad412c4001898a005400684c900023be49148e2305f238ec7628f0b05ee3af2000c4c900020a3c0354001802a0bcc26684c9098a0034008800f0f461e8414d86f300023b64771847924520be49528041125e38dc7738ee51d02398429e81c713d1000635a82f3099a13240078811098a1e84477886f2496486c68a881f267205740008f730d82183c0208f790b6e3a4c29e81591ee9000627e815d0f4a1e8c3a987e724520fdc0008e550b7a057c7184015801a004400787a30f423cd47058eef1022005440f924b004a13142648f2f1c460be43798ecd11fa52ea012c011001e3cd47058811002a207c925800d1dde1e840058025008a3c9c0c08abb009e3b340ff800903ea26641c7826124fe0fc4531404f801e0a3c79340458022003c79a8e0b001a3bbc408800b004a0114007808b1c81011600780111e6a382c0068eef1022002c05a80250f422aec0078e69006600544108b07103e4964411805b008a3a2491b80f11e56046c02780551a7a06b47574055801e1e8455d8f270f564c5c22d8a62809f174c08e4045801e3c9c7348045270e01f42d5811d1e7101160078f271cd2029c75780f301ba07340528f2b05fe07040588e5f02e23cf4787901f1e81009600a88211a2a207c02d800f0fd2057479380251cd205940af8f391d1201f402280dd014a3cac17f80b11e7a1fac33683c7296101160078e41257213ac7974025801e06d473b8e40802b003c3d180151d4639f4034933b1d9a3904019815d1cd23c9c050807e802b003c0a98f2f0f461f9c26284cd1e7211e4914892f07ee39a415285bd02be3a22006c011001a0a0c7a7400d850609e40078011015a204436387a30f421bcc262800d22ba3c9c7688f13002a004c7ad80238dea1d22006c7a30f421bcc262800f04d63c9c7688ea3105221c400682c91e26002433285631eb625f429b855e801b3a8c4148871006a003c7938023001e3c9c3c287e70eae3d6c006855512f9008e87180b30ac100663d187e70f4a527c0278534802b00d43d2875717760bdc3d190e3290a08ac4148d5b10e218e42b14011801215bc0118019001e1e8c3d080850de61ad40228e0b1bfe005470b85470d821b1c7148e0311de09644378def26e2038428e8e19002241d470340159bfe38840078e0b00161e8c3f487a10fce149c01282ed1bde002416784fd0ad215dc00a882f03ce4aac06588ef0626380a022c019010a002c2a380451dc6132c76c819100e616ac02a8092808b1e8c3d08085001e1bcc35a86c70d82151c01180450136064403992290b56015408e80ab1cd1026e0058023010a1e8c3d086f30d6a1b0436380450996027c77c88ef2496207c04d40458a8e016c0078f391f2a3c0c06a82f7008a096443792ab1caa4dc4070851d24523dfc7b980110a823c7c09d81bd1035008e01184f1010902b61418e0e810b03ac33a861a80831e840be8888804700643d1854709b6002c0118dff1dc6132c76c819108f224bc2d580928047021426d86c70d82008c020409f801e382c2658f2e8047002c04286b5001e1e8c0118e0b1e823bbc26590bd1e5e492c2938479125e207c72083b11cd1008e042800b0d6a1e8c3f3802307ee16ac25b811d015624bc04f84cb1c0609646f740ab9cc60964000409f9df209647264023801e0064345800b0a3a48a4011809f1df2132c701409f8fce1e1438786b50f121e9402f81ff112621bc9258859103e026c70b8e131c3211bc09f80ef013e17a42ee849b023a133c6f9936d0099027e3d08d730b4a17ac2e88df3157610ac0b98df681371e84a7985f50bd635ca020c00f010a136c36086c70d6a388479c8f651f2a3c0c02d80d505ea42f412c886f2556486c72a93710a3a48a47bf8f7308de150427f81570276010430a8f91037a3a6c2e2936e810b1e8c3d080ab0de5008e0118e17008637fa00cc28f003101ce3d184d10545006600c806b9c463d22031c2f31646521200cc0eb1c1e151c26d800b0afe132c123400f8032)))) (q (q (ReplayFast.packedGroup 6 0x5c4a089170d02005400e88e304422414105401b803a00ec4718017128201044a588c11156226400a801b00ad010600e80f9008101ae395853106ce14b2020c0150e5601ac081802d003a00ec00b8941115622643e184190142006c044809500ce1fec02080df06de19bc1b68c7c80d7461c00a40558c6e0c6c02a84551981015e11090d7067a4a8c628401d804200ec00b8941120a00740548221122e2edc00a86810415007600a87d5003a010406980730011010601d8017128e205c4a089050eaa00543ea80690142106439587c302061fec020822121ae019c18d875d0ab241a477640418142106439586a70d5619f4245809100f23bb200ec0210076005c4a08905002a1cac3508411067a075486b822107aa02a200cc62b009500560168021003a005400c803b002e53d44a59409177500760108b7529ea005657a8021158e00ec00b894b118200645a391c10032008401d80171282252c460801515da01ac44c83ed003a0e3c482805711c608bc113897b168e01640ba8137128e205c0b4844f010a024c3ac85730ab6010459f40938032008400b89411132005457683ed003a25ec471822f044e241402b81391102051c9298b4711561cc48388edd01260652042c75b02e21d72035c421089d016618e841e80af1a0c35285a7040d007608982068033015c00a8aed0032015c00e80211132241456383ed16862c442d3907880af008400480190b0e007448b8905002a2edc83c848b1d6213e49668b68803b002438c87d500ae15d409540199282005c01d401580120f6404b803b002e250448286a10f7e016438e840d1e6e0da43ec801d003215a400a850b0109016638e807b06d21f642068f3709161aac35282210cfa0164035809d03e6013c8348018812f033c25780210096024e31b8206811f068c80892af05723bb2046d13b226a1884865408b8456023a000c001151102260008098810b000439c408180021b2a03fc00117b501f600093e080f7000477b407380021d2a036c001058501ae00083e680d300048ba4063800248e202ec00101fd015e0008f2480ab0004231405380024622027c0012315011e00087ec806f069415f40358dae2ed2018c031019a0022018c031006e012c31b80471296230409080351ae22c44004847f009348fc6604047846e1f1a01bc0310dae00d4018868f067614440048727137a404432381290702011a01ac6e7006300ec05a800f004b30d455590591abd008e1e78008803723641f6822100f50066206836926c60ffca3f82b90336032a00ac56718ad004e00d81a08023124c005400f80422eca000c00109c60064008800f0f42214c000800f0b9a16ac0bf80a28023003c2e680010f42177c2d591ad0145003e00a8001001e1f843f38011004a1dcc14c802302f616f40094025802200043d187a1004a1bcc14c828505221ad4018817b1ea5009600084f700450046011802500021f9c2708011254a188c335852c804b009400084f50f461e8401a86f3002a1f840078105001100d635a8001004a0a4427a8299050a00c4037919b1ea5009600a8001001e1e8c3f087a10fce1dcc01284f70de60a6414282910d6a00540078ed11eb63a347ab8f4f1e4e000c17b8543038e036409940318002003c06d8ed11e4e000c12c8e44804b005400787e10fce1dcc3c087871f2a3ce474d85cb0cf63e447c382f70a8601740e3875701b208cc315882d098a053a011c00105323d4a00ac01500330a6400040158012006400a87a30f42022200cc4e3000100562ba8001002a13dc592801f215900567a78f5300020be42718f49098e002a008c7a10091000600080570021004e3d0857b1ea500463f3800f00021bbc36d8f590fc21dcc17c852c800302d4000400d86422cf2000c015002200340098eff009e009400087a1051e018c76f40138002002c370801500321d5c027800f00220094408805b000200343c187a1051e00c4034881f104e492c40780131e163b9c17981ff011a0e3c04b89f50892116c0688f6b006e02c4a95810b1f323a840e880af0fd616ac08e8f948027003c40880691042345440f80a700a63b1400984fd0069004e76294ff09fa38ec06e81ad1d5203cc02a8eeb0046004a02ac311251e03d477d8f07038603f2029c00f102201a440f805b05e6014c02a806b1c6e398406e80812496029c0d68ea501e601b47648311251e03d476d8ee503863f72036c7a10962397c1c78ed508b6025a035c7a100c702341c7802d012d015603488211a2a01b2029c0691042345440f924b00da06d43d08e3703fe02341c7809708b600da027c019001e004401288110002002c00a800d0f461e043c487a505361b8405a8f4f00061d5c1798f5b00aa014c40f882124b234540278f57109a0ed40318915036a084490f8e4480c71fa43f087e701f6018c96287eb0b56028a027c53b009d018e00187810f123a341dc80f102be1adc7a281cf1259014e0088001004a003c40887e90fc21f9c02940558016003c3f487e10fce11ac4268f570a76013c40f80539cfa01a47228033036a03ea027c05b126604f475981c703563a349c385ab09be028a01bc767036a38c40fc8e48806b38ec0da8e62803300640078011004a20440008015001a013c01b803100d244ac87188291dfe02cc94a4031806600c401a8e61036a) (q (ReplayFast.packedGroup 6 0x3d64297852d0e3a00040264017804a00bc4168016803f4fac3a980050f9a1ab402e4017804a005c00f83b7008e00c433681ab006b029c0254031805e009400b801f076e011c0ae860a805f00b40028021004a005c00f83b702ba40149938afd08e5005e0028017200a002200bc1cd003e3fdc0ae938702de0554836810702ca450c012815d0c1619b400b882d014d007e00280e302ba00bc80286f100ea007c36f84be805f00140ae80e3006200bc3788074806300c41428002806300b40028e79214e00c48a1816120da1bc40234031805a39e4853815d295e073c8968afd01c64b9c04190cd01ee06f401890e509c23eea018c39302d654ac23688732356138425d85ab0289009e1e68004804b1bc4002401d8dd2001200dc22b142d004e36f8004801f1bb4002c00903ea008400e8031001e001401e803f006e010431b80991e2a1cb445f400f800a003c009822b0081004e002800f00360d5c018871d004a00e446c910f112e015419187bd0d2a09bc01b8637013239ac202806d053a009c1b5807f23a638440c7841b014a49449b6950e800b00c401a871d0206008400d801d024202241ab800f0ff6004c110910f000a0152009c0a10242106438e801300ce330431b8099028204b42b78095009d00c6010801b006200ec00e812106ae003c4e78221002600fa01dc0310042006c01e8041054200741ab803b007e0164086403b8062015436889171252473c01f401b804a00ea002c01b000900f601a803c8073009401b8035007a014401d80530072012401f80412066381431b829d008a003c04c8e3280a700fc024803b0b260146010801c806b002401b8021003a014401a889d116618dc03c80730dce003c8d08040806b00d402b83ec806b009402980350dce003c9b08057822a015a028c051006d014e039863700f1014637386ef0151013e04c80a50faa0214029806a8017023400584b4808f429c8a18163235a3fda012c02500ee011a012c7e3009e1c740124047811e1f640238087016e02fc06080c31b6202ac03e865e808f10340288091008e024c3ce92ea8127026404e404780a21f642068047012619cc00b409380a20244027840d0f3a46c49dd82b51dd90246048809a80a31f642068047009e0d740568093012e02ac04e855700a102b620694912362100c3cd8bb88127024c3fd804f06ba0214949409383c2515a042c08501260272027c04f011e01de31b8036809f00240fa8db10fb20484007840d0e560284010804f037607bc99385350a62122c84293eb09f24f7c03b8f17053a00c49988ec28137026c05540a7814e44fa055c08f009502a6008800e803301fc00c40a7a28a188486640a58132012a005c4c90015028e265800a813f17ac005404b8c5e012a04ec6310095026e284804a8133144402540978a26012a04ac19d0095024e28a804a81231934025408f8346012a042c595009501fe2c7804a80f31f5c0254077881a0dc4192405783de015a02cc22b0dae003e0078de080af003c55d4055801e379a024c00f25fd011600790828083003c5a4403f801e33ea01ec00f1bd900ee0078ca08073003c6214037801e35ca01ac00f15d500c60078dea804b003c1ec93cd1bc100760078bbc802f18b4025401582320392007c00f0242005a007c0b5002a2aac05a8017001e005400489e71abe51b408a84190c6e0094025905b268a325411081992396253491690d7087200da00bc0090072007400b8637007a012a00bc00f002e00c411080350c022f3201ac0170062088400788d91142252c00e86d70299005e00e86e7001e005c4a08899006a327c1f681ef008900d601c801d006a1fe431b804b0fae04d201ac035002e24fc4768941122e226401c801d0dce003c62a8af507da045431b86d714c6012c2cf85a319ea061c368940b19ee18ec01d4035807e00d4576403f802e252c4608941113200e400e800f06ae0fb436b803f0b3e48fc59f9263168500fe00e80171282226400788d90e4e1b5c01c83ed022e04544a588c100b20d5c45586e7002a1bd434780410202248c50b86371c220fbc1e5804b0836063c6548f1a807300743738b111ae200e400b894b118207d40244039801e00c420a8c02806b40f400b401d802a357c004801d001e00540f78024803b003c004801d022a00540f78aaa803b005c4a08899001e0fb41bc83530c6e012c01c80151929003e010801d1776003c0908b91158e002401a847f16ea010401f86eb00ed010634780170c6e251c02588171f9e509a01fc71b0d1e06140108121158e261c5ac9167129623049eb841b1f3a02e437f8182806b008400e8bbb001e2e4401a800900422e442f681ef007d00d60108bb702422b1c3e589410c6e245c025803d16d21b4401a403b945a3f54090871b0d1e11fc047818504f608e49fd86d70062110c2cc81110202111c288836d0f1e18bc4a983bd107e4e1a007c015001d007600a86e7001d006e34a8177017603141568270802b007401d88e30442006c3ec8017129623044a08899120a0054395804109161a943bd8379021e015c7948055009500de1b48e590e560abc16c8079087600da03cd3530a1204b202bd0d70029010600a801b001201fc02b801d0076238c1108041002e251c40b922d21ae0054395831b05b214d42ac875d1bd1006e00d80578076) (ReplayFast.packedGroup 5 0x9400e8005016a005400c8d5f155630d40018f7721ae00347be4019800a006c33f80270031006e008801b022a0fec3be8016803700448d2890d1142001405a8a3926ca435c00d401f804a001405a8015003e027c0158011234a24344508a390b464742015c01d016a2aaa014d0d71619007e00e80051abe19fc00f8027824e300a00fc0090016006686b8b10802b008c00e8bb300f6004c5da801d176600945c88011234a24344608005002a00a422740178b3e1674073837880030a64000400b852a0002004c28f0001001e0038000800b009c000c009002e001400f80130df6005c33a80010cda0064002801f005606b4416800b009500ae00b8675000a007c2d84019802e007c00c800500260d0a00bc0090056005c2b485530cf500ae0158005001100ae0128013098100a67ce80148047005c0044005a00a001200fc605000900663038004802f1fc40024015805a2dd2003c7d10009000e0168cf08003001437880050006008c0004003800a00540018001000e180c36f84c0802b0a2c00a4003805a14dc88d80030a9e44b2001c01f0032000c179805f000e000400b802b02760924014402b800e00040e2802982f2429a00fc007000206241cd401984f2005600286ed000a00b400080070c06006412b801f05361b7c37483a109821bec8a380c3019202f4063913706a2005438f8192803f001c0c480008033000c142800521ca001c00b8ff700b61f3413f86df22360e6ca79881f000a000400386031ea23f1c416802b0102451c89f826b042e0eac17b8ebf214e07148964007800a1b7c8a180011eb2001c7fb80a3226e197437d85530032029c00288670fc60cb2003c02d050a000c14890e5005e0e3c00384c1097e031c2a7802902b6192a003c0051eb2000443380070fc601c403786e9003e25440189137228e005438781030c920524032402f800a0004376807100de007c018914700661bec89b86e9005e0052019c005003e00c48a38301244621cc8d58033018e030c0ff805f1eb244fc00086e907c20a8c3f1913708de010c00a817510ba03bc32440338002005c26082750b56052c0de8143214d00c62aa8750805f00047ac821f000a34cc1f0401f800a3d6400080c1018a032426084bd0cba1ba41f08485226e1f8c42e8749228e005600a80110e690006002802d0026000400f8ff701b60d0c8029009235a09a200fc005005a004c0009143014644dc32e86fb017a031c80281fa8003001400086df1eb23e4c00f852e8003000483684ed1fee00cc00284ed1fee3d4400b87cf005e493481a402f8a56018a00fc1ad0069000600280211ea2007c3e686e90dbe))) (q (ReplayFast.packedGroup 2 0x1a2000c01d000a00540038023004a003c000801f00c2000c006800918662ffc08a8011011601a456d4009801a000c00f80090016003c012801d002a0d546ef867f024e00a408a8f7711d6004400b85a8801b000c004800b001e009400e8005016a005453f8a35155200449b590d71425000e00f80090016) (q (ReplayFast.packedGroup 1 0x8400e8013000600046b34003800a02d400a80011baa30e455880111eee027c08a889d113e18dc45988c900f216a43bc80030d5208ac59f40038046) (ReplayFast.packedGroup 0 0x4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40531 : (runProg 6 (evenMask 217) (s40531,get4 s40531 0) p40531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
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
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h78 h80 h84 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s40531 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3319,Z6855,(R u1 Z4 1)⟩,⟨(R u1 Z817 1),Z4769,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1496,(R Z5471 u106 106),Z1496,Z1496⟩,⟨Z2277,Z5976,Z2277,Z2277⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3524,Z7185,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1004 84),(R Z4866 u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5565 u63 63) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u57 Z2512 57),Z6178,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u65 Z422 65),Z3763,(R Z7594 u28 28),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),(R Z5268 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1894 u38 38),(R Z5666 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6432,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u80 Z584 80),Z4283,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1322,(R Z5373 u106 106),Z1322,Z1322⟩,⟨Z2083,Z5802,Z2083,Z2083⟩,⟨(R u121 Z2949 121),Z6660,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3352,Z6897,(R u65 Z28 65)⟩,⟨Z864,Z4792,Z864,Z864⟩,⟨Z1556,(R (R Z5487 u63 63) u127 127),Z1556,Z1556⟩,⟨Z2310,Z6014,Z2310,Z2310⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3570,Z7244,(R u102 (R u78 Z293 78) 102)⟩,⟨Z1032,Z4887,Z1032,Z1032⟩,⟨(R u102 Z1750 102),(R (R Z5586 u63 63) u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2560,Z6230,Z2560,Z2560⟩⟩,⟨⟨(R u78 Z467 78),Z3823,Z7701,(R u78 Z467 78)⟩,⟨Z1197,Z5285,Z1197,Z1197⟩,⟨(R u102 Z1957 102),Z5691,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 Z2809 126),Z6480,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4396,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1372,Z5395,Z1372,Z1372⟩,⟨(R u46 Z2147 46),Z5826,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6715,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3390,Z7037,(R u1 Z44 1)⟩,⟨(R u84 Z901 84),Z4818,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1602 u127 127),(R (R Z5507 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2412,Z6058,Z2412,Z2412⟩⟩,⟨⟨(R u71 Z325 71),Z3619,Z7339,(R u71 Z325 71)⟩,⟨Z1073,(R Z5198 u106 106),Z1073,Z1073⟩,⟨(R u99 (R Z1816 u67 67) 99),(R (R (R Z5616 u63 63) u106 106) u127 127),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6284,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩⟩,⟨⟨Z517,Z3859,(R Z7758 u28 28),Z517⟩,⟨(R u84 Z1221 84),Z5308,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1993 7),(R Z5762 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2855,Z6530,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z719 7),(R Z4568 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1422 84),Z5422,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u99 Z2230 99),(R (R Z5846 u63 63) u127 127),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z3069 u127 127),Z6752,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z3447,(R Z7097 u28 28),Z141⟩,⟨(R Z941 u20 20),Z4836,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u80 Z1644 80),(R Z5545 u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2452 u127 127),Z6114,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 Z364 71),Z3696,Z7518,(R u71 Z364 71)⟩,⟨Z1114,Z5226,Z1114,Z1114⟩,⟨(R u99 Z1853 99),Z5633,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6384,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z550,Z4039,Z550,Z550⟩,⟨(R u121 Z1265 121),Z5332,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2053 u38 38),(R Z5779 u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u116 Z2910 116),Z6580,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R (R Z4672 u63 63) u127 127),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u84 Z1440 84),(R Z5444 u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2252,(R (R Z5862 u63 63) u127 127),Z2252,Z2252⟩,⟨(R u126 Z3200 126),Z6775,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3323,Z6880,(R u1 Z10 1)⟩,⟨(R u1 Z827 1),Z4775,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u126 Z1533 126),Z5475,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2289 u106 106),Z5984,(R Z2289 u106 106),(R Z2289 u106 106)⟩⟩,⟨⟨Z247,Z3531,Z7216,Z247⟩,⟨(R u84 Z1008 84),Z4870,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u65 Z1704 65),Z5570,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2521 57),Z6190,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u65 Z430 65),Z3780,Z7611,(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),(R Z5272 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z1899 102),(R (R (R Z5671 u63 63) u106 106) u127 127),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2757,Z6440,Z2757,Z2757⟩⟩,⟨⟨(R u80 Z590 80),Z4313,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1338,(R Z5377 u106 106),Z1338,Z1338⟩,⟨(R u57 Z2097 57),(R (R Z5810 u63 63) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2953 121),Z6676,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,(R Z6961 u28 28),(R u65 Z32 65)⟩,⟨Z881,(R Z4803 u106 106),Z881,Z881⟩,⟨Z1565,Z5491,Z1565,Z1565⟩,⟨Z2339,Z6026,Z2339,Z2339⟩⟩,⟨⟨(R u7 Z306 7),Z3589,(R Z7253 u28 28),(R u7 Z306 7)⟩,⟨Z1050,Z4891,Z1050,Z1050⟩,⟨(R u99 Z1792 99),Z5591,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6242,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u78 Z478 78),Z3827,Z7729,(R u78 Z478 78)⟩,⟨(R Z1204 u20 20),Z5290,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u102 Z1966 102),(R (R Z5701 u63 63) u127 127),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 Z2816 126),(R Z6496 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z651,(R (R Z4419 u63 63) u127 127),Z651,Z651⟩,⟨Z1377,Z5400,Z1377,Z1377⟩,⟨(R Z2160 u58 58),(R (R Z5831 u63 63) u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3020 57),Z6730,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3417,(R Z7043 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z905 84),Z4822,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1606,Z5513,Z1606,Z1606⟩,⟨(R Z2427 u63 63),Z6066,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z332 71),Z3633,(R Z7353 u28 28),(R u71 Z332 71)⟩,⟨Z1077,Z5208,Z1077,Z1077⟩,⟨Z1831,Z5621,Z1831,Z1831⟩,⟨(R u99 Z2651 99),Z6354,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨Z523,Z3863,(R Z7763 u28 28),Z523⟩,⟨(R u84 Z1225 84),(R (R Z5312 u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2012 71),(R (R (R Z5767 u63 63) u106 106) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2872 u127 127),(R Z6538 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4587 u63 63) u106 106) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1427,Z5427,Z1427,Z1427⟩,⟨(R u99 Z2235 99),Z5850,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6758,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3491,Z7124,(R Z164 u20 20)⟩,⟨(R u84 Z945 84),Z4841,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u80 Z1652 80),(R Z5549 u106 106),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u46 Z2465 46),Z6126,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3713,(R Z7530 u28 28),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1126,Z5232,Z1126,Z1126⟩,⟨Z1857,(R (R Z5637 u63 63) u127 127),Z1857,Z1857⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6400,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R Z570 u28 28),Z4197,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u121 Z1274 121),(R (R Z5339 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u102 Z2058 102),(R Z5783 u106 106),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u116 Z2916 116),Z6592,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u80 Z794 80),Z4693,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5449,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2256,(R (R Z5870 u63 63) u127 127),Z2256,Z2256⟩,⟨(R u126 Z3206 126),(R Z6808 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3327,Z6888,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z4780,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u126 Z1541 126),Z5479,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2293,(R Z5992 u28 28),Z2293,Z2293⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3547,Z7226,(R (R Z271 u14 14) u38 38)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4874,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1720,Z5574,Z1720,Z1720⟩,⟨(R u121 Z2541 121),Z6200,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z443,Z3787,(R Z7648 u28 28),Z443⟩,⟨(R u71 Z1171 71),(R (R (R Z5276 u63 63) u106 106) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u102 Z1905 102),(R (R Z5679 u63 63) u127 127),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2767,Z6452,Z2767,Z2767⟩⟩,⟨⟨Z615,Z4344,Z615,Z615⟩,⟨Z1355,(R (R (R Z5381 u63 63) u106 106) u127 127),Z1355,Z1355⟩,⟨(R u121 Z2123 121),(R (R Z5816 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2957 121),Z6690,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3376,(R Z6992 u28 28),(R u1 Z36 1)⟩,⟨(R Z885 u20 20),Z4807,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1581,Z5495,Z1581,Z1581⟩,⟨(R Z2346 u110 110),Z6034,(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩,⟨⟨(R u7 Z315 7),Z3608,Z7289,(R u7 Z315 7)⟩,⟨Z1056,(R (R Z4897 u63 63) u127 127),Z1056,Z1056⟩,⟨(R u99 Z1797 99),(R Z5608 u106 106),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u116 Z2602 116),Z6252,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z493,Z3832,(R Z7738 u28 28),Z493⟩,⟨(R u84 Z1209 84),Z5295,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5753 u106 106),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2828,Z6504,Z2828,Z2828⟩⟩,⟨⟨(R u78 Z683 78),Z4464,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1386,Z5405,Z1386,Z1386⟩,⟨Z2212,Z5835,Z2212,Z2212⟩,⟨(R u57 Z3033 57),Z6737,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3425,Z7055,(R u65 Z68 65)⟩,⟨Z909,(R Z4828 u106 106),Z909,Z909⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5517,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2432,Z6082,Z2432,Z2432⟩⟩,⟨⟨(R u7 Z337 7),Z3661,(R Z7359 u28 28),(R u7 Z337 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5214,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u99 Z1845 99),Z5625,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u99 Z2659 99),(R Z6362 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z538,Z3875,Z7787,Z538⟩,⟨Z1232,Z5320,Z1232,Z1232⟩,⟨(R u71 Z2019 71),(R Z5771 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2876 u127 127),(R Z6552 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4627,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u84 Z1431 84),(R Z5433 u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2244,Z5854,Z2244,Z2244⟩,⟨(R u116 Z3117 116),Z6765,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3501,Z7159,(R u84 Z184 84)⟩,⟨(R Z969 u67 67),(R (R Z4848 u63 63) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u1 Z1668 1),Z5555,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u80 Z2489 80),Z6136,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨(R u1 Z389 1),Z3729,Z7545,(R u1 Z389 1)⟩,⟨(R u7 Z1132 7),Z5240,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u116 Z1861 116),(R (R Z5642 u63 63) u127 127),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6408,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z574,Z4236,Z574,Z574⟩,⟨(R u121 Z1280 121),Z5345,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u102 Z2068 102),(R (R (R Z5787 u63 63) u106 106) u127 127),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2924,Z6610,Z2924,Z2924⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),Z4716,(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1474,(R (R Z5453 u63 63) u127 127),Z1474,Z1474⟩,⟨Z2260,Z5956,Z2260,Z2260⟩,⟨(R u126 Z3302 126),Z6835,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,Z6892,(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z4784,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5483,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u46 Z2299 46),Z6006,(R u46 Z2299 46),(R u46 Z2299 46)⟩⟩,⟨⟨(R u102 Z289 102),Z3564,Z7235,(R u102 Z289 102)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4879,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1735 u38 38),Z5581,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2548 121),Z6216,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z461 u14 14),Z3805,(R Z7688 u28 28),(R Z461 u14 14)⟩,⟨Z1177,Z5281,Z1177,Z1177⟩,⟨(R u102 Z1951 102),(R (R Z5686 u63 63) u127 127),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 Z2800 126),Z6464,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z625,(R (R Z4367 u63 63) u127 127),Z625,Z625⟩,⟨(R Z1364 u28 28),(R (R Z5389 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2131 u106 106),Z5821,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2961 121),Z6706,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3384,(R Z7000 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z894 84),(R (R Z4812 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1590,(R (R Z5502 u63 63) u127 127),Z1590,Z1590⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6048,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩⟩,⟨⟨(R u71 Z320 71),Z3614,Z7326,(R u71 Z320 71)⟩,⟨Z1064,(R (R Z4902 u63 63) u127 127),Z1064,Z1064⟩,⟨(R u99 Z1808 99),(R Z5612 u106 106),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R Z2634 u35 35) u52 52),Z6264,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩⟩,⟨⟨Z503,Z3839,(R Z7744 u28 28),Z503⟩,⟨(R u84 Z1215 84),Z5300,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1981 7),(R Z5757 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2849 u63 63),Z6518,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R Z4556 u106 106),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1391,Z5415,Z1391,Z1391⟩,⟨Z2222,Z5840,Z2222,Z2222⟩,⟨(R u121 Z3048 121),Z6747,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨Z87,Z3441,Z7062,Z87⟩,⟨Z932,Z4832,Z932,Z932⟩,⟨Z1637,(R (R Z5531 u63 63) u127 127),Z1637,Z1637⟩,⟨(R Z2448 u127 127),Z6098,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z3668,Z7387,(R u7 Z344 7)⟩,⟨Z1105,Z5218,Z1105,Z1105⟩,⟨(R u99 Z1849 99),Z5629,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u116 Z2697 116),Z6370,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R Z544 u67 67),Z3999,Z7850,(R Z544 u67 67)⟩,⟨(R u57 Z1245 57),(R (R Z5326 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2030,(R Z5775 u106 106),Z2030,Z2030⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6560 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4645 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1436,Z5438,Z1436,Z1436⟩,⟨Z2248,Z5858,Z2248,Z2248⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6769 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3517,Z7177,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4862 u106 106),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5560,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u80 Z2500 80),Z6160,(R u80 Z2500 80),(R u80 Z2500 80)⟩⟩,⟨⟨(R u1 Z402 1),Z3754,(R Z7589 u28 28),(R u1 Z402 1)⟩,⟨(R u7 Z1141 7),Z5249,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1871,(R (R Z5651 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2735,Z6418,Z2735,Z2735⟩⟩,⟨⟨(R u80 Z579 80),Z4248,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5355,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u102 Z2072 102),(R (R Z5795 u63 63) u127 127),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z2945 57),Z6626,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z4727 u63 63) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1485,(R Z5467 u106 106),Z1485,Z1485⟩,⟨Z2266,Z5964,Z2266,Z2266⟩,⟨(R u126 Z3306 126),(R Z6844 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,Z6862,(R u1 Z5 1)⟩,⟨(R u1 Z819 1),Z4770,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1497,(R (R (R Z5472 u63 63) u106 106) u127 127),Z1497,Z1497⟩,⟨Z2278,Z5978,Z2278,Z2278⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3527,Z7187,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R (R Z4867 u63 63) u106 106) u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5566,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u57 Z2515 57),Z6180,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u65 Z424 65),Z3775,(R Z7596 u28 28),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),(R Z5269 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1895 u38 38),(R Z5668 u106 106),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2746,Z6434,Z2746,Z2746⟩⟩,⟨⟨(R u80 Z585 80),Z4291,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1328,(R Z5374 u106 106),Z1328,Z1328⟩,⟨(R u57 Z2086 57),Z5803,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2950 121),Z6664,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3353,Z6898,(R u65 Z29 65)⟩,⟨Z869,Z4794,Z869,Z869⟩,⟨Z1558,Z5488,Z1558,Z1558⟩,⟨Z2332,Z6016,Z2332,Z2332⟩⟩,⟨⟨(R u7 Z302 7),Z3572,(R Z7248 u28 28),(R u7 Z302 7)⟩,⟨Z1044,(R (R Z4888 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u102 Z1751 102),(R Z5588 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2570,Z6232,Z2570,Z2570⟩⟩,⟨⟨Z469,Z3824,Z7704,Z469⟩,⟨Z1198,Z5286,Z1198,Z1198⟩,⟨(R u102 Z1960 102),(R (R Z5692 u63 63) u127 127),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6484,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u78 Z635 78),Z4399,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1373,(R (R Z5396 u63 63) u127 127),Z1373,Z1373⟩,⟨(R u46 Z2149 46),(R (R Z5827 u63 63) u127 127),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6719,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3412,Z7039,(R u1 Z45 1)⟩,⟨(R u84 Z902 84),Z4819,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1603 u127 127),(R (R Z5508 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2423,Z6060,Z2423,Z2423⟩⟩,⟨⟨(R u71 Z326 71),Z3620,Z7345,(R u71 Z326 71)⟩,⟨Z1074,Z5199,Z1074,Z1074⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5618,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u116 Z2646 116),Z6292,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z518,Z3860,(R Z7759 u28 28),Z518⟩,⟨Z1222,(R (R Z5309 u63 63) u127 127),Z1222,Z1222⟩,⟨(R u7 Z1997 7),(R Z5764 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2858,Z6532,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z720 7),(R Z4576 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1423,Z5423,Z1423,Z1423⟩,⟨(R u99 Z2232 99),Z5847,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3071,Z6753,Z3071,Z3071⟩⟩⟩,⟨⟨⟨Z159,Z3449,Z7103,Z159⟩,⟨(R Z942 u20 20),(R (R Z4837 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u80 Z1646 80),(R Z5546 u106 106),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2453 u127 127),Z6118,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3699,(R Z7522 u28 28),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1123,Z5227,Z1123,Z1123⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5634,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u116 Z2703 116),Z6386,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z555,(R (R Z4047 u63 63) u127 127),Z555,Z555⟩,⟨(R u121 Z1268 121),Z5333,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2055,(R Z5780 u106 106),Z2055,Z2055⟩,⟨(R u116 Z2911 116),Z6584,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z4683,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1443,Z5445,Z1443,Z1443⟩,⟨Z2253,(R (R Z5865 u63 63) u127 127),Z2253,Z2253⟩,⟨(R u126 Z3201 126),Z6778,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3324,Z6884,(R u1 Z11 1)⟩,⟨(R u1 Z828 1),Z4777,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u126 Z1535 126),Z5476,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2290 u106 106),Z5986,(R Z2290 u106 106),(R Z2290 u106 106)⟩⟩,⟨⟨(R Z268 u14 14),Z3534,(R Z7217 u28 28),(R Z268 u14 14)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4871,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1712,(R (R Z5571 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u57 Z2524 57),Z6192,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u65 Z431 65),Z3782,Z7622,(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),(R Z5273 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z1900 102),Z5673,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2758,Z6446,Z2758,Z2758⟩⟩,⟨⟨(R u80 Z591 80),(R Z4329 u106 106),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1339,(R Z5378 u106 106),Z1339,Z1339⟩,⟨(R u57 Z2099 57),(R (R Z5813 u63 63) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2954 121),Z6680,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3372,(R Z6972 u28 28),(R u65 Z33 65)⟩,⟨Z882,Z4804,Z882,Z882⟩,⟨Z1574,Z5492,Z1574,Z1574⟩,⟨(R Z2342 u110 110),Z6028,(R Z2342 u110 110),(R Z2342 u110 110)⟩⟩,⟨⟨(R u7 Z308 7),Z3591,(R Z7254 u28 28),(R u7 Z308 7)⟩,⟨Z1051,(R (R Z4893 u63 63) u127 127),Z1051,Z1051⟩,⟨(R u99 Z1793 99),Z5595,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6244,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z480,Z3828,(R Z7735 u28 28),Z480⟩,⟨(R Z1205 u20 20),(R (R Z5291 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u102 Z1969 102),(R (R Z5704 u63 63) u127 127),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6498,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z4432 u106 106),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1378,Z5401,Z1378,Z1378⟩,⟨Z2189,Z5832,Z2189,Z2189⟩,⟨(R u57 Z3021 57),Z6731,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3420,Z7047,(R u65 Z65 65)⟩,⟨(R u84 Z906 84),Z4823,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z5514,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2428,Z6068,Z2428,Z2428⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3637,(R Z7354 u28 28),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1079,Z5210,Z1079,Z1079⟩,⟨Z1833,Z5622,Z1833,Z1833⟩,⟨(R u99 Z2655 99),Z6356,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨Z526,Z3864,(R Z7765 u28 28),Z526⟩,⟨(R u84 Z1226 84),(R Z5317 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2013 71),(R Z5768 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2873 u127 127),(R Z6546 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4596,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u84 Z1428 84),Z5428,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2238,(R (R Z5851 u63 63) u127 127),Z2238,Z2238⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6759,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3495,(R Z7128 u28 28),(R Z165 u20 20)⟩,⟨(R u84 Z948 84),Z4842,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1654,(R (R (R Z5550 u63 63) u106 106) u127 127),Z1654,Z1654⟩,⟨Z2485,Z6128,Z2485,Z2485⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z3715,Z7535,(R u80 (R u71 Z369 71) 80)⟩,⟨Z1127,Z5233,Z1127,Z1127⟩,⟨(R u116 Z1858 116),Z5638,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6402,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4199,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u121 Z1276 121),(R Z5342 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u102 Z2059 102),(R Z5784 u106 106),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2920,Z6598,Z2920,Z2920⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R (R Z4707 u63 63) u127 127),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5450,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2257,(R (R Z5871 u63 63) u127 127),Z2257,Z2257⟩,⟨(R u126 Z3208 126),Z6817,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3328,Z6889,(R u1 Z16 1)⟩,⟨(R u65 Z847 65),Z4781,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5480 u63 63) u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2294 u106 106),Z5994,(R Z2294 u106 106),(R Z2294 u106 106)⟩⟩,⟨⟨(R u102 Z286 102),Z3548,Z7227,(R u102 Z286 102)⟩,⟨(R u84 Z1013 84),(R (R Z4875 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1726,Z5575,Z1726,Z1726⟩,⟨(R u121 Z2542 121),Z6202,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z450,Z3789,(R Z7651 u28 28),Z450⟩,⟨(R u71 Z1172 71),Z5277,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1911,Z5681,Z1911,Z1911⟩,⟨Z2769,(R Z6454 u28 28),Z2769,Z2769⟩⟩,⟨⟨(R Z620 u14 14),Z4357,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1358,Z5383,Z1358,Z1358⟩,⟨(R u121 Z2125 121),Z5817,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2958 121),Z6692,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3378,(R Z6995 u28 28),(R u1 Z37 1)⟩,⟨(R Z887 u20 20),Z4809,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1582,Z5496,Z1582,Z1582⟩,⟨Z2347,Z6036,Z2347,Z2347⟩⟩,⟨⟨(R u7 Z316 7),Z3609,Z7321,(R u7 Z316 7)⟩,⟨Z1058,Z4898,Z1058,Z1058⟩,⟨(R u99 Z1799 99),(R Z5609 u106 106),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2611,(R Z6254 u28 28),Z2611,Z2611⟩⟩,⟨⟨Z497,Z3833,(R Z7740 u28 28),Z497⟩,⟨Z1210,Z5296,Z1210,Z1210⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5754 u106 106),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2837,Z6512,Z2837,Z2837⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4467 u63 63) u127 127),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1388,(R (R Z5407 u63 63) u127 127),Z1388,Z1388⟩,⟨(R Z2213 u35 35),(R (R Z5836 u63 63) u127 127),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u57 Z3034 57),(R Z6738 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3427,Z7056,(R u65 Z69 65)⟩,⟨Z910,Z4829,Z910,Z910⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5518,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2434,Z6084,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z338 7),Z3663,Z7367,(R u7 Z338 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5215,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u99 Z1846 99),Z5626,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u116 Z2693 116),(R Z6364 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R Z540 u67 67),Z3881,Z7791,(R Z540 u67 67)⟩,⟨Z1235,Z5321,Z1235,Z1235⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5772 u106 106),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R Z2877 u127 127),(R Z6554 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z742 71),Z4633,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1433,Z5434,Z1433,Z1433⟩,⟨Z2245,Z5855,Z2245,Z2245⟩,⟨Z3120,Z6766,Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3503,Z7169,(R u84 Z187 84)⟩,⟨(R u84 Z997 84),(R Z4859 u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u1 Z1677 1),Z5556,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u80 Z2490 80),Z6148,(R u80 Z2490 80),(R u80 Z2490 80)⟩⟩,⟨⟨(R u1 Z392 1),Z3732,(R Z7568 u28 28),(R u1 Z392 1)⟩,⟨(R u7 Z1135 7),Z5243,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1862,Z5643,Z1862,Z1862⟩,⟨(R u116 Z2713 116),(R Z6410 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z575,Z4239,Z575,Z575⟩,⟨Z1288,Z5349,Z1288,Z1288⟩,⟨(R u102 Z2069 102),(R (R (R Z5788 u63 63) u106 106) u127 127),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2928,Z6614,Z2928,Z2928⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R (R Z4719 u63 63) u127 127),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1475,(R Z5464 u106 106),Z1475,Z1475⟩,⟨Z2261,Z5958,Z2261,Z2261⟩,⟨(R u126 Z3303 126),(R Z6839 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,Z6893,(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z4787,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1553,Z5484,Z1553,Z1553⟩,⟨(R u46 Z2300 46),Z6008,(R u46 Z2300 46),(R u46 Z2300 46)⟩⟩,⟨⟨(R u78 Z290 78),Z3566,Z7237,(R u78 Z290 78)⟩,⟨(R u84 Z1017 84),Z4881,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1737 u38 38),Z5582,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2550 121),Z6218,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z462 u14 14),Z3806,(R Z7692 u28 28),(R Z462 u14 14)⟩,⟨Z1182,Z5282,Z1182,Z1182⟩,⟨(R u102 Z1953 102),Z5687,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u126 Z2803 126),Z6472,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4383 u106 106),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1365 u28 28),Z5390,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2140,(R (R Z5822 u63 63) u127 127),Z2140,Z2140⟩,⟨(R u121 Z2962 121),Z6708,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3385,Z7005,(R u1 Z41 1)⟩,⟨Z895,Z4814,Z895,Z895⟩,⟨Z1591,Z5503,Z1591,Z1591⟩,⟨Z2401,Z6050,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z321 71),Z3615,Z7328,(R u71 Z321 71)⟩,⟨Z1067,(R (R Z4903 u63 63) u127 127),Z1067,Z1067⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5613 u106 106),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R Z2635 u52 52),Z6272,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z505,Z3841,(R Z7745 u28 28),Z505⟩,⟨Z1217,Z5301,Z1217,Z1217⟩,⟨(R u7 Z1986 7),(R Z5758 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2850 u63 63),Z6520,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4560 u106 106),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1392,(R (R Z5416 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u99 Z2223 99),Z5841,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u121 Z3058 121),Z6748,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3443,Z7064,(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,Z4833,Z935,Z935⟩,⟨(R u80 Z1638 80),(R Z5542 u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2449,Z6100,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z361 71),Z3670,(R Z7491 u28 28),(R u71 Z361 71)⟩,⟨Z1106,Z5219,Z1106,Z1106⟩,⟨(R u116 (R u99 Z1850 99) 116),Z5630,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6378,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R Z545 u67 67),Z4020,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u57 Z1248 57),Z5327,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2036,(R Z5776 u106 106),Z2036,Z2036⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6566 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4647 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u84 Z1437 84),Z5439,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2249,(R (R Z5859 u63 63) u127 127),Z2249,Z2249⟩,⟨(R u126 Z3195 126),Z6771,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3519,Z7179,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),(R Z4863 u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1692 65),Z5562,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u110 110),Z6166,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u65 Z415 65),Z3755,(R Z7591 u28 28),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),Z5250,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1885,(R (R Z5652 u63 63) u127 127),Z1885,Z1885⟩,⟨(R (R Z2740 u54 54) u61 61),Z6426,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z581,(R (R Z4249 u63 63) u127 127),Z581,Z581⟩,⟨(R (R Z1312 u28 28) u58 58),Z5356,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2073,Z5799,Z2073,Z2073⟩,⟨(R u57 Z2946 57),Z6628,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u80 Z809 80),(R (R Z4731 u63 63) u127 127),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1487,(R Z5468 u106 106),Z1487,Z1487⟩,⟨Z2273,Z5966,Z2273,Z2273⟩,⟨(R Z3315 u127 127),(R Z6845 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,Z6870,(R u1 Z6 1)⟩,⟨(R u1 Z823 1),Z4772,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1498,Z5473,Z1498,Z1498⟩,⟨Z2285,Z5980,Z2285,Z2285⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3528,Z7202,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4868,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5568,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u57 Z2516 57),Z6184,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3776,Z7601,(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),(R Z5270 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1897,(R Z5669 u106 106),Z1897,Z1897⟩,⟨Z2749,Z6436,Z2749,Z2749⟩⟩,⟨⟨Z587,(R (R Z4311 u63 63) u127 127),Z587,Z587⟩,⟨Z1336,(R Z5375 u106 106),Z1336,Z1336⟩,⟨(R u57 Z2091 57),Z5804,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2951 121),Z6672,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3355,Z6900,(R u65 Z30 65)⟩,⟨Z871,Z4796,Z871,Z871⟩,⟨Z1559,Z5489,Z1559,Z1559⟩,⟨Z2334,Z6018,Z2334,Z2334⟩⟩,⟨⟨(R u7 Z304 7),Z3574,(R Z7251 u28 28),(R u7 Z304 7)⟩,⟨Z1046,Z4889,Z1046,Z1046⟩,⟨(R u102 Z1757 102),Z5589,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6238,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u78 Z472 78),Z3825,Z7708,(R u78 Z472 78)⟩,⟨Z1202,Z5288,Z1202,Z1202⟩,⟨(R u102 Z1962 102),Z5696,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u126 Z2813 126),Z6492,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z641,Z4412,Z641,Z641⟩,⟨Z1375,Z5397,Z1375,Z1375⟩,⟨Z2151,Z5828,Z2151,Z2151⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6720,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3413,Z7041,(R u65 Z62 65)⟩,⟨(R u84 Z903 84),Z4820,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1604 u127 127),Z5509,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2425 u63 63),(R Z6062 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 Z330 71),Z3627,Z7347,(R u71 Z330 71)⟩,⟨Z1075,Z5205,Z1075,Z1075⟩,⟨Z1818,Z5619,Z1818,Z1818⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6350,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩⟩,⟨⟨Z519,Z3861,(R Z7760 u28 28),Z519⟩,⟨Z1223,Z5310,Z1223,Z1223⟩,⟨(R u71 Z2007 71),(R Z5765 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2863,(R Z6534 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z722 7),(R Z4580 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1424,Z5424,Z1424,Z1424⟩,⟨(R u99 Z2233 99),Z5848,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6754 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3488,Z7114,(R Z162 u20 20)⟩,⟨Z943,(R Z4839 u106 106),Z943,Z943⟩,⟨(R u80 Z1649 80),(R Z5547 u106 106),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2454,Z6120,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z366 71),Z3703,(R Z7526 u28 28),(R u71 Z366 71)⟩,⟨Z1124,Z5230,Z1124,Z1124⟩,⟨Z1855,Z5635,Z1855,Z1855⟩,⟨(R u116 Z2704 116),Z6390,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z561,(R (R Z4048 u63 63) u127 127),Z561,Z561⟩,⟨(R u121 Z1270 121),Z5335,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2056 u38 38),(R Z5781 u106 106),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z2912,Z6586,Z2912,Z2912⟩⟩,⟨⟨(R u80 Z790 80),(R (R Z4691 u63 63) u127 127),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1447,Z5447,Z1447,Z1447⟩,⟨Z2254,(R (R Z5867 u63 63) u127 127),Z2254,Z2254⟩,⟨(R u126 Z3203 126),Z6802,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3325,Z6885,(R u1 Z12 1)⟩,⟨(R u65 Z840 65),Z4778,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5477,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R Z2291 u106 106),Z5988,(R Z2291 u106 106),(R Z2291 u106 106)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3545,Z7222,(R (R Z269 u14 14) u38 38)⟩,⟨(R u84 Z1010 84),Z4872,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1714,Z5572,Z1714,Z1714⟩,⟨(R u121 Z2535 121),(R Z6194 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z436,Z3783,Z7639,Z436⟩,⟨(R u71 Z1167 71),(R Z5274 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z1902 102),Z5676,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2761,Z6448,Z2761,Z2761⟩⟩,⟨⟨Z596,(R Z4331 u106 106),Z596,Z596⟩,⟨Z1340,(R Z5379 u106 106),Z1340,Z1340⟩,⟨Z2105,Z5814,Z2105,Z2105⟩,⟨(R u121 Z2955 121),Z6686,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3373,Z6978,(R (R u65 Z34 65) u67 67)⟩,⟨Z883,Z4805,Z883,Z883⟩,⟨(R Z1578 u63 63),(R (R Z5493 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2344 u110 110),Z6030,(R Z2344 u110 110),(R Z2344 u110 110)⟩⟩,⟨⟨(R u7 Z311 7),Z3593,Z7262,(R u7 Z311 7)⟩,⟨Z1053,Z4894,Z1053,Z1053⟩,⟨(R u99 Z1794 99),Z5596,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u116 Z2589 116),Z6248,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u78 Z483 78),Z3829,(R Z7736 u28 28),(R u78 Z483 78)⟩,⟨Z1206,Z5292,Z1206,Z1206⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z5706 u63 63) u127 127),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2825,Z6500,Z2825,Z2825⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4444,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1381,(R (R Z5402 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2196,Z5833,Z2196,Z2196⟩,⟨(R u57 Z3022 57),Z6732,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3422,Z7048,(R u65 Z66 65)⟩,⟨Z907,(R (R Z4825 u63 63) u127 127),Z907,Z907⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5515,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2429,Z6070,Z2429,Z2429⟩⟩,⟨⟨Z334,Z3641,(R Z7357 u28 28),Z334⟩,⟨Z1082,(R Z5212 u106 106),Z1082,Z1082⟩,⟨Z1836,Z5623,Z1836,Z1836⟩,⟨(R u99 Z2656 99),Z6358,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨Z529,Z3866,Z7772,Z529⟩,⟨(R u84 Z1227 84),Z5318,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5769 u106 106),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2874,(R Z6548 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4620 u63 63) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u84 Z1429 84),(R (R Z5430 u63 63) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2242,(R (R Z5852 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u116 Z3105 116),Z6760,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3498,(R Z7132 u28 28),(R Z166 u20 20)⟩,⟨(R u84 Z950 84),Z4845,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1659,Z5553,Z1659,Z1659⟩,⟨(R u80 Z2487 80),(R Z6130 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩⟩,⟨⟨(R u71 Z370 71),Z3716,Z7538,(R u71 Z370 71)⟩,⟨Z1128,(R (R Z5234 u63 63) u127 127),Z1128,Z1128⟩,⟨Z1859,Z5639,Z1859,Z1859⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6404,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4215 u106 106),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u121 Z1277 121),Z5343,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2061,(R (R (R Z5785 u63 63) u106 106) u127 127),Z2061,Z2061⟩,⟨(R u116 Z2921 116),Z6600,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z4709,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5451,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2258,(R (R Z5872 u63 63) u127 127),Z2258,Z2258⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6825,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3333,Z6890,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z4782,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u126 Z1544 126),Z5481,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2295,Z5996,Z2295,Z2295⟩⟩,⟨⟨(R u78 Z287 78),Z3550,Z7233,(R u78 Z287 78)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4877,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1732,(R (R Z5576 u63 63) u127 127),Z1732,Z1732⟩,⟨(R u121 Z2544 121),Z6212,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z456,Z3801,Z7656,Z456⟩,⟨(R u71 Z1174 71),Z5278,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1914,Z5683,Z1914,Z1914⟩,⟨Z2770,(R Z6456 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R Z621 u14 14),Z4359,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1361,Z5384,Z1361,Z1361⟩,⟨(R u121 Z2126 121),Z5819,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2959 121),Z6698,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3380,(R Z6996 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z891 84),Z4810,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1584,(R (R Z5498 u63 63) u127 127),Z1584,Z1584⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6040,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩⟩,⟨⟨(R u7 Z317 7),Z3610,(R Z7322 u28 28),(R u7 Z317 7)⟩,⟨Z1060,(R (R Z4900 u63 63) u127 127),Z1060,Z1060⟩,⟨(R u99 Z1803 99),(R Z5610 u106 106),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2613,(R Z6256 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z499,Z3835,(R Z7742 u28 28),Z499⟩,⟨Z1212,(R (R Z5297 u63 63) u127 127),Z1212,Z1212⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5755 u106 106),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2838,Z6514,Z2838,Z2838⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z4475 u106 106),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1389,(R (R Z5411 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u99 Z2217 99),(R (R Z5837 u63 63) u127 127),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u121 Z3046 121),Z6742,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3428,Z7057,(R u65 Z70 65)⟩,⟨Z915,Z4830,Z915,Z915⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5520 u63 63) u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2438,Z6086,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z340 7),Z3665,Z7376,(R u7 Z340 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5216,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z5627,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u116 Z2695 116),Z6366,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z541 u67 67),Z3983,Z7793,(R Z541 u67 67)⟩,⟨(R u57 Z1239 57),Z5323,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2878,(R Z6556 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z745 71),Z4636,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u84 Z1434 84),Z5436,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2246,(R (R Z5856 u63 63) u127 127),Z2246,Z2246⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6767,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3505,Z7175,(R Z189 u67 67)⟩,⟨(R u84 Z998 84),(R Z4860 u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u1 Z1678 1),(R (R Z5558 u63 63) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u80 Z2498 80),Z6150,(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨(R u1 Z396 1),Z3752,(R Z7578 u28 28),(R u1 Z396 1)⟩,⟨(R u7 Z1137 7),(R (R Z5246 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u116 Z1863 116),(R (R Z5646 u63 63) u127 127),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2719,(R Z6412 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u80 Z577 80),Z4240,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1296,(R (R Z5351 u63 63) u127 127),Z1296,Z1296⟩,⟨(R u102 Z2070 102),Z5792,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u57 Z2939 57),Z6618,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R (R Z4720 u63 63) u127 127),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1481,(R Z5465 u106 106),Z1481,Z1481⟩,⟨Z2262,Z5960,Z2262,Z2262⟩,⟨(R u126 Z3304 126),(R Z6842 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,Z6895,(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z4789 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1554,Z5485,Z1554,Z1554⟩,⟨(R u46 Z2302 46),Z6010,(R u46 Z2302 46),(R u46 Z2302 46)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3568,Z7240,(R u102 (R u78 Z291 78) 102)⟩,⟨Z1023,(R (R Z4882 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u102 Z1739 102),(R (R Z5583 u63 63) u127 127),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2551 121),Z6220,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z464,Z3821,(R Z7693 u28 28),Z464⟩,⟨Z1191,Z5283,Z1191,Z1191⟩,⟨(R u102 Z1954 102),Z5689,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6476,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4384 u106 106),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1369,Z5393,Z1369,Z1369⟩,⟨(R u46 Z2141 46),Z5824,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2963 121),Z6713,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3386,Z7012,(R u1 Z42 1)⟩,⟨Z897,(R Z4816 u106 106),Z897,Z897⟩,⟨Z1600,(R (R Z5505 u63 63) u127 127),Z1600,Z1600⟩,⟨Z2402,Z6052,Z2402,Z2402⟩⟩,⟨⟨(R u71 Z322 71),Z3616,Z7332,(R u71 Z322 71)⟩,⟨Z1070,Z5193,Z1070,Z1070⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5614 u106 106),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R (R Z2637 u35 35) u52 52),Z6276,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩⟩,⟨⟨Z514,Z3854,(R Z7747 u28 28),Z514⟩,⟨(R u84 Z1219 84),(R (R Z5302 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1987 7),(R Z5759 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2851 u63 63),Z6522,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z705,(R Z4564 u106 106),Z705,Z705⟩,⟨Z1393,(R (R Z5417 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u99 Z2224 99),(R (R Z5842 u63 63) u127 127),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u121 Z3059 121),Z6750,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3445,Z7067,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u20 20),Z4834,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u80 Z1640 80),(R Z5543 u106 106),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2450 u127 127),Z6104,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3689,Z7500,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1107,(R (R Z5221 u63 63) u127 127),Z1107,Z1107⟩,⟨(R u99 Z1851 99),(R (R Z5631 u63 63) u127 127),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u116 Z2700 116),Z6380,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z546,Z4027,Z546,Z546⟩,⟨(R u57 Z1253 57),(R Z5330 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2047,(R Z5777 u106 106),Z2047,Z2047⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6568 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4648 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u84 Z1438 84),Z5440,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2250,Z5860,Z2250,Z2250⟩,⟨(R u126 Z3197 126),Z6773,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3521,Z7182,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),(R Z4864 u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u65 Z1694 65),Z5563,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z6168,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z418 65),Z3756,(R Z7592 u28 28),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),Z5254,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1888,(R Z5663 u106 106),Z1888,Z1888⟩,⟨(R (R Z2741 u54 54) u61 61),Z6428,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z582,(R (R Z4252 u63 63) u127 127),Z582,Z582⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5361,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2074,Z5800,Z2074,Z2074⟩,⟨(R u57 Z2947 57),Z6656,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z811,(R (R Z4732 u63 63) u127 127),Z811,Z811⟩,⟨Z1490,(R Z5469 u106 106),Z1490,Z1490⟩,⟨Z2274,Z5968,Z2274,Z2274⟩,⟨Z3317,(R Z6847 u28 28),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3322,Z6873,(R u1 Z7 1)⟩,⟨(R u1 Z825 1),(R Z4774 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u126 Z1530 126),Z5474,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2287,Z5982,Z2287,Z2287⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3530,Z7211,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1007 84),Z4869,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u65 Z1703 65),Z5569,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),Z6188,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u65 Z428 65),Z3778,Z7604,(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),(R Z5271 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z1898 102),(R Z5670 u106 106),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2755,Z6438,Z2755,Z2755⟩⟩,⟨⟨(R u80 Z589 80),(R (R Z4312 u63 63) u127 127),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1337,(R Z5376 u106 106),Z1337,Z1337⟩,⟨(R u57 Z2095 57),Z5807,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2952 121),Z6674,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3357,Z6955,(R u65 Z31 65)⟩,⟨Z873,(R (R Z4798 u63 63) u127 127),Z873,Z873⟩,⟨Z1564,Z5490,Z1564,Z1564⟩,⟨Z2336,Z6020,Z2336,Z2336⟩⟩,⟨⟨(R u7 Z305 7),Z3579,(R Z7252 u28 28),(R u7 Z305 7)⟩,⟨Z1049,Z4890,Z1049,Z1049⟩,⟨(R Z1762 u106 106),Z5590,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6240,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u78 Z477 78),Z3826,Z7727,(R u78 Z477 78)⟩,⟨(R Z1203 u20 20),Z5289,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u102 Z1963 102),(R (R Z5697 u63 63) u127 127),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6494 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z644,Z4416,Z644,Z644⟩,⟨Z1376,Z5398,Z1376,Z1376⟩,⟨(R u46 Z2154 46),Z5830,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3018,Z6726,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3415,Z7042,(R u65 Z63 65)⟩,⟨(R u84 Z904 84),Z4821,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1605 u127 127),(R Z5511 u106 106),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2426 u63 63),(R Z6064 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u71 Z331 71),Z3632,Z7349,(R u71 Z331 71)⟩,⟨Z1076,(R (R Z5207 u63 63) u127 127),Z1076,Z1076⟩,⟨Z1829,Z5620,Z1829,Z1829⟩,⟨(R u116 (R u99 Z2649 99) 116),Z6352,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩⟩,⟨⟨Z522,Z3862,(R Z7762 u28 28),Z522⟩,⟨Z1224,(R (R Z5311 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5766 u106 106),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2864,(R Z6536 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z723 7),(R Z4584 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1425 84),Z5425,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2234,(R (R Z5849 u63 63) u127 127),Z2234,Z2234⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6756,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨Z163,Z3489,Z7123,Z163⟩,⟨(R u84 Z944 84),Z4840,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u80 Z1651 80),(R Z5548 u106 106),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2459,Z6124,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z367 71),Z3708,(R Z7527 u28 28),(R u71 Z367 71)⟩,⟨Z1125,Z5231,Z1125,Z1125⟩,⟨(R u116 Z1856 116),Z5636,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6398,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4191,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u121 Z1271 121),Z5337,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u102 Z2057 102),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z2914,Z6588,Z2914,Z2914⟩⟩,⟨⟨(R u80 Z791 80),(R (R Z4692 u63 63) u127 127),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1461,Z5448,Z1461,Z1461⟩,⟨Z2255,(R (R Z5868 u63 63) u127 127),Z2255,Z2255⟩,⟨(R u126 Z3204 126),Z6805,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3326,Z6887,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),Z4779,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u126 Z1539 126),Z5478,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2292 u106 106),(R Z5990 u28 28),(R Z2292 u106 106),(R Z2292 u106 106)⟩⟩,⟨⟨(R Z270 u38 38),Z3546,Z7223,(R Z270 u38 38)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4873,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1715,Z5573,Z1715,Z1715⟩,⟨(R u121 Z2538 121),(R Z6196 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z440,Z3784,(R Z7643 u28 28),Z440⟩,⟨(R u71 Z1169 71),(R Z5275 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z1903 102),Z5678,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2766,Z6450,Z2766,Z2766⟩⟩,⟨⟨Z599,(R Z4332 u106 106),Z599,Z599⟩,⟨Z1341,(R Z5380 u106 106),Z1341,Z1341⟩,⟨(R u121 Z2121 121),(R (R Z5815 u63 63) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2956 121),Z6688,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨Z35,Z3375,Z6988,Z35⟩,⟨Z884,Z4806,Z884,Z884⟩,⟨Z1580,Z5494,Z1580,Z1580⟩,⟨(R Z2345 u110 110),Z6032,(R Z2345 u110 110),(R Z2345 u110 110)⟩⟩,⟨⟨(R u7 Z314 7),Z3594,Z7279,(R u7 Z314 7)⟩,⟨Z1054,Z4895,Z1054,Z1054⟩,⟨(R u99 Z1796 99),(R (R Z5597 u63 63) u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u116 Z2590 116),Z6250,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R Z490 u106 106),Z3830,(R Z7737 u28 28),(R Z490 u106 106)⟩,⟨(R Z1207 u20 20),Z5294,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R u102 Z1972 102) u110 110),(R (R Z5707 u63 63) u127 127),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2826,Z6502,Z2826,Z2826⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z4456,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1384,Z5403,Z1384,Z1384⟩,⟨(R Z2210 u35 35),(R (R Z5834 u63 63) u127 127),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u57 Z3032 57),Z6736,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3424,Z7052,(R u65 Z67 65)⟩,⟨Z908,Z4826,Z908,Z908⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5516,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2431,Z6080,Z2431,Z2431⟩⟩,⟨⟨(R u7 Z335 7),Z3656,(R Z7358 u28 28),(R u7 Z335 7)⟩,⟨Z1088,Z5213,Z1088,Z1088⟩,⟨(R (R Z1839 u35 35) u52 52),(R (R Z5624 u63 63) u127 127),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u99 Z2658 99),Z6360,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z535,Z3868,Z7783,Z535⟩,⟨Z1228,Z5319,Z1228,Z1228⟩,⟨(R u71 Z2018 71),(R Z5770 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2875 u127 127),(R Z6550 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4624,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1430,Z5431,Z1430,Z1430⟩,⟨Z2243,Z5853,Z2243,Z2243⟩,⟨(R u116 Z3114 116),Z6763,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3500,(R Z7133 u28 28),(R u84 Z181 84)⟩,⟨(R u84 Z952 84),Z4847,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u1 Z1666 1),Z5554,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2488,(R Z6132 u28 28),Z2488,Z2488⟩⟩,⟨⟨Z387,Z3725,Z7542,Z387⟩,⟨Z1129,(R Z5237 u106 106),Z1129,Z1129⟩,⟨(R u116 Z1860 116),Z5640,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6406,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u80 Z573 80),Z4223,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u121 Z1279 121),Z5344,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u102 Z2067 102),(R Z5786 u106 106),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u116 Z2923 116),Z6608,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z4712,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5452,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2259,Z5954,Z2259,Z2259⟩,⟨(R u126 Z3301 126),Z6831,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3335,(R Z6891 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R Z4783 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5482,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u46 Z2297 46),Z5998,(R u46 Z2297 46),(R u46 Z2297 46)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3563,Z7234,(R u102 (R u78 Z288 78) 102)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4878,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1734 u38 38),(R (R Z5580 u63 63) u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2547 121),Z6214,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z460,Z3803,Z7682,Z460⟩,⟨(R u71 Z1175 71),Z5279,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1923,Z5685,Z1923,Z1923⟩,⟨Z2771,Z6460,Z2771,Z2771⟩⟩,⟨⟨(R Z623 u14 14),Z4364,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1363 u28 28),Z5387,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2128 121),Z5820,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2960 121),Z6700,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3382,(R Z6997 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z892 84),Z4811,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1585,Z5500,Z1585,Z1585⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6046,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩⟩,⟨⟨(R u71 Z318 71),Z3613,Z7324,(R u71 Z318 71)⟩,⟨Z1062,Z4901,Z1062,Z1062⟩,⟨(R u99 Z1805 99),(R Z5611 u106 106),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2631,Z6260,Z2631,Z2631⟩⟩,⟨⟨Z500,Z3837,(R Z7743 u28 28),Z500⟩,⟨(R u84 Z1213 84),Z5299,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1977,(R Z5756 u106 106),Z1977,Z1977⟩,⟨Z2848,Z6516,Z2848,Z2848⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R (R Z4511 u63 63) u127 127),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1390,(R (R Z5414 u63 63) u127 127),Z1390,Z1390⟩,⟨(R u99 Z2220 99),Z5839,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u121 Z3047 121),Z6743,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3437,Z7060,(R u65 Z71 65)⟩,⟨Z917,Z4831,Z917,Z917⟩,⟨(R u80 Z1635 80),(R Z5522 u106 106),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2440,Z6092,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z341 7),Z3666,Z7384,(R u7 Z341 7)⟩,⟨Z1103,Z5217,Z1103,Z1103⟩,⟨(R u99 Z1848 99),Z5628,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6368,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R Z543 u67 67),Z3995,Z7837,(R Z543 u67 67)⟩,⟨(R u57 Z1242 57),Z5324,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2023 71),(R Z5774 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2888,(R Z6558 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z746 71),Z4644,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u84 Z1435 84),Z5437,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2247,Z5857,Z2247,Z2247⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6768,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩⟩,⟨⟨⟨Z194,Z3506,Z7176,Z194⟩,⟨(R u84 Z999 84),(R Z4861 u106 106),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1680 u35 35),Z5559,(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R u80 Z2499 80),Z6152,(R u80 Z2499 80),(R u80 Z2499 80)⟩⟩,⟨⟨(R u1 Z398 1),Z3753,(R Z7588 u28 28),(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),(R Z5248 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u116 Z1864 116),(R (R Z5649 u63 63) u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2732,Z6416,Z2732,Z2732⟩⟩,⟨⟨(R u80 Z578 80),Z4244,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5353 u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u102 Z2071 102),Z5794,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z2941 57),Z6620,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u80 Z803 80),(R (R Z4725 u63 63) u127 127),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1484,(R Z5466 u106 106),Z1484,Z1484⟩,⟨Z2264,Z5962,Z2264,Z2264⟩,⟨(R u126 Z3305 126),(R Z6843 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,Z6896,(R u65 Z23 65)⟩,⟨Z859,Z4790,Z859,Z859⟩,⟨Z1555,Z5486,Z1555,Z1555⟩,⟨(R u46 Z2304 46),Z6012,(R u46 Z2304 46),(R u46 Z2304 46)⟩⟩,⟨⟨(R u102 Z292 102),Z3569,Z7243,(R u102 Z292 102)⟩,⟨Z1025,Z4883,Z1025,Z1025⟩,⟨(R u102 Z1744 102),(R (R Z5585 u63 63) u127 127),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2556,Z6224,Z2556,Z2556⟩⟩,⟨⟨(R Z465 u14 14),Z3822,(R Z7696 u28 28),(R Z465 u14 14)⟩,⟨Z1196,(R (R Z5284 u63 63) u127 127),Z1196,Z1196⟩,⟨(R u102 Z1956 102),Z5690,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u126 Z2807 126),Z6478,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u78 Z631 78),Z4391,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1370,Z5394,Z1370,Z1370⟩,⟨(R u46 Z2143 46),Z5825,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2964 121),Z6714,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3388,Z7031,(R u1 Z43 1)⟩,⟨Z899,Z4817,Z899,Z899⟩,⟨(R Z1601 u127 127),Z5506,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2403,Z6056,Z2403,Z2403⟩⟩,⟨⟨(R u71 Z324 71),Z3617,Z7335,(R u71 Z324 71)⟩,⟨Z1072,Z5196,Z1072,Z1072⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5615 u106 106),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6280,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩⟩,⟨⟨Z515,Z3858,(R Z7754 u28 28),Z515⟩,⟨(R u84 Z1220 84),(R (R Z5306 u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1992 7),(R (R (R Z5760 u63 63) u106 106) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2854,Z6524,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z716 7),(R Z4567 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1421,(R Z5421 u106 106),Z1421,Z1421⟩,⟨(R u99 Z2226 99),Z5843,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u121 Z3060 121),Z6751,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3446,Z7091,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),Z4835,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u80 Z1642 80),(R Z5544 u106 106),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2451 u127 127),Z6108,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z3691,Z7508,(R u71 Z363 71)⟩,⟨Z1108,(R Z5225 u106 106),Z1108,Z1108⟩,⟨(R u116 (R u99 Z1852 99) 116),Z5632,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6382,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z548,Z4028,Z548,Z548⟩,⟨(R u57 Z1254 57),Z5331,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2052 u38 38),(R (R (R Z5778 u63 63) u106 106) u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u116 Z2909 116),Z6572,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z4664,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1439,(R (R Z5442 u63 63) u127 127),Z1439,Z1439⟩,⟨Z2251,(R (R Z5861 u63 63) u127 127),Z2251,Z2251⟩,⟨(R u126 Z3199 126),Z6774,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3522,Z7184,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4865 u106 106),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u65 Z1695 65),Z5564,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z6172,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u65 Z421 65),Z3757,(R Z7593 u28 28),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),(R (R Z5257 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1893 u38 38),(R Z5665 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6430,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4275 u106 106),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1317,(R (R Z5362 u63 63) u127 127),Z1317,Z1317⟩,⟨Z2081,(R (R Z5801 u63 63) u127 127),Z2081,Z2081⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6658,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z814 1),Z4768,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1495,(R Z5470 u106 106),Z1495,Z1495⟩,⟨Z2275,Z5974,Z2275,Z2275⟩,⟨Z3318,Z6852,Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40531 ok40531)
