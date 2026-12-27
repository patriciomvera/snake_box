import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s36902 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 8264979114614571089974) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 7453178241490100633620) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 7969903271426765963326) (lf 6913040483) (lf 6913040483))) (node (node (lf 11342585993) (lf 3424627) (lf 11342585993) (lf 11342585993)) (node (lf 3288670245) (lf 119860995244116) (lf 3288670245) (lf 3288670245)) (node (lf 12101460469257547055112) (lf 7969786155846221561878) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 131407411962059)) (node (node (lf 14026940553) (lf 1008923970718318603) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 6051252706886319079432) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192777) (lf 8781442900588476366880) (lf 62128917192777) (lf 62128917192777)) (lf 811091)) (node (node (lf 118757323341960) (lf 1008898681950765096) (lf 118757323341960) (lf 118757323341960)) (node (lf 105015642841239) (lf 7674521151578461880332) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804250415255) (lf 8781505954281794551846) (lf 135804250415255) (lf 135804250415255)) (lf 3195157))) (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (node (lf 95119098552483) (lf 131953610063926) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042021443) (lf 8781415872393642328084) (lf 55531042021443) (lf 55531042021443)) (node (lf 6778806341) (lf 7674755370644922777670) (lf 6778806341) (lf 6778806341))) (node (node (lf 112709673787525) (lf 9060286475) (lf 112709673787525) (lf 112709673787525)) (node (lf 32438747504683) (lf 126458199326806) (lf 32438747504683) (lf 32438747504683)) (node (lf 8043708269824413548682) (lf 8781541974282720559126) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 827469)) (node (node (lf 14161207443) (lf 15704580202) (lf 14161207443) (lf 14161207443)) (node (lf 3288719405) (lf 7231916385199915925512) (lf 3288719405) (lf 3288719405)) (node (lf 1080978823360118928) (lf 891800693458386976) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 7986798647)) (node (node (lf 981886983818403978) (lf 9371765739143089799212) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 171527438237736) (lf 7453205258689818394636) (lf 171527438237736) (lf 171527438237736)) (node (lf 14564384981) (lf 7453340383171314171946) (lf 14564384981) (lf 14564384981)) (lf 3391773))) (node (node (node (lf 2483134469) (lf 3473755) (lf 2483134469) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 13690830920) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276495052932) (lf 891794096388620308) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13208400238163494748198)) (node (node (lf 385031) (lf 94567328710700) (lf 385031) (lf 385031)) (node (lf 8633859947400709554314) (lf 126458870415456) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 7453232287984164061210) (lf 112713566560397) (lf 112713566560397)) (lf 132507192090855)) (node (node (lf 117110136283283) (lf 98966515908636) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855234388183685070992) (lf 7969876220142187741192) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698569923) (lf 7969759141945038684196) (lf 14698569923) (lf 14698569923)) (lf 17114775790)) (node (node (lf 10537361557) (lf 117659287601196) (lf 10537361557) (lf 10537361557)) (node (lf 855786745484361882) (lf 7305703363693911605260) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690034767) (lf 7969849220534656024624) (lf 53332690034767) (lf 53332690034767)) (lf 3309863))) (node (node (node (lf 73735) (lf 3457381) (lf 73735) (lf 73735)) (node (lf 127005875314855) (lf 16107044936) (lf 127005875314855) (lf 127005875314855)) (node (lf 963883583311200390) (lf 7453205264187376533526) (lf 963883583311200390) (lf 963883583311200390)) (lf 131407143297191)) (node (node (lf 1140957193) (lf 1053944576715079738) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 5460866824533992112136) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 7969885237237047148570) (lf 7449731143) (lf 7449731143)) (lf 8855513644349823500462)) (node (node (lf 14429642899) (lf 139648446742556) (lf 14429642899) (lf 14429642899)) (node (lf 1482805) (lf 6124985642184786214924) (lf 1482805) (lf 1482805)) (node (lf 117112082825364) (lf 7969903257133114802212) (lf 117112082825364) (lf 117112082825364)) (lf 3227913)) (node (node (lf 1318945) (lf 100067638165556) (lf 1318945) (lf 1318945)) (node (lf 105015911309487) (lf 8781541968785162420236) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 8781560002974881234992) (lf 1843297) (lf 1843297)) (lf 3277113)))) (node (node (node (node (lf 155659) (lf 3342663) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 12214403126) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 7010483405318030360596) (lf 13624713411) (lf 13624713411)) (node (lf 6913024035) (lf 936853182406590526) (lf 6913024035) (lf 6913024035))) (node (node (lf 352267) (lf 3252619) (lf 352267) (lf 352267)) (node (lf 97318121824421) (lf 126458065109076) (lf 97318121824421) (lf 97318121824421)) (node (lf 58829979639883) (lf 7453340372176197894166) (lf 58829979639883) (lf 58829979639883)) (lf 130857656139978)) (node (node (lf 7674638256168252833928) (lf 14630838362) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 7453205256490795139080) (lf 11879702699) (lf 11879702699)) (node (lf 101553901283135817486237712) (lf 7674701306558673305632) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2023651)) (node (node (lf 32437673631771) (lf 116559507521576) (lf 32437673631771) (lf 32437673631771)) (node (lf 135802505322647) (lf 6272586616372495335436) (lf 135802505322647) (lf 135802505322647)) (node (lf 972895731106496662) (lf 7674755353052736733222) (lf 972895731106496662) (lf 972895731106496662)) (lf 3211543))) (node (node (node (lf 1335435) (lf 3473749) (lf 1335435) (lf 1335435)) (node (lf 125906229436579) (lf 116560715481146) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 7674638249566820237332) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789637) (lf 972886377472131142) (lf 15369789637) (lf 15369789637))) (node (node (lf 112711552835717) (lf 10469212167) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884478223274941366282) (lf 139652339056726) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 8781587010278994346006) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 62129856929895)) (node (node (lf 1220629) (lf 16107044875) (lf 1220629) (lf 1220629)) (node (lf 7583703085) (lf 7969786148149640167432) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 909815091967901728) (lf 1728595) (lf 1728595)) (lf 17114783927)) (node (node (lf 18143888236565) (lf 9371783753541599313964) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 8781370831999322030092) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 7453376411968333201450) (lf 1794139) (lf 1794139)) (lf 3178785))) (node (node (node (lf 4630814725) (lf 3211615) (lf 4630814725) (lf 4630814725)) (node (lf 56628540153895) (lf 1035945568885194824) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630151028807) (lf 8781559987581718446100) (lf 56630151028807) (lf 56630151028807)) (lf 15504007335)) (node (node (lf 81605370723245044590002182) (lf 1053936880133685292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 139653010145376) (lf 1417261) (lf 1417261)) (node (lf 114362968260748) (lf 7453250302382673575962) (lf 114362968260748) (lf 114362968260748)) (lf 140203907735783)) (node (node (lf 12147925125) (lf 8633995046589074866204) (lf 12147925125) (lf 12147925125)) (node (lf 1466419) (lf 7969885227341442498568) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 7969786163542802956324) (lf 46734814781461) (lf 46734814781461)) (lf 140204243271870)) (node (node (lf 10537312397) (lf 123156845821996) (lf 10537312397) (lf 10537312397)) (node (lf 1482925) (lf 8781442889593360089100) (lf 1482925) (lf 1482925)) (node (lf 53332690001951) (lf 7453367408067613327408) (lf 53332690001951) (lf 53332690001951)) (lf 3244331))) (node (node (node (lf 1122439) (lf 3457383) (lf 1122439) (lf 1122439)) (node (lf 6715398561535624495238) (lf 117661435084876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466157489704943750) (lf 7969732112650693017622) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15504023721)) (node (node (lf 2214731785) (lf 119856096297032) (lf 2214731785) (lf 2214731785)) (node (lf 11879686309) (lf 7969624018563054534664) (lf 11879686309) (lf 11879686309)) (node (lf 16040730831) (lf 6493992592248802672672) (lf 16040730831) (lf 16040730831)) (lf 1974385)) (node (node (lf 10805764245) (lf 8633850937998068514856) (lf 10805764245) (lf 10805764245)) (node (lf 1387137825643986964) (lf 7231790286609372577804) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775720983) (lf 972867685774458916) (lf 52232775720983) (lf 52232775720983)) (lf 3178765)) (node (node (lf 6509830173) (lf 112162266251316) (lf 6509830173) (lf 6509830173)) (node (lf 139650796044470) (lf 8781559983183671934988) (lf 139650796044470) (lf 139650796044470)) (node (lf 53332287299617) (lf 8781623053369664536624) (lf 53332287299617) (lf 53332287299617)) (lf 3473723)))) (node (node (node (node (lf 548883) (lf 3162443) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 8634058111277509328950) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 7674566191972782178324) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 1071961172301561918) (lf 15369789603) (lf 15369789603))) (node (node (lf 1400971) (lf 3416479) (lf 1400971) (lf 1400971)) (node (lf 11879653543) (lf 8412697199984778100822) (lf 11879653543) (lf 11879653543)) (node (lf 99740291233317385788735498) (lf 7305793441184017317910) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1071985919098699946)) (node (node (lf 1812127763) (lf 1053967666459263076) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 7453223270889304653832) (lf 11745452199) (lf 11745452199)) (node (lf 132505178595533) (lf 7453367399271520305184) (lf 132505178595533) (lf 132505178595533)) (lf 1859763)) (node (node (lf 85231410240267290920763402) (lf 125355600674856) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107989974220161174) (lf 7453178237092054122508) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1108003719927611542) (lf 972868785286086694) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326231))) (node (node (node (lf 1597603) (lf 3408215) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 125356808634426) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377182403) (lf 7674701299961603538964) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909249589412) (lf 8781587038866296668234) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 7527046286980976582794) (lf 774711504212951080) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129204361732267) (lf 125358956118106) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336231399437) (lf 7010483408616565243930) (lf 42336231399437) (lf 42336231399437)) (lf 69826572574767)) (node (node (lf 46732801187861) (lf 17046790270) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849709) (lf 7453340364479616499720) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107586627) (lf 8781587015776552484896) (lf 6107586627) (lf 6107586627)) (lf 1144050110474928310)) (node (node (lf 1279039888305635348) (lf 7822338316140471222316) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414164371814563866) (lf 7453232280287582666764) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558295504352788506) (lf 7969903260431649685546) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178789))) (node (node (node (lf 13221568645) (lf 3342687) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 14630469704) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687948871) (lf 7010456384819777716246) (lf 56630687948871) (lf 56630687948871)) (lf 16577781959)) (node (node (lf 1695889) (lf 981883684142137396) (lf 1695889) (lf 1695889)) (node (lf 24741897609229) (lf 131956697071716) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 7231979445490303877146) (lf 5436465227) (lf 5436465227)) (lf 131407411994831)) (node (node (lf 7822230220957683957892) (lf 117658213859356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550840499) (lf 909801897828368392) (lf 12550840499) (lf 12550840499)) (node (lf 1531270608053633044) (lf 7969849213937586257956) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227907)) (node (node (lf 4228128799) (lf 125355869110316) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 7969849200743446724620) (lf 1564735) (lf 1564735)) (node (lf 69825364451407) (lf 7453376415266868084784) (lf 69825364451407) (lf 69825364451407)) (lf 3211569))) (node (node (node (lf 1122313) (lf 3260783) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 8855464088253328293964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 7453250300183650320406) (lf 48933703852103) (lf 48933703852103)) (lf 131956832239784)) (node (node (lf 5436088337) (lf 1105992) (lf 5436088337) (lf 5436088337)) (node (lf 792728653582860428) (lf 5682272789415183171592) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1071971074416656582) (lf 6494019613846566944800) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1657386792661942320)) (node (node (lf 14563942551) (lf 819747495990444072) (lf 14563942551) (lf 14563942551)) (node (lf 99517749035156) (lf 7969660049559096819724) (lf 99517749035156) (lf 99517749035156)) (node (lf 52232641372183) (lf 7305703377987562766374) (lf 52232641372183) (lf 52232641372183)) (lf 3162383)) (node (node (lf 123705863938193) (lf 123157382692916) (lf 123705863938193) (lf 123705863938193)) (node (lf 516145) (lf 6493929535256949604372) (lf 516145) (lf 516145)) (node (lf 1585320401054597152) (lf 7969876249829001691198) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 125356540198966) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 7453232284685629177876) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442819) (lf 7674755369545411149892) (lf 15772442819) (lf 15772442819))) (node (node (lf 80999653353768227677749252) (lf 3441023) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11342749833) (lf 8855446079352376918102) (lf 11342749833) (lf 11342749833)) (node (lf 129206375243971) (lf 8781532967083465801750) (lf 129206375243971) (lf 129206375243971)) (lf 876589)) (node (node (lf 12013707411) (lf 15301959780) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 7305658325498614562824) (lf 16040452263) (lf 16040452263)) (node (lf 132505178579089) (lf 8781532972581023940640) (lf 132505178579089) (lf 132505178579089)) (lf 8523800679)) (node (node (lf 120409073885339) (lf 139649252048936) (lf 120409073885339) (lf 120409073885339)) (node (lf 450613) (lf 6493974566855176880140) (lf 450613) (lf 450613)) (node (lf 53332287348809) (lf 7453277332776530870314) (lf 53332287348809) (lf 53332287348809)) (lf 3277083))) (node (node (node (lf 1409359877) (lf 3342681) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 131953878499386) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182341) (lf 7453367392674450538516) (lf 125908377182341) (lf 125908377182341)) (node (lf 65427854647335) (lf 1071971067906211920) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 385041) (lf 1053934681110429736) (lf 385041) (lf 385041)) (node (lf 129204361715875) (lf 9372026973210245202010) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436448781) (lf 7969714100451206758426) (lf 5436448781) (lf 5436448781)) (lf 110620845065368920025317422)) (node (node (lf 10182981059645083369476) (lf 92369446043676) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 132503030833297) (lf 8781505937789120135176) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 7453232293481722200100) (lf 14295916691) (lf 14295916691)) (lf 1720444884563640382)) (node (node (lf 88521223397525) (lf 112161729380396) (lf 88521223397525) (lf 88521223397525)) (node (lf 12550824107) (lf 7674611223571009454092) (lf 12550824107) (lf 12550824107)) (node (lf 14698496154) (lf 8781623050071129653290) (lf 14698496154) (lf 14698496154)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3490145) (lf 11074183301) (lf 11074183301)) (node (lf 100616656707747) (lf 15435874376) (lf 100616656707747) (lf 100616656707747)) (node (lf 98531217821735768226848774) (lf 6493974572352735019030) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131407143526567)) (node (node (lf 1695879) (lf 12080734260) (lf 1695879) (lf 1695879)) (node (lf 3288703013) (lf 139653412798566) (lf 3288703013) (lf 3288703013)) (node (lf 5302214727) (lf 8781505947684724785178) (lf 5302214727) (lf 5302214727)) (lf 140203773452495)) (node (node (lf 10256777044238822162438) (lf 9371972895929856196636) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12282388643) (lf 5534689831825006821388) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 7969885242734605287460) (lf 119311307415701) (lf 119311307415701)) (lf 3350935)) (node (node (lf 6375596059) (lf 128654404042796) (lf 6375596059) (lf 6375596059)) (node (lf 8523341879) (lf 7969876222341210996748) (lf 8523341879) (lf 8523341879)) (node (lf 105784551419033653416149022) (lf 8781541988576371720240) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391797))) (node (node (node (lf 9740205152082650513412) (lf 3457393) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 22542605918217) (lf 128656551526476) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 7231916392896497319958) (lf 44535120437257) (lf 44535120437257)) (lf 1925227)) (node (node (lf 11879456909) (lf 13691347020) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 7969669054559328321544) (lf 4228259887) (lf 4228259887)) (node (lf 53331750395977) (lf 7305703374689027883040) (lf 53331750395977) (lf 53331750395977)) (lf 16174948529)) (node (node (lf 14563844233) (lf 8264979106917989695528) (lf 14563844233) (lf 14563844233)) (node (lf 3691307031) (lf 6493929530858903093260) (lf 3691307031) (lf 3691307031)) (node (lf 119311441748167) (lf 7305766428382346068006) (lf 119311441748167) (lf 119311441748167)) (lf 3293455)) (node (node (lf 2617548835) (lf 128654940913716) (lf 2617548835) (lf 2617548835)) (node (lf 175926021586976) (lf 6272586620770541846548) (lf 175926021586976) (lf 175926021586976)) (node (lf 15101198496) (lf 7969885257028256448574) (lf 15101198496) (lf 15101198496)) (lf 3457347))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 8412553067204515938358) (lf 12013838499) (lf 12013838499)) (node (lf 5570617411) (lf 7969687075554907602964) (lf 5570617411) (lf 5570617411)) (node (lf 7181475939) (lf 909831584642318398) (lf 7181475939) (lf 7181475939))) (node (node (lf 756683911430455428) (lf 3473779) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786647049) (lf 123159530176596) (lf 26940786647049) (lf 26940786647049)) (node (lf 12101460473106039078920) (lf 8781442895090918227990) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 131407411962027)) (node (node (lf 11879587985) (lf 14362402902) (lf 11879587985) (lf 11879587985)) (node (lf 4228243495) (lf 6493974564656153624584) (lf 4228243495) (lf 4228243495)) (node (lf 53331750363153) (lf 7231979448788838760480) (lf 53331750363153) (lf 53331750363153)) (lf 811059)) (node (node (lf 118757994446984) (lf 1026913080728682536) (lf 118757994446984) (lf 118757994446984)) (node (lf 100617327796375) (lf 7969669056758351577100) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 7453367402570055188518) (lf 118211661586583) (lf 118211661586583)) (lf 3227925))) (node (node (node (lf 1335431) (lf 3375445) (lf 1335431) (lf 1335431)) (node (lf 99517145063587) (lf 139650191573046) (lf 99517145063587) (lf 99517145063587)) (node (lf 46734412161093) (lf 7231916391796985692180) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778806309) (lf 7969930297422576746566) (lf 6778806309) (lf 6778806309))) (node (node (lf 112710479126669) (lf 756690508633669660) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827831877675) (lf 128657222615126) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634004080183119200394) (lf 7674755344256643710998) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 827437)) (node (node (lf 12013756563) (lf 15704612970) (lf 12013756563) (lf 12013756563)) (node (lf 7583703087) (lf 7305703361494888349704) (lf 7583703087) (lf 7583703087)) (node (lf 8855446076609906966672) (lf 8781541979780278698016) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 7986667575)) (node (node (lf 8043618171440365453450) (lf 8486340038001930223660) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1531963) (lf 7674566187574735667212) (lf 1531963) (lf 1531963)) (node (lf 15101272279) (lf 7969849217236121141290) (lf 15101272279) (lf 15101272279)) (lf 3440925))) (node (node (node (lf 4630618117) (lf 3490139) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 1053958868151468104) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276964839556) (lf 8781541973183208931348) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 13208400242012120989734)) (node (node (lf 385055) (lf 918828891312324652) (lf 385055) (lf 385055)) (node (lf 8633913991695816810634) (lf 128657893703776) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912724033677) (lf 6494019610548032061466) (lf 114912724033677) (lf 114912724033677)) (lf 140203907735787)) (node (node (lf 10537312389) (lf 100066027552796) (lf 10537312389) (lf 10537312389)) (node (lf 1080961229026328720) (lf 882780300064096264) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698569875) (lf 7305703376888051138596) (lf 14698569875) (lf 14698569875)) (lf 140204243271870)) (node (node (lf 10537361549) (lf 9371909854331165917228) (lf 10537361549) (lf 10537361549)) (node (lf 1532085) (lf 7453277316283856453644) (lf 1532085) (lf 1532085)) (node (lf 69825498701915) (lf 855780692532379696) (lf 69825498701915) (lf 69825498701915)) (lf 3326247))) (node (node (node (lf 188423) (lf 3359079) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 17046683720) (lf 100617059360931) (lf 100617059360931)) (node (lf 1035941177349128326) (lf 7674566193072293806102) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 135805189808295)) (node (node (lf 2214731789) (lf 12483354682) (lf 2214731789) (lf 2214731789)) (node (lf 11611234469) (lf 5682227753418909384712) (lf 11611234469) (lf 11611234469)) (node (lf 7449862223) (lf 7674755346455666966554) (lf 7449862223) (lf 7449862223)) (lf 9372026984762365821102)) (node (node (lf 14429905047) (lf 774711499716657192) (lf 14429905047) (lf 14429905047)) (node (lf 3557187621) (lf 6272559594774731063308) (lf 3557187621) (lf 3557187621)) (node (lf 118761551593620) (lf 909817290991157284) (lf 118761551593620) (lf 118761551593620)) (lf 3260681)) (node (node (lf 6509830175) (lf 8264979113515059462196) (lf 6509830175) (lf 6509830175)) (node (lf 140200551866551) (lf 7674755338759085572108) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690018385) (lf 7969930285327948841008) (lf 53332690018385) (lf 53332690018385)) (lf 3359035)))) (node (node (node (node (lf 286731) (lf 3408201) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 112162400469046) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 7231844334202947633172) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 8781587032269226901566) (lf 15504023779) (lf 15504023779))) (node (node (lf 614411) (lf 3449251) (lf 614411) (lf 614411)) (node (lf 92919941079177) (lf 128657088397396) (lf 92919941079177) (lf 92919941079177)) (node (lf 99739700883462732043010058) (lf 7674701301061115166742) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 130857656139946)) (node (node (lf 1204243) (lf 14630871130) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 7674566185375712411656) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298487312) (lf 7969849211738563002400) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2023635)) (node (node (lf 50031738724379) (lf 117659019165736) (lf 50031738724379) (lf 50031738724379)) (node (lf 135801968320663) (lf 7010456379322219577356) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108004270019068054) (lf 7969903258232626429990) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3227927))) (node (node (node (lf 1597579) (lf 3490133) (lf 1597579) (lf 1597579)) (node (lf 95119098552453) (lf 117660227125306) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681079912863791333380) (lf 8781442893991406600212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789605) (lf 8781623065464292442182) (lf 15369789605) (lf 15369789605))) (node (node (lf 6346382602072256233604) (lf 10470088732) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90068884532267570048622602) (lf 8412724223781565628506) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679437) (lf 972859989193064470) (lf 1679437) (lf 1679437)) (lf 69826572574827)) (node (node (lf 46732801122323) (lf 16107266160) (lf 46732801122323) (lf 46732801122323)) (node (lf 7583703081) (lf 792708307516522504) (lf 7583703081) (lf 7583703081)) (node (lf 5839167571) (lf 8781559994178788212768) (lf 5839167571) (lf 5839167571)) (lf 16577781975)) (node (node (lf 18143888236557) (lf 918828887084433452) (lf 18143888236557) (lf 18143888236557)) (node (lf 32439015923739) (lf 7305649320498383061004) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 7674737340853250474026) (lf 52232909840411) (lf 52232909840411)) (lf 3211553))) (node (node (node (lf 9463472261) (lf 3244383) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 14362001480) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 7969930269934786052116) (lf 56630687899719) (lf 56630687899719)) (lf 16577847527)) (node (node (lf 1187979) (lf 1080958477897957420) (lf 1187979) (lf 1187979)) (node (lf 26941055131685) (lf 126459138850916) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713499443340) (lf 7305703371390492999706) (lf 112713499443340) (lf 112713499443340)) (lf 140203907735759)) (node (node (lf 14295408773) (lf 112160655638556) (lf 14295408773) (lf 14295408773)) (node (lf 3959857203) (lf 891787499318853640) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 792723700679311396) (lf 48933972254741) (lf 48933972254741)) (lf 3162371)) (node (node (lf 720662262378037388) (lf 9371954890327439704108) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1482909) (lf 7231979437793722482700) (lf 1482909) (lf 1482909)) (node (lf 69825498701855) (lf 7674728336952530599984) (lf 69825498701855) (lf 69825498701855)) (lf 3260715))) (node (node (node (lf 1237127) (lf 3506535) (lf 1237127) (lf 1237127)) (node (lf 8486285992611741450374) (lf 119860458373196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453701) (lf 7453232285785140805654) (lf 44535120453701) (lf 44535120453701)) (lf 16175128745)) (node (node (lf 3288473609) (lf 123151745351691) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 5682263782215928414216) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 7453223284083444187168) (lf 13893198023) (lf 13893198023)) (lf 7584211025)) (node (node (lf 10134659209) (lf 94569274638376) (lf 10134659209) (lf 10134659209)) (node (lf 12148170917) (lf 7305577262904345001996) (lf 12148170917) (lf 12148170917)) (node (lf 48934106488855) (lf 8781623046772594769956) (lf 48934106488855) (lf 48934106488855)) (lf 3195149)) (node (node (lf 10625756950164884652048) (lf 116560312827956) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 139650796044462) (lf 7969930265536739541004) (lf 139650796044462) (lf 139650796044462)) (node (lf 1585320401457315920) (lf 7305793463174249873470) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506491)))) (node (node (node (node (lf 548899) (lf 3195211) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 119858981978166) (lf 1351717) (lf 1351717)) (node (lf 15235342531) (lf 7969714097152671875092) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 7674737355146901635140) (lf 15772475619) (lf 15772475619))) (node (node (lf 1663115) (lf 3359103) (lf 1663115) (lf 1663115)) (node (lf 11342766217) (lf 8855419057754612645974) (lf 11342766217) (lf 11342766217)) (node (lf 120410416455883) (lf 7453367393773962166294) (lf 120410416455883) (lf 120410416455883)) (lf 925803)) (node (node (lf 82814444134824463330082835) (lf 1080989264223535204) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226795) (lf 7969732104954111623176) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353743) (lf 7674728328156437577760) (lf 132506252353743) (lf 132506252353743)) (lf 1728691)) (node (node (lf 85232590831888008332066826) (lf 126455112319016) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1107986125593821334) (lf 7969687071156861091852) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777753) (lf 7010555475006696325162) (lf 1777753) (lf 1777753)) (lf 3162395))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905424130181) (lf 9371972912422530613306) (lf 125905424130181) (lf 125905424130181)) (node (lf 125908377247941) (lf 7969849205141493235732) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 972888576495386698) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980775231620) (lf 837761898996252712) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 102815948431523) (lf 126458467762266) (lf 102815948431523) (lf 102815948431523)) (node (lf 5167996941) (lf 7231844337501482516506) (lf 5167996941) (lf 5167996941)) (lf 69826438324327)) (node (node (lf 46732801122309) (lf 6715371533333206204444) (lf 46732801122309) (lf 46732801122309)) (node (lf 132503030849705) (lf 7674701293364533772296) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430150867) (lf 972865486751203360) (lf 14430150867) (lf 14430150867)) (lf 2089087)) (node (node (lf 1279039888305635340) (lf 8412634126500250615852) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414162721943142426) (lf 6494019602851450667020) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 120410684874907) (lf 909820589526040618) (lf 120410684874907) (lf 120410684874907)) (lf 3195173))) (node (node (node (lf 10000375941) (lf 3375457) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 15033172040) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98530627489893313900199942) (lf 7453178242589612261398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16577781927)) (node (node (lf 1433739) (lf 12080021511) (lf 1433739) (lf 1433739)) (node (lf 3020251173) (lf 139653278580836) (lf 3020251173) (lf 3020251173)) (node (lf 5436465223) (lf 7453340374375221149722) (lf 5436465223) (lf 5436465223)) (lf 131407411994799)) (node (node (lf 1237015) (lf 119857237147676) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 8781559980984648679432) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522401300) (lf 8781505953182282924068) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3252619)) (node (node (lf 6375612447) (lf 9371972904725949218860) (lf 6375612447) (lf 6375612447)) (node (lf 4228341815) (lf 8781505939988143390732) (lf 4228341815) (lf 4228341815)) (node (lf 69825364451359) (lf 7674737344151785357360) (lf 69825364451359) (lf 69825364451359)) (lf 3244337))) (node (node (node (lf 9740061023700435124228) (lf 3285391) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1384489) (lf 125358016593996) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 7969759134248457289750) (lf 44535120453641) (lf 44535120453641)) (lf 15436906664)) (node (node (lf 5436219409) (lf 1138760) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 5903633718300100444168) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 7453250305681208459296) (lf 1712209) (lf 1712209)) (lf 16175194321)) (node (node (lf 14563860617) (lf 8633895973994342301736) (lf 14563860617) (lf 14563860617)) (node (lf 1499191) (lf 666609716973174796) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 7453277330577507614758) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211535)) (node (node (lf 15100813457) (lf 125356405981236) (lf 15100813457) (lf 15100813457)) (node (lf 516129) (lf 7453160227091591118868) (lf 516129) (lf 516129)) (node (lf 123709622460577) (lf 8781532989073698357310) (lf 123709622460577) (lf 123709622460577)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 9371972910223507357750) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 6494019607249497178132) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 7969903274725300846660) (lf 15772442787) (lf 15772442787))) (node (node (lf 81000833945388945089052676) (lf 3473791) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879653513) (lf 123159664394326) (lf 11879653513) (lf 11879653513)) (node (lf 129207314784459) (lf 7453376400973216923670) (lf 129207314784459) (lf 129207314784459)) (lf 925797)) (node (node (lf 14161191059) (lf 15436144742) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 7453232278088559411208) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353681) (lf 7453376406470775062560) (lf 132506252353681) (lf 132506252353681)) (lf 8523800663)) (node (node (lf 120409073868947) (lf 98967589650476) (lf 120409073868947) (lf 120409073868947)) (node (lf 3691421737) (lf 7010483400919983849484) (lf 3691421737) (lf 3691421737)) (node (lf 53332287332425) (lf 7674638261661448142890) (lf 53332287332425) (lf 53332287332425)) (lf 3293467))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 139650460008506) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276964839618) (lf 7453376399873705295892) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13208400242012121219142) (lf 1071975465952723032) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 647185) (lf 11275395112) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 139652607492186) (lf 129205167055019) (lf 129205167055019)) (node (lf 5167947789) (lf 7010501423015074758682) (lf 5167947789) (lf 5167947789)) (lf 110621361578709332567638062)) (node (node (lf 10537312403) (lf 7527046286976412385308) (lf 10537312403) (lf 10537312403)) (node (lf 132503030800529) (lf 7305793433487435923464) (lf 132503030800529) (lf 132503030800529)) (node (lf 14698602707) (lf 7969741127546529169444) (lf 14698602707) (lf 14698602707)) (lf 1720444884563509310)) (node (node (lf 88521223397517) (lf 8634031084182186917932) (lf 88521223397517) (lf 88521223397517)) (node (lf 12550758555) (lf 7969759128750899150860) (lf 12550758555) (lf 12550758555)) (node (lf 120410617757850) (lf 7231979457584931782704) (lf 120410617757850) (lf 120410617757850)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3514795) (lf 13221666949) (lf 13221666949)) (node (lf 127004935774371) (lf 1144040757645852744) (lf 127004935774371) (lf 127004935774371)) (node (lf 98531217821735768159698950) (lf 7010483406417541988374) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 127008828350631)) (node (node (lf 1695919) (lf 12214919222) (lf 1695919) (lf 1695919)) (node (lf 3020201997) (lf 131957099724906) (lf 3020201997) (lf 3020201997)) (node (lf 6375989323) (lf 7453367395972985421850) (lf 6375989323) (lf 6375989323)) (lf 140203773452463)) (node (node (lf 10256777044239291965446) (lf 126454307012636) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282388627) (lf 5682263784414951669772) (lf 12282388627) (lf 12282388627)) (node (lf 118761551708356) (lf 891802892481642532) (lf 118761551708356) (lf 118761551708356)) (lf 3482023)) (node (node (lf 4228112407) (lf 131952938975276) (lf 4228112407) (lf 4228112407)) (node (lf 8523341871) (lf 7453376395475658784780) (lf 8523341871) (lf 8523341871)) (node (lf 105785658228184424664121374) (lf 7674755358550294872112) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3424565))) (node (node (node (lf 9740205152083120300038) (lf 3482023) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3288670247) (lf 131955086458956) (lf 3288670247) (lf 3288670247)) (node (lf 48933166948361) (lf 7305703369191469744150) (lf 48933166948361) (lf 48933166948361)) (lf 7181262891)) (node (node (lf 14026940557) (lf 981901276328181844) (lf 14026940557) (lf 14026940557)) (node (lf 7449485359) (lf 675614717204676616) (lf 7449485359) (lf 7449485359)) (node (lf 62127843418185) (lf 7453277327278972731424) (lf 62127843418185) (lf 62127843418185)) (lf 132507124760752)) (node (node (lf 14563942537) (lf 102265856147496) (lf 14563942537) (lf 14563942537)) (node (lf 7986405415) (lf 7231799293808627335180) (lf 7986405415) (lf 7986405415)) (node (lf 119311441748119) (lf 7453340380972290916390) (lf 119311441748119) (lf 119311441748119)) (lf 3326223)) (node (node (lf 2885984291) (lf 131953475846196) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 7010456383720266088468) (lf 1597507) (lf 1597507)) (node (lf 123709555343520) (lf 891817186132803646) (lf 123709555343520) (lf 123709555343520)) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 8633913996089433210934) (lf 15235063971) (lf 15235063971)) (node (lf 97322144410151951708749891) (lf 6125039689778361270292) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7181492323) (lf 8781560010671462629438) (lf 7181492323) (lf 7181492323))) (node (node (lf 106507) (lf 3506547) (lf 106507) (lf 106507)) (node (lf 2751766537) (lf 125358553464916) (lf 2751766537) (lf 2751766537)) (node (lf 1663051) (lf 7231979443291280621590) (lf 1663051) (lf 1663051)) (lf 131407411765419)) (node (node (lf 14027071633) (lf 14362435670) (lf 14027071633) (lf 14027071633)) (node (lf 7449468967) (lf 7231844327605877866504) (lf 7449468967) (lf 7449468967)) (node (lf 62127843385361) (lf 7305766425083811184672) (lf 62127843385361) (lf 62127843385361)) (lf 679987)) (node (node (lf 118757994430600) (lf 11274879016) (lf 118757994430600) (lf 118757994430600)) (node (lf 105015642742935) (lf 8781325796003048243212) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 7453376409769309945894) (lf 135804116066455) (lf 135804116066455)) (lf 3293461))) (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 125905424130211) (lf 12482838586) (lf 125905424130211) (lf 125905424130211)) (node (lf 55530505183301) (lf 7305703368091958116372) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778560549) (lf 936857580453101638) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552868493) (lf 85771235688476) (lf 112711552868493) (lf 112711552868493)) (node (lf 32438747488291) (lf 131955757547606) (lf 32438747488291) (lf 32438747488291)) (node (lf 8634058124478226456714) (lf 7969903249436533407766) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 630829)) (node (node (lf 14161240211) (lf 16107044871) (lf 14161240211) (lf 14161240211)) (node (lf 3288703017) (lf 7453277314084833198088) (lf 3288703017) (lf 3288703017)) (node (lf 1080987069898670224) (lf 7674755349754201849888) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 17114783975)) (node (node (lf 981886983751221386) (lf 8633913990591875072044) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 34638576115755) (lf 7969714092754625363980) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272277) (lf 8781505956480817807402) (lf 15101272277) (lf 15101272277)) (lf 3490077))) (node (node (node (lf 2483200005) (lf 3539291) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113757855876) (lf 14227767368) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1630279) (lf 7674755343157132083220) (lf 1630279) (lf 1630279)) (lf 16040911075)) (node (node (lf 647199) (lf 963864887586111532) (lf 647199) (lf 647199)) (node (lf 8633913990596238000266) (lf 131956428636256) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114362968260804) (lf 7010528444612839030810) (lf 114362968260804) (lf 114362968260804)) (lf 132507192090831)) (node (node (lf 12147990677) (lf 102265050841116) (lf 12147990677) (lf 12147990677)) (node (lf 1080961229026295952) (lf 7453376393276635529224) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8043744303020015894674) (lf 7453277329477995986980) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114775742)) (node (node (lf 88521223348365) (lf 119858310889516) (lf 88521223348365) (lf 88521223348365)) (node (lf 1532077) (lf 7674638245168773726220) (lf 1532077) (lf 1532077)) (node (lf 53332690001999) (lf 8781505959779352690736) (lf 53332690001999) (lf 53332690001999)) (lf 3162411))) (node (node (node (lf 319495) (lf 3408231) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 8634031101774372962380) (lf 127005875298467) (lf 127005875298467)) (node (lf 1035945575395639430) (lf 6493992586751244533782) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9076870067985174806694)) (node (node (lf 3288473613) (lf 12483387450) (lf 3288473613) (lf 3288473613)) (node (lf 95119232770189) (lf 5903588682303826657288) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 7969903251635556663322) (lf 14027448523) (lf 14027448523)) (lf 9372026984762097385646)) (node (node (lf 118209782145171) (lf 7822194198753371848744) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187605) (lf 6493920523659648335884) (lf 3557187605) (lf 3557187605)) (node (lf 1761367) (lf 7969930278730879074340) (lf 1761367) (lf 1761367)) (lf 3293449)) (node (node (lf 2214830097) (lf 102266661453876) (lf 2214830097) (lf 2214830097)) (node (lf 140200551833775) (lf 7969903243938975268876) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690018337) (lf 8781587024572645507120) (lf 53332690018337) (lf 53332690018337)) (lf 3391803)))) (node (node (node (node (lf 548875) (lf 3424585) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 116560447045686) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 7305631310497920057364) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 972881979425620030) (lf 15772459235) (lf 15772459235))) (node (node (lf 1155211) (lf 3187075) (lf 1155211) (lf 1155211)) (node (lf 11342766245) (lf 131955623329876) (lf 11342766245) (lf 11342766245)) (node (lf 99740291179273090748661770) (lf 7969849206241004863510) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 130857655943338)) (node (node (lf 1543675923) (lf 15033491552) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 6493992579054663139336) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298454544) (lf 855771896439357472) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2023603)) (node (node (lf 32437673615379) (lf 119858042454056) (lf 32437673615379) (lf 32437673615379)) (node (lf 855784546461073558) (lf 7231817308207136849932) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076770979996205891734) (lf 909818390502785062) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277079))) (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (node (lf 125905692598437) (lf 119859250413626) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747289283) (lf 7231979442191768993812) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 1071965570348073030) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7526974222789667537028) (lf 10469212171) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884532266470469812234) (lf 8855446081551400173658) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535388921925) (lf 6125039693076896153626) (lf 44535388921925) (lf 44535388921925)) (lf 69826572574823)) (node (node (lf 29139004465157) (lf 17046757502) (lf 29139004465157) (lf 29139004465157)) (node (lf 91882494582086001678942224) (lf 7231979435594699227144) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107603027) (lf 7969930276531855818784) (lf 6107603027) (lf 6107603027)) (lf 16577781943)) (node (node (lf 15944730714125) (lf 1053936877918814252) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629418) (lf 7453223273088327909388) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275530) (lf 8781541985277836836906) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244321))) (node (node (node (lf 10000343173) (lf 3277151) (lf 10000343173) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 1035947767908483144) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834057990211) (lf 972858889681436692) (lf 47834057990211) (lf 47834057990211)) (lf 16040911047)) (node (node (lf 1187975) (lf 11543830572) (lf 1187975) (lf 1187975)) (node (lf 26941055131661) (lf 8855491123045232099428) (lf 26941055131661) (lf 26941055131661)) (node (lf 114362968211596) (lf 7453277323980437848090) (lf 114362968211596) (lf 114362968211596)) (lf 140203907735727)) (node (node (lf 14295670933) (lf 116558702215196) (lf 14295670933) (lf 14295670933)) (node (lf 3959873587) (lf 7674755336560062316552) (lf 3959873587) (lf 3959873587)) (node (lf 1531272257522516036) (lf 7231979450987862016036) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3187075)) (node (node (lf 2214846491) (lf 8634103141776224976940) (lf 2214846491) (lf 2214846491)) (node (lf 1417373) (lf 7453340366678639755276) (lf 1417373) (lf 1417373)) (node (lf 52232909938767) (lf 7969876242132420296752) (lf 52232909938767) (lf 52232909938767)) (lf 3309867))) (node (node (node (lf 1368199) (lf 3162479) (lf 1368199) (lf 1368199)) (node (lf 8486322021408760414342) (lf 123158993305676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166964805) (lf 747680007824130070) (lf 48933166964805) (lf 48933166964805)) (lf 16175112361)) (node (node (lf 5435957257) (lf 128652189450312) (lf 5435957257) (lf 5435957257)) (node (lf 11879686285) (lf 5903624711100845686792) (lf 11879686285) (lf 11879686285)) (node (lf 16040714443) (lf 7010510433512864399392) (lf 16040714443) (lf 16040714443)) (lf 62129856716849)) (node (node (lf 14563860629) (lf 98967321215016) (lf 14563860629) (lf 14563860629)) (node (lf 12148170901) (lf 7453151215494289850380) (lf 12148170901) (lf 12148170901)) (node (lf 52232641470535) (lf 7453250308979743342630) (lf 52232641470535) (lf 52232641470535)) (lf 3244301)) (node (node (lf 10805813393) (lf 117659824472116) (lf 10805813393) (lf 10805813393)) (node (lf 139650796011694) (lf 936825694615896076) (lf 139650796011694) (lf 139650796011694)) (node (lf 1585320401457315872) (lf 7453367415764194721854) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3522875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 9371927874227233570870) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161633475) (lf 7453223277486374420500) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 7969885260326791331908) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 97318121808009) (lf 119861129461846) (lf 97318121808009) (lf 97318121808009)) (node (lf 129206509478091) (lf 7674728322658879438870) (lf 129206509478091) (lf 129206509478091)) (lf 876645)) (node (node (lf 10134659219) (lf 15301640199) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 738665111987978248) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353741) (lf 7969876233336327274528) (lf 132506252353741) (lf 132506252353741)) (lf 135255098540210)) (node (node (lf 85232590957989897477251082) (lf 128654135607336) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1107989974220062870) (lf 6125039685380314759180) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287348821) (lf 7231916403891613597738) (lf 53332287348821) (lf 53332287348821)) (lf 3195163))) (node (node (node (lf 1089541) (lf 3490135) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 126456320278586) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289221) (lf 8781505944386189901844) (lf 117111747289221) (lf 117111747289221)) (node (lf 56631493189671) (lf 8781623067663315697738) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 139275) (lf 1026913083346157608) (lf 139275) (lf 139275)) (node (lf 129204227498147) (lf 128657491050586) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436448837) (lf 7305631313796454940698) (lf 5436448837) (lf 5436448837)) (lf 69826438324303)) (node (node (lf 10182836931262867980292) (lf 8412471988117571960860) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 97318390276241) (lf 7969849198544423469064) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698586323) (lf 8781623044573571514400) (lf 14698586323) (lf 14698586323)) (lf 69826438225983)) (node (node (lf 1279038238836817932) (lf 8633995055385167888428) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325099) (lf 7305676342096147333132) (lf 12819325099) (lf 12819325099)) (node (lf 14698561738) (lf 8781559999676346351658) (lf 14698561738) (lf 14698561738)) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3408225) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 15301640264) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 7969687076654419230742) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15503777959)) (node (node (lf 1695883) (lf 12080701492) (lf 1695883) (lf 1695883)) (node (lf 3020251149) (lf 128658296356966) (lf 3020251149) (lf 3020251149)) (node (lf 6376005711) (lf 7969849208440028119066) (lf 6376005711) (lf 6376005711)) (lf 140203773485263)) (node (node (lf 10256632915856606773254) (lf 123155772080156) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170899) (lf 7969930263337716285448) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 7453367401470543560740) (lf 119311307530437) (lf 119311307530437)) (lf 3293443)) (node (node (lf 2080595991) (lf 126455380754476) (lf 2080595991) (lf 2080595991)) (node (lf 4228341807) (lf 7305793435686459179020) (lf 4228341807) (lf 4228341807)) (node (lf 69825364418639) (lf 7969885249331675054128) (lf 69825364418639) (lf 69825364418639)) (lf 3309873))) (node (node (node (lf 9740205138888510980100) (lf 3309935) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26940786663461) (lf 126457528238156) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964745) (lf 8781415873493153955862) (lf 48933166964745) (lf 48933166964745)) (lf 16108011688)) (node (node (lf 9731940489) (lf 1026932874555457612) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 7010438362724686807048) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412365) (lf 8781415878990712094752) (lf 53331750412365) (lf 53331750412365)) (lf 16175194289)) (node (node (lf 10805747849) (lf 100066832859176) (lf 10805747849) (lf 10805747849)) (node (lf 4228309031) (lf 8781316788803793485836) (lf 4228309031) (lf 4228309031)) (node (lf 103367511432038939215151126) (lf 7969786164642314584102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244303)) (node (node (lf 123156108116112) (lf 9371972909123995729972) (lf 123156108116112) (lf 123156108116112)) (node (lf 4228259873) (lf 7969669061156398088212) (lf 4228259873) (lf 4228259873)) (node (lf 15101264080) (lf 7453376422963449479230) (lf 15101264080) (lf 15101264080)) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 126456051843126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55530236715075) (lf 7305676346494193844244) (lf 55530236715075) (lf 55530236715075)) (node (lf 8634112179769926238370) (lf 7969930296323065118788) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792726454291169416) (lf 125358687682646) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129207314800843) (lf 7674737329858134196246) (lf 129207314800843) (lf 129207314800843)) (lf 925773)) (node (node (lf 10403111059) (lf 15436177510) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 7969741112153366380552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069898670284) (lf 7674737335355692335136) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 8523800631)) (node (node (lf 837755303000948874) (lf 6863008545114027376684) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 450601) (lf 7231844329804901122060) (lf 450601) (lf 450601)) (node (lf 12691792317210438565960) (lf 7969786166841337839658) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3326235))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113757855906) (lf 1053954470104891464) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 954875284410613892) (lf 7674737328758622568468) (lf 954875284410613892) (lf 954875284410613892)) (lf 13208400242012121219110)) (node (node (lf 253963) (lf 11275427880) (lf 253963) (lf 253963)) (node (lf 129205167022243) (lf 125359358771296) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724082885) (lf 7453223280784909303834) (lf 114912724082885) (lf 114912724082885)) (lf 110621361578709332299202606)) (node (node (lf 12147925139) (lf 8855211860285916020764) (lf 12147925139) (lf 12147925139)) (node (lf 797232803100295312) (lf 7453367386077380771848) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134467) (lf 7305676355290286866468) (lf 14430134467) (lf 14430134467)) (lf 1720444884026638398)) (node (node (lf 10805813403) (lf 116559775957036) (lf 10805813403) (lf 10805813403)) (node (lf 105015911276699) (lf 8781415867995595816972) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410617757850) (lf 7305766433879904206896) (lf 120410617757850) (lf 120410617757850)) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3539297) (lf 13221798021) (lf 13221798021)) (node (lf 100617059377319) (lf 15704342600) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393151171) (lf 7231844335302459260950) (lf 118211393151171) (lf 118211393151171)) (lf 135805726941383)) (node (node (lf 927837190414745734) (lf 12214951990) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 97318390292645) (lf 139653681234026) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 7453376403172240179226) (lf 7449731147) (lf 7449731147)) (lf 9372026984762366017742)) (node (node (lf 84023517546408279781031942) (lf 128653330300956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550824099) (lf 5903624713299868942348) (lf 12550824099) (lf 12550824099)) (node (lf 118761551708308) (lf 8781541981979301953572) (lf 118761551708308) (lf 118761551708308)) (lf 3178761)) (node (node (lf 6375596055) (lf 9372026947921477763116) (lf 6375596055) (lf 6375596055)) (node (lf 69823216705591) (lf 7674737324360576057356) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424395685918) (lf 7969903263730184568880) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3506485))) (node (node (node (lf 92918464454789) (lf 3359091) (lf 92918464454789) (lf 92918464454789)) (node (lf 26940786663433) (lf 139651667968076) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852041) (lf 7453277321781414592534) (lf 48933703852041) (lf 48933703852041)) (lf 61030076604459)) (node (node (lf 10805715081) (lf 14228185172) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 5903651732698609958920) (lf 3154468903) (lf 3154468903)) (node (lf 44535388905489) (lf 7969786161343779700768) (lf 44535388905489) (lf 44535388905489)) (lf 974947)) (node (node (lf 87970997764232) (lf 9371783751342576058408) (lf 87970997764232) (lf 87970997764232)) (node (lf 34638307581975) (lf 7305586270103599759372) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 7674701309857208188966) (lf 135804250415303) (lf 135804250415303)) (lf 3522835)) (node (node (lf 2886000675) (lf 139650057355316) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 7231817312605183361044) (lf 4765294659) (lf 4765294659)) (node (lf 123709555343520) (lf 8781541996272953114686) (lf 123709555343520) (lf 123709555343520)) (lf 3227973))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 102266795671606) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 6272613642368306118676) (lf 13356277955) (lf 13356277955)) (node (lf 6913024067) (lf 7969930293024530235454) (lf 6913024067) (lf 6913024067))) (node (node (lf 221195) (lf 3539315) (lf 221195) (lf 221195)) (node (lf 3288670217) (lf 9371972926716181774420) (lf 3288670217) (lf 3288670217)) (node (lf 58829979623499) (lf 7305766419586253045782) (lf 58829979623499) (lf 58829979623499)) (lf 129207851638955)) (node (node (lf 14027202705) (lf 1144031961552699403) (lf 14027202705) (lf 14027202705)) (node (lf 7449600047) (lf 7305631303900850290696) (lf 7449600047) (lf 7449600047)) (node (lf 101553310987325458780586000) (lf 7453340377673756033056) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1666396739890462770)) (node (node (lf 1269787) (lf 112161460944936) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 6125012663782550487052) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004270019068102) (lf 891803991993270310) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3162391))) (node (node (node (lf 1204363) (lf 3424597) (lf 1204363) (lf 1204363)) (node (lf 125905692565667) (lf 112162668904506) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042054213) (lf 7453277320681902964756) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603336999258325028) (lf 8781587036667273412678) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112710479093893) (lf 1053928084040663068) (lf 112710479093893) (lf 112710479093893)) (node (lf 90067113590792198824411146) (lf 9372026971011221946454) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058123378647646346) (lf 936831192174034966) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 16107233392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288702993) (lf 7674638242969750470664) (lf 3288702993) (lf 3288702993)) (node (lf 1080987069898653840) (lf 7969903254934091546656) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 17114783959)) (node (node (lf 1286173) (lf 102266124582956) (lf 1286173) (lf 1286173)) (node (lf 34638576115739) (lf 720652912501719052) (lf 34638576115739) (lf 34638576115739)) (node (lf 123159866687700) (lf 7453367404769078444074) (lf 123159866687700) (lf 123159866687700)) (lf 3522845))) (node (node (node (lf 4630683653) (lf 3162463) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 1008923970718318664) (lf 1368103) (lf 1368103)) (node (lf 56629748359235) (lf 7969903248337021779988) (lf 56629748359235) (lf 56629748359235)) (lf 15504007367)) (node (node (lf 647215) (lf 1026915282369413164) (lf 647215) (lf 647215)) (node (lf 8633913991695749628042) (lf 9372026976508780085344) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 936861435992506508) (lf 7305676349792728727578) (lf 936861435992506508) (lf 936861435992506508)) (lf 132507192090799)) (node (node (lf 14295474325) (lf 10469572636) (lf 14295474325) (lf 14295474325)) (node (lf 1080961228892078224) (lf 7674737322161552801800) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1744981) (lf 7674638258362913259556) (lf 1744981) (lf 1744981)) (lf 17114710206)) (node (node (lf 10805813389) (lf 9371927868729675431980) (lf 10805813389) (lf 10805813389)) (node (lf 1532061) (lf 7969786150348663422988) (lf 1532061) (lf 1532061)) (node (lf 69825498701911) (lf 7305793455477668479024) (lf 69825498701911) (lf 69825498701911)) (lf 3195179))) (node (node (node (lf 581639) (lf 3424615) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 116561923440716) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575865442438) (lf 7453223278585886048278) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16175128805)) (node (node (lf 5435957261) (lf 112159514787912) (lf 5435957261) (lf 5435957261)) (node (lf 11611234445) (lf 7453115184498247565320) (lf 11611234445) (lf 11611234445)) (node (lf 14027448519) (lf 972862188216320026) (lf 14027448519) (lf 14027448519)) (lf 9372022478413690945710)) (node (node (lf 963870385950048390) (lf 7895981175048344272936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3557072917) (lf 7010429357724455305228) (lf 3557072917) (lf 3557072917)) (node (lf 52232775721031) (lf 936838888755429412) (lf 52232775721031) (lf 52232775721031)) (lf 3326217)) (node (node (lf 53328528777233) (lf 12080185396) (lf 53328528777233) (lf 53328528777233)) (node (lf 105015844192430) (lf 909804096851623948) (lf 105015844192430) (lf 105015844192430)) (node (lf 53332689952801) (lf 972874282844225584) (lf 53332689952801) (lf 53332689952801)) (lf 3440955)))) (node (node (node (node (lf 286739) (lf 3457353) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 117659958689846) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 7453205263087864905748) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 8781623061066245931070) (lf 15369789635) (lf 15369789635))) (node (node (lf 1269899) (lf 3219847) (lf 1269899) (lf 1269899)) (node (lf 97318121824393) (lf 139652204838996) (lf 97318121824393) (lf 97318121824393)) (node (lf 99740291233317385855918090) (lf 855766398881218582) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 129207784521898)) (node (node (lf 1812111379) (lf 15033524320) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 7305649318299359805448) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 7305793446681575456800) (lf 123709085573325) (lf 123709085573325)) (lf 1859795)) (node (node (lf 50031738740763) (lf 123156577386536) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989974220161190) (lf 7305604284502109274124) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108004270018969750) (lf 8781559997477323096102) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3293463))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 99517145063557) (lf 123157785346106) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840311491) (lf 7453340371076686266388) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369543845) (lf 7969930299621600002122) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046280383705464964) (lf 10470121500) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884532267569981440010) (lf 123159932829786) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 6272613645666841002010) (lf 44535388921869) (lf 44535388921869)) (lf 62129856897103)) (node (node (lf 46731190509573) (lf 17046683659) (lf 46731190509573) (lf 46731190509573)) (node (lf 97318524526761) (lf 7305766411889671651336) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107619411) (lf 936836689732173856) (lf 6107619411) (lf 6107619411)) (lf 16577650871)) (node (node (lf 18143888187405) (lf 11543314476) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629402) (lf 7969732107153134878732) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275482) (lf 7674755355251759988778) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277089))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 1053962166686400584) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630151012419) (lf 5903651740395191353366) (lf 56630151012419) (lf 56630151012419)) (lf 16040911015)) (node (node (lf 1433745) (lf 11543863340) (lf 1433745) (lf 1433745)) (node (lf 3288703019) (lf 128658162139236) (lf 3288703019) (lf 3288703019)) (node (lf 1695823) (lf 7969786158045244817434) (lf 1695823) (lf 1695823)) (lf 140203773485287)) (node (node (lf 117110136283269) (lf 8265105201110486532124) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 7969903241739952013320) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522515988) (lf 7453340379872779288612) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3195139)) (node (node (lf 2214846487) (lf 8855464070661142249516) (lf 2214846487) (lf 2214846487)) (node (lf 102266662387868) (lf 7674701295563557027852) (lf 102266662387868) (lf 102266662387868)) (node (lf 69825364451415) (lf 8781532981377116962864) (lf 69825364451415) (lf 69825364451415)) (lf 3178801))) (node (node (node (lf 1630343) (lf 3244399) (lf 1630343) (lf 1630343)) (node (lf 8486322024707362447494) (lf 8634103159368411021388) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 40136939708425) (lf 6494019608349008805910) (lf 40136939708425) (lf 40136939708425)) (lf 16108011748)) (node (node (lf 3288604689) (lf 131948912115719) (lf 3288604689) (lf 3288604689)) (node (lf 11611185293) (lf 7453151213295266594824) (lf 11611185293) (lf 11611185293)) (node (lf 16040714439) (lf 7453232291282698944544) (lf 16040714439) (lf 16040714439)) (lf 7583965233)) (node (node (lf 10805764233) (lf 6863008542915004121128) (lf 10805764233) (lf 10805764233)) (node (lf 12148056213) (lf 7674512144379207122956) (lf 12148056213) (lf 12148056213)) (node (lf 65427317907527) (lf 7010555472807673069606) (lf 65427317907527) (lf 65427317907527)) (lf 3293453)) (node (node (lf 15100813469) (lf 119858847760436) (lf 15100813469) (lf 15100813469)) (node (lf 1144019321196298414) (lf 972854491634925580) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1585320401457250336) (lf 7674728344649111994430) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3277119)))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 1106053) (lf 1106053)) (node (lf 55528357437477) (lf 123157516910646) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235375299) (lf 738671709057744916) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 8781541999571487998020) (lf 15504007331) (lf 15504007331))) (node (node (lf 42334217805837) (lf 3408255) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879653541) (lf 8412724221582542372950) (lf 11879653541) (lf 11879653541)) (node (lf 120410282221763) (lf 882787996645490710) (lf 120410282221763) (lf 120410282221763)) (lf 876621)) (node (node (lf 10403094675) (lf 15301927012) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 7010510420318724866056) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556881) (lf 882793494203629600) (lf 123709085556881) (lf 123709085556881)) (lf 2023543)) (node (node (lf 85232590957989897410068490) (lf 131952670539816) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653868811560468630) (lf 6272613637970259607564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 7305703380186586021930) (lf 48934106603593) (lf 48934106603593)) (lf 3244315))) (node (node (node (lf 872488965) (lf 3277145) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 128655343566906) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311429) (lf 7305793440084505690132) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 972891875030270032) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253969) (lf 1035920282600914984) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 131956025983066) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 7453205266386399789082) (lf 44535388872717) (lf 44535388872717)) (lf 69826438291503)) (node (node (lf 10182981046450943836164) (lf 8633832917002489233436) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 132503030833321) (lf 855758702299824136) (lf 132503030833321) (lf 132503030833321)) (node (lf 14295916739) (lf 7305658340891777351716) (lf 14295916739) (lf 14295916739)) (lf 1720444884563640414)) (node (node (lf 1279039888305586188) (lf 8855355984270085161004) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819325083) (lf 7453250294686092181516) (lf 12819325083) (lf 12819325083)) (node (lf 14698561690) (lf 972870984309342250) (lf 14698561690) (lf 14698561690)) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 96218610196643) (lf 1053968763756265544) (lf 96218610196643) (lf 96218610196643)) (node (lf 98531217821732469624815622) (lf 693636812295585814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 131407143526599)) (node (node (lf 1433735) (lf 12080021515) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 131956831289446) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 855768597904474138) (lf 7449747535) (lf 7449747535)) (lf 140203773485231)) (node (node (lf 10256777031044682629126) (lf 125354795368476) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550856883) (lf 972852292611670024) (lf 12550856883) (lf 12550856883)) (node (lf 117112149942421) (lf 7453376408669798318116) (lf 117112149942421) (lf 117112149942421)) (lf 3318163)) (node (node (lf 4228112411) (lf 8855491092258906521644) (lf 4228112411) (lf 4228112411)) (node (lf 8523341883) (lf 7453367388276404027404) (lf 8523341883) (lf 8523341883)) (node (lf 69825364418591) (lf 891809489551409200) (lf 69825364418591) (lf 69825364418591)) (lf 3375413))) (node (node (node (lf 79791760605864921497911300) (lf 3342703) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2751782949) (lf 8855491109851092566092) (lf 2751782949) (lf 2751782949)) (node (lf 48933703852101) (lf 7010555464011580047382) (lf 48933703852101) (lf 48933703852101)) (lf 16107995304)) (node (node (lf 10805715085) (lf 1053954472319729740) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 7453160220494521352200) (lf 3288719399) (lf 3288719399)) (node (lf 62127843434573) (lf 7231916398394055458848) (lf 62127843434573) (lf 62127843434573)) (lf 132507191877809)) (node (node (lf 14563942549) (lf 9371765736944066543656) (lf 14563942549) (lf 14563942549)) (node (lf 4228309015) (lf 5903633720499123699724) (lf 4228309015) (lf 4228309015)) (node (lf 103367511405016791359471638) (lf 7231979452087373643814) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260687)) (node (node (lf 1335331) (lf 126455917625396) (lf 1335331) (lf 1335331)) (node (lf 401441) (lf 6125012668180596998164) (lf 401441) (lf 401441)) (node (lf 15101264032) (lf 7674737351848366751806) (lf 15101264032) (lf 15101264032)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 128655075131446) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412128323) (lf 7453250299084138692628) (lf 46734412128323) (lf 46734412128323)) (node (lf 1876069) (lf 972885277960503364) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017453136196747268) (lf 3539327) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1400875) (lf 9371972927815693402198) (lf 1400875) (lf 1400875)) (node (lf 129207314768067) (lf 891795195900248086) (lf 129207314768067) (lf 129207314768067)) (lf 925741)) (node (node (lf 12013723795) (lf 1080992562758418538) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 7453250292487068925960) (lf 1450033) (lf 1450033)) (node (lf 1008921229322190992) (lf 7969885240535582031904) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 7986798679)) (node (node (lf 981870491076804746) (lf 100067101294636) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 434217) (lf 7305631306099873546252) (lf 434217) (lf 434217)) (node (lf 123709622509781) (lf 7231979454286396899370) (lf 123709622509781) (lf 123709622509781)) (lf 3375389))) (node (node (node (lf 1409392645) (lf 3440987) (lf 1409392645) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 1080976068271767624) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026932878448541828) (lf 7969885233938512265236) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 13208364209366475784230)) (node (node (lf 385035) (lf 1144006672784883723) (lf 385035) (lf 385035)) (node (lf 6862972516324592599178) (lf 9371972933313251541088) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 7010510430214329516058) (lf 114912724082829) (lf 114912724082829)) (lf 110621361574202983892762670)) (node (node (lf 14295408787) (lf 94568469331996) (lf 14295408787) (lf 14295408787)) (node (lf 1080961229026328744) (lf 7674728314962298044424) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430134419) (lf 7453250307880231714852) (lf 14430134419) (lf 14430134419)) (lf 140204310388927)) (node (node (lf 86322065875085) (lf 8043744281021662281772) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911211163) (lf 7231916387398939181068) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034775) (lf 7453340386469849055280) (lf 53332690034775) (lf 53332690034775)) (lf 3260711))) (node (node (node (lf 7231862348606289805445) (lf 3391845) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005338443943) (lf 1144042956669141064) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023044291) (lf 7305631311597431685142) (lf 127008023044291) (lf 127008023044291)) (lf 135805726941351)) (node (node (lf 1187857) (lf 102263910105146) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 139654083887216) (lf 11879686315) (lf 11879686315)) (node (lf 6375989319) (lf 7674737332057157451802) (lf 6375989319) (lf 6375989319)) (lf 9372026984762366017710)) (node (node (lf 12282159251) (lf 131951865233436) (lf 12282159251) (lf 12282159251)) (node (lf 12550824083) (lf 6051198665889813790732) (lf 12550824083) (lf 12550824083)) (node (lf 972894631594852500) (lf 7674755351953225105444) (lf 972894631594852500) (lf 972894631594852500)) (lf 3211529)) (node (node (lf 6375858207) (lf 139649520484396) (lf 6375858207) (lf 6375858207)) (node (lf 96114251522628260181950494) (lf 7969885229540465754124) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105785658223678075989245982) (lf 909823888060923952) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3522869))) (node (node (node (lf 11342520453) (lf 3391859) (lf 11342520453) (lf 11342520453)) (node (lf 2751782921) (lf 117661971955796) (lf 2751782921) (lf 2751782921)) (node (lf 12101460473106039095364) (lf 7674638250666331865110) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 58830516477995)) (node (node (lf 11879456905) (lf 14228217940) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 7453178234893030866952) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192781) (lf 792721501656055840) (lf 62128917192781) (lf 62128917192781)) (lf 974899)) (node (node (lf 118757994446996) (lf 918826688061177896) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015642841255) (lf 7453160222693544607756) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441649815) (lf 855775194974240806) (lf 119311441649815) (lf 119311441649815)) (lf 3178773)) (node (node (lf 11208532131) (lf 8043618185729653817398) (lf 11208532131) (lf 11208532131)) (node (lf 5033730115) (lf 7305604288900155785236) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 7674755366246876266558) (lf 1859683) (lf 1859683)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p36902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a3a7e2c37506ee31aa508c5b9142126fe2e389be90331fc440c4fc3911a1e4a7e0c4e909913efe0868154810701a40414e6d809e39b27dec15f024d3eee0ff823e8f8f1f1c1574e51812239427d1c0651f451dde3bb80c89edb01947b64fb9820e3ede27380dc9ddb3bb404e4fb584e6020a7d9c29b01053ec637685089f5f1ffc3ae4fad9dc620027d5c4011f093bce77980c89f530bf47674fa7820e3e92409c88f10253e96048830901b9129604984a49f470dd412a43398672037277ac7350bbd200e0648ef502ad1dc606487710eea2234444875d100601d400384528953024c2544e679cce14327d0c06d061603727cdc1d7010e3e6a7cfc3751d9d3e761be8edc9f3704441be8f229f330abc00781909f2f1aa452f4f95806e02727c9c5e10bb93e3e268806108023e3a7c8c0611f1f11cc22a4f899f1203227c6c81b0a113e2e28c80dc9f131dd479280769e97018401d81fb1e960aba3bdc77b01913e1e03081569f0b19f42484e658bce39927c1cf25103d1d4e030875292d319f44b44f818ee20322768ced1049d3dd67ba80c890ff224443f87069eff0f5c4b74f7d8df20d127bdc06104f200ec0394f798bce14327bbc6e906893b760308f01109e1f04126800f000a3b72780c0610eca1e3c7804ef39de6094a7bac7770fdf21cc3f74f7385d63dc637c83409edf0b2419e4f6d8222075404483a906fa06447ae8ef70f2d3b7e00a80c91dbe1d3a7b5c84f0f991ff644487fc90131fc44044f698dea0d12776ceed01913d9e02a82e51ecb080411d47738ee60322732c0c90a1a39943b84f6383fe08ea7b0c06101c2026403a8f5f9e4a1db27aec11102a90a9e1d482a69eb714bc2df85ae9d8b01b47624f59861a0faa7abc089054d1f9644887e48f5b3bdc3d64f5590e61f2a7a9c0991ea31f34427876e9e9f03e4175833c9e9b023407c82eb1e3d1d5e3ab88209e971f3400a884f0ea93d2618582689d8b0c2c7624f47912e20f6448883c9e8b3bdc3e44f438ef203227a0c83510b62272412c89110493cfe12e838e9e7b09841c74f3b8a2a1bea79cc71b0b8e1cea79bc34d07ba0eba764c0f71d913cd64e285cf13813cce27480dc9e630d9c10d4f2f81ea1d62796c2a90f8f032476f87c69e5722343e24f2983fa18dc12a4f2791121ef2792c8890ec13c86032827d1e413c8e03180c91dea05723f1c8950fc51f463e387d106593c8601c80728ed7223c3b54ecd9d9a0cb278fc05501553c26044806503fa3c241548f1d8f763c6e44787c69de73bcc3de4f1980ca3c2278bc1cd0356032404d8eed8ee222343b44759811a012c055475781921d643bd474d8f721f043a687570eba201c7764f158eea03223a9c0c90ee21dd43a687530eba200c776ceed00ed3c4e1fe8f11819211543ba8f0f9112200a786c7c1109e201a785c7d506593c260fe824e9e0f10042b8845a9e0b04447784f0380c603ac14380c90ee21dd43a687530eba1e2c780c0730006055277fc04f1cd51f4644787d09dfb024c77dc4e501b93be677a80c89de33bc40644ef791121e2a77ac78b1de722243ba4ef18eee3bbe73d81548fab1d5c3ea4eed800e1152764c08d038a3b223c3c88d0f0d3bae031803b01d23b2e03980c91d961d72774c8730f313b6676c87b89dcf07540aa4ee5911a1ee2771c88f0f291ffe44687fe9dc303243ca8edf911e1dca0d0c08f03411e363c688730f7d3b760aa80731db71e1c76cc88d0eb91e064478780848b02441224ed783f60d9c022821a9dab1d5c3e04ed3862e0e4a768c7c101921d5c3bc424586260b0a11ec23d003a0912767c1fd04993b3606487cf1d9722343b84ec980a602aa763c06d062e3b160ff826890f301b418b81ff04d51d6e3ad88789d87007c760c03104753afe0288e5a9d7b13cc26241a5811e069275dc6c90e853ae6104820b0e293ade0b183929d6b062c0d847d991221f62759c49b09913ac608281f49d5f1c7c22585729d5b17b429588571d57209c2a74ea98e3a1cea753c5eb1d4b209444888549d4714cc2d08ea1828e1572440c8810e0d3a7e28c86fa9d3b1e8c413c88b104d3a6e421885b0fd53a66411883b912a20ea74bc10306793a562b98823105f225441747db91161f6a749c02d005e1872748c20f062a0b02747c313057d3a3618882c09d1710cc26245278936131228ec51d01a2149a744c5971d0f14ac2a64e85803600bc21e4e8384020b8c15f4e81812613ac20784a89cff01bc231872b08c139f64028e7b90e61e3273cc4630c8e194438a420581aa036401942038406081438a45898e56162403784eb08c539de03784eb08c139d64ed83c5147139ce08d85449ce31c24387858a8a17135428585dd1036211e44688469cdf03340fa4e6d80d203fc14a80829cd701a414c80829cd3040c1a14e678ffe3996446881a9cc70c3c372458f8b1e1c2c2c44e618b1616243958e5e9caf024c2048e569cbf139c72ec06f080e118a72dc0690202020a72cc06909ce118a72bc4bd09ca128272ac4e708c1394e11c82290065394618a82c29c9f081c15f485f9122217a726c7130e1609841c94e4b8cc23912449c89511253926092819e9c8f14dc29c80329c230d341e983ac9aff38446fd86371afd3916103831104e1390e2df8e418a5e16b271fc59909f238f227dc4fb0a0229b271ec44b08fd) (ReplayFast.packedGroup 6 0x3d4c064cd3902de31ac0648f6181e61dd46c44f5d8e661aec6c74f5385ea0b2c7a5c0451e9307ec1b382a904363ca63da87c88f9b0b543e64f21835a0e5278bc8590bd53c36082851e9e133c9c7414f079a7e3bd602a81c71fb93bce164823a872b043c746438d871a1c341ca4eef9e1a11522e6c1df0b991f3617f87cc9ddb02147764ed180ca3b42775c0651de53b9e0718f169cf301bc73c4e9181123d2a3a6c0670e993a3e0e78eea8b1316242c54e8d85fe3d4a153c089054d225626a8f789123022c7c2488f81163eaa446c4e31de9222e1818f9a9113019c794488789b63c1a442c0851ec1220e0e78fbe910301bc7d9487d80de3ee243dc1cf1f0d21de2698f9090eb02147ca487385fa3c2203bc06100ed01ce030807280f3018403c407580c201d203dc06100f506460438190849b0194126409d810a027204fc085013d0ab604482ac855302241544193810e064a0cbc087032d115e033845688ab019c22a4099810a0262246c08b0919114e033845288b7019c22d445980ce11620cac08703290946032825084ab019412a424f80ca093a129c06504a50576031815c82af018c0ab415980c605620adc06302b5055603181548917022c245448f8116123a04dc08501350abe04482ae8923022c24842ab81120aaa436c88b1101219e44588669067222c419480d911620323d0c8910f411d4644487508f6b22243da478391121e0a42dc88d1f011d2e446874a9023223443647f7911a2042089c7f702251fd63fb87f48fdb1fdc3f647df8fee1f7a3d3c7f70f4d216642d88589087216c421483590b620d2415c85b10551e9642d87a4880b21ec202486990f621a2407c87b101d218643d88608eab22543aa4863912a218a3f8c7f110ed21463f8885090731fc441c48218fe22082427c84f10e91ede42787b6909b21cc426483790e620da3f0c8730fc11ebe43987ae8e9f223c3a747b3911e1eca383c8870e0d1fe644287068efb220c383475590fa1c1a202c7f90809044e3be8112802b1d5400a47518ea200523a7c74f00291d2e3a580149d0701947d44e778222018c7734e55839a3bba727c06d1e91392e0488e909c9302447464e4581223a3a6dfc0911d05284602e8e6a8fa701bc72a44a181261282059c08d016502be04680ae8f8b01b4725426980da09a2251c0930945129e04984a684e301b4138426d80da09b2135c06d04d509be036826e858f024416342bf81220afa160c09105810b0e04882c28f83024472742c581220b12231c06f08c5059e0358166815b023405640ab811a02aa058c08d01611e4e0478e48833f023c0cf419d811e06720d1c08f03451196037846488cf01bc233446180de11823c5c40f1ced1dd60808efe8eb301b472240c9809603d40348fb509ee330407a8d6d01920b240e387588193012c07a811103aa018c6b982f501121e2c0d381ef0f820aa4155800507461e4c1f3888901b60c6c3ba87d31b1e032419684d70dd214946c447c18f9222243c980451cd634e23c5c0f505ea02243ac878b055207ec1778d388f1705ec6c580630f9222243c581570f7b15a46c647b986363cca3c9c11103aa018c3c1878b026a0e647ae44f789ee1e4c6bd8dbf0f82334c0b48c2f1b4207f40438dbf05ee05bc59880eb1e421d7444687c5059e0aa23c9c4f714221e4c3de8fc71fae1ee47ec808705f20ea40fe82af1fa209f47cc4fd185f22c247e88ae68f73021c17c8d6d163633bc5d883a901d606ac01b82cd0f713f1e7e3816905f202247f08c0119822bfc5c881fd059a0aa43b0c7c911121d847ef4fe1811205a417c81d707523f8c0fe82af0f9222247f04fe595de06b45734fe381122ec460c82cd021e06b4155879903211e4e50887930f7b33346b98d99010e0ea418181fd0f793bbe043810f035206423c9c7931f8d3b3e30c80328f2728443c98eef1fae07f404482f907521ef615787c911121ef23c9c08905f2284427b879303fa05a47f088890f920abc1d48aff18023f7c76c8ece9fc30be43dec7bd1d9f01941ba8a151d9d3f7e0758f208f2703dc04482f9142213dc58d8cc100c203ac0eb83a902d230641438039021e01cc3ae888d0f261f140c881a71e3d3f7607b808d05de02aa508c4f702de28427e8c0e5059a06ac3e64f9f9f3e06ac0d48b6c9f3f2e840d68c0e8f9b02241d482af0f9a213c3b78f53000602627ccc7c911121ef403282f91f3d3d4e04481d707523f440c84eef87ea33ba3e7c5e71b191e5604487af0f5621cc44787cb0f2a3e623dccf53055513de27b8d7b1b7e334c6d087b919111f061fb8d068f7304440ea82f700ca0de413d8ecf1dde1efa3bcc2c91d9113de1f88ccd1ae6366463e808707520c0c0fe82af0f9222243c58fd4889b0394032806903f209d416b8041049a1f043dc884f111a1de43aa876f0f1e1f3c0648015013a057419683fb089a13dc2b28da91caa36ba7edc17518313f661fa8cf29faf0fd465b4fd583ae01941be8f5c9eeb008401784629e3f022404682af055607ec1648f1f1a7117362e785cd1eea0f7a7e9c5f30a4911a603784689f9b09f47e64fd18f320aba7e7c53b0b753d5636187468f333d543cc4fcd81d63b7250ac27b14293f2e0ea8fc986f23b727e3c3f11b31285613f8b2494230fc41f98cfa93ff3f1450885b9142a0f5c4ff83c10e22)) (q (ReplayFast.packedGroup 6 0xe0438a4405880a1df27efc60d0d1d369e0438065006a014c02a805700e6307c69f8da70ebe043c0fc83670f021ecc3a781390842087a7c3c0f7011a0bdc13d8fcb18e201ac043806502d2307c7ef875d10b6133c06e831b1b6a36a62718db2889b00546648da9176e41047c3844ca08300d4026804f183e34fc08781ad05ae40fe1b3903b813204d43c1876c889b00546d48bb7019209ec664808705ee05bc0ba8c71183e04441bc8e77035a00fc81d844d0f121e3c69f876b0f023b5404c8135049a0b241b081f7047540f63c68252a077043c04382f706f2113414c8d3e9b5313dc064801504f6332417b8f531b523e1e0ea8d269b5305d460f810f011a03f40438065207609340fc8d3f1b523c5477b8f869b5336a43ba8daea0771efc73d8f8782aa349a7a9c3791a4f05bc6384015819207f417b8f53059a0aa43e48f271e4a025400a827b1d060fdc1bc8cb718a605a4693816f15fd3d4e1fb8015172232dc064827b1ea62bfc7c3903a9ea705d4600827b1ea640ee77a8cbc8fa3014c3e850399c6a138c71950379dee40d61bc8e769ea30b447a8503386960eb2338c6e90ce140c625b809a819333040648d6ca05f03ec17e81fd00ca00d401e8dc9098602bc16482a910e61f2478d86331e4a1dcc72f807b08923742816c5e903d5407e01c80e9039a021c17e80730eba407c0678f84a047408c269806f1ba1407e07682fd00ca01cc3ae8f8510b6035c8114da9a03e134c0378da8a05311f4814502b806210fa814d00f00f5409e23e807a8f5b17942b481eb0f5a055a812c57102b9408e26784d72043037418d8de09f1b216c7c6501f899e135c06e831b1b6940763f68706802b0fdc00a501b89aa2d4280cc37307cd0ca619483e6a02f1a3c306861b04850056064827b0029311e20384688ec31dd45d646af859202ba00ac0c903fa0bd400a80eb0d5e1d846238ba0a02b05a4801500f8eba3e160fe90149a4f03ac7ef8073006e2db23b0c6af002a03ac06481fd05ea1d840b49003188f0b3401b8f848ec300540648fed059e07f417a8873055218cc3e48f25188d1abe3b0801501d603240fe82f509ee403c7f68c610d5e033c07d8d2502da349c23e807b0eba40567728f2b202709347ec82ae8d5f3fb46308f8719d6015404686af20230b243e8c1c901551abe03580eb03fa019417a808910e60aa435787d08f3306443cc82aea01f1d8400a80c903fa0bd46078fdf0eba3cac16782a88ec300543b080c8a01b3c9403b47619dea1d82623cfdf188e05c45f94c4781d63f7c03d900d188e11f423a8c451cbe30ea3b0cf871fda319c0b482cf0ec140360758fdf00e600f461c476181d607f417a8fb505521d8460a4f099e121f22805c3e907ce1c9c194c31b0e810056064801501ca0ca45d08ae7201305bc801500787fa1152228c16916d90ca600a80f301920ca45848d2508a240063ba8cea9ffb0c6c06e44519fda3d4c630816b181d0ca606483291dea1142508c6bb16a511462288ff515dd11467a98b10865305d45084015819207f417a8329002a2e8458482cd05523dac3b78ffd17423e7c7fd8c0e802b07f403282f50112400457382cd10e60aa431987c91ed63bdc3b7900502d22bdc0ea811102ae3d0c2b28451099e2d1423483fb080e00540218b3ca00b2b9c7f28ffb15dd40060ba816f20060b3480050039fda2dfa800c1fd05ea0aa47b5876f1fda2fcc5bf8fff807e06b404c4ffb807e0262194c0c906523fec5848ffd82d63fda7fdc1751feb05a47f68af6865303240fe84f71fea2c2407a804b06521f441658e6b19d51f4617a87d105510ca607a808d065201a40fe806505ea022443982a90d5f1abc7b58f431ff3076469446af899e1abc06e831b1a553fde7f68c609feb28445778f531dea2c427f9c1c7015528465088ff18592071c7974fef97e63fb61bc8fe99d061e3473b4a1181ee03240fe82f505521f243c18f27049a3fa41bc83991fd6043c7a98135008e05bc6338a1119253fae0b78bf29fd307f417a82a90f923c9c12681a71e5e05bc1bc8bf31ea60bbc6334fe7906a1fe27f1c0f501053f8608881cd0eda1da477b8fc31fbb05540c88fd986e63f5e1d183e69fa3101c21f4fc781f63efe26180ae9f7311f42398d8b1b0a1564317840708813ed60fd803b1f0903260648fb49ea301040fd80991ea20aa27dac3f719dd3eae3ba8a1109893d8616481a71e5d03260648bb1059a03947b08fab02ea30640d6810f007e02643b687831dee05bc635839b9cee0e6c09a4f61976203941668f61183206b401f80990eda3c947da807316353ed65d88c19007e03940d680990eda3bdc3c1810f02de04d47d9cc6b073239da7b0cbb101ca0b3417a8175163600dc039875f0eca1dac3ea809d0d3a0cb2780c4d51b19032627b82f50112023407b80c91e020a0469c828716363d847cd4fab850e2c6a780cf0101913ea6206840b0e293e6e1b9806902de31ac03181d51cee39ec3bb84cf01ba0c6c7cccd8f1f23138c6c64f0186e63c0460c8f531f213c0617a8ec902ea0b2458d816901d631ac0ea8f011cee3dac73d82a90ec600140394f9580e63b6c73b40c981922c6c14380c916363e1c7c8cef51a713e1e07582f500760b2c0fd8f8585521f247c0cf2500e53de63938740819305d460c8f79050203227bcc1751832) (q (ReplayFast.packedGroup 6 0x21c08783670e96086c10f8139059210841cd479b8222075403985698eba1e1c3de8156883b2c6c7a68d39007603e417f83a91e3e1f247928079164a3c7c3e487b5007607ec08783671e923a4410f82c9083a0e6e05580571b050ab600a8d6d01fe0ab42b48bb119820e6c67781ab07e635ec186879b12dd37463b68783073e04d23cdc0e304e63d441808f691b1d0e6e5d8827301fe35b40ba8c19021e00fc0d6879b1af60c3419e834505921ba40b78c6b03aa0e6c3b6879710de02640c880b90176039c1d18d8907d61bdc7ae439b821e1e0c77b839a90731be46c4479b835a00fc08782ff0752075c790819103ee07ec3cb879b1a721e0c7b5804f026a0aac1b08ef28ad30ab4139801509ef03fc0258082855b33046b684f719de0ab45d880150ad225ba3c2c029114622e40a28fdf048115a607181ab03f601041688f5101321e143b68c191dee1ed40b58fb304350ab600a8cc11ada13dc67783f31af607345e18d3903f60ab405c80f11b12363441c816b02f231ac6c581110ad2055c3c48f1b05520b2467dc1c91e5d20e65e18d39061a03fc60c80450f5b3d2416486f906850ab65e18d39039a0ab441c8785183205ac0bc8c6b1b1604443d68d8c8f0b07ec087804506ce3d4c3bf87851f861edc72a82a104352f0e1868bc290730ab4046830d01fe01a40fd8d45183205ac6358cfb1071351602282d31e910ab6046830d039a03fc0348087034e06a47978f4d18320b2469c816b02f207ec6358d8b1a8a031c6c68111039a15a42f281570f121e4478d8851055a36660c585d89a8b018c1548f1b0ee633ee26780dc999b07ec1548f290439309e309868e90730734043806302221ddc3cc8e7b0746406473b44f7802a35b466084f710722ec40b7817518d6306461380b912de31f601f904c984f06b4088830d01fe309c1808d8f18fa34e414a8f6898fb00fc168903e984f3d444b7ce6d1a7120e618680ff02ea306441c80b912de34e45e1c2951e9d25be02289339fe23d2241cccc102de31ac08881d502f6362c034808d01ba133c02589330602363c27484ef1b1a36246c285690bc611c40ab87911012208441c84530a0e16741fd83fd0956151c21e8d82926733040b78c6b022207540318069011a037426780870eee3e6c7a18ee907ce3dac1d18bc31e3d13de6b68cc1002a35ec1d484f71762309c69c829502ea05bc60c838d1f8a06b44b783c71265309e0fd8f211fb513de6608d7b03ae35b41d4801502de05d46358fc5183204440aa84f70f1234e47718f4d1787069c0c84b25983228561768ec889ef07ec17f810f008a3a347b08f48802b005466680871b3235cc17e806509ee39ac5928a151fda31f46a28cfb039a03a46138bc3006e06ac039875d0ebe1d8c42d876b0f5e3e14267809b03d6033c25585e109ea147c6ed4c2781d20bf40468dd1019e03ec6ed901f2052309c0b68ddc9ba3023407481cd00d6021c17e80651bc23744829885b0eba01cc03d902f08e6376a6f0c08d01d2073404382fd00ca408c6ed902f208e01cc6f0875d20aa216a811c0e9039a021c17e8065203e408c6138f4310b6045476a875d1d0601ec1b9847d02ce15fc6ee4dc9822a059a6a2cd991fda31f417e8d4501be02ec07680e11bb62f0c04690471bc237246e88ddf8c6e21cc78c87c30fe21a7c35c4dc9811a411c6f08d9903fa021c17e80651b9218cc4398f1905921eec3e18ec91e361fc461382af0d7e043c01c83a30e661d3c1fd87d302c60fa26e4c4e71cbe118c2338dc9082610442bf86911bba11ec0b48c270abe290e2a58a429a8b07f404382fd00ca377c5e1803700e61d743af8f2b0ed61e0415482d102d23514613810f035a1d2c09b809b07f6151c255841f1b92408602e843c9bbf01ac0fe82fd00ca377c07b808d010e076482784cf09c64082827c77310b63c6c3ae82a900e60b2401c8ec9184d411e03587b89cd700546b98d9905fa33348278cfb1cd609cc13b8d45009e1dd46ed808301ea2f0c0d5904701e20734043806510b63c543d48ef703d640d42f48c7d02e63772735c015209e33ec6b98d9903fa333404382fd00ca13dc7f68c7d1cd6037c07180f11786376c025816b184e043c0d490571ba241640228f491ea60b243bf80af0e96130c1fe8dc8a0af333467d8c270352043c6cc808709ce415c82cc7751a89415e0fe82fd00ca01147a9877f1dca1d2c78c83fb209718cc2314e6b9ae633347f68c7d19f6073404382fd00ca05ac0b98c271bba06a482b8bc31ea2351482c904b1cd541660b98ddd0202376c2f481eb0f52411c42d505780d20bf4032808d01ea415c42d87a903d617946ef5057899e037418d8de120ab138c6ef5053899e138481047ab83d6026c3b587aaa09f00546b980fd209e09cc13b8d4520a3013c041504f802a36646b98ccd1fda05bc63e504d85a23d22825c04d009e309c6a281ad1ea1411e26a8dde9ea70114357c367026903267d48440802b005406483f719e5113626186ae8193032400a827b19920bdc22680f301d636bc58f8f531a4e39dc3c78ed5049a07e46d9c7751a7d11360648015199211346d99047176d41262038460a08f09ec58f803700e61d7c3b582f71f9631c40b48c1f208b06b4821c09b0d4a02627c3c399026936ce00a80c91992113458f84f71f0e07646d950418712) (ReplayFast.packedGroup 6 0x224032803f021a05543c4878f1cf61d3c76a877707f60954267844f0c66118c66e45c185fa07f47a68f2f197a0b2413b82a906ea3c220cac2a103fa00540ca85c1107233bc3e68b3099df0bf47a88cef1cda353a677c1fd1e423db460c816b18d520e604a82fd03fa06ac7cf8b091a0e0ea415787c91dee3f540b58c608b8307f46b685c116623c847b688388b830bf47a885c11a9e013c0b78cee8b8307f47908f6d0b8135b604a82fd03fa06b43e78b311fca0ea415787c91dee3f540b48af68f9f1f3c0ba8c2e8f9f0bf40fe83a9055e1f2477b8fd50b8305bc0ba8bf2855b3f14741419585420bf40fe808900ca0ab43e785691ada2cc458483a90f2a0abc0f587cb1e363ba43b981950b822d426b6cd6d179a0fcc5d04d6d802a012c69cc29b010533be5f48c8899830c3c7a74c6b87e6303a60cc3f318c11f3e15682a103fa1f3c5988e8d1eda043c41ccaf702d22bba3e7c2ad05421f3c5e68f6d10711f3e0e387ce97d33fb45f3c27301052c6e77b816f073517360fe8e8d1eda043c7f542ad85420ab42e6896f96620fcc58445cd85fa07f42e681a705fa07f479782c905521f2477b896f1a0e06a461789ff82d60e6a4b7c1a71e5e0b24025808303fa0bf415487c91e4e09cc445c3751d050ab615681a705420bf40fe808900ca1f3c5988ae70752075c04682af0f923c6c77b87731faa133c57b888580d603723e7c2a105fa07f400a87cf179a0ea415787c91dee3f5441cc16f16fd1f3e17e81fd1e9a3cbc16482a90f923bdc793816f07363f547e28c6704ee3a0a1cdd03519110ab60d382a1002a0e6c1568ae705da1082156c2fd03fa0ab42e6cbcd1f3e0ea415787c91dee3f540b58b7e855b069c156456983ae07346834421834e3cbc0558b0900a606a4577439b802a0c3c17e81fd011201941cd8b3116a62d441d481d709c61f1a1cdc015061e1d1c17e808900ca05bc1c682ad179a2fa45f38b7f07523f144ff84e30b9a222a156cf2f00960cbc04142a1802a33046b682ad16360e6c5d8803708420c342b482a10602363c3e780d1020e362441c82d5110920e623c84731b063614203864d08c51f3e1808d8f01c200dc6bd8d8c854300546608d6d055a2c6c1cd8bb108420a8467781cd0ad2038401b8061010e3d4469c87cf020e362441c80750eba1d7c3b1885b0ed61ebc04d84f503d520e6070803700c211e42398d831b0a0174317840712de10fc3b484ab01351f3e00a8cc1055a2c6c1cd8bb1084215a407082a119de073401b8061010e1f3c3ae875f0ec6216c3b587af099e026c0f584ab0bc213d428f8d888f9f07342b4830d01c200dc030808700e636341398d8f067a0b2404c87691f22216a150c015198235b41568b1b07362ec42108569061a038401b810310721f3c06183011b1e36343ae875f1f861dac04c82a1032204440b48c6a8f9f00546b682ad07362ec43e784209073040c6608b1b0ad20c3407080371832043c3e780c30602363c41c8d8d80e609cc7b447cf99822c6c2b480e1006e1f3c6bdc75f0ed60b5404c496f810e3c0442d47cf8ad203847a88d39061a00dc3e748398eba1d7c7e1876b03220a8404c47cf820601cc3cdc2730f7915a618680e1006e06ac0d68cef1832040c0bb81691b1631ac0ea81110ad201cc03a827308fa20e41a24421855a2c6c1cd8bb101c200dc6b68cc1002a35ec17f83a903ae1e6c7a886af0ef21e5469c87690eba09cc04c809b00ea0b2425587cf183225bc6c48421020e33bc0f585e1067a2c9606d851e92df016423c8fb91b05108600a8103198235b41cd8bb1055a2c6c01b8d7b0f360bfc0708f511a721de413986af0ed2026c3ae807501320b243e78c1908420cf23e7c6af0efe043c7908135026e07dc1b08423047601746c1479b998235b41568b1b07362ec40708037002a06ac0d68cef1832040c3cd807304e60a1469c84210f7b0ba419e44219af6075c1d482ff00c20c3c6c7842102d23f141ef87351b1910866bd81d705fe021c3f784210eed1eb62d481968f3706ac67781031af6075c1d482ff01c20184043875d1e56216c15782ab03f60b2469c8421052e0cf2210c30f1f310e6e1568b1b002a0e6c1398421061a0a147a78d388843108467783f31af510860e382ad16360e6c00a8f4d050a34e21cdc01501f202341568b1b198235b41cd8cef01d210843bc8d7b061a1e6c01d80391a7230640e48f4c8f3703a40e68061010e01cc3ae87631e4a1e1c7e187af03d61e6c63581111fb91e6e03580dd099e3c541808d8f208e1f3c6c447798d5e1d740398003000a3a32357c3a905fe3f0c79587bd001e0aba210c0f9034e06a460c8053083b0bb4055439b802a03e404682ad163635b4660879b083a35ec1868ef51a7200ec21080b901da362443e8d85073607143d68c18873700ec0fd806103ea17cc6c5847500f21d741cd8f2b18321de4154442180e61d7c3c08421038a306408786ae883b2c6c20e81c51832043c01c8e8d0f7a07dc0fd87971a721e0c02a82eb026a0d8414b823a8f7b0ea40eb81908f37005407c808d055a2c6c6b68cc1034e3d3469c803b083a35ec18681f50bc2108405c80b7017603b46c4887d0be636146c68d8b08ea159c03c875d1e56211c6cc8f1e884300ec0fd806100e60e6c60c817702d2362c3cd8c6a87371d7c3d987810eba)))) (q (q (ReplayFast.packedGroup 6 0x1d7479582d5055113d613f823d09ea1d747bd8073197a00e47a681c9180113d6186845185fa3e1211ec27f047a07640e68d2908a208f40ec84f51e3e3bd46b145699dea357a27ac30d05fa403c7bd423d84fe13d40fe82fd0ef20aa4164830d201e01cc2b4803d006e00e45eb8b6d052e18bc1b7823c88a30c3417e8f850eba01cc01b803908a2400a2b4cf7b00e600dc5d644f584fe0bf427a875d03fa3cac15783a31dca3a0c1b98523861a0f9a27ac27f1ef603e418685231e9e023427a4523852e03e4046830d09eb31840358d8e889f3bd46304189832a0624150844f19a609fc5c8803700e61d74772888a889f334c6c18cd305fa07f413f83751d061eec76a8f1b0eca0aa403982c900723b2460044058e4e1d120c4c19505420bf40448065002a062407c8103020e15a42028bcd1bfe00dc13f80730eba216c26a8e02880b15a417e81fd07520abc13f877883130654150827f03110eae3b388210a1906365bf8f2117e506260ca82a105fa07f40448065002a1e141d581d70ad210145e6803700e61d743af8f2b0ed61e0415782a903120634168816901361d2c6a78c2f09560fec09b8547083e40846f6440583ae15a417e81fd0d5e3b24617810f007201cc3ae875f1e561e0415781891ea63bd46a743ab802a0a840ca878505fa07f40448065089e1de415783a907562f3401b80730eba1d7c3b18ee510b61dac3c087af1d063c642678721080a30bc0b48d070356026c0f584ab0bc213d46ff86f90a4510167e184048ef30bf404480650f923c6c7928f270ee601cc03d8f19099e00f401b84490c662f5c72e8bda889f005415081950f0a0bf422786af0ef2341c3cd87d1185d1e6e0878039035201cc3ae875f1dca1e047c38e828ef3023403582fd011201947648c2f007201cc3ae885b099e03741878e0509c6380a227c2fd03fa022403283a90ef20abc0d387c91e363d347928f270ee63dec039807b1e32133c01e84490c66355472e8d56880b043c0d6874b0326026c09b8607089e14c420f84048f0b0bf40fe879b19120ea43bc82af034e1f247928f7b00e6319c01b87848f370bf47e547859e9a2dfa357c2c905d63ed46a74195854200540ca86af15fe1e1407f830d05fa07f414d833d05920aa43e48f271d060dcc1e283e68f0b09dc7368cbc8d5f0c3417e81fd0112019435780ff0206041c5848b4d039a1e14139901b0ee63d0c78d884f055e0aa41d182c907d60cfc39986e90dea28423c2c1cd20361f32357c30d05fa07f404480650d5e1e6c58481cd0f0a09cc19e834505921bd437c82a916a62d3478d84d70ee51e16357879b1612073417e8be915ee01ac1868b4f15ce06ac7a88d8f1622006414b8784969f0734779479b8d5e0bf45f48af700d60c3459e8b4f15ce3d44588879b0d5e0bf45f48af7167a01ac5a78ae71ea22c441868f850ed20a5c19e82c902d240125a7c30d011a3bd406e8b11099e09dc3e681d916a12cf618682fd034e05a40b88aef1fca2d3c0878f4d162209dc02283671f0a3d243bf82c9027202ac2a5805716792fa618682fd03fa022403281d5206a3fb43c48e7b04e63c6c3bb82a905920d0437a86f916a6135c5a646af861a0bf435780951cd62fa46c68f511e0205ac17e8f511cda09cc60a810f007e37447b780989e030c3449b8ceb039a3c0249bc069052a013c0b587850396037449b82e906821b143464f0180d20c347a54d8d812a3c025f4ce6b05fa2fa47a88f5d04e601a46c68f298032020a6c6cd8d061a0bf40fe808900ca03742678f289ebb39b4630478591461e140e54c619fda319a5f4c09503563e7c630804d17d139ae0b7830d05fa07f4735827302ea0cf416482a90f923dac77b876f1ffe3a4681a8bf29cd70c3417e8f850ed2376c7a8879518ce0a540ba833d17e60b247fd4ddb835a05d47f746af8d5e376c7488e6b0d5e3a445d081cd00d20c347808f4b9b1e05ac0e5829b11453cb6361868c9e0305ac7cf4e9180d20c3417e81fd0112019404680dd099e3c041398e91039a3ca67a18f6b1ede0aa2780cf011e3f07347fc4f0180d20c34779c08d1b1d376e6ed90031cd709dc7368bac9bb736346ed8e6b17863782735c08d00d20c347354e91978639de13b8cea9cd70bf4044806501ba133c81b8f149bc309dc6334ddb811a3634034830d1b1d366617683429b1f037426787cc9b1b07340ea8c608d5f05bc3574d89878e0faa3e6c2fd03fa02240328f151e863c9c7b590128d5f0c3417e86af034e1e545bf81c51dea2fcc633810f04ee3d4c7c2877e8f2b0c3417e81fd03aa04443cc83a307ce0dcc7f487951ced1abe18682fd02ea1abc5bf8bf31e9a3cbc63382c904ee3d2a357c2fd03fa01940ea86af200640d43cac2730f120cf478d82c905511abe0348089011a3cbc06e82c9099e3cb20cac2a105fa07f40448065002a065407f80f90206041c57f8b3116122b9c2b48b4d075206ac3ca8799055e1abc0f580031e361da43b984f5013506561508015032a334c57f87cd1b070fcc65b421585fa07f40328883008a04343c4878f0f023c6c76a81350552085474147cd9b061f346c2cd7b00960dd40e28c01034e0bf40fe81db021a05543c487811e363d4c1548cbd05923eac0574d838b821f365c887cd1af705bc62947cd86fa076c3e68cef82ea30023e6c2fd03fa) (ReplayFast.packedGroup 6 0x3d341fd8ceb04f201e478c84470c6608f468d418d813e0a8413f8189013e03b405a80b901be0a8400a818d042a0ab401c8b1b072a015402b8d4f1e920b240e380b105d614540fa43958172037c0e38f4d01561ef46a742eb9bda0d0c0b8830f1c02158c346847b14850ab60fe87d1185d085610a810f00720ab47f68c88855b07f403283a9055e1f247928ef71e4e1d4403c8fd51e320fec2238633193608f62738462842b30bc1758bf2831b07f43e88dfe813f062405b82a1002a027c57f818d19a60c3410a8b9101ce038c6718cb70b9a33bc15683791af508560f2818d19a6012c05c8c01083e0e5465b80f119c606346698bc3197a3004022808d061a02e406f8f4905923cbc11e81a7110a314c1bc8214883f2f0c65e804504ee24ca0c6c41f031a2e440718175196d107e05b8c01031a2e4407380e319c632dc1ba82ad04ee1dd465e42ad9d061efc73d816f18a604340aa418d81be360c6c285c0813f06241508015031a0c3404f8421055a2b9c0738b4d0b9a027c21082ad15ce038c7fa8b08855b0ab40ba841e855b05d40b582ac8edf14cc2ad4421813e0c3406f81e50ede108413b8b4d162203c477a8b088edf014c046830d01be3fb457b8169161203c45a6904710fa2d4c5a287618c6e4044439439581be2f9a0f2c2ed19f5027e18681fd016e02e40f2809f15de3f94573810f01ce1e645a683a307ce0fac1b98733072a3c9c74185cd84e61de204fc30d0172037c04f8f9f0b9a107c15689370ec2038c6a28bac8ec32e8463e8cea883f107c3b780e304ee1d823b7c2772001107e20f80e301e22f8a20fcba101ce3492156d00301c63fda04fc16f061a07f405a80b901be01941568273067a0b2415487c91ed61e0c77b876f1d22043c3c280e7035a00fc3ca81370ea2027c651841f1d7e324a3c2d03516fd0ab605c80df2006376c3ca8bf318fa39b463341e5861a02ec05c80df011a079457782ad161203c45a684211fda2bdc823887d16a6377c5a2442184e609dc7b98b10872b02ec05c80df0f9221bc15482c906861ba437b8a10855b0c3477a8b1104ee3e147f6877f15ee2cf40ca423d80960c3405785110685079602580df1a7106360c482a1031a079411e839516620ab457380e316110e5611e81e5031a0a840c4896f00a6037c1568be71fda05ac64442ad9eda05ac60c423d831a0a840c480b902ea05a43cd41e5831a04a415081890172005411e8839055a07945d042ad802a0a840c480b9031a069c7a682ad162209dc4b942ad83fa02e406f8129047a108416482a90f923bdc4ff81fd05521f247938129047a20e40d3816b0f0a0ab211ec1a71ada1f3c573879b169e25ca0c6c2a103fa062405a80b901be005411e8395031a2d445f48c2f1a0e043c0788dff1cda353c13b804b03fa01940228f491ea60b243bf80af1dca1d2c2618f1907f637b43198e5907fa37d25f4c1fd1d1a043c6354b518b9a043c7468b31979a038c68345cd981e038c5b6418d854207f400a8189017208f41ca85cd02de063258dc1fd0fa106365a8818d01ce32246ff8fed04ee1dd46a745cd83fa173458d87c91fe20aa21cacb31072a2bba0c6c1fd1eda06325a8cbcd1eda2dfa11ec1a7047a2d447cf8f4d17d206a473b4be984ee30525a8c23d034e35b43c28b4f02de2b9a5a7cf4d02de09dc588478583fa1e6c3c281fd1e9a3cbc16482a90f923bdc1cd8fd51bc11e165e6878516fd1e6e0fe8b3115ee1e161d48fd51e8a0aba11ec1a712e61e146b6823d1e9a40223c2c1fd0fa21e6a11ec973034e35b411e816f0f0925ce0fe8b310fa30ea41ba8f09055d1e1663087852006011479787bd85923d223cdcc2f0352341a3c2cb3115ee0bae1be8fe8847b1f3c5774189854200540c4823d0f0a09fc3cd82eb176e00dc039875f0ed6410a20ec6cb0e810bae1758c1f039210723cdc2eb183e09fc66481a7083a2edc01b81ab00e633cc3ae878702d225ca20ec27f199203e46d3841c85d709fc664803900e61d7c3b5879b05d6410c5db42eb999209fc01c80730ebe1e043cd81951a7e1d743c3903518e23c94186808700ca023407c8f4d05d63bd44428cf3099e073478a8305068636243658db48f3709fc01c80730ebe1ecc0d381ad176e03e46d38f4d015634fc16481f91e611e1611e818919920a8400a8da1060609fc1ba8fcb09ee31c469f82970f0a0c0c13f837509ee34fc01c80730eba1d7c772876b049a07dc3cd827f007201cc3af8781021e369c1758f4d0476069c1b081348f0b307c3c28bb7006e01cc3af876b208606ac0b48cf28f0b0c0c13f837509ee34fc1758ec90f091e6e8228bb689ef07e47bd8ed9049908f60c482a1002a2c7c11e879b061a2c7c07f8cc909ee2edc14d833d0f7a1f424b9d03518e11f461e689388f7b06b40d58c1f02ea33ca3d7c4ef08c513de3d784f7163d1ebe14d8b1e847b00540c48b1f054208f43cdc27709e908f60c48da1002a2c7c07f8cc9054208f43cd8d3f052a1ef23cdc375060607e412687bf1cf63f5463883f302de33ca11ec1891b420a8400a837519920c3c6da823d1a7e1abc3c2c3f319e51abe14a816f071a1a344b944f59cda34fa11ec1d70606021c03281f9049a3b546d48f42832b043c7a94189854200540ca8189047a13d45c8827f0d5d1de60838f7c8d5f00dc17e81fd00e6)) (q (ReplayFast.packedGroup 6 0x116a6abc63708b1355608888029a9f303c2544d458116136c42d4d3f8606077c78a421b84f207e410d4d398bc61772695cd2b0bc617a468b4d2b9c3e179c68a4d29877e0672693c7190e71349608180dc9a3713bc2334d118df2139c2904d0786120b7467dc201057d33ae0358cea99e712bc2568b68889f113c2294cef9e8e16ba675c06f0b1d338e277874099b7041407b8b6e8d5f134c23986af08b1195e20987410cae118a66bc47308b133063308270997b3e0c28440999ebe026265bc0910626037264dc68b1d01200e0318802991f01740194c898c2a31f6396871498e30bd40fd82cb055131ae06d80d118cf09ac00e808298c304740b3444389d6110a62bc1cf1df2056a629c3bf18a30c4c1f34347877e391219fc347019e0cfa624c2a30d56369261dc52b0b2a153a60cc52b183130e62e38f39185f17b460fc859113930662ca8f390a9e30564138898981f14ec2db4c01822e06725f9c6ab0e712fa63d0885497cf106c2a64be58a6a156a5f1c3151b7d110e2078462887710ec00f844297b703ec0574bd780ae1304204843c979b170c2f64bc38a6a15725d6c49b05292e8629a8560972314d4219856096a708c41b84b5182c62d3e3978590969b0d3c5844b458e5e0e422afc5330abd2cf6299855c96630d3c1b84b1f893616ea58dc4330c612c4628a85fc96131cbc0b1839095ff209c3f34af78c1a1a22577c49b0b692b9e41285c7148721542f54a15833216da508c52d1d5620fa4ffc31307d525ce308860f006525be27985ea926f14d42da433986620ce20f8c6cd0d9603740f8851b0bf124ce36680dc83e307c406e487386361b820dac131036921be3f1879e90730adc34547e186960eca3e8c4ed0dc11f3e29685b08f930c4c1df83ee8f8f01944038f0f1daa3c54005824e8f7b022c26e885a8f63023407b80dc8f3718f43ccc8690ef91e5602b80ac87bf0ea41ef44a5894a12a43c2c40909991e0e3c281d50f051e163c28c5103ba335a3c2c1db03ae077c62b478383b2075c64747818ed620023b0c4550d5f3ebc03b45cd80c615c44438e7d02b915a601f806301c615a444185c18f0e1da22b4c1af013114c6309868889eb00f42378455089f3ebc03a444d889a375423d8dc6889b11bc23a8dcc8843012c056441f861e1bdc27486e0874304740ce439b8e4e1d0a1cac2971ee10dee1bb815485d71bd41a142a181fe014469c42958a7616d20f2c117037206720cac0e7008612dc04e4191833a068409285b4831b1d7403b41898c363b3a09cc6570cba1c5209ac30d068502d63948740813f104c2088714808b022417f83a90f8d005600a82a10312037c05c809f008a2c7c07480ed01c233cc6d78bb7142a3c1c05a830d0df2366205ac27903f2307c6d0836706ea09343df87e10741011604f8189016a02dc05c82a1002a04d4679804501c607945db404599e633240328c1f1cda043c0d48d3f03f201140ca877f1f863b943a58e55032614c413b81f9049a093c303834d06ea0dec80e83ac826b05d41508189013e04e45db80e71b5e063466480b70172005460f81ad026a0c3427a810f03f206543bf8fc31dca06447ec824c831b09dc6d94135813e332409c8bb7183e06b401f818901720a8400a8d271b42043c1be8fd50f121e3c3c08ed5026a09341b081f703f234fc14a804f05d208ea09cc175002a0a840c4809f0272332405c8c1f05d62f0c69f804506ce071c0fc816f1e5e31c4164818d206904e613b81391a7d0bae6d08375183e0bac0d383951a7e07e40ca824d1dca1dfa1cac29519821aba175c16f1e9a3cbc6388d3f05923f540fc804506ce063610d87b70f1d04e60e38f4c813f062405b80b901be0a8400a809f01d203b40708139196e338c5c8818d142a30020c6c27f011a00e40c6830d10fa3e1466e875d00f211bc23a8cdb19ca1be426185f30a390636669803903fa063462983751d061eec76a8f1b0eca0aa403c82c9038e02ac0b8805719ca11ec66d418d86fa0434741878d02a904e60c4809f01c203b407480b901be0a8400a813917422f8c0c6827f20290ab613f8e82831b06345e6830d0b9a2db40c68bcd061a00e47c2875d00f2400c186817117ca11ec23a86f917ae2f6c1a18e5f059218cc439418d84fe2c6a09cc189013e03b407480df05420054046813900a609fc0c6830d142a34947fb904710fa34ac3b08d1a831b04e40c4809f01d20a840fe80b9031a1f44683418d83fa3b2416482a90f923bdc7938e8302d23f141cd41398312027c1508015031a09fc186808d01da03a40fe80b50172037c0328139181e349408780391fee411c43e8d2b1a3618dc78c88730f760b243a783fd1a22015c7df4139861a023407681fd016e02e406f8f850eba1dfc3d882ad021e00e403c813910fa0bac1ca81a71b121e6422783a3208e0f9c1c48740872b3d346ab8c6102e211d46b042eb861a02e47c28039021e1dfc03882eb034e3d4a175c30d011a02e406f81f50be60604442850f0f7a02c209cc10f0ad206541b38f49034e04e410f82c9084e02ac02b8e18855b0c340468c451dea21f47f68c1518762fcc01d904700f231242378637187221cc02b844c842b3ea421e418d8312027c07680e9054207f405a80b70172019400a818d1a0e303c69283a9021e00e415787990f92069c7928f270ea2) (q (ReplayFast.packedGroup 6 0x7647ae421b8076086a6abc4e11aad039e07390309a23041c6884d25861a34921cac10707290dee0ed837a854f0bfc153489581e22252448c4dd1121223e26c888e911b077c446488986022222443c067110d3b161458ec4a0d3017483442e181f20b8280fc03f203d330618c8cc0a10f0f64754488380c6220a440c0ff110121d60708874a0a719248294dbf862636fa463c6a5118d3f8e0258fe29c971a0c72547c186221f02842c66b08c5420e31b874ca10306642dc507f8332419a83ec357071d41ee185826e8ee31dc4000800d089d3fce07b8ff2a0f30de47cb5077871a236a83ac0eb0e9941c61fe803d04fe0de403c875d0ffe3b9422a80c704a502de1bc827f021a00e48388155018602dc839c2531db201ca838c03904fe1e3c73d8ed50ec6094c05c80729ec71c4c1c94ec5809e3d8a144c2891d8937266e48184a0df03ec058476189da0c5434286e08e9b1d843a64f9783f209dc1264f4b83fa3d2a6d9c05902a130ce6198cd497272e4c6d98cb894b71c7c38d8ad894af295c7cb8a5a94af1ab43558a56a0db04c460c4099806e0262835c0c7018a09343c6815a884307e4181824c81eb03d42105069852e0b743178201047d419e29a85b6a0cb1c547d490638c2e00ca830c64d0f5d39261038e48a0bf0c0c1ba8eea8133038404c8072a0bb03a4039505b87d602d41f350598c3212643445057807203ac0395055812601ac1c583831d721c5420b80328dbf07fc13846dd8dba036c36f50538e121c3c1488eb9061609aa170c2e11f33015c05547b58c6e3e623b6c76d0f6a0872827c52d0a99413641288550be1411629485908f5700fc3d54ff983f23fe2821c7bb049d36fe1da8dbea07f3d5c7b58d82a06f0dcc629502f9cfa116a814c5450e292e4e0d781a91725408e0ee857102ad40860ed8f9ca03f06bc80f474f811207f43a7501f81c6026a80dc72f072d405601081bd076e06723d5c1af0f552c2e3878560960f14cc2b04b05960a2c2c2358b06a027035c06682df0685027616b809ca02317644288790a01f1dac04e500d85463842804c3c7033d4016075827d05ee216c401875d000601ca801c1fd1da14006336843e9e330bf478c44f784f213da6c7c72f1b1d3ffe008845a9ff701047764ff984ea3eca7e2c7291f8936666cc863a9fef343c2398d129feb20147878e7b1e2a00240ab4ee789c20c1404380411dcd3fc638787090b193fbe0f488aa9fdb19dc33a860b0c613e761818f9c9fd700dc7654f31801a116a0e0c021002e070479883c302a135566aa8cb5035a2e7a6aac1af03522e3a576c78702a92bae24d868895cb07546aa4ae395c62bb457081ab15d52b8e5718ae5035a2bf2571c1af03522b8a7f3c3670c4d1d8600980050ec13f962958eae828b060c0c081451cdd13d61fe84f49fbb09d413c8b289fb707a468f4afb80de01ac0348b5715f615ac5a54fd984aa1e340ae4fd5871a0e4c1ab83ea9f9701bc036806b193e0de46c34f178e763c5c44e4fc580da01ac1f18357072d090612083c9047d3f0e38f8fe71d5d3efe00e82689f731d8c402847308a63ed600380749f670bdc768474d8e9a093a7d7c70f0e2608427d5c2c7078a0b027cfc3fd08da114a7cdc1f91f330c141274f918a0e3e1e806881e8ffb1ff440a4f85840a118a7c1c6551af53df62608f73881212827b8c10f035a064a7b6c7290e853d8675c82689ebb16ac0cb4f5383aa04440ae4f5180c607747a14f4f8a7a3d3620b87149e970bf412a4f4980b610fa7a3c1db02b93d1624982949e6307046004a7794ee1a944eb4f218fd6210c2d74f1f814a129625284c89e1301b4135802901b91b263648f078e4a1d02780c5331df31cbc38a4ef382c61cbc29d85b508861642767c5350be616dc0f28bc297c718347ef8be30d113aee24d84ca9d571834158868a9d231cbc2c34e8d8b8616b273bc1b71d3a1542735c5a51785396602b80b2984f024c0488c269cab1c9475d4b819caa2e042568b7a9cab12bc2588c949c33224c39c4e058ff220ac2a64e038a9e20ac3fc48f58d4a23d2464c6a70e71231e04980910d421a5c4638fdf119137fe2cf8b3c980f024c046851509912e5e1518b9697f3024c04785b8972f02445fc8b97035606b46034b9797f202340488b6303522e5a47ac09301221a6435188f49bc314b42a74db58126023c6da4ddf8fbe20b26dac5350b75331629985a10ab932c601b8072995f32bc6ef88e5004e059c06983e719622372322c6450e2932c64578de11216062c6588399119e0f2446c4cb1811a023c5c5809105aa3312657c8e507a623725fcc08d0122023c5c48caf035e2fe247bc60b0e2923d647b8fdf11e9247e2d185f69227024c0488f2c9197232c48f869f1191232e349869911952446488869b0d2a247a488c9110d26244a604c08d011e2fee6048bfa986730cc0d68bd0981336d460481ad17352fee5fd8cb09beb14942644ded8b8616ba6f0c093011e3f3a6efc3cb1bb723741cc88d89ba31b0c37d4bfb97f606bc5c54db5835206ac5b34db3835a2e926d4c311040e09aa6d3cedb02a9369618581ff051209aa6d0c057015d366637e87010ae5363e0b185330b153636106820f0e29361641e88550bd9360e04482f51e8535ee0ff828d04d535b60e182e70165358e03281f90e95357e26e84010c6e) (ReplayFast.packedGroup 6 0x43da75ec4851d79386670c88229487290c2d6518b8a7a1c52573c59b15ce3a22753c42309f2166c753904e94cb20fc413904e94931c6452449bb88463a224d8c9b10d4a1a5c4dd49b194ca1a644d851898a5a16ba80dc1632035461e2438e98a30b0074018843c98fb182c63e4ded8a5a37b28c1c611044a18c28c0ca170b362822730c1691cc145fe557852d150545ee4f389f10b3627aa8b4c39922d137d60468093019603546fa517981462f5c26184f101b942368bd908d22f145ee8bd8a82a2fb1464264517b94a6165c54d517994fe166452251779eb616fc5215175828e15828b9c53321ed45c62df8aa4a2df45bc70485e91a1945be2f285e31a1145b66858e070bce38321afc35d06be00ca8b5c611042145a61cf8974a1df43bc26551678812128a8b2c35d0c221c528b1c5bf1486390a4dac9b50d2e1a6434989b69e0b018c78251479d462a524ebc9d70d321a4c4ed4f3d9e7a1a5c34c89b89e7b27643528a789d5b1cb479e4acd840608ea53bc5951d59275e56d869f13b126d653b869d0d3e26d24e6c9d70d3e1a6c4e649d7959a1a8c4eb513b83d217b242ec85d227619b489ad0bf13f12a462e18a90a2671c3420e512d8d2e27a2895c72d0c2e1c5242ec69510b9444e02980f9015521761e2885ca197173c2e18a9a90bb217489591329e931c3c3858f48a0ff13e42f54f4984ca199254bc5cf152d23de29a8f4890bb44d4896885d078a451a42ec8f7226a0f1483f90cb086614d42b091630252156c2c984970b6e061c889809322ca42440f487a710ba0e642f885ed0d32267c27988cd06ae133402980330b4218444e087150b8e1ca44ef51658d3227228b1c5150bf23b2426651618e561c527a4c55b178610247a4515f8b4a17d2832c72d20c9457629a805d00b215828adc3570781456629691578a562a528aac7f50bf207841fc512d878a44b28a9c59b084e15328a8c69512ad453e35987190e6d449e1309126a29b0e7c4c648f791ee0f14895914d22770f1489d514d878a23dc8959134a29703dc055512b882e44ac2545149803a393a8a1c5c70e6d4286385874491ef23dc1e29143214227e28a1d14722221a6489fc399133d44f6434863aa1434444850512f8c0a1acc85a48f791ee0f1454586991379422e42c883510561c6c84548f7878a0f1c47b895d21971a6449f508b8a56171c86548f7a25e23dc28a85f90bea44f4249908b01260f140b891430732452434c8921227e287a8a4c8cd227e267a845c0cf0206422c37d51478d32266a8a2c35722831cb41c9513f81ba0f841c683191f421bea47bd143078a44f48a288f713921a6456148f782620f141cc913f2282164c2cd908d14120d5c47b514183d21a647568a1f15460d5c8a0513f83d204c44d7899f0b360d5c89f88f71d5a27028a2c9df0d322b728a1c3c513361a644fc5141a27e23de29d8e910e5e23dc221513f8b4e14ec779872f11ed44f61e2913522772b3c35189d8a1b343641b451398e5e058c2c55135878a44d289bc5150bf144d634a91338d322742892c5150be90cce19d833301b929be8928a6ea2630154059512f878a44b41e2912f14dd3d3620a8f4ca25f0f1489683c5224b1a54892512d882e44ac25144178062007c20b512b81b6034485d866d067944a627680dca24f1cb483e4a6f94de1a8c35089b494df27343528a6ea24b1a6434b89b2882f105c20486310cda08ea891c43d0c61442e88589eaa2430e6450b511fa1fe250288ec6970d2a29ca88dc0fb0159446620b861ca22f0e645055115873e261a85dc4e52175444e2a1819b0b6d44461f1910f8e521d12756c5c71d5944367038df908d637c2885c399141944261cf898ea20f0e64509510592da440e1ce89e0a2031c6456550ff873e24e287ec31b0df543ee3798740a1f310540928205095143de3938714a1eb034425450f38df60cdc33950f189ca17d2877c4a909ca1332548c5c715213a6e85c88d487673a6c1d94a43907a290a876c39f132d43ae318822d0ce943a638e83d90e71439e20b84a8a1cb0f8c7b650e3913a1cda870c7250c16199286ec4ed062a437286fc7250cc9437616380310951161e2d18586a1b704740cf50d98e0a153a86bc1050a493d3e7a784a8a1ab07a40db50d394223a32716c5cf1c59434638c86ad0e6d433e08383449c5b112c71650cd86063f22746c52d1d19432e2a6857308d617aa864c03306be431e29f87149d3314b43e78e990a99431629f8165169d430e02e8440a18303cc7c650bf873e265285ec83b10a542ee27686fa9b9337240c150b98732236a85bc2df0df542d6225863aa1671c7c43650b187ae28c2857c4271d1142b620d84f3099942ae2308664a09b165409881e9209a30ea854c1530ae9429e4118893213142962cb8a5ca1470e6450c50a18732287a84fc437213b08dc318509b92be04c454650998d5a349a62bc06318ad425e2cd8946a12b1a4c56850938b362952848c1e903612fa60f485f117d206c2847c20706220b1a846c59b0b2a292a845c6670dcd422656d869b159d41c618a86e29f2303b47c846578afa195a022c1d7008940c623790708f57038c3d54fb981da3ee27e4c27f1f9134fe0328d3e9a73135469c46af81da1aba6c7c5a11b1d17360ee85cc87bf0bfc1ef4fcd85ee3f3204ec04101391d3e032874e9ebb))))) (q (q (q (ReplayFast.packedGroup 6 0x271c90780ae83770f1c0dd41c7a40e26fc8c741bb87960f340518fe3011a44148e681c7037618c430786110c1a07240be815f0066029c79e41bb8376071c1e68055040617e2896d1350d322f6a7bfc993073e27da5edc96b073e266a106ca5b237d080e28a8bda837706ec1e591e283770f2c90483cd01463f8c0469105239a080c306863100aa482c11d8f6723ee07fc34586c50d8e06ec4e1920c8377126c0578969071e083438581ba840744148e69209079a028c3338fe3011a080c318870f0e221c2430891bd22ae44b47bf80a704d60c5c019815f072146f60b191a5168a464618b826aa2af3f8c90c4203a20a473490483cd0cce3f8c0468055047647dc016861103fe080c90b8ef91eff169c88291eb2212475c8ab919107a20f5c1c68f7f145647bc0a991bca42f44143858eb70a89080e02a823b03fe44147f1921704061cbc90cc5a7037706ec2db5217a20a4424385853b071e169c1e89191a3d6475c89a91910252485c0c281e11871485e34c89c0a3231a648c8521586361b9a909ca3b07a6288a908c3011999483e37991950989483605780d10941482e3068af70d1e08048fd5209879a028c018801f0c1e18c41e5823aa40f0d3c77c51b7893e2bda6e5cb271b9611bc6e95157a36e455a902d1b722ae2a02896d135240a0e7c89652058d2e261a051c3c7014547b64c2898f09f2261a051c6670145476e39691f70e293f1e4d187149eff28bc2e38a2a83870e7c4c240a383860b247e38057014603e4057833d086610bc06b830b061a0f2c0e48ff30bf2015c7f1808d220a47dc106818481470f2c0514f7d880e3e12051c1c305923f1c051897d80ae476a4bbc97707a625f2051c1c305923df405191049b430f647bf4cff858a47ec57b40a38c52070c1648057011a028c21984311b42033407b896923ee3c0488491eb126e47b467f52038dce1bea051c1c30592028c3e08fdf24031a6489a51ff93da406e1cf898a82770f5c51440a38c5e18a40e182c900ae3f8c04680a312d202bc217901b239a47dc4ff8211006647041c4813b030147061c9917982421c5280dc2c900ae25a4057842f011a169c3978163072647348fb4969819e0faa051c62f0c52070c1648fc700ae3f8c0468969203610bc051917908ca42348f59109071a47348fb838f0e1647fc8e0821102be00ca8e0c2c305e60c548e085b523d947fe0468af723fb1b1436380dca2f3023439791cd23ee0e3a80dc1c30592015c6d0843d019e00c415f8fdf1e7925a68ef85a6841b406c2d341c3879a015c10680f9015e130419e83091fbe0c34187842f08663f1c314862f0796070c7f985f912d126fe39790c692d313047f185b923d644148849179137e42342d389691c7547ee34786c7057d08361e6820d1efb2f5c2608da101a23df429a81c30b6d08361e5820c93470d4c1aa8032841b08343178629079a3f1c02b91fb163610bc4d191db9fe617e24d1c057220a47ac20d8fe323fa1ebc0e48ff3030a268c8ed51fd9f8e1bea8bcc08d00ae47348fb872f0e2a14fc019821104c645e48fcc3eb168945e6046858322f1268e294859323f125a64d183d71aa2380459a8da3050a25a28fbc35923ed473603680d7239947ee10683cd1f8e36844e386fa9f8f015c7e349a5935e27242cd89bc9347268c35989a48b0316042bd8714a3f327644ea89a7133626f430287191adb0d2c70249cb82c205f24e3c0cf01a21b9a106c629079a023457b868f0d8a1b1c15f8023041a270e05180dc841b0afc10680311b52015c7f18da1087a03dc1f583cb1ada0724882838f1e021c2c0c285bb0b4a33fc4e189bf1391270e4e589c70b7e270a8fbc35b006547d618c826a837706ec0df8184a00b019480251f393fe0e3a8f8c4f90be147be51b86b31469442688489f0a3db170c54ac5c71529470671d8d691bce38cc7148d9116ae38dc26e863704ea03ac8e051eb93fa0e7c4cc51e98e5e14fc1ad8714a3cf14bc2e78eaea3cb166c51251e3a2f6475c884839f0b362612559c1632272163c29e84628e7b1cf46938ab30b862b028f0c399140d477e0b1838ca3bb1c4c1c751db96a2169a8ecd17b073246068c08a0ca3a7298c547859b1591370e87491d30e7134361f883f319f933fe67f83f107ee343267fcdc307e633fa3b8c0670ee1475e4c4839f13d547561ec91d387ae281a08cc11902361c528e8c11d071901160fe8044a39f0f5c84c51c989f247228e6c06b23970fac1c651c98846166c70e5105a2d244128e3c541094547162138a60a38709647d751c188e61d328dfc719154146e62038464885310a48dc50b58d5242d28dec71b0aea1cda8ddc71b0e3a283a8dcc427148107c60f88740a36f14b42978a7ea36b145c28780dca3671cac38a90638c2a418a8d8d12b006546be21685608aeb3d042ba51ad8e0a16ba8d5c223045e00ca8d4c4850b59469e4fe8399144546963978eb6a3471a8c34a89d8a34344844f85117a22e27a28cfd10713dd40fe17a903ea33b03cc37682fb1d99466e3bb884d0bb133be38d852f0b9e33bc39d4c2f985e1cea8cccd851c8527364e686930d321a544e74a938b86171c54949bf8b8626fa8cbc4930b7146562768f4d0951464e01885449c3729948c44bd9813e11a2257c4231c3a386c2578bd8a323277c60c89c0a31f14f4729518d8a7a) (ReplayFast.packedGroup 6 0x3502721c2f720e938f65678a798d4229e26c3ca1d073227da64fc08f020a3bea636c0f31f612d2e0308f889687024404682f111612bee32a8e5c847708ec1e18e44855b0de41564a1589a615ac7cf47e981220c4406e42c389b21004229420f85860afc10786888b83077481244bfa03e170444143498d0a41c2056c0fb09ca12fc056801f09410716306868a826f04dc46a8903069200e4036806b07320e7c46d88bb07261c4c0e285930fd2248450a8693124d285634a866d122d1fa6036806b07261c4c48687e9124e210636187408fd33f14471925500da01ac1c688f10a020f4450a87e91082498c8198187053e1a3c2428e430b6e242250ac6e911e201bc036880f0eb61a7c4668a150d4e437c48d8e3d0cde106c1168630942b01b403486f10d360c7c48b822d05391dfe361868a8693235401c890d00da01ac03485a7030606040f081291d360e341c983d10692240c0368069073e23f445d8c3b105a1fd43ef83f924c20da22a3c82510150716035806903063a8473741b981d601da09bc903026e00e448680d700da01ac0dc81c50a8e3f5446d4547925a1c6c094859300d23f2c2a388fd0ab223c46368f1708e611ac5a14547925a31b460c41c5a4b624320dcc1370b262434036806b00d205f40f0892d24b617b442988931e720f446369076826f01ac0348181125a24340108017026e054448185c715f649240358cab00da3644034818304fe0de40dc81c519ce2fbc07080371f2904de066806b00d2051c0fa8182807300e42c9806b00d204dc7378182826f00e438590b90b263a84924403991aa49ac85c856524da49742d3925f24da2434037806b00d200e469092651fdd00e62a3806d24da01bc85c925f1b0e01ac64f806916964974496870b019a07d40bb81a718823a6c9158039021a04dc1c68a150efe0f444848787206a33ba92fd0b91d3623c4396844b12354976496890d0e1601bc036806b24be38a46c88cab11fa497444e885922763a84455526da4da42e646a89030e5e42e2936c90d0aca235492d926b8e5242e2934c4e103f23bba933c4850d1149960a3817c9eb7062c7ad526386960eba930c213063e0a726bcc3771af1497e037806d00d636446558e2924ba227484588f0a4bb1c5c39d873706fa18dc46d872d1235496e49685c7120531b6036806b06ee0dd4636525982a2060292bc1310aa54956036806b0e22494e3848392a4a30d2c3aa4d6381ae01b4035834f07860e341c9872907d5063601d8d630319493e2b8844ea49b2094743524b961618c2924c8fd0b2a2432923c3151b1a3eaa7dcc4d31f710f7e0eb83de9f9b0de47e650dd8d0a437204ec0e501393bc60318ef085d70c3c1754ff580c63fd2210c37508413bbe31b8eef0f69491623c803d00e921ee3df876300e60014127444f9f7211cc73d887b0022000c2274ae5810e2b9236dc7250db61d0a921c14d248316942ae49338d9624ca91fc4930b6948f691e8adb0d3a29e291ec6930d2e29ea754c5c31d5148ee34587c10cc948e60468093099548de04780930b7548d60b2858aa46747dc4df523182be0e4a917c16322721c4c5a2522d8e161c3409340a38cda028a915d1cd1d3548665548a630b2e2a3a686cd410b75342e6868dc107ee342a906c3d707f147e638887090721478e30882252317096410850cb87d60e3a32fc65f0e2942b60b191f881470f340514a95a1962a5455742038c22080a20bc35723490726397918a8147199c1e581c90146441485684330996105c8ba8433099a1c2c38787130a6a43bc37983c70d1636a48f9512d83de16942fb41c98cce0f2c0e4859323c607bc2fe8515215907260e490ad0a2a44560f785f8a15b2f6c746c6a5177744544f44a4389e617e20e4d1eb014644248eb81c9225a4834242849b14ca14b42e189c3215a290a532d14d13dd270e5328e8c83933cf48eb910523d6028c30689c317b60f1c0e48ef30b4e2eec760839f064a279c4f484231b993b06352898697773b0490c8203175e0f5c7228bbaa45308ec913c1ff234948961a78c888d8f1b1c8c786faa4471b1c34541c993860722910c44b1551487e21885370ac14876360868aa4371bfc39d52198d4a289a863c72b218d485e1ce899e9ecf1a6450f4d4181263d9a5ddcd511b820b5c5e84baf975e36745e382d11a912ebe5d782cb05ae2eea5d7cbaf059a35024cec3d907ae2672907c3d7075d483657b86f30991482606580d306793be629d8ef8a3df036c904518f86120c3c34549c38c1a0f1c1e5918f1386105c37a91230d1600748dfc309057d07268f791bf0392270a760c05d1d8210f2905c30d06794826068833c81cf010c073520784020b128f7d20b039246fe36290bb15ed463e68391578c1a451e37a868a9ecf10240194d89881242ec25044a7894e183c204863093872bdc30691fb0407007401891228393105c25041bb8cfa0aa2057c4150941028e1e583c70376028c05781c9037f16942b140af8376028c05786310e1e45d2057d105239a06ec051808d1ece02bc30683cd24161a2c20b86c50d8e06fc4e184a0815f06ec05181470ac21c4c02a9105239a47ac88481bb0146199c04685610ac61c2c29985351c8e164c11381ff015e0e3c1e88d89061a1bec2798203041a3c5a0dfc5350ac206fc2db4203a196451c2e38aae815f)) (q (ReplayFast.packedGroup 6 0x1bb497bd2f70a194cae07e8cdb15c24c4c141803b26314ca60b38b58a0d703f407f8fffa5e22d7250ac1ff051609aa4b3c4df16e505664b38b6101fa05ec92c8b7116d20bdc13d83791ffe2d7c3ba8b6f142a20144038e7b1daa0564007824c9fff0de40fc8f9720d61f0c4048f9e92cf0c7c7df8b75088a0c6432782931b5235ec0bd8b6316be0bc45b8816f05962d64140856b0b1e259a7dfd31102de2d649958b651ffe2d84149931102de2d649958b651ffe2d840bd8b7109c203f492c8b691f3e201473d932906e60ddc5b383171f7d4cb61d183ee9fff0bec27082750c6e0de412987bf0f8639ec4048fff02b14cae98884e105422da40bd8b711f3e20144038e7b1daa4cac5b083050c6e0de412a800f02b14cae07e932906e64522994c15b264f07745b953258cf231c45b1532396c24bbc3b6532182de2d6298fc29b16c94c7698882c2a63715c45b9531196e6159c988531981da01da98bc2f916cd4c560ff8240a62711cc2388ae1262305ec5b852f788e6138443b845925ee17245b94fbf9f7e020a8a4c28f2292020a987ce49078a423a986c3ff24b22da2801c08920054c2e0e98b72a613216c768875d000a4172983c08901162d8c5b684e5196d4ab61298eeb1dca0004956427584ea09f45af8ae1260b4c0c3ba8b6ea6074c045708eff01fa4baa980c0f3060a09f497fc4732105459e25e9166a5fb0bdc7688ff903fa2d7c6df8b629f9b3f345ac52fb86364be61f88b66a5ef001c00682fb0dda03cc26980670ef63e3441087f10d2e1ae435d86330c6e2d845b980f30dda143417d85e3112a1cd45b88b5d16ce05ec18b8ae11af62d2c1418b5ea5eb0a2c7dd4c6d96ca0bec079827308e6420c5b086ed09a60a345af803b00ee1d943b387d510420cb43528c6ca5e72da415092f187ee2d92977ce6d25db09dc5af52eb87ee2d72974c30709ae118423185650afe18cc5b98b710e6a077c35e8d39109a21c2973c63707fa138422d4f938aca42145b9852509c61cd40ef8f92a5cb0ed41e68e448c97135c07682870dda0eac03d46458c96191270ecebf1fd92d0620e80dc9437286c5a084731c39286e235846f16a9142e2f3850a9407286c1e98a3293530f641eb8a02934315f42bc8714933b26744d083d31351484e8ea9212a06b161438a4c45a3ee2d12256c4ad188a12c45b744ad896e12b45b64f8781da3e1c81a52e38fa6007c91552e1803e118a96fc10d1de14b763c48f1b054d4b6e0b185a6a5b312b481a867d103a204c24652d780b6054281ac4ad206949660288082a46f10242204c1590063fd400884529807048c0ce4a498e3629221dbc3b712d12ede60a904e972f07a475a4b898a66458245ac01924b122c606581f491474b1c38792368397023404781cb114622c45cb88b491c30a8c049808d0122023c04b8bb71712121c0c588e097272e4c60148b591724ad445a4911984e244296ac43324714b4e966892aa5a3233c3518918a59b1a6c3498919256a248a5cac1ad1729355696688bc97ff35545ff52cf81a60f9a966c39f11b14b2e0658f28a593024404783e322b54b1e04980910d1d4b16299859f0b194b0e0d581eaa583156422052bf8fc6498a7d6c8871f5a3d7295ec6c3216e1dfa585c43316162c6a95dc02f0a824ae60ce85baa56f10b424b84caa56b02440498fdea13b10e484e52b38c22089c58d4f5f8cca1e2c34448759ebe21d2381c7030c4d4ac60868158a55f07e413c8250a55b1d7403947fb8ffe1fea3cac4c30f294aae138829ca5530a6c0c052a78a364a9a849ca8521262af2953c1f30bf94a96309868aa5471b3c34552a18cca4a841bf8714a5430c5c7b0529f823200ca94ec5350aba4a6e60085baa5333634160502b803a40aa94bc4330ab548ce9198032a52b126c8405065a3ee4192949c47f0a8e413a579c1d5039a2bca948c06101d60bd43bb528f8a663a422bac71b0aea1cea3fec3ff091a1ff4215528d9bfe167c02d855a9d2b3a1c2958e94a517058c0c0521d8c264872944c6f50ec14a1e08b811b0b6d4a1628a84c4a5071b042984b8786ea4a0a0d4c1af03522e1a941c30304a5477638591dca5030a2c0ff8385062e09a2841c4e1210549fe3a286dc99670c541634c1389ce119a602c5f5020a17da5c6cb8d035a06a45ce4b8d971a06bc6594bff97fe2daa5fbcbf716c1300e5b88c030356304a5ffcc0d03562ffa5fbcbf7035630123b6cb6916c22dac27081f907fa11b477742199232233c10c88d8813b19f4476404180820b5c3b6809ca4d700ec935527d807601d293dc27d10f549e6015843e82af04440ab52778da60ae434552759b1a0afa939c3bf032149c6327826aa4df103421f526d9b1a3912935c28300e5459e2729166a4bf006c92f5265869a0eba930c4d709c22f723a7c2fd0e9d497e017843e9af30de46bc516f820214947f1851d09ca132a816c0f1205945b68b7916ca4bb081c1888268a4b70c2c1a2524989d6103c234522b820e0a3c0415227801a004c76850f1a0a63694318504389c61afa3a7c74f208542e618c826ea0ef43c42da507582c6060a838c5bf0bd940d6268850880bb01741215025869e489c8de501f8e261c342c547998f3218ea7eac7130b6d3f2e723855a9f631334292849509953e2614f90329df742ec3628688913721a444d4ea180ba) (q (ReplayFast.packedGroup 6 0x4bcc5b68f5701fe4bc27abc4ed01263ff2128c1f901e62d740e782511eae1efa817c96316ce03cc5ae81cf04e609dc1408b6116ca0a8418b80ff2292020c5b4896706e600741fe826b0c662dcc2b8902f02b53efe1508b6907fa0dcc4b380f316ba073c2358455100a3d5e73d931b02b535161bb81f904ee0c0c12689718f7e3c9c73d8f15001205524b1c0f32681157e1bb8b5882b30c3c2ce40f381fa03cc5b58fbf0abe2dd45b3815916ca0a6c3b6c30f1ed103ce07e80f316c20a4c41b801f010503ce0798b670eda03cc5b3824701fa05ec92c808316e22da40b7801f112a2d641c6906106fa076c5ba897108ee2dbc4a787d282b31db498881588abf3efc5ba896316c2351414d8b650abe13a498e8b6e9a8b3efc5ba931101fa35145b2815982b24c826a2c31b1ed1258e07e896312cb0a4c04149638526007418b826b0caa193c5b58fbf16e9231681e815a81e703cc2af476d85360fc45b2455f81fa3bfc5af81f9048e01a465b8b6305fa157c139829b16ca0bc49b682cb049a1eec3df8f1b1cf63d5c1d1876d16d63efc5ba831b01ba4c4404792cf118a2d6c0b190788edb01a407e8cb716c63bfc5af855f05362d9417e81f904e6091c9b6824d0f763c6c638867926de2dd433e8b6d0f163a0429d840f02de05ec2c4455f80d203f465b8b6305fa3bfc5af81f9048e05ec92c808302de2dc45b48019003e00d45ac80dd1a4a0de413b831b16ca0bc41268b7505961eec3b689630f66118410e855f084e2592079c0f316c20a4c32a8c6a81e713ac5b684e716de133c03480fd26de2dd40798b6511020a8414d88951a8903ce18280fd1dfe2db40458b7316de09ec0798b5f03f2091c0b7936d16b2093476a8f50a6df0c6c83084ef005603729b6cb6106f24c82974c3f516b91af65ba86ed09ae03cc31982f301b615949748b5900c6076c9b48b6106222d8c6c1884f0d7a4dae39a8b72a6d3076c031837d1fb23c547918f27001e09527ecc00900163f62974c45f25d13ece04481fd1ff23ecc5af827304fa41445704f5384aa1e347a950c18dda43029b3c1cf03a24d965ac9363870a2d9a8bcc38502ce047c8bc536183f60bf413c824ea6bf041c9ae8b6e9db33b6403b535b820e2dbc9ae80df01fe2b840818b5d26b62d840e7803b01120344067936116d64d7c135827104e60dcc0398e8f0eba0bfc3c38b6702b60dfc1c3856517b14d860818b5d01fe2b840838b6f01be4c6c227535f80620344231535d89aa2dca9adc1cf05fa3f227ebc2f505963f5c7ab53298aca15c4994535983ba074c5ac8b5d02de318457050c5862e00b409190c50e2a26fc3958270a18b00bc01683170cb209c43d790c4a6a31e1c9768373070a056c5ac52ed8c9e1d6283ccf5316b1399626a8e649f7319e41634d4582f62da42638cf316e225fe23b897e929f1594182894f0eea41e45af494f8f7e39ec1bc815a912b013c976484784e63bfc0418b5f003e20dc13b8b60906f195463584628b3b01a407f80dc88070fcc5b341ed88062dcc0f6856716e205c45ae81d31dca4d0c1b9806101be0fcc5b3838516c209fc03d87671042167442d800b0499167606f80d1019a3e9c5b785e7112a1a74283440396e607b42b38b7102e216720f6cb732686018406f883703da11cc5b78cdb020e2d742018b6503a62db40458d4526a20bdc99f8b66906f2dcc42387ff0bc207cc5ae81d30bb216a441b845305860ff45b68b691cae17e241bc1f30b3b2d74239859c88072044423934301a207b4237847316d22dbc20481071cae12f428e86f316ca16a425186e916ea19e444682fb16ce1ae41c2863716c107b60b193430ffe07b45ae84030b3b2dbc08392f08807179c52341ed83c2336c0f681f302e211cc5b885e30ace253c7dc8f9f08a620dc2018e770b394d5e3179314a6ab041c5b7810316ba037c5b48cf3248a11e43b388210a0e4d4e2f38b72a6a3074417c885aa69f2d9414380df20ba49ac01a800516be4c2c3178fb316c207fc1468240a69b022417f8f14a6972dd49a3c4e316e54d0e9a18ae10176031c267816306e64d1c5b784d309a2135c5b58b6d16ea41249248b690c6619849228b610eba09fc7728252a68f4d0c57080bb018e133c0b1934920e70dcc8248c1308c22da4319872d013e00f41c18b6104fe41ca7d3c2f705fa2d947d38b62a687058c0b7934316de4d045b3838107124d1c9a4c96716d54d1e04f87d2a687058c9a153458f162db29a1c4d309a2135c5b58b6d16ea1934924534187e62d72647cfa9191d4cf6036926b00e62d7c01a81ff007a00cc7d48b68a5e74bcc978933d16e54cfe1c28b60a67b0a8467980f109a2179c283881f1e1e0b0c99bc5710ace4cda938c2f305ea0bdc17d8b6316c22dd4103829324e14cee9898b5d25e711ac97953398e66177298ec2f701e613b45b98b6d263a4baa99bcb59265f05cc5b8531d8116134c0339313263a3c3c78a81dd26413186989806716ca03cc141803b00ee1d743ff8ee5265e2d8417b81f9260209345ba837309da2dcc5b68d45058607740ec856516b231845ad532fa6262d940798283007601dc3b388210eca1f543ae87ff265e18cc9988b7509da2dcc5b682c30ae24cd62b38b59266705c45b8533196ca0a0c07982fb18da1bb46d4832d05962d8a997c4cf01e63e3c5b684ed16ea) (ReplayFast.packedGroup 6 0x3ac660c29116c926fe248830387463ee205fc65901822b845ba84e100ce09cc04380be818303cc14d8ffe817f3b2c01d828d16bd02e6179830316ea00b405f80b90c9e09c205cc30316ea02fc327835b06e60c0c5ba80c1017e02e4179802d04d609cc1488b6505ea0be45b18b670d060e141c3871516b204945ad89bf05262b824dfcf950f3b00ec6bd8b5e8607030405f82f3005a1a9c17d8b65060614c43cbc29104d50c0e17d8b65017e0bcc0168303052209a2181c0c106022d8c34382fb16ca0c1c5b3830316d602fc06380c301720bcc085802d06e60d6c1c283870e2a2d642a1812516b61e5c319879d15c238747df8b6e8f3b13d40aa8b691cf6395c834876316de2d7c239927c8f2f09ac6d28273051e2d7c570803b1f290c0e06080bf06062db43cb8b75060e1e745b34797805e00b466086610d020d6c3cb479d804e0bcc010830316da13ac06e80c1017e00bc00d802d06020bec9cc8b6316ca1a1c692879d04e209a43318335057e43248bc817c8f3b0c0c5b684eb01820c045b18687005e0d6c9b74303818202fc242830306b61e745b38385137e2dd417d8b6520a61a224dfc02f0cc24c4429f90c5024d1e761ad80c1017e00bc18382ff16ea2d8c33086830f2f26fc988465f8042009c0808fb68607121406080bf05e600b41388cc10a61030605f830316ea0c045b1908f060e0302181c0bf05e6042c016830309d213bc2768b6f16d62dcc5b6865f04e20dcc3a8879716b215c42e08e7d05851e5e01680bf05e6197c138812107160e145b3924727551d46239933b15c1197e32780be860702fc1798021004e00b406e8303058e2d8c17a8b650c9e1b8419d826a8607009c179802101ba02fc017801b005a0d7c181865904e21b8413586e706760f8c98b8b648cb3196432f4303805e0e8c05f82f3021600b40908543024a2d642548b5b16da0c0c319866116d63eb45b945e7878a39241e0430384e21b9c1f18fab22b502fe5b0830305fa2d9c5b183b516c20bdc5b2802705e602fc2ce8ae106062d9c0108d2516ba4ebc5b782fd16c60c145ba80c7017200bc01682c70d060f9c4ff835b137e297c3678b7302424c445ac924f16d502fe5b0830316ce0bcc05f83eb05fa2d8c18180c1876a2d9a05fc30516ea13b45b684ef16d610045b98021275e2dbc17e8b6305ee2d941818b67018e030c06080bf05e6042c01687330daa0b0416382dd07460efc5af8b5b03f216ac7ae87970f3a1d44428803b0bb62b842f39392a75f0c145ba84e91f4d297e39f86830e29295e2b285e30bce2dc45ae857f01e62dac57084730585293e27686811a9d25969d78b730412082c4d08b71040e00c400e846316ea2d8c1808089270603442758b6d0d2219f43ab896515c11d5e2f184d700c211f47bc829514ae297c527850d0ba61d5a9d7c03108c939960e98e649e930d647a4912a9ea70c142b886371ea54cfe0318065267e2d629d6c4d709c213745b78b6b16da024c43e53ab85fe2d8a9d4c15302f94e9e1f9810316b94e969c1924516d23ea403a847308fa2dac5b890530caa268423253a389ae0c1c78a4d3f81124e0c13f83751d063c9c69f8b72872b0c241ca41b984fa06e29d0d38309e62db425684d10a0d4cde277830f0b3a0064440531f96c207e45b587b50f863c9c404931f266e2dca98fc4e1060a18dc03292e708b62da4006805116e603cc5ae81d31e2a037c077931f0105387614d87750df23872799c30f1e6541e60748074970f03cc5708b6104fe2d8431980f315c211d42708fb5170e3e6c78c8b6716be2d8c18683949f6b1f0c77288090eba115400380789ccf11cc9c184e106023ed40ef81dd03a62d9c5ac8b5d061a41e43198e66a0f30c34239938309c241e4733ce6704e6420c1488b609ccf040c9c1834502e21ba45b885670bc6399c22c50798c6e2d84148838520f53ed6239938309c2019c180808910b61d749d08fb50c6e2d846d28b5f007641e403b4fb581120c04270806727061dec404885b0eba11cc7da53a180ce4e0c3bd880910b61d7423986331f6b3ed443b4f13a706019c07982a116ba2da40e9846b1e254e7e6d4826b16c607dc0ddc30103754e767fa8452a73719545b0539985e60bec2ce8b64a72f41845ba494f81e62d745ac81cf129d4e562bf8b58a70703b40789382a72703cc5ae539184fe1d329c7cf5715c14e3626f8b6b09c6136c9c5cb7516da103c830439585ba0e529c4c6f70a494e1e6c682c68f5b0b1c25483a30f594e1607780eb27072d740798ae0a70303cc7ff537f88ce2daa9bec65504d54dee01d8b5ea6f339f40ad5377909a20129bac57108b10dee3ae878706f54dce7fa8c57011200345b1845b0c6636a29b8c3f516cd0d0616e8340a6df26fc230536da0922da29a0d31b16b14c860418ae0a62313bc23452cf81e62d74201c385080541e66d2828516bd41ae081888498cf09cc1498291051a193c5708b6516be00ec6338b6b08e64c643ae8f2b0ffe41ac63092eaa0d72d9418c86e10cf231c45b187590ec22db4161931b16b240f61c292f898cf00ec32784f309de39746338b690cf211e498c875d1e561fdc6388b630ec22db425684d107fe1232633c31909de1b824b1c293106d09464b18b6704a22d8418b863320d60a4c6334f5781e64baa128c0f316ba01a4128863716ea)))) (q (q (ReplayFast.packedGroup 6 0x19e422d86bf0b9e1ccc996819683af04e45ba80eb004e008405d80dd01be02fc5b08065023a2d6c04380b9021600b426e81d70e660f7c5b586370b7a2d740e687771e86400c774884f16e62d8c7ae83030d7d16f606f80f319b64c4c8418ae087bf02ec017846103ae1ccc09c8b7509ba009c01080bb01ba037c05f8b6100ca04745ad8087017215945b981d90b561ddc42685de83af04e45ba84dd004e008405d80dd01be01145b380bf16c2019408e8b5b010e02e408581d702ca0fbc5b983a303b23b847ae41d783ae2dac09c8b7509ba03ac01380210176037406f804516ce02fc5b0811d16b602e4085802f08d218cc37341d782722dd405f8b610c6e1cfa09cc0eb004e008405d80dd01be01145b380bf16c2019408e8b5b010e048408f80b9005e16f43e586790fde2db409c81d70cc61c5434183ed16c60dcc0b281fd1d061eec7938f1b10263c54157818f07bd075e02281d716cd04e608f8121008a2d9c3e587ef16da16f431981390e7e2daa3f7c68103ae1c523e5c5bd017601145b38121023e191490a473f81d6009c01080bb01ba037c0228b67017e2d8408e8b5b0172042c26c86e796e6019404381d91dd61ddc1b98ee907de0e8c7ae45bd81d6009c01080bb01ba037c0228b67017e2d84032811d16b6021c090811f0172042c017802d0e661cfc38a8b7303b216f45b684db0b561ddc7a1877b1dd2213476a88191eba177c1d1856507be0b1c5b190191d050f7e33c861309224c442008b6a81d702ec090811f005e03ac73c8b6a81d7009c05d80bf16c203ac5ba827516ca167440b40eb817e2d8405d804516ce048408f864501d62d8c1ef86e50dce1bd4379868516ca2dbc5b6827d15c203cc9798b5c87bf047c090802d14be0f7a075c02f023a047c09080bb004e008406e80bf16c2191433180df008a2d9c0328b5b010e02e40eb871516e607643bd881901d62db42dec6810d69075e39f838907d903ae20085ab0f9502ee05f8b6100ca04745ad80870172133c07580bb16c616f44388b6b03ae1fba438c5bd04e602fc5b080eb01762d8c26780d100ca04745ad8087017213ac2778b7316da2dd40ec85ab0ef62064448930d102f09fc57045bd817e2d8407580bb16c6133c0228b67023a2d6c2de8b6b09d613bc5b98b6d16ea076433e87cc8b7b02fc5b080eb01762d8c2678065023a2d6c04380b90b7a1fbe5ba84ed16e62db40ec85ab08021dec40c87cb8cf612422dec4cf023a2d6c05c8b730c6e076480140eb817e2d8408e8b5b02424e0c10b8b6f16ea139c2728b6b16e616f45b686370b561f2c57080eb01d22d945ae817116e211d45c38a4c8f974e0c5b780f316ba03bc0f3ce1d16c9075e13a8b6504fe4bbc57040bb823a2d6c73e84cf01a201145b380bf16c2019408e8b5b010e02e43bb8f431e2a1dec7748ed5109e3c3c40c80bb16ea075c27584e516d62dbc31b81e700261ed4139827516ca1f2c33c8f770d711f2e01683df876a0b1a0f3c4cf08aa21dc238932f15c1075e08e8b5b010e02e426780bf16c201943bb8ee90ef6206405d810b005a2db40eb82c707463d745b941d796da133c04380b900ca1dec40c867915ee075c2d58b7283af133c017801b0922123c1ff84ab087e2da205dc4cf021600b427784ed16d62dcc5b685ab1eba10044df4045817e2d84032811d16b6021c05c810b005a075c05d821707be3ba402284cf09de13b43bd8b6b16e62db440c85ab1eba10041d481e70921011605d8121023e191405d8217023a2d6c04380b903ae02fc5b08065005e047c09086630ef620641ef8ee9021600b45b9804516da16ac7ae83a916c63eac34186790e2a12442008b6b0b0a4c42022cb5b008a1ad62db84a8808b019433c8685008a2d8a331cb7309be136c5b58b6d0bb74c44527903487bf02ec10b811d16b6075c05f8b6100ca021c090811f017200bc3bb8b7309be2dac09c87ae842f008401380df270603742748b6e817704745ad81d7017e2d8405c810b0042009c0168b75042e037c9c180dd16de139c2728b6b16e62db431b87350b560f7c2b38b71017621c440b9043111e079e33c8fab16c502ee9c18b6f16e613945b685ab01763ba442681930bb6079c0b88b5c87bf357c9bb888c842f2dd408e8b5b03ae02fc5b08065010e02e410b93471e861ddc78a8ed5109a3c3c1ef85650cc62dac31b845b00263e8a331c565023a2d6c0eb802f0afe2dcc5b887351a7208f45b743df823a2d6c04380b903ae02fc5b08065268e3d0c4278ed5005e2dcc1ef863708ca2daa1efc735017e2d8405c802d208619e47d58b631e960dcc1ef421796ea02fc5b08065023a00bc31982170e561cb41ef866309ae13845b787d316d5198e33c863316ea2d6c0eb808701723d0c427936b0d7d0f7e08e8b5b017e2d8408f80b9005a3eac5b1837507bd085e3198b75023a2d6c0eb83d1017e2d840328121023e02e400d802d0e2a184c3058fab16c60f040fe83a90cc60a9c1649347200609cc11f8b5f042e2dcc3a487351465198e04380b902161f2c78d8ee90ee6065c27084dd0b522dac7408b6c87bf075c1e88065010e0a7c1d48f4b078228143df8f270fde3c5435a83de817f057c090811f005a09c405f8b6b0cb7196c3318714817f048408f802d04e209a408e8b5b017203045708e49017e39f60ec8b729c93) (q (ReplayFast.packedGroup 6 0x2d9205fc11d16c200b45b380bf03364e145b2830b0b7a097e319879683372d9c0758b6b021601145ac80bf0b821e444048ef7023a2d840ee857101822d6c0918063017200b4791934d001a2d8c22d83110c66066c1388b7507222d143948735120d085e3198f30823b0f7c12f8b6501d62dac10b8b750c6e04740228b5903ba15c405c810b0b7a3f64791411d81d62dac0228b5902160c241868b6316ce0df408e85c0842f097c5b2804516b207740758b6b0ae202e4085830f042e200c0cdc0c116b600bc016808901162d8c0cd8b6c84bf01145ac81dd01d62dac2b880b902164e1412f8ae101e62d742e68b75100600b4044808b16c62db42af8685196517369c2804516b207740758b6b0ae202e413ac63704ea05722afc0c116b60efc9b8425fa70a097a0cdc4ed0d0a0b1c0cd84a884bf01145ac80b903af07747e4415d8f8e489c22d40c182ba075c5ba80c116c201145ac81d50172009c187821704be16747e48ae084bf075c5ba804516b2075404380eb16d6018c05c84cf09da13a43bd8b6d16e62dbc40484010ae21d44229415d808a2d640608b6106f203ac5b5896716ca4e140ae41d781822d840228b5903aa021c0758b6b017218dc27085cd0bb62d949c281d70abe2b841be825f16cd176e2e680eb16d603045b0804516b20c241868b6316ce07f41be8f5316e517360758b6b01822d8431b804516b217341bc85bc8b9b01145ac80c116c20de42af45bd81d62dac0228b590216008401380df270603745b784e516e617345b640c1805a03042de938516ca0c2c3cb45bd8b7a01145ac85db062e2d9c1bb815c8bb7021c0228b5903aa02e403180c10b7a1ddc73d80eb16d6042c016865104e116f60759348818303ac5b5802d0b7a0c5c2ed80c104d20dcc4b3815c8183177c5b285bd062e176c0228b5903aa021c0758b6b00c602e43278b75018213841468ae110b62d7c3ae926a8bbf00b42ef82911c9d177e043804516b2075405c85bd062e176c03180eb16d6177c5b784d30eee39ec085865186e619162e08b728bbf16f418b82910ef1176e31980eb16d601145ac810b0042009c01680df27064e1406e8b6f16ca13941488e4f16e62db41b985cc8b7b01140c3922d005a16f49c28b650522393c1ad83908b7b2d9c3278b75017e157e0758b6b09c205760758b6b008a2d6404381d5021602e498d8f2281d70574075939a87df139c5b743df808a0de45ac425f861a0c4c5b28b63270a09f480140eb808a2d641bc80ea82bb00bc23180eb06e601145ac802d01b609c41bc8b6081d703ac5b9804516b2133c0ee84e716de4e0c08580b909d62db40458ef081d701145ac80b9005e006c23084630aca18cc1ef8b6f01d62b84079865f02022d7404181cf04e6097c4628b6081d703ac5b2802f08c214fc2b28463008a2d640858b7303ba057473d93850c6601145ac80b924f62d8432d866102462dd45ad84e315c903ae1ef8b6f0042009c07581071e664d2a1efcb73270600bc231863308c214fc2b2804516b202e408581dd09aa3c8c0438fd916b62d84091865a860701dc002824c81d701145ac810b005e03ac185830d06122d845b38b6308c2118c2b286331e8e04763c68f4a81d701145ac80b9021600bc010802701ba037c0818b5d039e3bc40438b5b0246049473c40bf808a157a032c4eb16e616ac5b640458172042c017811d023e04845ad8087008a02fc0758b75061e0c6c18a831916ca2d9c5b18b61270a0ea403283df06062dac5b985db16da3d7426d8ee0860701140758b75061e2d9418c8b6104f60c6c5b3831516c6222c02280eb16ea0c645b08065023a2d6c18d8b67062a2d8c1d481fd061e2d949c280bf01b6021c05c810b005e1eec7938f1b1dc63c54157819709b219e418143df81d62dd4090811f0c8903ae02280eb16ca0c34184830b16ce2d8c5b083df0f760fbc31983751e950fbe1ef87bb008a03ac5b2830b16c20c345b3830916c60fbc5b5837511110fbe02280db1ee90f7e08e8b5b008a03ac5b2830d16ce0c245b183a906162d840fe80bf01b602e4085802f1e363b8c15781970cf219f4181c5a909522db2075c04501d62d8418b92f881d70114067801b01d609cc13e932081d74e1405f804501b604745ad8087017200bc5b984e301d62b840eb8b6b20964e148018b630626417c5b341d7a70a18dc7fc930516bd03ae05f8065023a2d6c04380b91e863b540758b6b0f6a04e60028eca81d7011406d8121023e00bc73c40bf823a02ee73e8b5a808b04745ad8e7d004e008405d80dd03ae2d7466d813916ea41ac5b284d701d6037c0228b67017e2d8408e8b5b010e0c0c97e41d782722dd49a3811d16b6073418181d716da04e45ba80eb004e008405d80dd01be02fc5b08065010e02e4085802f005a1ddc7a18ee9109e0f7c80186bf16c619e43d6430386062dac05d802f20950f7e08e8b5b039a02ec1818b6b005e1ccc82580bf16c2019408e8b5b010e02e401380210176037406f87771dd20c0c5b581d716da03ac0228b670242047c085802f1dd6400c1b98b6307de0e8c0cb85a909521a1c38a85850ca211a2181c1d716da04e45ba80eb004e008405d80dd01be01145b380bf16c2019408e8b5b010e048405c810b005e18dc27085bd16ba07343bb8f431dd61f1c7688ee9109e2dcc35a83730026) (ReplayFast.packedGroup 6 0x19f427984dd007a11e425683ff0ffa4b6430f8670843b09e40fc803b263208742e0c7b70ec90fbe03780dd0056118a0cdc2910616066c31982911b522d8c2e08b7506163c241f78b6b01e62b8433fce6716e51706148830b1ed10fbe18580f315c2177c1f744e3a55e00ec76c43039d7209aa165d17916cd0946165832c82b3020c63592e081e703cc5ae815905364bc20f3c4d3039e11c42b581e7001a30520f3c471060505669c080f316ba4b2c0f38b6f270619fc5ac81cf00c603fc0ac8b7509ae39b40418b5f003e05fc1288b6b106e2d841bc830512e23e5a128c1e716de19fc5ac844504a240bc98f415983ce2dbc0798b5d266e05645b592f316d9079e0f380b916ea19fc5ac80f316ba04045b984e30eea2d7c0e7806300d24e1493886870b820a4c5b083791f2e35147938b67260e3c522e0c0b916ea19fc0808083003e1f4c41b85c08d0f49c49c280b916ea19fc5ac80f316ba2dcc27181cf16d61a1c2b8801d00a23fd45b492e707fa2d8422d82930c664dcc1b9826c8cff03cc5ae867f0d691a1e05c8b750eea2d7c080808304e60a4c98f467f81e62d7498586870cfe2dca343c6bf01e62d745b692f316d615fc3438b708cff3d5c5b282a116d203cc14d92cb0cfe13cc35f815916ea1ac42bf8881081e2dc42fd883708ee260444a8b608d6313547ab8b6505422da433f938309e61afc2b280f316d611ac1fe8453100a3c3c426881f0bba143435686b11e2605cc2fd88ea82b313b40ac46bf81e605cc5b886bf0dbe2dac5b7867f08e22dcc2fd8567148d1b7e35f804502ce05cc5b880f316ba4bc405c8b750eea2d7c15092cf26451afe0b98b7101e62d743c586870d6b2dbc1fb81e68d0f2db42798f5716ca0a6c15080ff16d2131c679884712fd19fe079935316b90c0e0e7856b273909460b98b5906063c3c12893808623134c235900684a3134c15080ff1cda45245b48b5f06e611ac1fe902f04a21152181c17316b20a4c0798b5d25e62db4049806706223d5c5b2859d01fe452463586331f7d0bfe5b58b6105fe2d7c33f8b7526024e3a17fc2f700ce4e0c26780d1008a4c0c5ba84ed16da2dcc04584010ea20bfc7a1885b1e2a3b543ae8f0f08a64ca41b983031dfe2b8217fc1d303ba2d745ac80f305fe2b8416188090ece01ea33fc2f7063e13b45b68b730ea2022c9c184cf263a2b8401d8c61169615be0e98b5c874b0c7c5ba84ed16da2dcc3a88401011607dc0339383099e011412381ff040e2d7c5b182f505964d647a18f15207e3dac7878c7108a6115433f93290ade15b42b8879b16b20e949b1466383ba077c9b245df8bbe13bc148896526f9177e32f85de86234e0c18b831106322d9c5b18b7503b602249d1465f8cbe0a4483d465f9b4a2d7c01d810316ba041c5b7806101be4d9c142807305223c946d4935d16c64d349ad93648cb707dc7eb8b628cb32d7c06880cf16ca196437087612649196606f86e90a1a19462f18b7280ef00ec06f907900ee2d74141810316c9176e13e93851e4a01ea2e6c407270a143437693968b83253c5b045bd8c1a18c21efc3190c9e3c2205cc0b909e60f7c2afccdb1ffd0f7e5b286f309d2157c97d85c101ba02445b185bd16c2193c1ef86e08b7b09ec5b892fb270a1bcc27485cd1dca1d741fb8b5d01e616f22e6cf191d0618cc1bc86e116b20f7c44245bd95c201ec23d847516d22dac20390608abf1bcc274852516ca17cc97540bf9f9a2b8205cc6f309d2041c2af86331c3a193c3268ae116c22dac03085210a4a09fc05c8b710be62dcc5ae938d03a603a427a8b69097a2db42e6808b16b24c240358fa6817309fc23a80b916d212f45b684d9080211547da88091e321d9c5b18079072a4dea05cc03d07fa09fc818807916b21d7403587ff017e02e422a455f89d2041c18785df16c2107c37985bd0a4a17cc5b98b5d03a6176c57085cd16b201ac2af45df85223c222edc59d05363ca22e6c0e91f923e9c17e901316c516f62de85c180d201ac0c045bd8de6107c2afc0bf07bf4ad433742ff8ace4cca12fc0610eb21b7c5b18b5f01120bfc01d8eca823b0c2c08e8b6b04d618cc3278b75275a13d49c1819b8ef22dba08ec30b26f903ae79586a7062e04745b1867d01d62dac32a8f8316be31c45b2829104d600a44b2887d16dd047626e86a7090a04745b282911b5214c4987411d840e022c0229385023a1d641c2933f16b2216c0ea8b5b024b4b94694411d8ffe18cc32a86490ca62dac200845b0aca45e45ac888716e503ae18b83d10802019c40887f70ffe3cac26e808b111e19f4075938518e2216c5af8d7b051a3b1c31983850d7e116c5ac81d519dd03ae26e87f7080219f4246881116ca03ac319869d0d7103ae14883171e5635ec83d939f16be0e141648b5926b60cf2060c1a516b502fe0838f328173011401480190056024c5b684d916d619347c2404581d62dac4b38b73005a04745b080bf062e066c1b98269008a4e14660404581822d6c05f819b06e600b408e8b61062e09c409281230cb2097c5b18089008a2d640ee80eb16d615c405c810b1005097e78387c8833704745b080bf062e01145ac81dd01d62dac2b880c116b6049409180b9021600b42e087911012066c7918089011600345b18b6d08b60efc319908f04e21a1c1c38714833700b49c285bd04be))) (q (ReplayFast.packedGroup 6 0x66c5b3831b03ae086c5ac8885011e02ea10dc31b03aa073c5ad8b5d011e405406e41d781d62d8404484d301e62b84239809d05ee09f49c2815d80c205720cdc0eb16c207f40cd415d90b605720cdc0f315c211cc04e80eb16c20bdc13e938503360934772815c833703ac1ba8b6081d703ac18b8b67031b0fc404e411383ae48748b340eb80da02740798ae102262dbc77e8b6d031a2dac14380ea831b044c5b7806d09ce03740158655047903ae5b9811316de02740798ae101d611d405c8b7116ea06340e981dd16ba05c45ac418d85f6100426c808b270a03cc5708061008a3c54787818d110e116c5ac903d2651063617d938501e62b8403087bd0eba18cc6bd926b16bd03ae26c808b02262dbc04e938501e62b8405c8b7505f603ac3a98b4b0c661e72075c0f315c2077c5b380eb02bb1d7403d4113813a0c7c0798ae102262dac0ae86330c9e2dd463682fb0dda0634143938501e62b840cd8035000e00f401d887716d22d7c403862f03fe1f5411f82c90659063637684d301e62b8423993850eba1d9c3ff882125ed05760898b6b013a0c7c0798ae11af62d7c01d828303361d943ea933102ba09ac1d28f0882bb044c5b5809d063e35ec5af80f315c20a0c01d819b0eca1f549988b75270a319c374818d02ba2d8a0c6c2f504a10576036809d063e03cc57087e925e231845ae4113813a4e140798ae100c219547c18b5f16e600ec14184d502262dd44b282fb04e2198c2218b6d01163b2a089c65509de0fba04ec0f315c22d9404e815d16de044c5b0830b0caa177a089c0f315c209fc0ae8b6f16ca0274037811301e62b840c68b5f043a2d8c78c87bb1e3609e410d8b6d01260374187830d16ea2d9c26b8d3e843706345af821d16c62d940898f190f763c6c13c821b02ba2dbc04e806f01e62b8424284d11a7e2d9c18680dd116e191c326869116ea19f445c427983fa086c5b2809d01b613ac2778b6d16ea3dbc0dd421d843605745b78b65013a01bc0798ae11f4a087483484eb0dd22da45b6803d08f23e1a0c6c15d16de2d9404e806f022603cc0c68ae0843705745b78b65013a01bc08980f315c209cc14b829116be2d840c6c18d0eba3b949b08f9b16c62dd42778fa4831b03cc57093831ef505765b2809d00de044c0798ae101721be42738d1116ea3e942928b63060205745b081fd031a09cc14b824f16be1eec772803b1e361d7482e8b5d0be62dc403c847b16d212f45b682d30375063604e84e702ba2d840378fa516c607f437c80b916ea044c1a2833f061a0b245b3818d0f761efc78d884d03762db43c5856508862dd43238c9b0b5222345b9418d81e60a54570415d85220c2c32a8f08813b027437c815d16c20a4492d415d813a1be40c68b6b01e62b840ae8b6d03ae2da42378b6b031a027437c815d16da075c5b483fd01722dd40d2821a83af12f4290415d96d6027405c8b7509c21be40c6811301e62b84200815d01d22d740eb84551002086c78d8273068a0cfc18482c916c607f40dd421b89c23bbc93481fd16be0e545b141d781e62b8423a85250be62dc20aec08b013a02e45ba830516d6138437c818d022603cc5708045034a1d3423a852516e217cc5b98b5d03a63bac0ae8373265102760c68b6b022603cc5708b6f270611cc269821b16da3e3c787881f013a2d8c0488fa116c20b7437486f50a122dd4679830503ae41a413c8b5e813b0a7c10d8b6d16d603cc5708b6f08e606341758b610522414c1ef8fa10d2202745ba42eb822603cc5708f8f100e3b5414ac27f1e31086e5b58b6f09a603cc57084732706063408980931f422d8410d82dd052a2d8a16ec11301e62b841848fa506860d1403582dd04e62d645af837909c50a5617e9390843b0c241a0421b831a024c7d08b6116de2dac0798ae10dea2dd4182827f03af03cc570938325fd06960798816831b044c5b5818d23de044c0c680db01e62b843b6877916ea2dbc16f867f16c506360798ae104e60a5c1488b5f16c200ec0c68b751f361f0c77288090eba41745ae819b16de13945b98b6d110e4cd46af419b88e64c620c6c0f315c200ec02280b916de2dcc9c186af08e64ca41b984e2822703cc570819b16c219c4139829716be00ec0d28b6b0c6e18e431a8b7501721bd41758b6f05924e0c23984d3043a4c645b9875d0ebe1ffc77287f70f66108410d8b6706c6075c2768b6d01161004161818d0ada15c438384910225075e31b8b75061e18cc370867908a20b7c5b141a58c6606945b78d111cbe110c26541a581e62b84338829716be00ec139819b16c218cc9c18687099e13ac2778b7316da2dd4182848d16d2101c2328295034a11f45b8857f03ae2d620d2c08b270603cc570804526322d2c3ae81dd03b2077c3ff8b5916b62d9c2c2858314ae15fc0d283bd0aba3e4438a84ab0c5210ea246c4f308f212b47c383ff26321aa43ae87f709191a1e0798ae10ce20a5c5af803b03362d8413986331cba2da423c93190eba3b942108b67061a0fba248c6950b561242338c19b16c218cc3b68b750c6e2dac221867116de344472f84ca8ce319c418482df06790eae23e85e307564c62338d3830eda2dd40cd8b610c6e2dac319844316da1374045830501e62b845b181fd0cfa19c45b484071cba11948f78b7305921a340dd87571ed62dc47a893948ce3) (q (ReplayFast.packedGroup 6 0x2d9404e8b6105ee03cc570800b01be09f48418b750ece20847728f2b019e03340228b6f09a63e7c721845316d218cc0038013049a1964750820116c60dd45b3845116e61a4c1d5400d81761d745b2809d16c20bdc079803d0aca002c5b9800d02ba05c408440c581761d745b2809d16c20bdc01e856501e62b842398b6f02ba00345b940bb81e62b845b2809d16c209f400580df00f611cc2af409d807a002c0678163013a2dac2c185851d721954138409d807a058c5b2800b01be033c0798ae1013a1d749358b5f03fe02e61468268813b00f40b18b650aca2dcc04e82fb05ea2dd49768b62813b03cc5708b65050e3cac00580cf013a2d9c00686331af61d64138865b16bd003626f87ff0016037c0798ae100c2116422d8473001a336c2b7885a813b137c3ff800b01be033c0798ae100c2077c42d821704bd00f6022816701722d9401e903d16c100f605c8b65007a2dac02281670016037c0798ae104fa02ec0ae8b6f08e6027205dc0b916ca0bdc0798ae104fa00f45b5804502ce4d0c1b9800b01be13d43a68253255a2da42398ee5017a336c3ae934f16b902e601e8b6b008a059c00580df01e62b840838b6f08e601945b3838516c209fc04ec07b03da1d72032d3a7001500f602281672686002c06880f315c200f40b8904900ca04249aa934480cb01140b3800b01be034406680f315c2041c8398b650fa6304c7d382f90c2a1cb41658b60807b002c079803d19b6061201ec00b01e600f40328b64807b00f45ba80f315c22dc423e804502ce4d0c00580df050e01ec3b388210ca217345b4864d24924e8201ecb71013a00f45b2409d81e6002c032c103030900f60798ae108fa1944325400b81e62b8404e80bb16d602e45b7800b007a13bc5b98b7503a607745ae8b5902e22dc423e85e30c9500f605d8b6b01e62b840758b61001600f45ac81db16ce01bc65b8b6300ca1d7477282ac807b00f405c8b6f017e02ec5b5806f013a03ac5b082f701e62b8413e804502ce0dcc032875d1dca3a0c126825316c6001431980912492311c06e8b6d16d20c542468b7480cb00f405c8b6f01762dac0798ae1013a03ac5b0827d01824db201ec0b916de02ec5b5806f01e62b8404e80eb16c209f49c2818d16ce32dc5b1803d0c663c64772875d00ca15fc8138b7080cb086c005403d8016086c05c8b6f017e02ec5b580eb16c202749c280f315c215fc5b88b7308fa178c22185db16da207c28385cd19e5002e05c8b6f017e02ec5b5806f013a03ac5b082f701e62b8413e9385018a2d8c0328b69007a11e40608b4b0eba022c0058ee516da09342758cb706ea2d9a032c0c516c6024405c8b6f017e02ec5b5806f013a03ac5b082f701e62b849c28061080e019478a808b16da13ac65b80dd16ce0c5408986bd0f15044e05d8b6b01162db42758e5c80cb03145b1809101722dbc05d8b6b00de02740328463196e03742308b67062a1af2032cf2701762dac2758b6d011601942328633027101960798ae100c202749c280bf01d62d8417b80bb16d613ac5b6808b0ee63b8c13e80db018a2d8c0c68b6702261ccc1f689ff06e60e8c1df824d16b6003c03281968227159404e80eb16c20bdc9c280f315c2018405f80bb16d613ac5b6808b0ef61fc4428827d01722dbc2778b750dda3b341648b7301b603145b18d390d762dc433c85790afa4a62062c0b916de02fc05d8b6b013a03ac5b082f701e62b8413e938500c202240fe90031b063c543198f6b109e3c940608b69080e110c3d7846316da2dd406d867d0dda0abc35d83d70f9a2d9a060c03d08f24c6205cc0b901762dac0798ae1013a03ac5b0827d270a03043198e5f16d200f40628f811029031605d8b6b09ce0304319846307f603145b68b7500de066c0898cb716c6011444885a916e6074c0ec8b5d16b606f40cf40c1818a2db45ba80bb16d6139c037819b022632dc5b1867d01d62d840fe80bf013a0bdc0798ae104fa011478c87bb0f863c6c40987f1055e1ae41d186e90a4212ac24785a9031e03020cdc0c516da022c09c809d01d62d8417b9385018a2db404580f315c2018405f80bb16d609f43198e5f16d200f47654139817e02740758b6105ee03cc570827d270a018409c8ed082272d9c0ef8b72818b02ec5b584430c6603ac05d8b6b00de3bf404e831f16ea031418e8b67081e024c27380bf16c20bdc9c280450f1639fc2b2936916b2160c6c68749006600d40628b6701762dac3c580bf013a4e140758b6105ee2dcc39a81df081e139c0798ae104fa0184765887b117e21347c940c581762dac20784e7017e01bc0798ae1013a03ac5b0827d270a32dc5b187d3088618cc0898f191f662da4772803d0eba06e423d8b710afe086a05fd38d16e502ee02280bb018a02fc0cd85652686059a05dc0eb16c202ec5b7815d01e62b8404e827d05ee075c9c2874d08ea2dc49858b5d02e2086e9938b5883af03ac5b080bb16de057404e82f701e62b8413e9385008a02fc0cd856502ce0dcc956415d8c6e05720cdc96701762dbc04e80eb16c20bdc9c2827502bb02e45ba40bf813a03ac5b080f3017d02ee222809d01d62d8417b80f315c209f49c2930105fe11cc2698b7501762d8c048831501ba01ac5ac819b114205720cdc1db04362d9a05dc0eb16c203cc570809d04fa4c045ba844505fe) (ReplayFast.packedGroup 6 0x192165c64f21710b0e39286d90e810b0638f882f10c6366215bc897055f1f9441e91ad075d0ab65c08c92852b027c230428980b6032207bc0f7016109e602b80c884eb0ca43a2426f862e0f9a12fc5fb09ce163a12ac14d0aba1c4c29b853923560dc2129c34f244a46c2128cc011f9d093e029911a833f045c0cf424d813e119210ec5430a82394a10dc2611d6e058c389858a842f1b0c1cd4209a3aa288a0f6c5ed217a16b20ebc5c31b0a16ba0e9ca95159106f6504839913cd06e601882bf058a0c5482c41a589363cb20cdc02d003608fa0cbc6c30e85063e21a8560831b0d3c0a4837082bb0d3c09c8b0880b30164027818082730f0c1f54125869e469208ec2f1078a43742644113812601b418c912881e716fc55340eb955a2a4c55c40c58e161c4c1c840c18896190a05fca1b08f22d2205ec6130c1a19ba05dc08505ea0b3476640b995ee49bc344409d883a4a9c06e403d80da00f2045c6cd07cd01ee299929680ef0adc347407589361a3a032c0ab019e03ec29382c0808b1314009c4cb001b03ec055400b952a1cda003c7110e120e3a002cceb026d000e36e86e509da1a3a000c00716b203cc9d48001018e002c0798ae102062d9417b82f916c22d9c002800d0506000c5af40058002002c0818b6505f22d9c17a8b6305f62dd417b8b610186001c5ac800516d6004c3ae931b26a1004e0058cdb01e62b840818b65000a2dac23980df00f5001600082f916ce0bd45b182fb16ea0bdc5b080c30016037c06880cb01e62b8402286610f8a0dfc1c38bd90aca4cf49a8875c800302fc00040038016033c0ff827304d61cb406680cb01e62b84022837f191e0a1c5b4811d16c9000600580cd019603cc5708045000200145b0800304e600341bf8387050e0a145b28b5f03fe00f408e8b68801b09cc0038b590016037c06780f315c209bc7638b5f05062d9408381030caa2dbc5ae8b6b2682113a001c00d000200145b08013000e2d6400580df01e62b840308ecb000600ec7788b5f06e60192009c0450112021c5b18b5b040e0492002c1a50002001c5ac8013264e0012006c007043500160068b65034a001c5ac800b01be03440798ae100c2216c78a8ecb200a1d7479380050aca01ec127844b0c664dfa009c00716b2002c06f80f315c2022404380bd16c62d6c81b8edc801b001c5ac800b01be03cc570810316ba073c7e44001800e2d6400580df01a203cc570806116ce076c0008b65020e2dbc0068b6106fa13dc0098b5e801b001c5ac80f315c2002c0008b6502062d740068b6701be0a245af803b00ea3a3c039800906f501d60798ae105122d7c01d800b0cbe001c5ac810716de076c06f806104e6393c92e820916c6194c9a68f252749000600680f315c20004141827d00ee2d7c0ff8b608003002c06f80f315c2001c5ac8b6703b600047ce8b60800300340798ae1000200ec5af806583fe002c06780b88003001c5ac8b6703b603cc57080610016037c765800d16ce001c5ac8089000200245b1806516be080403b837b00e901de00580cf01e62b84139827d04d22d8203ac00b01be03cc0398ae080cb2d9c0798ae10012001c5ac81db0016037c1bb80ba801b001c5ac8b6703b6002c06f80cd01e62b840228373001a2d840328089011600245b18b6d040e01d45b48ea116be01dc5b7810701762d9203bc04501122d8c103808b16da002c0668ea116be00241b9800716b2034407984f3013a2d9408480770eba1e1c7a38565209219145b540778016034499580768177055476d926a813b001c00580f3020605f203ac065001200041b9800716b2076c00580df01e62b8404e8b65020e2dbc23c8da700e902760328009000e2d640ed800b013a336c974409d86e6001c5ac8aed01e62b843ae8287018101960038b5903b603cc570837300ca3c0c5b2407795f62daa01ec1ff191d004e009885b1e2a3bc43ae8f270006003c922807504aa2da423986331cba2daa009c00b020e2dbc0038b5901be03cc570808900122d8c0aa90691cf62da43b19244801b001c123838c800f001c0b1803c800f001c01e800b01e62b840068b610cbe1cac03b400d8016001c081803d01e6004c00687ff0016001c0818b5d020e2dbc01e856501be03cc570847309a6355c161845916ea2db4319928916c60bf4985877080ef00343ff800b000e041c5b7803d0aca033c0798ae10cbe0a243198b5f007601dc7b0858316d64d7c66b4077801603cc57080070cbe18cc0838b6f020600f42b282730d5e004e0c2857f16d500360058007020e2dbc01e80df01e62b843ae800d16c2197c395801316e215fc2bd8b6b1d7211cc03b8e4f04e601ea03bc00b000e040c5ae800d08062d82009c03d001603cc5708007001a2d8432f872b0eba041c5b780df019a032c022847d00ee49145af8b69051207fc1c18c8e801b1d740798ae104fe002c003810716de00f406f80f315c2409c5b8857f16d611cc03d4007807a001c5b5857f16e203cc570801308fa00345b74013807a001c5b58b730afe2dc40798ae116ca02745b0800b01be176c40f800d16de13542f185070a1a173467986ed271500365b2800b020a4baa003cb65013a2d8417b80f315c209f401e856501761d743ff8ee5018a001c0ae824f0026115a003c00d16e200f42b280bb0eba1ffc06282c316da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d45fa87071ee246945c183170f61012e2b28ceb0b1e139c65b873f05ea39c4242868f04a20f341e482c903aa055c3c487911cf63c6c3d988510e6a03d40c98ae5011203945ab8bef02ea012c04182ef189a09cc76b874c832713742448e3b0556176c0c588a681eb055c3c48ee303aa04440c980f509ba38ec2ed8019004e23ec46881510262313207ac1570f12204c73d81d505ea2b9404480e516ae2fbc07a857b0956387c1ff848a8e7f36dc63985d983b21cfa04cc5a30bee17841288565079a026405682e707e217623a6cd6918d21cfe2d584db2022055a39bcdb11ac232940fd92dd02ad17667068e011b4607642d584db0bb2212c4268ef70112055c59a816f191902662d18ceb0bee30140c385e104a2159416483f11c1a076404c8c8d0b1e39c40ab840f0f22380442887358b56136c2ec409997a205a40b78c33166a0a1c04c470799561bf62d5919e8dcf0884115803284971744125440f9dfa103c74082b10d161b4c11e4061810e16ac26d919b15ca018457c46df9d0a4b5a35fc72f1da6311235ec32f22091aee0708cb08d7317d42ed85f68d6b07842fb46b187a21012354d21b241d19fe4ff82f08cfb0f4c9324657a1da27ea325c99107530e7c4f9425184a21cbc1e683c5181e0e841d48c030721172e34a91348b131a6c2b7c693159d0ea612883cd078a303c1d083a90e5e0fac18b8c0307250ea629d8f79181e19f42c485b509da0e8432b8b4e84a30f1432c856f07320f141e483cd04a20ea433f853b0b46288c4a191a1221604c4325865e8adf0f244f083c913fa0b241e283c9079a0ea433f83d3069a164c2d189f111a6235c4a081e9099e172c6078187241e1fac3f687e510b2227c3f985f121d20fe41ce856e899f133c843467fa3c227921d4c67f07511a461cc89e48cff0f341e28385097714ec25d85b48b1314ec60787270742162a1d4c3c90752445a128c2510b111966393827484a30f341e2838504a11946148908f05e116261e283cd0ca20f341e28589086209462d08cc5097609422c4c5a117c90ea61d48cc5075216842c44653958a07a44af45898a760f141e682510ca60ea42ad8431097714ec60783a10b1112d63ac8271063207121d4c3a90b2619621d4c69d07522a341d4869d078a28e41d4867f0ca61a743508697095614ec1e683c9078a0b24530923d124e257c211860d0262495c33e86af10460efc1cf90ed15be084c44987e323d23be41ac866907ae16f495c8d4115ae40cc693803524210ea632983c9075219b48eb43a98cfe194c1e283a90cda1aa21d4c6910cfe194c34b83a90cda42fa1d4c6530cce0f3432385bd0cda084c17782e3038a1a9c37990ff02620d1435787d70fba12d425d842311261e945dc81b514b2298c1d48d268d23194c255853b079a0f1474292b90cce19b422186908d5f154c6ef83448d5725a40fa46a9873e25ea348c53b07922d4488246878792475a33fc6530d3a0f341e483c513f619b44b686670a76303c2da83a108862d3c881467d8a76303c60190f68ca719642d186590b26194c35083c913e60f343508957150a2af452a81e90ce3108c27c85f11d4a495a331c9a91405197e848865b90de191232cc53b079a0f1460785b50742163c2c5840f09d639fa329c4ab079a0f14328c5a1178623dc128464b830e16da323c6c31ef119161eb92628c731c343899386823f047c0b341238246068a31bc52f0b9e15ca31ad1bb0e46288a2f3ca951575178e09f814b0065177e0fa817c839b057c83240e3839a038a2edc1050f7117362cb908a8b67137c9ba41e781e2079a2d7c71b22850e1624b92ba811302249484037820e00da137c38504dd16b602792f48b0b185c93b45838b424a3a1a4c4ed06910836399820c8aff1c9c20e457d8a664a322bdc0fb0f2915e61ad91c08adf135c8ce456d86b244aa2afc5b321f102de6188c8b016e35f2071c0e32585055e0ea815689ef1c2c7b140bf817e286c23a847108da2cfa05fc0bf09ee11ec23b8b4689ef384c23e8b3a817f02fc70a44f58e121c4412644ef829a3312271c5eb1d7a16b226cc15f02f913462e38f16899f307c89d44ad8b4e342a248c52921520312247c80906211236132821088c30e3c1c890db0bcd115e3058b1a88ab015c7f944538b3e37fc29985f50bee39842ad4451a0ce3004735444f8b4a4492222c71b0a5615cc41a90e28843180431d40bf817e388a201cc050a4217d21f7c71306ae0d640ce8d0c836304c40d843ed88760f7e220805709910efe4fd839914410eae1d58ad70d662b6a1d5c6ab0d5a2b521d2cad915be1aa456e439b892e10bc265424b810a01840708fea806f13a49c4401181c200dc039875d0f0e1ffc042806103ba137c81185711d9600440ad824b08b50a3e273810100d20a3c91592e302b2452400c872b1a4a03142c5439581ba1b542dc85b503221c2c38790e50e92314c34843878d9e14c21bec68f0d120c54372437b80b64b021bbc60b22c10dd615e8210868b0d2c1b4434187220e4c18b8302865b07f43a743298d86499a0e3c34f038d0c761ab8b0880b3058c761805923ee48a2185c34d10fd0c262ca8c38860b17fc37e88c90d150bfe03a870f163d0be61eb8f3885ef062434742eb89a6113a16ec6010e3e1c1a169c49b2535019630680750b7a3aec100805505ca) (ReplayFast.packedGroup 6 0x1b3434b89e9094a02945a042af93de27c41d882af0fe6215444b83f90bde0c7c27986fb0d4e1b0c39e89fc87630f441eb821713f90ebe4a089f103d20ec442a83af0bdd0ec64f2894113de062c4f881e9054f1e8441e82a7231204a466289ea875f14044f3424f8792005412889ef13e2170c4fe87270e8a0f441e6894103d201244fb824f0fe60fe443288550e820c6c35383c513ca062c46c88d5075e1b0c4fc86050d2a1a5c4f989e913ce19b4882896d1b1e09ec4f5917b168218fc2f88519014a11ac26484851d310ebe1e4801504a227bc4f885c313fa1c9c3a283d1079a25040f4824f0fe60fe442a89fb0dde1a6c34e85f113e627a42c9807b22f5093e1e483c513ca0f344a0818b0fca20f41d783b10e0a0a7c2d884850cf627e47968fdf13f61a6c4f94049802a09441e4872b009227c44f783d50b8627f4364824f0e810f561e483c5009227942be8251002a0f344f7818b13e207a41ea89eb22f6103a1eac8d911aa3314273812913c20a9c437867c849f27ec36781fa80930f1412791e1078a093c47288e309ce0122127c04904a2093c485890909ce441a127c57d002a093c02483d506960f240c58b970cbe0e643cf87e3075e0e7c1e88453220a469c3348e5514321a6c1df44538a6600541e683c90ada114c25991df04c222f21eac90d121e0e642738a168093093c00a82510afa0f242e88049155e2a0c8bf91212212062c3348261157a477c1e88a53084e498c57f855080930e7c1288049131a19a4558869b0cd62ada024c57d0ba20d2c1cf824f0592062c5cb85ab0f461e7c29687db104e20ec3f183450aa216c41d787e10092189433d83d5199917461cf83c5059225ec3348a310d3619ac73a424f8afa04c412785ab8792475c3348a850d3619ac546457d87920f344a0839f127219a44ab869b0cd6257a2a5c2e705de18c45eb868e89cf14cc2b684b289b71c9c2038ce308c512ce2998cc50b42160c2f184070ab5122e08e86fa891310246a74453802e0084034806b1cde05f40c185a102a1107e75f916e881f462485e913a87ff0964019439781fa4142127c1291989092e00c92788327106c2de412f998a442a00ac251079a0f241e282c9002a064c125824f072e04a46ff83d30b2619641f481a1073227f44f7894111a627ac38e812f031603d42a58f370ba6174466887ed0fca17d42fb8e570af6227c3f981e119a62e2c6e183f90966039417d8eec872f092c12783c5002a164c0c9865904a20f341e4839913fa27bc4a0818b1e6e1fac3d286b5054d093e12583c507921a42125c3c903260f141e68251002a281c32c91a70b2617dc0f0824b025237fc4f089430262442a125c9e1233e250c0c5865b1d6908f642288430fda22743544193878a092c11e86c9239a00542c9913904960ffc12780150b2608f428d83c502c639340c98019010606020c9c7130325093e207824b047a1b241ff851b0a2a144c39783cd0792093c0b1841f0e2614fc0a88db30032018406e8267072d107e00a85932271103e125823d07fe145439780150b2615f43b78163258a199c7e8423d82c608f21ffc0150b2617d211ec0150b2608f42c74331811a0bc2186c3eb061a43f2195c31b07d508f600a85930e5e17d42c5853d04790bce27385f4855724e4195895e851f30244574061878a0182125c3c504a2058c00a85930bea3014675858f203e39c4273840f04960a3c0c942a793de3ad44a0428f81a642b2125c72f0e8a3de41f28cb70d1e193437041fb8d2627e20efc3d703163ad43cf88930fc61aa20ecc02f003e05420c9cb09234a0c5c1f586b91ef1055e369853081eb062c29680999e42499200ac5a3002a17d2044c0c5062e13da030cf590cfd012e06991f70d7d00561e28251079a06841e48453002a012c2d1891f00c2402c2028cd523aa469a030c16319d6163c80f8e71245e139c8d291e91a4a0a3c45a404b802a0f1412883cd0342168c2f08565199e012c1b9816318aa0fc41fb8cd5197207cc6758ce70b1e407c73881dd234a103c0ad831719ca1e441f584db10a24ce2025c5a3002a0f1412883cd0342333c1f8900b19a900562d18251079a0f2460285f719d6005404484050096058c0b7809900c2379c6e08ddd1652077c0568efd220a467c8d38bc705e609cc12540998b46012c0b1801504a20f2403086fd1bcd01862d1804b02c60f146578ceb180a018444291b50a260f2488b869d077d01861e486bc8097022400a85a319d6301422985e104a215941e683c90592163c73884e7081e012c16f82ed05d20264179832f066203d40308ebf0996100a07ac7371c0101860c387830e7e1d340fd80f502ae32ac5c18af901c2018207ac7890f223c6c42882a70e6a383204cc5a30b1e139c67580dd0032009c0a892a90ef1022600a85a319d630142f082510aca0f14044900b0b1e39c489c84e7081e32dc347804b1eb20c347bc841f0dee3934867404b9bce37742ec8c80802b168c67585f7180a061c22985e104a215941e280990112407c2c78e710096139c2078e33194a32dc0ec81571b621e3c3c88ed510a2402c1b981c901ea0fac18b831b1b16005481c8e351e961acc2ee40f5a0c23de2044c163195e411c7bc83e8809733ac12885650792407c2c784e7196e1cfc0258cab03b216ac26d873510922134771808915f2)) (q (ReplayFast.packedGroup 6 0xf244a083c5128a0d2c0f183ff209e381441186930bfe224c3f1895d055e40cc4b0829f25450ffe1e6894700e625341e48941084e06ce0d9895683c70f34039894d0092254c4af8947002a25444ad869b12ae078c20d90eb07631834349895c83c7112c2cb904f252620b427986ef22a901261e6895f00920f34153894b00e60f244a088ab115e0ec42ff83ff12ba078c87f43ff8a96126c03a84c9056246d21d8c3cd002a2544039894d128e165c153894b0a560f244a083c5128a0d2c3aa877d104621a41d8895d17ce01921d8c95f216a06cc4ad42a7879a0ec41e683c912821a84097895680e70f341e4894121fe0f34039894b0d3a257c35082a687631a744af42dd856a186c8c541e38c0618144ab866912b506c6040829c80e706c41e483cd0b4a25041cf89390732250c45588af224a257c0f1895d00e6156c2b185370a72178c37382b52385078e1e681e322a10abe38d87390e762fcc35385cf12ba254c24d8530854b0a5433241e383620f341e48941073e24e42d2822d252e1c3c58d41b1879a22ac45782a503624acc0f1822d16362c2c30785e283c70f341e4911e83630f344ab83c912820f144a2834b002a25440d882af12a614bc16e869b12b6078c4af42af879a255c1e682a50a6a1a54577895c83630f344ab82a512aa0f244a083c5128a0d2c00a89510fda0abc4af81e312b6251c30083af12a614d41d89263030e2c7c0d843b192ae25141e883d307ae250c4b08729032e06c21d7c5990a5e16fc7e142af879a0122152c3cd12960a943508956854b0f344a5869d12be0f341e4812f128109461ad8fbc849f1a9c57541e3879a06d61e489410cd643fa0d9c66921fd06c634a895c825b0ad430d821080e710cc024c69b12ad00561e6824f025a00544a683991b1e250a00ac251079a04b44a9852d002a2554024882b00e6257c0da81b3036106d609683cd00e6257c34d8957049e08b487f4073879a04b403981b512ad06ce20d90970a9904be33690fe80e701244158251079a04b44a9852d002a25548a98946809309441e6812d12a614b412783c5128a0d2c024895b115622bc3f5807303c6255c30086950d421fe44ae894b0e421c644a18961036615fc10b82e9025d078e03981b58cda093c1e6812d21fd04be1e883e52066037419c829f014a0bc2039c24f079a04b44af90ff079a04b4024895b078a251444e91cf12c21c9c34d89570fd6093c097812b026600544aa88a9115a09444a98273045a06c44a39097083614048279293105220942238449101e215424187450be203a403983d103c61d748198ecb054a1d2a097c251079a04b44a9852d078a251445588af049e04bc3ee834507320e7c1098943127206d4157895f0d361a7434989571296257421b842f0c1a47dc8f483ff23490abe1e283cd025a2514127834b0092256c19b81b3054f19b44ab41b3915622bc0d941b5878a0f340968945049e0d2c024895b115622bc0d8895f066e19b44ab81b38c021a5435087f912ba252c38c89610afe1b0c10b86fb07ca3e2a0d8c69b0d26255c2de895c825f0f34128812d12a620ac6f0812d079a005484b8954825b0054128824f078a04b45178aaf031644843978d8f150645fc098812f0fce1fac41387a5108615440da87cf083612c404a8485099629b2097c18b24c619141e88745159104b6128824f025e4534128812f14a209441e2812f145a093c096813103d2166c15381b1036619c453541b1825e06c2153c213045a1abc2138ab0836704b42cd8251025e07a412781b3156e140434d85f1156221542de88250836495a0d9c12d0b3604bc127813103d2094419b866d1562109c92b882d104a1e9c42a81b70be20254279848a8363094455a86950d262ac43368ab6825f06c40c3824f025a04c40f483c50592062c097882d104a1e9c42a81b707320254503872f144a166c8f885f1179a0ebc51384f30a0228ec1f2905b0992133473a86c30afe1222097c3c50362062c096824f026204ba0d8c3c504a2093c0f4812d026206c43d188270f3e1f8c1cc81b307a20a9c10482af1bc2164c91742af945a197c55d42a7878a094412781e9025a04c40d887a3104e1e7c3f186b10367498c516812fa3ca3782096c1e9002a0f34128824f009215941e483c505920abc0978a8114522a240c5910b06e6058c0d082a724c61fac3f687e50f4a216444f87f3172e06cc1fc8129025a02540728a4507aa2a3c1d88c4f02fe4ac42c9878923e2403a1eac7190b861cea1d8ca450e5e07a40fa80d101020414945859323e217c453386ef0e8212943618a8c854f0f1439783d102761d14547412f879a0944127804907920f141d88d8f025e062c8cf412f8a6607a409781290cbe0e645118a090e4e168409f855b0346136c2c6816902d60a9a1d8c24f078a0e646c78a06875f07a45e6874514750abe1e486871b1e4412153ccb515fa11d465c424f802a09441e483cd078a25044f889ef13ca07a40c5824f054e01241e489f704a200541e683c513ca25044f881e913de062c12783af13f60abc4fc88d911aa215444b85ef229e13cc4fe87270afe0ec41e8874312661a5c78f89e887630f241e283cd04a2005412783af13f601244fb89e5128227c40f489ef03160abc4fc8897229e27f42bf872710aa17bc27987f311b223541fc831f0df6) (q (ReplayFast.packedGroup 6 0xdcc0808e6d072e3f8c6e98bdd1c4634740bc8c3d0ad20b2416682fb1b55056e145804f01063f8c1cb8e6d02024d5c0ad82ad178a0fdc5d142ad8516013c04181ff04d20e5c73680df02020dcc061935701ce056c156808506023044698810d09c23bc40ee8d2e8603021414581ff009e09a41b980830202037c73681cf07ee379461484e125bd0ab60bc8de307ee34b20adc0e70186013c1458083019e28540ff82690c66037c73683971fc6056c156830108d60c444028e7b060e05e41fb8ba4860f0dcc12080010cce220c5d486ed14c10c0615681ff05163f8c0278269072e39b404180df019e285431980c301ce056c1fb8b9c855b07fc1458fe3009e09a41cb8e6d0106037c0678a150c66030c073815b09a60dcc04281af055a05e41fb8c0b021a3bc40ee8d16855b0fdc68a41af86220c1c400861f0ed63eec164819482b7013c0ad81791bd233f45e38dcd039e0214235865e82b70dcc120861f02b600045cc8bbf091e220a0adc4d3010a0c1c67b8c23039e4b7a073c04f0516020c0678a1503fe18cc0808e6d072e3f8c180815b055a31645bc8c7f190205e41208bf10c5e06bc63c80e70f020c42156c04f0516020c0678a1503fe0c040ad863302023f8c120861f0c5e0ab46548b8519320c1e25b804308d60ff418887fb08550ab6027828b0106056c0808397055a0fdc63142ad86020a2c0278083019e28540ff82410c5e199c0ad83970dda0ab4530846b18ba0fcc64242ad80d2013c1458083019e285406581ff04d20904317866702b61924396810101a23f8c1bf92a10bde133405782ad14f50c06736830118f605cc6ea430185160e5c0ad83f718bd056e1458e6d072e4a040b98d0a818739b406185b305c60bea063c5930e2a0724183404d83fe013c14582690106033c50a872d072e4a041bf804d02fd030e34885ad01860bec0e280c702b50bee76283c30f81056e736815b08b605cc35740c380d2013c0ff828b0106033c50a80cb04d2192439686911d8a0d3c2f783cb0b5a18bc0808e6d072e3f8c0a9865b2542071c72387930d52071406380c306020bec6618bb31b3633c46ca81ab1fc2039a061c0c306e63f8c34386af02f2169c2f08321179237946808dcf185612dc3d546af9bd20bd46dc46a98516013c0ff823a8d230b8c348448f891e1e42348c2c90516013c04180cf142a07fc13483731cda0e5c7f192a5018e1a1c0ad845b02e634d41fb8de88d0f1a1c18082fb19e22ecc6ce856902f2306a343c68705ea36e45de8cf502f215a461046879bd22f2468081790ad230aa22dce6d02b6116a063c28b009e020c0678a150c9207fc134872d0c66040406880cb1cda01a4063815b0802116e63a82f5190510062c9828b009e020c0678a150c9207fc134872d0202032c1cb80690706058c38a83079c8e17ec846415b9cda0c1c18082fb18de4a046c940c7818e030c1b9856b02b61e44404845b08b20fec200847123ee17bc2548e31060236ba2d9c5b31bb20c046cb45b385ea0bec6d6457183ba15c49bc85b2810f021c782404d81261c5420a804c83ab385c25b8be0833f346425b8ba88223023c2f7819e81e3135c031808703aa04441918ef101e233e233fc18b19dd1636397858d1fe21c4c0e4467b9c8e158232fc3fd0cbd07260e492328afb15f46804671941e0e744c5465f80ce1384788465b8e5a180a31fc1a1024d180e1a783908be30fcc1fb8c768bdf1c542eec5430a8200ca2edca19073a26422ecca2107a628e22e9c939073a250a174c0e5007f00fc17445d1882a4892156cb81055a2dfc25b8ca282ab073c0aa40e39baa33e46658bc10bd2038a2d5ca21073a265a2bec1e71bb1151e2a3856b07ea374a2a3cc8b0ad637da286c4d70dda1432298c60d02ae0df2273c5571ce5136e35c8744896336cc96b8630891719a430690ea821302040f981088913146c37d4483a0b61d1a229caa508962b5a154c44b17fd07f60fe82fd055111365798afd039e2bc2224c61b056a1a2a1e0d0090781111e3e08245071d056614989630caa00c40ac80cf04d50ef61de8c02883f2a5c55f43ff8c32186c2f143b190ba24da134c083019e09a2026c069009a4a7a1d2c9d10d36276a191c4d721810ba608781ad20750aae0838524854f0eac1d241b589923e6426241b3825e29cc35289d0825f1a8c35089b881df468c039c9d10d322b3a024c3cd00e6256c0da804880e70f340778957002a2544039894d0a560f244a083c5128a0d2c38f86010eaa208c857894681df0f241e68941025e01261e6801512a2012438f895b12be0f244a0869b036501261e6801512a201cc4a6895f128e165c153894b0092255434d850112ae0ec4155841b1d122b9c349882512c2257442a85eb0b7e254c57586cf01dd0aae1e6801512a201cc4a6895f0092251c34d89570762169c2cb82a7129643ac318866905de0ba415584cd0996107c3c5844d1651078e2cb8e890a8e11fa077c3cd002a25441e2894512be01cc4a689470b2e2554280895b0896078c454869b12ae169c15388ab115e0b2468d8df91c461a4c33a85db006e25741168e291a3e3754306854b1ab217242e280ef06463fec5ef42af8582214c2f54049879a0f144a2804903c70f441e983d71286443c4b04049879a01cc4a6804912a600544a8895f128e165c153894b0a56) (ReplayFast.packedGroup 6 0x4af20e1caff24c9070652a81bb8d3629820d7c1af148106de3948840835f1a8452a419f805a464a0a2c19f0e1605120cfc49b0c1a1a3c1dd8b1e832b02cc72c80550b7906268c780f90685056e57792950e1e05620a2c005078e4ad4306814500c9056624d807524e616e20a2c075086e0af41dc85ee826f29142148a54821b1c3c38485b50d021d02073c3b50efd038e002818881b300145fc84db0e81035e0f985f8819b07d46e440b7893a0e52037c6cf1e0d01b61ef852680d710b42ad406986c206f201cc605216900962378d1c80471b843a040218b52128200bc7130ac100160118021000a036406b80cd004a005c46d88f1073a22ec1e183e711c60f4c0ac80e708de11cc01c80690896240c2d085a30882243433683cb1fde14940fa8d0880d301b40358069004a246c335866906f605f407180b6807301b4035810d1909008e6b18004804300146b1806b00d2060c0f08021000a01ac034818103de05346758129000a23c448188ab11fa14ac2cb854f0792208c41688cd0fc61e9c0db836f11b6035c1e183e711c60f4c70882d11aa10086002806b00d20512002c8d5004601ac0368e9b071a0f4427b80690302060c09481e1000a3f1403788e303ca07bc2db88ab12123ad40c592bf0f3d0016034802300d6060c0f0818102520e7c45d806d1d360e341e884f7004a008400b91cd000a24b48a281ef123605442ad80392132249c89290008073106c0368069112e227c42f87d90fea0fe418f829d042618bc1b48703122d008e035806d1d360e341e8925509ee23c4011859302b647348a2835707261c5c397803911aa24b448d89030b4a112c47e8137032a208c449882f1a4e18dc35386b31212248441c85b7068e1a2a0cac52b0b26153a0adc8d50b260e7c45d806f0b4a02d447e813700d601b41c686a71f8a238c1e8806902b624246f08829104620b43ad87e30fbe498c1a2818b042622ac14e9115063e1bd427986f1124d056e036806b1f8a13dc03480210b6e06740f781c102f904de0358069025204c40be81ef115501be036806b09ee01bc5a8813682b301bc036806b01e105561bc8d6e821b0de46bb40f19af2321a073c06d00d601a458b837915e9038e06c80cd1fa5031e21380c38a56381204dcaeb0e1e2bba043c283163902160c5917680c71a24347831524e9013e54a91ea809b1a6c54640438d262972004c159009e0a2c04180cf142a193c004400f8386279a004c1ff009e0a2c1348083019e2854319810101be39b41cb8fe300d2030c9ab80e708020024033800f08e2010c026806318f231745bd86ed010a399464b406388e20c440d78f0f16f22ddc40f85e90a1901365c281af1931010e269847106e6079c2b5857108b23c3c40f804d0a0e010c0cf404d8b262e9c0d78d2a808714342838cf7096e2e62007c63306e6003c6318d1308da15c4697400f8196164c2c6837301be010c2c985fb001e159c26f8a47120211b462b8c9480870dcc2f2800f994e38e45f6856b09c2021462b4009809e0a2c04180e702020e5c0048d1d001e1794712400f8516013c04181010012389c1cb8d1d1cda374c0678a1501ce164c324800f09ba388402683f51bed003e034804f0516020c0678a1503fe09a407384010202002464e83971a3a073c7f18bdd010a018c06186490e5a0dcc06f8e6d18ae216c77880870f52043466f81eb187a069c2a3837f02210026027828b010607fc13480e708023f8c736935701860dcc08080df072e003c5be8b9f17c22f045ea8063039e17a493084770a1a207c40d8ef710b600240aa400f809e0a2c04180e7080239b49ab80c302020e5c0078c9108ee12dc62f8ca1008602142f4809b0dda0c8c37d88ee813731ec6e3816b096e1eac6124043801e013c14581ff1cda020c0678a150482199c04d81d100861bb463d92811b79026e073828b009e020c0678a1500d2032c0ff82690c921cb4080839718be0e0c0634043801e039c027828b1fc6020c9ab810103a2010c64892811bd5010e23b84b7099a28fa007c08501ce164c027828b03fe09a47368083019e285439680690c924d5c061837301be0e5c0318153001e348c67c8d0f09ae1bb423b84b7008614247c680f1103a076c65a876b1a0a026c1bf81a7022205fa007c0e7051639b40618397001e0fdc2be400f85163f8c027808301be07fc1348373018639b49ab81d501ce17a40e7815300c6021426b8ef1010e216c7a1810b001e1da43d4881b1ed640b40d380e3186e309423b850c81c7013c1458e6d26ae038c17d82c9032a0fdc6e340e381ce164c027828b03fe020c03480cb26ae038c7e58db281c70a2c0738593009e020c0678a1500d207fc13486490e5a39b41cb8fe3069e196c088804d198e038c66e82cd0375039e1458e6d072e056c07381791baa0fdc68f40e7855a056c073804f05163f8c0ff82691cda020c0678a1501860dcc08080df072e09043338301173e2f845e08001039e4984376810d12523bc2180c2ad02b6039c061828b009e020c0ff826906e6037c1cb808506023034691810d09ae3bc40ee8d2086030ab40ad80e700c6013c1458fe303fe09a4736808326ae030c1b980df039e07546218c37184a135c25b80431dda0b2416682fb183907560e78085021a12fc77884d703a90ab60ad80e70516013c04181ff04d2)))) (q (q (ReplayFast.packedGroup 6 0x1f1e760896a88fb11f45f5446b9c0e11e46f8445b88b611ac23784791bed116e6f78b2d08e637aa0d5c61308b500065ff8ae308de2e3400087c703562ff222dd0c708b600ca3e5c4430f5e2bda3e4c47908e6371a3e3cc0b08de30323e2c61317111eae3d582811652378c2398dd489ff298452084ff14a51f0e36081d48f7f1844318446b965e11ac59947bd8c9e0a7223ec47d08e62f7a3ddc78b1a362bda165d25d059607123dccf3513bd1ede2de83b51fbd1ed690e87b3838a19ca3d8c0030d1519363c5864d15ed1eb618a82be84fb1a2c346809301c5021e0438fdd162609f46a440879aea021c69d47ab962635942398d588f53016c22047a591da239c46f88c1114a238447447a38f4609ec13f8b288f472c741438d748b83346c20c421f95464294545407980f2170410f47a1813e081414a479f964211ac591479d9316112c4c947978e8e1cc2079caa5156e173c56f40eb81e603aa3cac86310451e4e4ab8a31143203d4558479189f229ea075ca99158e173c07540f3952603cc075478f861e1b823c6c3c913ad1e2621181e289472c2c96a8433243e43bc02a8005256602ac06880fb09523a2a0d2c72922221d040c884ed09460694017819c8f0f0b0c26f837f01af035c06e478386ae0e141bd478199121df624783f48ef74b545858b1b027e052c1ef47798ef2492a00bc01706e11c1696a814d0e091de611b80048edf16843b747778b4644923b8c5a30ee11dce19186fa8ecf182c3b3477183de2c423b6d2d5256617a494b476ba5aa1d6e2199297230617a2382c43309ce0fbc3ad85608c6f182c5c4430b8c0a0c2a159c30705663eba273cb1b25aa1c1458542eb8e3618da074c0e905d50ef638683bc8817145426643818816139a08fc381023d0fbe29b91ae81cb0d6c1f740bb81ca02ea11dc20104751da61a791bc80731c7c01c42a58e160a921dec713077a16da1b4c7130a7214dc1b483708cc7198c351899c814f029c02f466581a604e2195c32b0cc916b638991af06a616b40c783948ec7096c3b147678e4a136a3b1c2b304211d7e20288731ef1107e548841e83532fdc0d48b9519591d760c591868eb714e418847578eae26ac34b89ac8eaf1a643528a3c877b0ef43a247538b4214cc03584b7198907061a681c083ff07fc13547518d3225223a7c6cd0e52169404e46db8c5a1b6a3a6c1c51fbe1b54250474b82420e4239fc7290a8d1cf638883408dcf14fc37346cd87ca1b347b6465b8862196a39bc8930b5d1cd626b85b4844b08cc11280328e3b0c1c37e470782ee17d2382c60f0c2216b2381c5a90621196e30584390cb51bf625b92408def146c28988848de318348f446ef8d2e44d2376c11903011b9e39792348db7155438a46bf830205fc04081f48d7b06041cb817e8d73144426646b58b4201ea288c5190a220372358c0d103e91abe74991e88bdb0fcc2f646a987ae1a462e381e9185d1a1e8339287033908fe018801f047d107e20f8aaa8cf7083c346466182fa49642b0465f8a6a1c5232dc30707e9192692688968bf705c41c943e187c203722d6c14f0b5917be2f4855d0ab610b425b45e98a6e0c1c25b84350ac5179630b870f0c2a12dc2ae4279898a09e426445e38a2a0fb494245e18cc2163a2eecc0501b916ce74b85fc822f045c0d145b183e610022d6c141006516a61ad92308b1b057c019457d8b8e30ba0edc18b03b5159e117818c8a7b0dec38a445b8a7a116a15bc3dd1d52170c0c582b6837b159c0de42558b4a09521d9c49f0d110bee36886d301b9070615184870a5e062c1d985b0835f295417d8a55038228940d78a530ace279c1a586a30d2a1a844d78a5d14820f3405b8947002a294452586c90a5e3d6c52c883f0c0242ca2b8c307000a103c2b5c15f0c7d15a620783708acf29541e481ce8a8f49fc3a1450d829a2cc2284c32f066a0372283c0cf03e913862d281f489bf0f9436d42a58e1e1c4c15240b181f202c2002c0050cf51376002858c8223001408844db800a17ba26bc0050bb9072600281c887ff00141ff44b3800a12ca25fc0050dcd12de00285e28097001402541cd800a073202cc00500b10fbe00283ee8667001419942f7800a0bda12ac00504a90876002821c891f0014831445b800a46ca22cc0051f8d094e0028252813b001404e442b800a47f2214c0051df9103e0028c8e880300147fe43fd800a31121fcc00516810fd600291da87bf00144b943bb800a43221dcc005193d0ed60028d40838f00140e34395800a268a1bfc00523690dee00291f686d300148d5435f800a0d7a19cc005196d0c8e0028338863f00143d84311800a394a06ec00501b900ce0028032860f001472342fb8d460bea180c2970df50bee1e289ae855b0d5c1f18b08834b16dc8e385b8816f001436189130936069405b828b05620ce474f839485171b0c24d81a515d6083c38482838626065a134c72901b102de00280db01a202da0f8c0050e5207c2109c6c30e8204347aa870b0e521dfc62985b6832306442dc41eb81b2100c385907683cf0d3c14a41db8b7e103a0e8c70d0e220d4c0cb8e450efd073e35189ae835f07040d781cf03a2295435186951359074628a86c303a21bea0eac613247507463618f550e821ca429141cf835e070452a81cf0d2a29720e7c5150d861bec19b86730c26) (ReplayFast.packedGroup 6 0x16c1b68155017a00ec00883c90786102421e84bd0006055e0ba85f8800718340ab80030d16081c15c829d1cd217e2001c3490006095c10841578c1a12d430a87ee82ab00ec33740bd807602f433792c7087210c41ca814d06e102b61e489d7007620fc337403b80761e3203ec3690ac100ee00883c30792309c3098669037a055401d8223045e0dac03e81ab0f161f740dc844102ae0a641e183cb079219a433183e906de20846f5822f001a2cb423a80ac82af00ec14c83c307d2004433481bd02aa00ec1b58223184e08bc0d583c900fa1e2c1e586630c260dbc3ee81b90882208400680cd015b01f424d8663034202b2066c47b08da2cba056c3e9019a00042f98c32807719a41e18011037a184c61383e907920f2c0ab83710e261c34031884906a2125424d807f0cc602b472b85f903e60bec06e803b03a9096e3e087fe83ef0bec34541578cd205541e180110c26309c1e483cb109206e43d4813d029200cc2c2825b08ee0a74797837f099905560088c2704a901f6309815719f61a3a008c3c9002208c403e89cc829f28c415189d081d7110438481b880fb004403e80eb028308c433740eb86d608bc118822307860fa41e487d50c261eb424d8141211a169c33180eb1c1905063c583c3046206f46fa822f04460dbc1f483c9000a12f433180eb02470a6440b40eb81d61a6c34f841f0fad01f603e80108207201c2b0407d879208c43ee40118f1a00441b883530e22053c6fa83c907960f0c1a8807d020620043f7868b231e1fea081c3cb0792053c6fa801106e20d4403e83c30e1a1c4c38880630936048c1a983550dc6040a03ecf2f00a201f47d84103837a198c6fa83e9015a015c0818507057e39a43de868a82072fec066c9570d361a8c49e40ad8936125402f80a1015a116c06e803ba31e1f32008c3c307d20334008814100761b7484685a7054e484c707403b828200441e183e9007605d40bc829b00f34234685403b829e03341e480110282052409e81031bea038c14e918f02ce39a42d3818280230f244eb8141019a0db40a78df507860fa41e4872b0c3e18342de8437085e484c09e803303ee040c10882b900220de401d918102aa0fa4425829d1cd20aac8b68a5280770d841398d5100762cd40ba829b1a1500ee01d807886f30f2c0a0801106da053c6fa83c30792033439585bd086e10bc0949213027a00cc30681030b2605dc2c0817910960df4242849b06f21a7c4d74011829e37d40a083c307920334209872b0b7a10dc21783cb242604f4019836d0c1a040c10882b90c3e12ac1f480110f8a4604372815582d605d414d81548dcb474c425829d0dca39a4155884522da2b143568ac08f8b07dc1398d510f8a3cbc14d8bd1008237023e2c7f710960aac14e4011829e03340a083c30792104c39585bd086e0f2c0949213027a040c6fa842f006618341b6859302ee16040bc884b053a0df488982ab090a126c00841038eb2040a008c3e904e6398c1488845102e0de43758b3319162f3c6fb80111af90de61f4865306f21f7a395c0cd0cdd0506066814f09ce19ba081c7cf04fa0c643d840cd829e0f0c1e483cb028205344eb83e90cd206f49098613019a3cbc0408fb103721ea2066c5a7211a03346e48103020a1f343fb414186da053c1e483cb0282275c3958669051205243ea858504b611dc14e8f2f0102133421484ca88ef444c1a18107099905061b687c5028111c688684771bde11c46f5447788da11dc6fb414f87923cf40a7837106aa0d4c388870d0e260f0c1e486e30fb920e60b3817c8dc719a42de84b510221fbc0288615a31e0a7222ec07f0539053e1e4845d1e7905061b683c907862e240a781410c2e123c30a820501a61b8a22ec3c3079221240a6866f0c1a16f402d843d230a102441c44138886118c209845d06f9212e06d80d10f620d0c103829c90930f2433487dc8be3027c1028bd882ab0de42f883f702a90de662d837919d9211e1f883f3160633e42378cf6900320dc187880106320a72371c6e3108d06660cc8541093e16ea423c09107d2248c46788e5126224ac9098c48908b37f470584731671210e44d90989013202427f8ad0907f08c42de483b8c3206e60dc87e090730df406d87ee906f033c06886e4904f1864402430f861e0d0a410c29908b5207e14c80be8d0b1a14162481d810207cc0c1481b8b2e2a1240cc49f083103362d380cc902f2cdc6fd84731c1113fe34d86a114f5109621284ff150920562808ae6902723d446388c28f5b1a3c3d6868889ff108c2138a72884b10942138a6689f713ec27f48118b7a0ed4031428f91620a3a404c69d0d3629ca403c70f258e0c1a3fbce07166a11cc6fc446b88d62cd21a8c351072a06e43fb446388c61ebc22180db0cf520168fd868881730ed48fd80b88fd700bc3f54803966a11bc6fc480186864aaa3ffc64f0d151ff634587fb8f820a723c9c79315091fde38887e107291fce1c28bf900651fc647f890f0b2a24123f7c2bf0f611fae24f92b881eb2a34510895f156e03d451c47e9854e38ea3f0c4990d1d1f7e5118a0d1426434c50b47dd8fba1a7c34e869b13651f763ee89cf0d4a29c23eec6a10d4626da2f3c69f0d462b420e9ca9503a6179c2df8aa88faf277434d89d28fab309c0d547cf9bea038a3e6c655053906a6571827f0351)) (q (ReplayFast.packedGroup 6 0x110e2388149029a04f422181b288d728c41e98a18888720fc2359185088511de394841d0666037428d8108829f053c567447188e211b2109c213021911c61e484710e522104179866e872b0e54019447595422a242ca8ac088e30da4238866e86d30f240e8836906e111c620f8b5288db0f2479e446b907e1d342048fde88c743ec2fc42459ca209143a142e19c8a392c3a440f58bb203d2102c6a50d3e29ea029d0ef00a6003405584c501a2439a083c231166204f40928259040a1d7a05ec05b0e2a04640dc8259234a0bd41088545017a0b840838eb285e708c4598883f00b60f0c0a6813d230a0bcc3db445b86fe17e222acfa92051110e1da82bf0dae2bda20fc70d04e9104e00c837887730a345984127815603e409340d7980e145439486cd083a035a1dbc5a315650ece4b480aa868f0de40dc815f0b5248b41c68709076e0d1c1d2c42b0d1504e65a6812504ba04e21cac4d7103100ee01d90dd0882131201dc6fb222600ec26643798056110491c41b981c606e401942fb8e0e17e2179c7c11c8a46fc179838c82ab228c07182fb0e164a6c24f849d0066096410882b907d60e340b58154841f09f404880e3076600ca0d8cb310e52065c48986c30d9a0f0c1a78567029a04f413e82e90f8249b41078031234a06c42a2436980060d4611183498d862104384877f1c8a1d1a0d8c913093a0ccc0d880dc868717e42d3430f8c3a3c0217fc72907ca3cfa17dc4db04b247cc10842f587260bce0b5829c85d3038c0198f4d0d121a3c36b82be85af0da400287151d2615a2162cdb50cbe2e84749840e85571ca42b8429f8c263d7a086c10d0537443c05a83e50fa206420f2c4d715dd0436394834f016a2fe4086819109b61d84111918a81b30ef42fb80d906e21c2c0f285b682f319f40bc8e1083ab1e2c0ea41bd821a2bbc0ac90a082f30a7c0c382fe82af23dc94e4141a23a2b3a093c9c70911045e88e8a78804b2c147fb8479004903ae30682110f6d02ce7a2849b06f9005e2f383a4802311f45744003800619b40018011002e0f241e580b31e5e01fc04080eb01e314542669237036903ae00b843b01660a6c14c83c907963cbc00883c30cc60fa41b080eb06e20d540ce80f1084a06f2075c17901c305d42fb40b3802e000c00880eb01661cc41e183e9037a0f2433180e10a2a03bc1e483c3051e116c08b807d045e0dac01d411786da0a22070c3c9036502ce1e583c307d20f2400180110eee005c33180eb0b4602cc14c80ef051e03841b887130e1a161a078cbcb1a9a36ec6688c2d05ae0ba2070c5a302d6163a059c1bd0dd209cc21d80b300ce0a3c1799085084a00c40158bcb165a0b1419986bb01c2367c6dd876505ea0b34785401180060f2433680ef07860f2c1e48003002e00443368663037a05041f4866b051e01f4111822f06d600ec91c8821001a132c24c80330532019c2d381610a7e272c0938507077101f61b887130e1a1c441a9835503724b1c0318033092a01fc199829d0eb2488c1384011800619b41e480ef002e0f0c0de80eb00fa05e40ba816b07920f2c797800306de055c0a4836d028212ac1f4828f00763aec08b847105260a6c3798d0b0022460423680f080fb000c33680eb07860f24001801706de055c0a4813d06da05041f481bd01de0a3c01d8067247201f42d341578cda198a0a0c003079219b453781410006055c14c837106aa03ac040807f07860f243368017037a198c21d83e90556055c0b980170b4e0f0c1e4800301d60a3c389870d0b21055e1e183cb0792000c0a0866d002e06f4331843b07d2055c33582fb030a060403386b10a0e3ac4835828f24050bee1e583c907860fa40018017028219b421d81bd0cd6198c05981570b4e29bc147845b1d621bcc37c817d13960bec117836b01c6160217dc05f053a1d6413e4141802e000c1e183e9079204f40a4866d087606f40a08179010219ac3318a6f05570a3c238851f01aa036c27286c5041e0bda0a0c0eb0792005c00183c307d210ec0de86630282019c537828f8886118c0d5c031104d05061e183c9002e03ac33181bd0876052409e836f06da000c1f485930b4e29bc03e809101260504346407d81c6268422d86f30df21ff200bc003002e01f4091cc0704a901f600b814d07860f2c03e812305320dc2091c3e90b5a484c147407d8786000c0a6866d037a005c03e83ef198a0fa41e483cb01d646e4398815706d216b41b88715044618743318aef0356048c22a917d03e9048e0be83a1051a048c2bd86f317f6256c0e98d7e8247074c09141ab897a1a041804157995e22c40be407da47201f200bc003029a19b466283c907960f0c00b824b2056497c1b4825514de19ac39885690e2202e4031815700a220e20abc6b1033a419c7b94017829a01f400b8563019632bc270829902f90556199829c816702c483780b30df6116c00f87ae82831bd40a0829d0632082c13841418de6116c23589a11a3503ae3358002819b041444240bda31e0d0a056c2f308cd019e03380cd100500ee06480eb0875000e001803b0281019e6f58b2d08ea37c2008cdeb1be635345e58cd11aee340c0338ee680070f2405689d707920f0c0aa860d00060dc4389870d06a60d54371400382aa183401d801107920f0c0018af71fbe0df441b830f0f8213a40ab829c8007) (q (ReplayFast.packedGroup 6 0x16ac0018212801b0f24006872502aa091490e866701dd05564eb800d0e4a0554122921c82ab0034367872502aa05de001867682ab075457b400d87920032075c0eb141e1c7c50e40eb8e421c8c55040cf8d4a282a039cb910945003620f8003001a033c0758155051601ca0aac0cf036503ae00b80cf834a00340758003017a035c058c28b019d00360018673034a02f40758003001a02c406bc1d102aa1a6490b40b18006183436181c901ae16f425e85a70d8e1bec74b82a11b9100360d280bd001a000c0e0817706de02c42e941a5817a003400181a506de139c33941a583823cf2075c1b1001a03ac0018675021b145417d40eb9e7a18340de80bc801b000c1b8800d002e03ac039c1d100e60e7407ac6a3133d00361118371000608a411c800d01ea169c35e8caf0742043426b85b682733f8c7f98184821b4234001822f0ce2174c086839d140e285c0ed8a1281eb00341b882390452000c382921f2262119407a92070386069409c40f5922618bc002400d84460dc400180f10e0a083c07a8107001a0e74118c69f133d03d610980f4844706c41b880bd0446145411885f88447088c79e42319dea18bc266422f8452000c1a489951326262c4ba896b12f62624302871f069a40348ac901c8387070c49c417782ee25aa111c00304721b0c0e2823b1ea9084e34f8138841f048c4cb41c98d863cb434487090489033e361860d038a2bdc0e4849d019d07464ca869912d5033e067851f0d8d072667d8203057d070e4ca896b12f6261c4c2879d0546025c5da41c190821c240dec77f18a23d520d8c0030ce5069634c815482ef26344ca8939131625d44bd81c1130d05561ce8a1e8163080c253826d02720c9408680b1073a28245058a0f1426287c21185970eb902c651a8a07145a289c51b8249090e025c6b980b1176104e690b896a81eb2adc07a91711589048e34f896a821b28341ce8988820f126c5f140f1840a26e434e89da81d7000c33980d784520d22064d21f047d02f6001867481171b3c107408597f202d43c386cf0349014e30986cf2082437c20885448007000c1e4866b0cd2005a012c02507ee372c3e4879e80070f0c001403b86fe1322009d0890d2a4252001c3cb000500364ed869915b5000e0068003027200ec00983c9010900ee045836f0116014c1098013001a000c1e4834f0cda04f40a4815506f206e4071803104b2084401d84f30a2a1ea484685a703a6387c0de86251ad1022e02982130026003400183c9166219b4111822f051a0d1a029c08b0426014c1e480ee811705341098013001a000c1a783c91662088c11788070116126c58f8805051a0e84929408b801a000c5988223045e201c109805307920d3c2b592d1037101f69108a6280270f2400989d680a708c42734013801a000c09c83c9002e0034009814d0426000c1a783c9046220fc30687bb256a10bc21b8443017a04f4075870b03720ae402982d3211a169c09481d31c5205dc2298a6080a7110c1bf89ff071a05a40b685fc802700340018b31079208c400b400d8792003403e834f0e52084c083814d00260e1420e836f01ae04f40a48379066600cc12c82f48027041c03e8729001a084c045814d069e111c06b813d02920dbc394834f06f2032402980331e9a004c13c405380620964029821081af19b4083408b869e0bfc06b81b0801b01f41a782ff0e52084c0838b310cda088c117808b001a035c35781c900560c3c1bc40d78d86244c288830081170a2c1c282c50c3a0de426d400d80fa2cc41178223020e19b4394834f042606841a4808b01ae169c06481af049a207c00690ef1e9a132a06bc0d70425022e3368729069e06bc126808b05ae023448288af123a22c4154408b8246084a03ec1070116041c109807d0516021203ec10700fa021633680ee80fb01f4078908d0386052409e8213020e1b0c0e8905904fa19b4086803b09e61a8c4d3893f1382271404289c88387041c336836901dd06f6518895715622a740428abc80fb084c3828107029a03bc109835100f903c610981070a2a301c12a866d037a0ef42fc82fb06e207cc1178ef501e106f628a82fb0a2a0da40de92850816070c00f8283a29617e20e1c4a901b61b2c24141bd980e19b412a8515037a10244be84c8837b11041f6822f095244cc1b841078792041a086cab1153a06f42df8abc820f04340e181250f820a0c09e8107002d07260e48033037244642068044820f049412c8567069e08c43db81070c1e4632141c3b90249070e32c810c82ef1a7c4d3893f135e26944e28283139104360bb8567021a05dc39481c3027a053400b834f04620f4c30689d687a7115431841c382ee0d3c5a98016837b11ac3c94177802e084c0e181bd13ad036609e814901b22fe40bb83df0bf218c425e81908507062c2808be88387084c382878d107e106c141869f12be2a9451c85d9151a288455b81c314c10a0e4cf89a7127e26bc4de89c1138a0f4c0e1ce890316070a122c245050609d2045cf7901161012109c3cb0786084a236ca7f1512112c52242d7869e2cc41118231045e0b5a179c6a114f9084e109846c826f109409b42138426000c1e482f288e342c4569444384b209743f742f385e606ca109c3c91e7a0f24109427587ce065a109c4710292110c109844308e230042db870b04e9) (ReplayFast.packedGroup 6 0xcdc1e2830d071a057c226829d02e605bc588444d897e0bbc3c284c88557169403582610e5a16a42f284bf089a114c1f58357055617a438a445381b60c6c855444d84c23ab48ee83590df90bde19b86cd0e52101417b85a907f21444110822b05de00cc06892b709490e1612c82931b6a0e1414687f3096e02940af85de80bf02a40a5843500bd11061288aef0341107e216905909321702206c221097e12dc0af817d0d560e32172c2c5085a126417284ca880b14446e842f78d9a1ca414e808107f1092e2d2880705c649042ad813f1b12092c17b40c587d603121f6c8250fb2217c31390d906ca152443f433187c641f2048c09106610f961218201202d06660cc883a87bb14d491f43bd89d213121dcc49b25390e4e0b386fa86fb062c6f64379893624da1a4c17915d61fb4353834886eb180492843698a2a43ca1aec5150d8242dc90e4351980e145424d84c9014a0bb421586fa816f1b0c05b8aeb0e12056c0cb406d893601b217ac35d05e90d2644f90e8868f09648d2433f802a0f3a187c729034a1d020aecb4d02ba0c5c09243018e521b3c130829e85f70404290415d801a057208bc61f022d0bd630d837485d314d43f542ab8c2e0aaa170c0030ed10b5e336848a85a7159431a42c58c321f82035c53700d504463898110857318342a542ab86ba1d8a154c0db0a610a361468650852b1c6c268428186ae0f8c1e3865f08c109f66da853517ca15b432d4279876a1cd213ac3e504ba477a137c3e30e7d09b625b8ba084d309641ba42558d9a088a126c1630b460602124c70f0e790916218855a848304642584217830a4b6c0be421182c6060474880511ef9082e0b185a31ce107e6149818083cb1b0c0e2419f883638fa03bc49b00ee06420c6c075056a07920c1c8750d7505ae15a84491fbe1b44250416783e610aa082c6f9231e16ca074c1670301036692c80fd02fd032624d8aeb06fa20dc27481b4808307e402040b584ca123404fc9ff23b902768f786fa8097012c1f540998de6395c57b408ba37e455a037c78b0f85014e1ee818b013100361e583c300a61b24006806f00a615fc0b1812509de1b341a787290e66000c3b490251b523c241a0802d04162cc429d819d07921dfc7a7808b013a146413c409d80061ccc006805300de13bc092857f0ed24094366834f1e12058c3948341166200b40ce83c91b52082c3bf8a6f011714ec06f81630aca1ba410187bf0956146457d84a51e5e3b2488981d101160a04142844d16562c0c2858b26811702746a38d4319d2022c586409d850e0fdc580408b81d23192037c0530d920f240d8800d00a61b34394800300de07fc2d4808b001a0d3c3948239045209b404981908117022c006834f00a601bc11482390e52000c36681ff0b5209342f883930e82465404e809f04aa0dbc0ce8239000602d4797816f09963cbc8468083172604044d88757095e085a05ac1851dea07d426581050489027e1148239000605342ae8307019622c48288184813b00343948053069e107411c85a9045209341c9816d0bf605cc2d3834f045208e439480030e0a0aac36d80cb24121e9428f8024811701bc1b7800d069e014c03787290d9a022c04f809d04d2009c3158714813f003400180530d9a01bc0ff8729069e17ec231408b80de021e2d2862f0ac501be029800d0d9a1ca40018b31029a01bc0438da904d6067c01482030f7e1074058851115f6169c846808b1e5e05d42ce8baf13aa270449f89c9135e112c7ed408b801a2cc40a6908d0b4e1ca400180531b52022c13781690e861bd4685408b801a2cc40a6908d0b4e014c366800303063b2474b8baf211a169c0e887ab135d021e0068b31027a05340c68729069e000c1c9816d02d6022c0588447010e0f7c10884da81170034394834f00060f4c1ef861105c2021e04692090fe2021c124406f801a2cc40a680530d9a000c037826b033e0364101406f801a0d3c5988729072605b40b485f680a7003405e806f00a502167bc85a30bc101be092864f1ef1014e1e480030cee003405e806f00a60d3c63e8229047208742a1808b1195014e1e48053001a02f432780b480a7014c1b7806e80a701bc05e800d069e000c0428053005200640138c7d0481014e0018677017a00341a791410e520e3c2d4808500a601bc1f28003062208e412a85d1013e438436c80c90b4e04e426589b4819316c42fc837f13690216006834f00060cfc03780bd0e52021401480190196035461382410c5e1c1414a87a50106158c29085fb00490216001800d00de032439487030ced01be00683c9069e02f40c68b31029a04f40bb87290c160f4c318806f042a02142238df5091a1d9a0cfcb31029a1ca4001827504de1d0c8fa819f1d7109d61a780030c060d040cf919084db0f7c26d41cb839622ca12ac62d08a9093695a82e884932ebc5a14245817e1d5a11dc0a507f1009e013802b0a8908be1bf83e50e89088e361848283fb3a0c78e81fc842f1d4449d421389d21d1a0edc939130e025c4b5400d878600320eaca731562121c56741c9892a03720e1c13d029200ca0dec39d1411069636b86d501b905561ce8a1c801b0f2c00640d7a23a38f2006c00d00060f2406b400d82aa00343938275042e0694189921c834b05540068727000609d410b86c306261eca0aac3c90006))))) (q (q (q (ReplayFast.packedGroup 6 0xaca076c05d0006187c84680ed01f2109c0d789e714a6292c531871b0c4a188414040f98c3e01740ba80ed026e0acc19b80f9151e1b342028695151503e602e82fb056503b602e8175211a187c16e8337067619ac07681af0d9a1ca40eb80f90d2a2a8c20286a114d103e6225871f1d0e20a443480f90e81075e366869515aa1a842028a7481db01740ba82dd06764234335800304d218040eb89f114a62a6c56481990a56296c225880b1062219474a848108fe15dc21086410bae03b435b8fc883af05d402e82dd067642340eb8a4b14c63a1c41188251126215412541d780ba05d416e833b211a19ac134860100061a5435081df14d227b45548aa30332083442a83cd12a2495c89d882910562a544308aef0a52075a0efc6010a56296c7438251105220ac0ef89fc84d342345608a5915422b642e68e87113a209442a826886770cdc17d8a8f0d9a1a5454584050d42299a17dca8314fe42342e3871b079a25340f48c2f078a04ea16ec17505ba0bec394861f108203ba17dc66b05f60cc635189c885f70ba40e786a3138209444ef42e98d46275216ec05d05671a8c4de428187da215444b824a84d32a8423a824b15b1029e0a180a682eb05d402e869b238a2a3212ac52b0e3e3812128c59b0e32112c2e38e948497171c2f68f38845720a441581df90c2075a031c49b00c5075e31383630ff105d634d861f0cde2b1402e8a8d0c3e005c009801504c21cb45308aa506020a7c7448adf0d4e1cdc411412f8e520cc202fc3c71eb1017602e8175089e01740ba85a5025e045c02f825d0bb9045e289915e80bf0cdc30f811701c2490429c805e822f44b42d2861f078a055c19b829d044208ac1258116832f290435289ae81c31694070417580ba187c26884ff08f616942f781890c3e0aac337417382ea0bec2fe405f8b4a49042b18537097e117421f405d80be01740b981df0422065c0eb86cd078a0bdc12c908f0bde156412882ef0d7109463668729066e08ec17841d780ba017c0b981df0422363c2548251078a075a128c3c50d0d065e02e805f02e6077c0cb82119b1e0ffc0c78537083d077e02e84a909fe017c08b818f036e363c09483c505d2074c3508a6d129629f45358a2703d2077a0e6c4fb158a1e44530418f827e052c25b84bf06f60b720b9c66b00be05cc02e861f0143004c22f83010142038c24c82c505ce132a0b9c66b09fd017e02e84a90c3e017c39481730d9a0cdc33583c5031e0fbc1ad840505ee0dec12c861d0cbe09420c7c05d02e6017c1e28255022d05ce02f861f198a02a600983010cdd017e02e81cd07de017c0b98ba10ac243bc29c80a9097e00cc1e2809e82e701741e2818f00be07343358211095205cc0ebc69515862b7452e895d15462ad40eb8a3682e70fbc02e833709522f0c21a838502e60a642064173853a05cc1c683eb062624dc26082f080bf07341f7805d0952017c21a837b078a0de40818033060e06820ebc1e90b3214bc0c581d6839b01740c7866b04220f1402486a114d229b453e8a41144e296c2cc86a88393088412c82b3013d065e30f80128207088416e405f87de15843898539097e017c16e8102831f017427f861f07de331433780e38e5a09842d484bf078a017c253877c80bb12a430f812f00ba134406fc729000619ac1e7835707c6065c83e8391050209642f7861d02da0fba050c14b085a155c1bd81cd068d017630f80ef00ba052c09784a909c2363c29081d307fe12f405084b7060e107a050c3570006187c13483e5090a1a8c49f89c9135e27044e281e90b32466202ec61f01de13440978d8f0a42074c25e80a100ba14a4183825923ba13dc1e881530d4627244ef89af09d2270202ec12f09a212f4050835707de12a42708d8f0a42074c2b0855d0b26017438480e302be0e441e886a3127e27244ef81e9041a30ba02ec35708ca074c001861f0e2a1c5c0c780df00ba0804016868b08560f0404083d1071205f40f086a3139230bc4ef40df8dd212ac1398d5b182e072406f80810676146458a8d4b1ace415c23984d31979063e00186a30c46266c4e489af138227144ea8363075d028621a818f0e1e072428c80a1099907261d2842b0576072434444bd895212f2290c535025e187c285caef01dd13a62cc857489cb01f456c44e18cd6134630f8016897b000c1e7445f8312160c22f84b6896b29a42258a748423062429985a1160e1b9c10844a78a6e129a257c9fd13e227b417c89e489530f3430f84a90e52468c42080168953051c30f81b307de3a8c35189c10006468c00b899b1392277c4d7866b0b8e11944ea860108960de44e28c4106ca0eba253c7130e1e1c2c1308ead08a60faa04fc259013e3eba1a3c2612281066642f88250a9a154c3808fe683130d641a341358f02123c05a40f98d4e1082003c0f9031204d4003406d833201b2037c06f2505060e1428182894b1cb41bd838f072209942c644a39fc6414408084cc81b303640c0448d85de1332117c729045d042628b80a5066a04221adc22b00bd0946019830706b506860d0825087bb0f743c182ff01b9017e03f805e86b70d6c0af813f0c7d122e2e8928286571cb4195838e88fb1a845dd421b8e5e168c10d447b88c619ba23cc6f70bf911ae14f86d30da21182231c2c309be11861bf80dd0a120294084444d8a2a) (ReplayFast.packedGroup 6 0x2b2c2df852f1d5e0ebc41885ff0c0a20f456783291c81037e01489d101be1a945394123816600a4091899712d626444c68999014624e410285c322761a9442a8987104a0abc4c481311bc10abe35a86671316092c4c942058b3616644c481439b1e262a091c0b30246050c2cd85990cda2a346c78aa4828719b40a141658e3230ba0a1cadf13b62adc0a1820513ae0f1c3068005147220ec5468165154a062433486f10fde110c11281b9231e11720b2c5cd113a0be20a1c9db0ca62f3442a820513ae2094002909b1bc22a32002c6690009048e0148ab1024616648498a9d03121d4c0d9412380522b4c2e180b315a2048c4ab81b301de19ac565824b153a0f1c751818900522b4c880847102ca20ec617803303c201fc0a182168497479c41a824a824700a456985c32276215c429866b1066224c565910123ce1cec54e83d1063a11c2002c6b5000902ce05982730d3e2f6a01bc5350245001e30687bb00ea126c1ba8dd50f8200dc00384c8800b1834219877b230608cc1838005083e12da059c0b30d3e2722091d15d159902ce0598122850f125c02241938d262a2a059c0b3059e19a428082cf0dd21a7c07889d713aa0b340c989c10de20ab40c4883b0066089421b85bc8327112c14386a7055e16fc4e2849b15de24dc2a189bd03c615041128192850f183457b8aeb090a458c4e240b3859e19a416785010dd21a7c07889d713be2754166860d05f60a1c05985c313890b3e3748016859b164c3ad89a4850f277c4ea833b138109ee6a1828504ee2c8c6b88fe31b522f041688d96826709ec1438d37161e36a47f18d3d059a2eaa095c34b0e3e14ac16c8321064e0fc416783ad0fce1f6c419886d068a3f943038609025604cc2e485c51dbd0de635383758c1a2baa1a3c59b05b90cce1998e9485bb171c16e433b8b8e0bea199c8330663106c41e885709c50bee2f58c1f21a10b762e68fe50497227441988570495059600d802f02ca012e02583fc84b7184c12d40019306000449a41cf885e10dc1bd415d88721554218853c8053073c0ae81cf079200a416e81ce85e71cb422942e98a2a08fc86184cd00aa0c3425242dda3461cb426883c300dd0ace89b84a085030d3c86540298052187c339425195ba2a2c55181af1585090e4e489df138206bc4de422b8d32265210cc98f133226240d7898a83bf099c1f541cf80523554014847d043208ac0e7869513f2077c30f851506ba0da410dc1670bf1086610d80290456187c10c86a117761a5489a835d0ce508ae01481df0456187c121422b839e0f340e783c5045508f61eb85c306fa062c11e422b8052442411591eb04a200540e7425193ca0f5c4a081e913da12bc38d85c70612225c61789eb107a1a5435085931eb627e44f483b913dd08ae014861f03be08ac121c6c90ce508ae0e783cd039e0f1401485cb005243fc8f581cf221208ac12180152035090e1cf897b13120f5c836422b805247ac88486a117760cfc01490ff20360e7c2e3871b12f608ac0f483d7112e30bc41e85931eb60ee44c641cf8436073a115c2f912f5086e01486a3073e25aa0efc1df043300a434d90ec83af26f4098893e835f30641f98a7682eb062c931410381ba10ac85d867a81f7083439d40ed86b2040a063c4930321017636e87e8809b034424a850f036900a6026802900ba301c35088f880bb013434d892a8053013402e8029002a1a8c4674029809a247406a802b000611a44798905121e236400c80290c3e112c06383c52592086412189310b8e356a063c5990e3e1804472834b075e242c6da80c711fd0176335861f122101360269111009a0f1407d804d06ae03b402e800309a205d40b185a3161220741f085130be905d615981cf0d4626bc4e089d5084e14ac52d90af0c0208aa07dc04d078a1382026c0ed00ba187c0ba81d7009a0cdc10d8729035e1b3420e847707f211841db80fb063e0204244843b1a36009210dc175002a0174076817503ae013410d80030c3e09444f38a2514c629645258a4907ae0d2c30086a10a56290443f8369112e2322128c05d01da05d40eb804d0436000c30f825106d21a9c2268247084e1a54140860105ba1bfc31e886510be209431390af06c627b216ec29f15522a8c1068351240a1e6a14fc59704a90a065508ad9146a0f5c52d8e19215d094621382f30d4208345348a7513d2289c29585970c0235b210dc61f0d42299c1b481090d2a10ac545404d82ea013430f80ed08f613fa0ddc30f002501360dd817503ae01340018015084e086c2958a5b1d121a6c41189fb14720dd456b421b8d362a92026c05d0099075e33580ed02ea075c23184fe83af075c0dd41df8d3627ea0ebc61f00260174076804d084e098410d872d053e1a9c34d8a39154a2b7c1eb8e890e3638620bac0ed09a205d439486cd083a11dc19980dd01f637448d14175800605d40e7c6a3133505d602e80ed09a219ac159861f02ea06663bb81b280db14540364175839e05d435189c082eb14ac52d86a3215e27544d38375104503e632485ae81db05d407680f9002a0ab43668223234503e6076801502ea03b433580f90332109c0e74199839e0ba4198860102c61cbc001861f0b361a8c077899b13be066438c889703ae0d5c58483d107aa3bcc4e241d7934e0a3c1a590451c0903e602e80ed002a)) (q (ReplayFast.packedGroup 6 0x192a00bc0170cda001400b80370312168c0b1820b0dce03c403f81ef20ea05fc12f817280ff12cc0b185a30962093403f803309ba101c04d40f1831212cc2d180c9251641d40f784b0819301fc019842f01370a6431840758b3e01ea01bc0170cda00da02fc275137900de00b8669016600dc002805f01e201b60f7815a80bf00dc88883ce806f01b4002801701362a945308ad7151a2b7c52d844b0a56165c06481ef01e2275c01b805f01e63a542b9841b106a16f444e8299052e211c07d405f806e01d436e82a71a460fdc1f98dd900be37f2064caa5151a165c2958ad72136153c07889d71046032441780f31fc9026e04d869f13a9026e04d869f1381026e34f809a813f492423284110b69026e4d789bd0b2e112c09980f113be1ab44d7844b137a165c04d81ef006e01d404f413393be27143dc82eb1e82434204fc9df0d5a112c36e89d91a4600e41f9884280eb183424d807515de0aa484082bf19f6027a04dc9bd0a56075c2a789d7104603243dc82c0806f4924609803680db005c3368005002e16943ad80f0802f00140368199002d01b6002809b026600a454e8017028601b40f88ad280db2954225871f150a165c09b8ab1036601b407741378a56173c1758e951062106c09b883d23524a12058c0290161056e11785f882670014896809b8052001400b89f3153a255c52a8133150a026c0a1c66b1595026e2cb81310a56153c41187e301362b4c8879111036e0f44518814f2065026e2cb81310a56153c411882f23ce2ac40d980ef226e059c04d4133800a113c0d940c98c1a0322095c2a713fa2aa456c8a8f14762b742728a5b0a560d2c302879881ff20bc2bb40b393361a7c4fd40058166001400740b381660014014866d14a902ce00289af0d3e2982058c3d1224e11c2053c60d0f61018e24d92b8806f46e42624005800a02cc5629109005219b455e40058166001413980630256266c4fd8143000a04ac03180b3016227ec33389f7014e1ca420e86cd133627b4233859908960c9401b85a71baa1bd43a040378e5209cc29a803702660c0c13d828504ee0cf407f8b1882671ca41398535006e0c0c0998d371a8609fc06e80ff161d018e0598029025627cc4fd8667014e001409580b313f6056c29d872f133600a44f9827302c60d04352835713d2018c900415b933600a44f980a3128227f413989ed0b321c6c2e3866713ee04bc0f4913b226a30bc42b83d1106612445778e8c825f1c6c8a7889b225d029e00282730166029c058812b133627ec4f7866713ee04bc0a189ec825f16642df852f1d5e20c4419883d10ae39042f5907f090a13cc4f482231d16475a058c0290751029e0028273014e02c4051812b133627bc4a089fd0b8604bc4f5917b0a5a056c39781630cce08f40f4824913ca07b434c8357082e121489a91bd040e1a3a0add17b13fa27bc2e18941133609cc2d38699064a07a489a8de71a6618348c78e96825f363c4fe89ef13da1664125866713ed04ae1cf800482471b9c31884b101b1037e02a914a816300a41d48004800f04c400340a7816600141398656800f28441be4005816600a4053800501be001c09180b3132e00a44c8896b02560f1c34c80b1226904ae35289870d3202dc89a41238166265c01489910cce1b34394841d0a6a00dc181812f24ea363c4b5897b0166265c014899103ca265415186671326262c233844b1a7a0d9c60e8147079d001e003866d036e03ba003c0b300522b4400386691de5001e059812313ae2a942d38a8d0b36276c494892500522b44394860d06022b5c3dd844b02b60f1c51c8007039a147471140078b36112c095800682b7426c1208c3e824702cc0148ad1024603c206fc0050052037c4b5899102b60814397853b0d4a261c115835722ca31f48de422b92d608ac031c60d00c508164c48999005226444c586a50b9a1a644c3889d132a0de42d7415b8166265c00280291322028c4b586a5130e10cc032920081bf001406f815b0cda08144eb853b15de03c2102c0df016619b410242758d4a299a127ce510d061a1467f420595be2a940788a8d0b9a22742d7837913ad056e00280df024619b407841238a6a10cc8c18ba122ea09b40a5828681bf00a40598ad115a6037c5428123153a03bc29d820506ae2c240ad81b2840b19ac1478b50824706bc1b2852b0e36173444e87f90b5e17fc0d9824f01dd037e29a850b036500160598029000a029e4f9896d0cda27ea002c005040a001409180b3132e25ac4c680291322199c05380df02871a643239134828304c46f08e9d172d037e4c9898d0e52262c2d385bf089610742338e28814f264c4b581430b7e14bc7578831106620f442b8e410d4a17ac242898709e63a2a002c1230166037c33680b301be2adc00285930b362a343b580f0800b00145468141055e0ab413a8189057e03c40c489d70de20b140dc822500fe10dc05342af954a16fc7538a7b044619a456b42238b7e14b438f8eaf08960ccc4184141951a194c4af909b1bc220b441287a710aa2e5c8388a39055a2a92002c9db0d4a29ec00289d681bf00a45588ad101be16648498a9d03121d4c0db814081bf00a436680df150a0abc156822301dd0abe296866b153a2b2c2df871f1fca112c753883110663a541988a7281bf00a406f83c71d4628c43358a9d0696) (q (ReplayFast.packedGroup 6 0x12042bb84fd097209e40388153006a016c02b8f9502fa0f145c781ef0339026e05c87988087028491e80a101f6026c050810b06e609cc0098005045a19a4005809b0142010c05480050cd208b431887110e1202c43498adc81630f3417f837f078a131414d91950e8102a61b9827300260014116866901360284021841b0d262b744fc8a8b0e520f3474383c500920a6c2a38823146e2ad41e887e302e9010e07d87330dba0eac10680a90c6217fc27a80430162064c225852b1aba1e641b181fa81530eac106841b0152042e349821e81730d8c6ae40a9808602c422581930a563a1c22281e31052208c2eb8505101e21a4449882f0902030484c857707b63b72050c0050016004c04d80a1017202a4554830f021204ca05cc2d70c1a08b42c992190e52048418781eb1d0a0cd4040881d08aa0e0c14e40a9814200140058013045a0b5c20d809b0cd2042c05480050e3e02e4187833501020a74123869d1482299c2258e8703c620a437588690181042e16b841b0c1a03b4334827306e6042484f842f078a00cc085830f15b21c7c5478a6313fa24bc2728a3b02463a1c74a81e31052208c26a86eb0a0a203c43487e3105e120406085772042077481982fd1de10286002801305ae106c04d8669014229fc4f68aa10d3a29a409183c51456473c44b88250aa204c41e689508143001400982d7013619a4139837301421a740a18a410b2e299a0a1c1470836048c1e28142828f29642cb8a88828719e416481430b2e279c51291cf112e20942a88131079a251a0a1c6ad041a11b44f58a290276473c44b88990fca219c81981fd0c8502860028013013619a413983730d3a050c4f48a4114ce29d429580a1078a289a0a1c669041a0b5c20d8123078a050c52c8a8913ee28d474483d70696208c3aa88930fc63e24182414385ae0f1420d827306e6050c7438823112643442e780f114a228b405089ee828727ac52280a11451048e2948aef2409026e002800b00260046008923d01da183484e80168017002c552800b0136169c84680050026292c09181338d3a29a2091c123155203ec090c72901da183416b909f039e10bc0c68715006639cc09081f909ed048e54d85010cd22a8417d8a9501e203ee3498aa281e303b43068aef213e135a005c09b0b4e42340098669001614740e680f114f62a345628ad714c2472422591b91c4503c691e85a7039a423428e86690f76388c078869d096903c634e8a408017002c04d85a7211a00140098669045a2a344fd8ac515ae2984295871f089603ec56d8605024618c427a80f11ab1048e225841b23720a7c1b18d5881f719a456b8a61151a183484f818d04462ada01cc44b007235641b389f881c7183484f818c8017002c04d8005002619a411680e3016203de2d3908d00ee18c42ff84f500861c7c22581930d26356429589f901e30d9c1b18e0280ef106c02180770d262b0a03bc44b00ee064a071c5a70cd203b430682d7213e106c217803302be038c394811903f216a2071ca8f14c62b2427280778a02078a005c09b002619a40058a8d158a2b5c1a38a6080171ccc00280130cd2002c36e809b045a0eac03b80b18d262b5203bd08d0b4e35ac03b863109ea38ac236844b13ce294c1b381ae80ef169c846841b237238ac236844b01f2294a005c00500260b5c20d86690136002c52c8a89102a2b02005c00500260b5c20d86690f76183404d86ad079a01dc10685a7211a2a540058e29112e4934236409b800a004c116877b01620014009809b045a1dec0e6851d0cd2038c5628ad714c22b7c2258599247a19a43dd8e2301e20b5a071c09b000a004c116877b01c648f2078c7290c520572071c0ed0c1a0b5c84e8431060e0dec38a872901731a7453e409b800a004c116877b013602c6534869d1549026e0028013045a1dec0e682c901362b145308599052a0f5c73a409b800a004c116877b247a0014009822d0ef6073433480ed0c1a0b5c1e6909d086200cc0c7815f0d7e164c04d80a98d3a29d204dc33b0d3a29b2009c809000a026c0848273015202c400980050e5a098423540b18052295454e881b037600a45698ad115962a7452a8005078a00a41b989f3150a28c429580a08153001404d866f08c60aaa050c44b0d5a1c6c8e783d7112e22643f2883310ce191481985771fd2030204dc005079a00a452a8abd153a2b4404d866f014202e41808588814314042cc873301620a5204dc029013602a4569409b800a1ccc04d80e301420fba04dc029000a15bc1e2809a81732afc4ac8a9f13ea2a1c280904c813703b41ad830704220fbc220803280db1d2c38a40378d9a11da00bc5a50e3a0c1c12240118b4a1d6a002c01717b63a34002801100da004401b80170146026a04bc147086606fa02cc66702c63fb421b81cf234a099432a84dc8023004401b8667002e026a008c005002e00dc008872f0b46058c02c8d8f0492048a008c017000a004404d8bdb226e3a32008c017000a2f6c04d80110a2a3a32008c005002e026c0f991ff223e2f6c05c80f71776025c07891ef24163e841c691dd02e205bc0b4800f08ce00442ae859723ad03c637d81670ddd02e60f980f123de482c7d080b881e307cc0da86fb2176100408980b9871a05c42fa409b97b61a7c32b407f8c1a080c8918631005e02e201bc0170052) (ReplayFast.packedGroup 6 0x195c34e8bbb1fda0bbc17184cd0a2e00a4005864b0c161a4c0fb9134806f182c317842f039e12941fa8969016a135c739808309b200ca007c00b001207cc014864b005e182c002909f010647ac00791ff007e475c2cb872d0c66010c07084b1033a060402880371fda00cc177808905c60fec1cd841514ca41542e7804680a3182c396862f039e04d4078404382e217cc0088c7d039e12347f6403f80520024005864b0c1600142d2827d213a1db400b8bbb006205ac377402f80520024005864b005e168c0b1820b1b1e1b9c25880d9013d00be050800b001200bc8eb8f7f23fe1c7c007844b000a00fc394841d036e1b3419180dd226a07cc2448605226e1a9c5dd863b0f2a26ea01fc0a10012002c00791ff005e475c7bf844b000a0f1401f91371776108c52181e2807f00240f9800b23d63dfc38f844b007e2eec21189bb03c620a42798869061a17d48978171226a47e41c68da9074900fe0048597224a0024002800b0a2a0c340f991eb1efe1c7c0b891f9071a36a41d29135225e21ac41a91e714ca064406381130ee500be004800b000a19d43a783c50cea16947bf80ad23d6003c8ff844b08a2299401783eb13fe0c6c3da8e2d0d6644d2017d1eb23fe29942e781170646375c1f88dfa80271ab4295844b0e3e3a1c74a81e31052208c2eb8505101e21a4449882f0902030484c90cd0aed002600283cd000a005400980090cce004c004802f0b4e002c062800f23fe442400282c91efe112c04d87290d9a0f14021801d005a00c4308822706b200dc8c2815108ca0f4c2888e231ab230fc0ce91970a060d9c6708065007e2f7a021c0090016004c8ff800f018a00bc7bf809b0e521c7c22591d70b4e4424002804300a22eec27c878880a31b343948080808714ac20d80431d0e0144411815301fd026e8eb910905ba47aa017c0130012199c0058009000a00bc36687290026026c5dd81b70ddd026e2198080805f002c0098f7f018a003c884800523d600bc11392b30161020611d86b8809f026c040402f800a0f14009800b0012442400780c51efe47ac002804f016218bc3158237177613e401a802f017244d405485c723fd02e601980c522121eec1ca841914ca12148b191fe805f00bc09f826d034102c65dd91ff0b8e41fc0978857226a20340cf85bc809f47ac007877b086608dc3bc813f096e0b9489a80a9009e0ec43f940a9825e47fa004c005002600241ac822700160284132812d0162195a032c359044e029417380dd04c645aa028c6df01b10026002801500260284305872d0016001405c80cd2212003c062806500122eec28e8051015247248eb40a9803e14743968bbb2212195c0078501042a10241c38e2f226a121c0728a6480131cb4305909f01e23fb439680090b52054425182170a0e1ac418f90d7098e1e2c05f40098e5a099c32a8009017e03840a886bd0152085a078c42f0066057c08c80d880cb002c03280ed97761a7432b40658016004c05080cd01720192070c15f0dd901968848657001e140406280e108363fb4058841b0c9a01940278e291c6e11bc3ba8b5681c347ac8ff8ae723ad033605c85a6818b003c884859923fd02e6050800b0cae02e405dc69d177502e60098005006a002c22b84330ac212dc17280b18d2644d2054c6b1019902860058674813f1af4318409b8a0e05c413591ca81130bbc2654043885e073c21b8042810305f4330800912d20e32038c55b086212da028c01304821474002800b00e208dc7f68051039a312c6b28b5506ce0a144b64071806610f40af86bd1fd9011e6268ce716ae387c6db8d91008e043c13f832c80bb074c02e40438066057c2d49191072100de30882270c6100d6387909d060d004e014864b0017001400a800a80230224062400b801619b40058005002200a452a833700261ca4366841d0e9e00dc33583f908ce118418f851b010210ec0124013801600a44f980050022295454e8ad3006a2b3c0098a85103614ac38d802914aa0f343358957159604c489787950a9d004e19b80290026007412c822103920a740709240806b00a40058a9d0e3627cc002801114aa245419b86e904e603b43358acb0896004c542881b026e14ac5588351013e29cc212843b13763a546e38823078a175c2ea83f107ee1f8c0248a31206604c405d8e768027169489683c50bde255c8588a3102ae19fc5584011801619b400980d70052002c00881b715a5004e014800b153a001455e801115a619ac565871f0d9a27cc19b83cd080a29544ab8acf089618140098a85209a04c42798c3b0df620a4353913c802700a43358acb0d9a0cdc2028acf0c0a0d6c17b83c514620d2c1d78ab107ba029414640118052001454e8a5500522af42e3871b0b321ccc0148abd079a255c0f48c2f078a11c2005c0050016004c334822d00862a944fd8ad714c21c7c0088a8d0a56165c01a8adb0c0a01c456f826f14724944411854f079a426a038cad715b618145528a8d14c21ccc1d586dd0a56112c38f80710c6213d404d40718896106c8dc80b9053d00d65528a61151a19a456b871f045a00d456f8729061e042419a808114f60a744dd8247105221a43a086a7018100d616b841b0cd21eec0768aa514c22a342cb852b15ae112c38f827306e61ccc74a8e8703c603cc414882301e2203c4178a7b1d0a)))) (q (q (ReplayFast.packedGroup 6 0x57c39491ca80a308b4334801500060a7400080db04e200b425880e8809f08b431884c3098200ec58d8669002a46e41e2841b079a000c2c985a7018e13c435385f902f60a7412380011b0e00dc885803d233e03ac0608795209d01361af8638807708b431882ed065e013402a80d50076013c20d8b1b0cda19a4001801509924234109805080ab19b4969850880a30004009c3bf1b0e00dc88591a7002600f2027c3c50002148a01dc2ed0075013619a8291045a18c4150832f0cda19a404982df009a1ec40d2868a809b19b4334804d09da1e3a026c015078a19a40268019065e120a026c22d05be0f1433686690e8218c426080610c621304049909f09560b2402681cf054e484c6a98bd303062ce2026c015012618c438a916b071e135c2af8381054e484c0248c3519b206b45e940478002361c02380031325012e5db8ea8808f00040aa40438002176a01fc001221500f600089ed0732283a01bc03713ce0004034403780022824001839d130900be00091048053087422c40278cda0096000800d220900660008730801f224c1ea400b8052267c0058145004d002e0148025142e002c5108019016e288c24d9283143a00dc50c83751fbe093c007802d005e018a01bc0f50053002c5108019016e288c4a18025142e126c9418a1d078a00541048a0f03d2171c0b283090b260ee45064019801628841e38019079a0a2a00cc00b1442069c0248019133d00960058a2106a200a44cf83c705160062005c025001608c2017c5350a76283450785c70b2a16bc07c889d083621644b785268053126c28a8351250a132402b8282804f1a8c50c40258d36286200cc6a301462862008c3c9133d003e35386b306ea287a005c8dd01c6287c3748693144100166d0897680030004005800f000a2d32007c001001600a448c834f0126023c00c800f18fa16e4013400f8016000400783c9002202f200cc00b000200a400789190a1a0534043400f80160034005800f00520004001891907960f24904872d0cca22c406a81e7005e002c00180010032032c04183c924124ad41e588b107860d3c06a8db50a1a053438281850a3e1e9436d8024801f000400583cb0052000c1e4920901aa034c0658f090cca22c400c8083001e00be3f884ac801f000c1e483c3011a023c0a681cb035222ba005c0011aaa002c0074011980e204a007d2d30001002e014866d12310016006866480030004002800b169a04941e1800d03bd002e000872f000a0b84092816307863ae40068010800300bc0008667001d0006007802f000a0034396834f000204a40a4813d029a00dc2478289001600c41329141071e05b40b482f308f1002e002802f001e04f40a48253091e053400683cb025200dc396834f0386136c088848b0ba24a141a7802907860f24223800a8003003c01780050052000c1e5800d0e5a0d3c1e18371079201bc0cd823f007a45041c783a1061a0fac3e986f30eea036c1798f49054a123c20780550ac2000428382e914dd000600081a912ad00f60028003005e003c1e4834f06e2066c39683c300de099c98a803d00aa1ae4537400f800a00340178005069e003c63e803f0c160d3c11483c3016900fe002802f0e5a00fc1a781c31f520dbc0018fec807f00140068005069e003c1b8823904520f0c017860b0e5a00fc2bc87a1065500fe017872d001e00141a783710c160f0c1e481df00da0c442e88be3136a0d3c1b8823907860f2c30583c90e5a18bc12d803f0ba2011201fc34f06e21c5410e823907860f2c1e4831121de0ecc036402f800a0f2c01f800506de00fc002802f0792010c1e180030a1a052433a807f1e79010e002802f078600fc094800d0792000c2738149027a0f7c3188675021a46e420d82430432169c84683250086154c1348823105a1a6441787f50f4e09440238ac912c201f486a82db1ab1011e0238a9b12a228ac0f4920c808f06bc2958a53145e3abc22583d703a605646fc404395122a3c5418a7f129a04ec38c8690807f00141a7802f001a00fc021804706e208a411c800307920f0c02580170f8e017c898862f1e7a022c0cb804d0d4a289c53e84b5064a0f5c5e08dbd05aa36fc6cb404d938227544dc844b08462f5425c81e28097304c2338d1b0139011e1a7837104720f0c1e4862f250a102c09380df020e013441d82b2808702f4002403f80860014017800d007e0d3c1b8823904520f241e18003211a04e435e815f07be011c1c583890cea18bc0258f3d01160a3c77d8d0b072e3c3405f87a31309012e25186b90a0e085a023c005069e0dc400186bd02be0c4411c83c90272003411483c30ad23d342658675008e0e3c1408969164a0c32023c87903fe43c42838d0a80870014017800d0b4e00fe1a78371047208a41e18003060e487c2ae804f02be0c4201bc02915a62a7454281af157900be0d88004801f05dc002400b92ae28c455881d5029e062c6644009a14e1542002c005079a0024017800f0b46058c0058085203e4692005c02f0052002c32586670016002400780050052192c01780ed02c6168c305872d00ea427c02c82270d7a07641dd804a801f00a4005864b005e199c0058009005e195c00784df058603740f9845b0175003e00283c50016195c017803f0d3a2eec00780290c96182c002909f006e0024005802f000a) (q (ReplayFast.packedGroup 6 0xf3c001806c812719b403840278d46023a012c0270002024c04a87410e12039c01240958d860092013c0951eaa009a012c0250111025600083c50125009e01380ee812700940e08088811f010c4cd4025804a19b40474091801625b2047c6950055023634a808881171a8400c40898002287c0058399132a000c4fc4087807202cc042c69f0085020e29a805081030d7490e86c1237e3cea03fc6c10a2a3cec74b85f880fb2eb402840798b6a014202bc3cd00561a8c021c001227d00c62cb80368057010c0018056802f00c4015801680ef39fc32e84eb15ed01ae2d2806a80a30144001800b131901d6213803680e7003401c4071805e0044001800d133225d41ec80a30046018c4b58071131a0f0c1f4897b0d322654306834923da076c0ca8bcf1d622e6a038c003127200344cc898f056e0f0c4bd406f8ef6169a036c673002219d2035c03500e21572005c39d073e09cc005406981ae004491e40678d3600e202bc05713e50196116802e80c724e40f4898e80c307ec01c405fa3760b4c554403b8eda025c03580730866052c5f2803a80bb00044a1405b800219c202cc001234d015e00090a280ab00048b440518002467a027c00123b1013600091a0805300e41b080030052265a022c04513c600040264045800625e40008044809b0e645004045873a2802002c00100090046020800306c2002c00883c9073a0742016c013005d007638c871f1551006e34b80198002445a008d2b50022145400c839300360064008860d0a2a1b1c3368e968037183416f9146803344dc008c019002208cc11c802e8023007495a80110df6059c2fc80118c1a18c404c86f3038a146c00c805b003a19b4011801b1df60ce47aa80a3002206747ea8371079d006600c866d0106396c07e85f880330064011819680530e7400540238cda0f240174019a56a0064379821a803319b400e8667005a183477d81c515ee1bec24483391eaa008c04c84a1015e18c41718ec306d6006438a40238c1a007477d81c509120ce47aa86670cda36a40168467256a46dc011862f04020b8c7b2839509ae00a42db91d10e61008e011860d236e169489140238c1a007477d92b50046301419c84010389008e60285f50de62bdc214801d0cce19b42fa86f3038a3d542fb802d0c1a3bec23382bb008a02640118066808b3aac0e282bb236e3b3c21e860d256a18c47b28019005100760208045003a0f0c1e4808a808b0f0c37a81c5000601143068d070c62102421e83c90b4a0412022c6f515ed00b601680418cda00ba016c02d0006168c0208775072e17f2020c64700060f0c333802d046a183495a81c7051e0fa431785a30082001403389848083191c1e1802d046a183495a81c70cce0a3c31785a307d2484c03381bc805b168c306863107860f2c01686f3013246dc25d402d8c1a0f0c95a86c700060f242fe810503e6040a008c3c3005d002e00089e1002228641e4899f1ece0f0c1e580410002281c4a1800d07d2484c4ba802d04520d4c1b882cb029a080c0058a130346062c65f82771975010600083c90786003446e80450b7a013421b8040809b16f40268371027a070c1da87b703560aa415f404d8c1a1c4c3868355102101160068a230786281c1e589432426267c46e823906de0dac3528a0b0372002c509818b19de283c0b0853f0c7d010600083c9019e267a008c00113c21a8c008403ba1de02ac87a8044807300041df401380261c2401c866d00761d14314860d0cd20c6c37084ed077900ee00987090e8200e61e2822d0ef6000c3348047002618342ff866d054e005401b812b041a008c39c889910ce015431d40238002484a009c22d0c62008c052803b16360ae404a804d0cd200548dc8091083619b400180410072164c0bd829d01ba0c6412e83170e8e004a01cc015000600e400080372216165c01e403983c201241e280150006011c00083bf006e442c01e80eb0a5639dc02c88650071010611686310076012433480470046130c05284c105ce2c6c15c804d002a0f14048909f079a19b400182c900820a4c02f85fd00ae4234028817f0742221408f804f00ba0bfc1df80f70079017e00a8342808308b431880490cd2008c26184c116360ae400a83c5079a19b400182c9008217e40284041845a18c401184c3163600542fc804080b320942a68a8b141a0c2c514404f8b763ebc26b40418b4e0612011c669045a00ec1788001009e01341e280910cda09cc255861f00b2008c158846080471d64020831300460fa2020c7450dba484c1538d531b8a2f4c0208d8080b3013c0848669045a00ec1788001009a0054398833905e2024406e83150e8d0156225803c809f00041168b1b0c6200ec00a85a7211a0bc40268669237219b43ac829d009e0404292404f80060efc6c38037007a468422585011c450136116863100760f1400a8091085e2c6c84f83cd0cd2000c06d80d1009e0bc402a82c7005a06742588001009a012402c81f5211a169c5c94059878a036c1f382f1058e00b400a809106fe031c08e879708a9015624a8fc115ed014684692d702364a6c0288e75151a2adc4fd814115890146023807701f5013e027822d0c62130c01d82e71636034406d8015078a0244217909f079a0144149805507ce015c2fa81f480af17f403c405581b60dec8f180c90af2) (ReplayFast.packedGroup 5 0x180438c8e991c0a062c1a58013079624fa016c66b0102161403f4015808600ac34a80890082104c00e835d002a0f24023836900260d2c017803f0c0201d4016402f8b26059c588402d84aa00f200ec04100aa010c0158695011200b4017835d078a00540238369145228ac300801d006e1a9c03a80311d0e1e5431d402f808600ac351802e805b010c01586a3005a00be01789a6805b00040248055078a28a4022809f140e010c01580751476484c0258695011201f40164055801201ca016c3c5145628ec514804503d2026401640438002010400580928083002401440398796004a019c0870cda000403840098dd200241e683cb010d002634f800900861ba4009800300810026004802d8792004a004c02d00120d8405240098d3600ac1e283610d260224966809b006614b4000805900aa0174909866905ae04c4023841b001100ce306909f013a1a3c15a8033033a01dc03c403380f6014403b8032805b0d8434d802b005a00e2033c19d00a100960158025001a019a039c02500e500ee4f2800123c100e6012800d015100be01d8361000200e4042802f0cda267c351802a810b0e6401d4039810a00e401d4085810a00ea020c00b041d00ee1e1801280370054277801b004e00aa00dc5a1167a1dbc218813f029a006c000803b1bb6089201dc14d005d006e00d814d0081006e3bd801b0b421dbc218923d0a66162c01d858e803702b408a80010a66052c3b7843100364ad4306803306be0bd415e917306ee0b2c12b866d014d006e044814d0ef6006a056c015015a000c75183ce815b3a8c056863706da0cfa056c00100e219d201cc361007102ae34b8088815300e4052c69d0031025604a8018804313b401040918002267a03dc07b01220142051c00b1332000c02c40a181061572038c00b00e100de2258036813f166c01b40518b76014204ec49b00a1025e24e80508123127c028407b8a82014203bc54300a100ee03b87ca803f169401d4017803e005a030d2b3012d004e03080390d3600ac34e89e90166004c0484061804a27f403080a30142266c35186a5005627a4008804d013e01ec267809c80f700dc026859322f6166403d89ec814302844f486a10149028601289fd00c2028c0548351078a0282054c02513fa0184051804d013e00044f09087112e1f941e289e502f20282030c08901520182051c94101460f3405940a3814600ac35180491335028e01280a312810286050805081531a54052c041005502860d389e507ae19fc19f89ec813f170c2e38051175a27b204ec00113c1026e1b0803e813304c453b40978b4a17ba02ec39900b90256001898680db))) (q (ReplayFast.packedGroup 4 0x4ad405588f8800b000c1e480030002008c05480030002001c00d92b3079200d494b806500dd000e002800d00050016019800080070f2c0014001800200e402b8001804a000c015800100760f140134001800e006c0128003007a016400083a324260014004867f00b9001600080250746484c0018059005600140038083248204fc0338025000600ac007808a800b001c00d803d009a3ce444b87e50d42004c00c9263030e0052001c0070036000402f800b00060f0c0a6805b133225ec002801d01060284921859300c615f44c7401d800e006c4c5867f12710056003808300a2003e04e808c801314bc4fe89e5128227842e78052800f0024003800b001e00a4011802b0d420252007c00b001e1a9404a400f801625ac001808e800f00bc009802d001e00741d180550002484c00a804300561a54044804d007e013c1e6805d000e41b403e803c805f0f24007402d80aa028a007c015003a010402a804300561a5404486a3137a277c4d289c900ea00b494180470c021c64007802f018601f44e0402f869a0242007c7190a5a170c8278e051c36208c1d3800e805b12144e1809c802b00741d1804100aa010c015869501121a8c00a89bd13be20ec2f18485013a00bc01889c1005a1dc4036402f8a5a00ac03a83a30d2a0224351802d008e) (q (ReplayFast.packedGroup 1 0x16940358449056a1a3c0108097080500360038001000600140048060801700040028007003e01a400240098002001400892d2800b0004003800525aa) (ReplayFast.packedGroup 0 0xd000e0004001800b0c1a00140048011002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36902 : (runProg 6 (evenMask 217) (s36902,get4 s36902 0) p36902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h60 h64 h76 h79 h94 h96 h100 h111 h116 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s36902 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z5424,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),Z7062,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z7783,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u76 Z184 76),Z3837,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u28 Z981 28),(R (R Z5766 u60 60) u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1842 u52 52),Z7244,(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z2757⟩,⟨⟨(R u71 Z367 71),Z4595,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),Z6779,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2047,Z7443,Z2047,Z2047⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5131 u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1379,Z6912,Z1379,Z1379⟩,⟨Z2225,Z7604,Z2225,Z2225⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z891,(R (R Z5506 u60 60) u124 124),Z891,Z891⟩,⟨Z1720,Z7117,Z1720,Z1720⟩,⟨(R u54 Z2566 54),Z7818,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨Z286,(R Z3927 u100 100),Z286,Z286⟩,⟨Z1025,(R (R Z5809 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1919,Z7277,Z1919,Z1919⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨(R u65 Z428 65),(R (R Z4714 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1184 32),Z6831,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2079 u100 100),(R Z7471 u111 111),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z649 u79 79),Z5221,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R (R u28 (R Z1418 u12 12) 28) u60 60),Z6940,(R (R u28 (R Z1418 u12 12) 28) u60 60),(R (R u28 (R Z1418 u12 12) 28) u60 60)⟩,⟨(R u76 Z2272 76),Z7654,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z914,(R (R (R Z5661 u60 60) u100 100) u124 124),Z914,Z914⟩,⟨(R Z1762 u100 100),(R Z7155 u111 111),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2637 u52 52)⟩,⟨⟨(R u7 Z312 7),(R Z4208 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1072,(R (R Z5845 u60 60) u124 124),Z1072,Z1072⟩,⟨Z1957,Z7326,Z1957,Z1957⟩,Z2852⟩,⟨⟨Z476,(R (R Z4950 u60 60) u124 124),Z476,Z476⟩,⟨Z1231,Z6859,Z1231,Z1231⟩,⟨(R u121 Z2126 121),Z7508,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R u94 Z684 94),(R (R Z5283 u60 60) u124 124),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1499 u125 125),Z6985,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2403,Z7701,Z2403,Z2403⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3780,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,(R (R (R Z5705 u60 60) u100 100) u124 124),Z952,Z952⟩,⟨(R Z1813 u100 100),Z7196,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2658⟩,⟨⟨(R u7 Z335 7),Z4408,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,Z6713,Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z7379,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2874⟩,⟨⟨(R u76 Z523 76),(R (R Z5056 u60 60) u124 124),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1288,Z6888,Z1288,Z1288⟩,⟨(R (R Z2187 u110 110) u122 122),Z7553,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3353⟩,⟨⟨Z758,(R (R Z5325 u60 60) u124 124),Z758,Z758⟩,⟨Z1590,Z7021,Z1590,Z1590⟩,⟨Z2454,Z7722,Z2454,Z2454⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5452 u60 60) u100 100) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z7073,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2522 57),(R Z7788 u111 111),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z997,(R (R Z5781 u60 60) u124 124),Z997,Z997⟩,⟨Z1885,Z7259,Z1885,Z1885⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨Z386,(R (R Z4642 u60 60) u124 124),Z386,Z386⟩,⟨(R u71 Z1158 71),Z6787,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2053,Z7456,Z2053,Z2053⟩,(R u121 Z2955 121)⟩,⟨⟨Z602,(R (R Z5155 u60 60) u124 124),Z602,Z602⟩,⟨Z1386,Z6920,Z1386,Z1386⟩,⟨(R Z2237 u111 111),Z7618,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z899,(R (R Z5549 u60 60) u124 124),Z899,Z899⟩,⟨Z1729,Z7123,Z1729,Z1729⟩,⟨(R u116 Z2589 116),(R Z7827 u111 111),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z292,(R (R Z4113 u60 60) u124 124),Z292,Z292⟩,⟨Z1046,(R (R Z5816 u60 60) u124 124),Z1046,Z1046⟩,⟨Z1923,Z7286,Z1923,Z1923⟩,Z2826⟩,⟨⟨Z440,(R (R Z4723 u60 60) u124 124),Z440,Z440⟩,⟨(R u32 Z1197 32),Z6835,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2083,(R Z7476 u111 111),Z2083,Z2083⟩,(R u121 Z3057 121)⟩,⟨⟨Z653,Z5234,Z653,Z653⟩,⟨Z1461,Z6945,Z1461,Z1461⟩,⟨Z2295,Z7667,Z2295,Z2295⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3752,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,(R Z5675 u100 100),Z926,Z926⟩,⟨Z1771,Z7162,Z1771,Z1771⟩,(R u116 Z2643 116)⟩,⟨⟨(R u7 Z317 7),Z4240,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,(R (R Z5852 u60 60) u124 124),Z1076,Z1076⟩,⟨(R (R Z1974 u110 110) u118 118),Z7337,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2856⟩,⟨⟨(R u76 Z480 76),Z5008,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1235,Z6865,Z1235,Z1235⟩,⟨Z2145,Z7518,Z2145,Z2145⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u94 Z695 94),(R (R Z5296 u60 60) u124 124),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6991,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2408,Z7706,Z2408,Z2408⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3789,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z964,(R (R Z5723 u60 60) u124 124),Z964,Z964⟩,⟨Z1817,Z7211,Z1817,Z1817⟩,(R u116 Z2696 116)⟩,⟨⟨(R u7 Z339 7),(R Z4484 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u94 Z1113 94),Z6727,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u71 Z2013 71),Z7400,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2878⟩,⟨⟨(R u76 Z573 76),Z5069,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6893,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2196,(R Z7561 u111 111),Z2196,Z2196⟩,Z3372⟩,⟨⟨(R u32 Z774 32),(R (R Z5371 u60 60) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R Z1602 u79 79) u96 96),Z7026,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2472,Z7729,Z2472,Z2472⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,Z5484,Z859,Z859⟩,⟨(R u65 Z1700 65),Z7077,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),(R Z7795 u111 111),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3875,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 Z1003 116),Z5790,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1897,Z7265,Z1897,Z1897⟩,(R Z2771 u125 125)⟩,⟨⟨(R u1 Z398 1),Z4680,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),Z6800,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2059,Z7462,Z2059,Z2059⟩,(R u121 Z2962 121)⟩,⟨⟨Z620,(R (R Z5181 u60 60) u124 124),Z620,Z620⟩,⟨(R Z1390 u92 92),Z6926,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2241 u111 111),(R Z7627 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3718,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,(R (R Z5575 u60 60) u124 124),Z905,Z905⟩,⟨Z1746,Z7140,Z1746,Z1746⟩,⟨(R (R Z2611 u118 118) u122 122),Z7836,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z297,Z4124,Z297,Z297⟩,⟨Z1053,(R (R Z5826 u60 60) u124 124),Z1053,Z1053⟩,⟨Z1931,Z7298,Z1931,Z1931⟩,Z2834⟩,⟨⟨Z459,(R (R Z4732 u60 60) u124 124),Z459,Z459⟩,⟨Z1212,Z6850,Z1212,Z1212⟩,⟨(R u57 Z2100 57),Z7482,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z3069 u124 124)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5258,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6965,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7674,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3757,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,(R (R (R Z5685 u60 60) u100 100) u124 124),Z941,Z941⟩,⟨Z1782,Z7179,Z1782,Z1782⟩,(R u116 Z2647 116)⟩,⟨⟨(R u71 Z322 71),Z4284,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1082,(R (R Z5860 u60 60) u124 124),Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z7362,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2863⟩,⟨⟨Z491,(R (R Z5027 u60 60) u124 124),Z491,Z491⟩,⟨(R u121 Z1268 121),(R Z6871 u111 111),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7535,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3321⟩,⟨⟨(R u7 Z713 7),(R (R Z5301 u60 60) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,Z7005,Z1553,Z1553⟩,⟨Z2415,Z7712,Z2415,Z2415⟩,Z3546⟩⟩,⟨⟨⟨Z141,Z3822,Z141,Z141⟩,⟨Z969,Z5740,Z969,Z969⟩,⟨Z1823,Z7232,Z1823,Z1823⟩,(R u116 (R Z2715 u100 100) 116)⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4506 u60 60) u100 100) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1125 u118 118),Z6748,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2024 u111 111),Z7423,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R (R Z2903 u52 52) u64 64)⟩,⟨⟨(R u76 Z579 76),(R Z5090 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1338 u92 92) u122 122),Z6897,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2207,Z7581,Z2207,Z2207⟩,Z3382⟩,⟨⟨Z799,(R (R Z5401 u60 60) u124 124),Z799,Z799⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7042,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7772,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z882,(R (R Z5497 u60 60) u124 124),Z882,Z882⟩,⟨Z1706,Z7101,Z1706,Z1706⟩,⟨(R u121 Z2550 121),Z7803,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z268,Z3883,Z268,Z268⟩,⟨(R u116 Z1012 116),Z5799,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1903,Z7271,Z1903,Z1903⟩,(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨(R u65 Z421 65),(R (R Z4688 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),Z6811,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2072,Z7467,Z2072,Z2072⟩,(R u57 Z3029 57)⟩,⟨⟨Z635,(R (R Z5192 u60 60) u124 124),Z635,Z635⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6935,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2247,Z7637,Z2247,Z2247⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3732,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z910,(R (R Z5584 u60 60) u124 124),Z910,Z910⟩,⟨Z1758,Z7146,Z1758,Z1758⟩,⟨Z2633,(R Z7847 u111 111),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z305 7),Z4176,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1062,Z5836,Z1062,Z1062⟩,⟨(R u54 Z1940 54),Z7303,(R u54 Z1940 54),(R u54 Z1940 54)⟩,Z2848⟩,⟨⟨(R Z464 u12 12),(R (R Z4919 u60 60) u124 124),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1224,Z6855,Z1224,Z1224⟩,⟨(R u121 Z2119 121),Z7495,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z679,(R (R Z5266 u60 60) u124 124),Z679,Z679⟩,⟨(R u94 Z1478 94),Z6977,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z7684,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z945,(R (R (R Z5700 u60 60) u100 100) u124 124),Z945,Z945⟩,⟨Z1790,Z7191,Z1790,Z1790⟩,Z2652⟩,⟨⟨(R u71 Z329 71),(R (R Z4308 u60 60) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u54 Z1089 54),(R (R Z5868 u60 60) u124 124),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1990 7),Z7369,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2868⟩,⟨⟨(R Z517 u12 12),Z5046,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1276 121),Z6884,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,Z7548,Z2177,Z2177⟩,Z3328⟩,⟨⟨(R u7 Z720 7),(R (R Z5308 u60 60) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u32 Z1560 32),Z7012,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2423,Z7717,Z2423,Z2423⟩,Z3564⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3829,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z973,(R (R Z5748 u60 60) u124 124),Z973,Z973⟩,⟨Z1831,Z7240,Z1831,Z1831⟩,Z2719⟩,⟨⟨(R u71 Z363 71),(R (R Z4548 u60 60) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),Z6760,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2041,Z7437,Z2041,Z2041⟩,(R u116 Z2923 116)⟩,⟨⟨(R u76 Z587 76),Z5108,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1349 28),Z6906,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2217,Z7598,Z2217,Z2217⟩,Z3388⟩,⟨⟨(R u1 Z814 1),(R (R Z5413 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7056,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),Z7778,(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z5425,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1674 1),Z7064,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2512 57),(R Z7784 u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z190 u100 100),Z3839,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z982,(R (R Z5772 u60 60) u124 124),Z982,Z982⟩,⟨(R Z1844 u52 52),Z7247,(R Z1844 u52 52),(R Z1844 u52 52)⟩,Z2758⟩,⟨⟨(R u71 Z368 71),(R (R Z4614 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1146 7),Z6782,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2048,Z7453,Z2048,Z2048⟩,(R u57 Z2946 57)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z5132 u100 100),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1381,Z6913,Z1381,Z1381⟩,⟨Z2230,Z7606,Z2230,Z2230⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3707,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,(R (R Z5508 u60 60) u124 124),Z892,Z892⟩,⟨Z1723,Z7120,Z1723,Z1723⟩,⟨(R u54 Z2567 54),Z7823,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z288,Z4052,Z288,Z288⟩,⟨Z1032,(R (R Z5812 u60 60) u124 124),Z1032,Z1032⟩,⟨Z1920,Z7278,Z1920,Z1920⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨(R u65 Z430 65),(R (R Z4716 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1191 32),Z6832,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2080,Z7473,Z2080,Z2080⟩,(R u57 Z3034 57)⟩,⟨⟨Z650,Z5230,Z650,Z650⟩,⟨Z1447,Z6941,Z1447,Z1447⟩,⟨(R u76 Z2275 76),Z7656,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z915,(R Z5668 u100 100),Z915,Z915⟩,⟨(R Z1764 u100 100),Z7157,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R Z2638 u52 52)⟩,⟨⟨(R u7 Z314 7),Z4212,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1073,(R (R Z5848 u60 60) u124 124),Z1073,Z1073⟩,⟨Z1963,Z7332,Z1963,Z1963⟩,Z2853⟩,⟨⟨(R u76 Z477 76),(R (R Z4964 u60 60) u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1232 u96 96),(R Z6860 u111 111),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2128 121),Z7515,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u94 Z686 94),Z5284,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6986,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2404,(R Z7702 u111 111),Z2404,Z2404⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z954,(R (R (R Z5707 u60 60) u100 100) u124 124),Z954,Z954⟩,⟨(R Z1814 u100 100),Z7197,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2659⟩,⟨⟨(R u7 Z336 7),(R (R Z4414 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u94 Z1107 94),Z6715,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u7 Z1997 7),Z7383,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2875⟩,⟨⟨(R u76 Z529 76),(R Z5061 u100 100),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 Z1290 28),Z6889,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7554 u111 111),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3355⟩,⟨⟨(R u32 Z768 32),Z5333,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1592,Z7022,Z1592,Z1592⟩,⟨Z2459,Z7723,Z2459,Z2459⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3653,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R (R Z5462 u60 60) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),Z7074,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z7790,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3861,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z999,(R (R Z5784 u60 60) u124 124),Z999,Z999⟩,⟨Z1893,Z7260,Z1893,Z1893⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z387,(R (R Z4644 u60 60) u124 124),Z387,Z387⟩,⟨(R u71 Z1161 71),Z6788,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2054,Z7457,Z2054,Z2054⟩,(R u121 Z2956 121)⟩,⟨⟨Z609,(R (R Z5163 u60 60) u124 124),Z609,Z609⟩,⟨Z1387,Z6923,Z1387,Z1387⟩,⟨(R Z2238 u111 111),Z7619,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z902,(R (R Z5557 u60 60) u124 124),Z902,Z902⟩,⟨Z1735,Z7127,Z1735,Z1735⟩,⟨(R u116 Z2590 116),Z7829,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z294,(R (R Z4114 u60 60) u124 124),Z294,Z294⟩,⟨Z1047,Z5817,Z1047,Z1047⟩,⟨Z1924,(R Z7287 u111 111),Z1924,Z1924⟩,Z2827⟩,⟨⟨Z450,(R (R Z4724 u60 60) u124 124),Z450,Z450⟩,⟨(R u32 Z1200 32),(R Z6836 u111 111),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2086 57),Z7478,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3058 121)⟩,⟨⟨Z654,(R Z5247 u100 100),Z654,Z654⟩,⟨Z1464,Z6952,Z1464,Z1464⟩,⟨Z2310,Z7668,Z2310,Z2310⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3753,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,(R (R (R Z5678 u60 60) u100 100) u124 124),Z935,Z935⟩,⟨Z1773,Z7163,Z1773,Z1773⟩,(R u116 Z2644 116)⟩,⟨⟨(R u71 Z318 71),Z4244,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1077,(R (R Z5855 u60 60) u124 124),Z1077,Z1077⟩,⟨(R (R Z1975 u110 110) u118 118),Z7346,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z2859⟩,⟨⟨(R u76 Z481 76),(R (R Z5010 u60 60) u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1242 57),(R Z6866 u111 111),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,(R Z7519 u111 111),Z2151,Z2151⟩,Z3317⟩,⟨⟨(R Z700 u110 110),Z5297,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z7001,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2411,Z7707,Z2411,Z2411⟩,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3791,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z966,(R (R Z5730 u60 60) u124 124),Z966,Z966⟩,⟨Z1819,Z7221,Z1819,Z1819⟩,(R u116 Z2699 116)⟩,⟨⟨(R u7 Z340 7),(R Z4487 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,Z6732,Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z7405,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u54 Z2881 54)⟩,⟨⟨(R u76 Z574 76),(R (R Z5071 u60 60) u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u94 Z1319 94),Z6894,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2198,Z7563,Z2198,Z2198⟩,Z3373⟩,⟨⟨(R Z780 u12 12),(R (R Z5380 u60 60) u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1603 u79 79) u96 96),Z7027,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7769,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,(R (R Z5486 u60 60) u124 124),Z864,Z864⟩,⟨(R u65 Z1701 65),Z7078,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),Z7798,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3880,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 Z1006 116),Z5793,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1899,Z7266,Z1899,Z1899⟩,(R u62 (R u54 Z2774 54) 62)⟩,⟨⟨Z410,Z4684,Z410,Z410⟩,⟨(R u71 Z1169 71),Z6802,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2064,Z7463,Z2064,Z2064⟩,(R u121 Z2963 121)⟩,⟨⟨Z621,(R (R Z5185 u60 60) u124 124),Z621,Z621⟩,⟨(R Z1391 u92 92),Z6928,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2242,Z7634,Z2242,Z2242⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z906,Z5576,Z906,Z906⟩,⟨Z1755,Z7141,Z1755,Z1755⟩,⟨Z2613,(R Z7837 u111 111),Z2613,Z2613⟩⟩,⟨⟨Z298,Z4136,Z298,Z298⟩,⟨Z1054,(R (R Z5830 u60 60) u124 124),Z1054,Z1054⟩,⟨(R u54 Z1934 54),Z7299,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2836⟩,⟨⟨Z460,Z4906,Z460,Z460⟩,⟨Z1215,Z6851,Z1215,Z1215⟩,⟨(R u121 Z2112 121),(R Z7483 u111 111),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3211⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5262,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6971,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2339,(R Z7675 u111 111),Z2339,Z2339⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z942,(R (R (R Z5691 u60 60) u100 100) u124 124),Z942,Z942⟩,⟨Z1787,Z7182,Z1787,Z1787⟩,(R u116 Z2648 116)⟩,⟨⟨(R u71 Z325 71),(R (R Z4305 u60 60) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u54 Z1083 54),(R (R Z5862 u60 60) u124 124),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1984 7),Z7364,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2864⟩,⟨⟨Z493,(R (R Z5034 u60 60) u124 124),Z493,Z493⟩,⟨(R u121 Z1270 121),Z6873,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7538,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3322⟩,⟨⟨(R u7 Z714 7),Z5302,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 Z1554 32),Z7008,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2417,Z7713,Z2417,Z2417⟩,Z3547⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3823,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z970,(R (R Z5741 u60 60) u124 124),Z970,Z970⟩,⟨Z1825,Z7234,Z1825,Z1825⟩,(R (R u116 (R Z2716 u100 100) 116) u124 124)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4508 u60 60) u100 100) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,Z6749,Z1129,Z1129⟩,⟨Z2030,Z7428,Z2030,Z2030⟩,(R u116 Z2910 116)⟩,⟨⟨(R u76 Z581 76),Z5098,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1341,(R Z6898 u111 111),Z1341,Z1341⟩,⟨Z2210,Z7582,Z2210,Z2210⟩,Z3384⟩,⟨⟨(R u76 Z802 76),(R (R Z5406 u60 60) u124 124),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7047,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2498,Z7775,Z2498,Z2498⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z885,Z5498,Z885,Z885⟩,⟨Z1712,Z7107,Z1712,Z1712⟩,⟨(R u121 Z2551 121),Z7804,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z269,Z3884,Z269,Z269⟩,⟨(R u116 Z1015 116),(R (R Z5800 u60 60) u124 124),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1905,Z7272,Z1905,Z1905⟩,(R u62 (R u54 Z2783 54) 62)⟩,⟨⟨(R u65 Z422 65),(R (R Z4702 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),Z6812,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2076,Z7468,Z2076,Z2076⟩,(R u57 Z3030 57)⟩,⟨⟨Z644,(R (R Z5206 u60 60) u124 124),Z644,Z644⟩,⟨(R u28 Z1396 28),Z6937,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2253,Z7638,Z2253,Z2253⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z911,(R (R Z5586 u60 60) u124 124),Z911,Z911⟩,⟨(R Z1759 u100 100),Z7152,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2634 u52 52),(R Z7850 u111 111),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4182 u60 60) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1064,(R (R Z5837 u60 60) u124 124),Z1064,Z1064⟩,⟨(R u54 Z1943 54),Z7311,(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z2849⟩,⟨⟨(R u76 Z467 76),Z4926,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1227,Z6856,Z1227,Z1227⟩,⟨(R u121 Z2121 121),Z7497,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z680,Z5273,Z680,Z680⟩,⟨(R u94 Z1481 94),Z6978,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7697,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z947,(R Z5701 u100 100),Z947,Z947⟩,⟨Z1791,Z7193,Z1791,Z1791⟩,Z2655⟩,⟨⟨(R u71 Z332 71),(R (R Z4362 u60 60) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u54 Z1095 54),(R (R Z5869 u60 60) u124 124),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u7 Z1992 7),Z7371,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2869⟩,⟨⟨(R Z518 u12 12),(R (R Z5049 u60 60) u124 124),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1277 121),Z6885,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7549 u111 111),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3335⟩,⟨⟨(R u7 Z722 7),(R (R Z5310 u60 60) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 Z1562 32),Z7016,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2425,Z7718,Z2425,Z2425⟩,Z3566⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3830,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u28 Z975 28),(R (R Z5750 u60 60) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1833,Z7241,Z1833,Z1833⟩,(R u54 Z2729 54)⟩,⟨⟨(R u71 Z364 71),Z4560,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1139 7),(R Z6761 u111 111),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2042,Z7438,Z2042,Z2042⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨(R u76 Z590 76),(R (R Z5113 u60 60) u124 124),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 Z1350 28),Z6909,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2219,Z7599,Z2219,Z2219⟩,Z3390⟩,⟨⟨(R u1 Z817 1),(R (R Z5415 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,Z7059,Z1659,Z1659⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z7779 u111 111),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z5427,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1680,Z7069,Z1680,Z1680⟩,⟨(R u57 Z2518 57),Z7786,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3840,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z984 28),(R (R Z5777 u60 60) u124 124),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1871,Z7257,Z1871,Z1871⟩,Z2761⟩,⟨⟨(R u71 Z369 71),(R (R Z4616 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1148 7),Z6785,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2049,Z7454,Z2049,Z2049⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R (R Z5136 u60 60) u100 100) u124 124),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1384,Z6916,Z1384,Z1384⟩,⟨Z2235,Z7612,Z2235,Z2235⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,(R (R (R Z5530 u60 60) u100 100) u124 124),Z894,Z894⟩,⟨Z1724,Z7121,Z1724,Z1724⟩,⟨(R u54 Z2579 54),(R Z7824 u111 111),(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z289,(R Z4076 u100 100),Z289,Z289⟩,⟨Z1034,(R (R Z5814 u60 60) u124 124),Z1034,Z1034⟩,⟨Z1921,Z7279,Z1921,Z1921⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u65 Z431 65),(R (R Z4721 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1193 32),Z6833,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2081 u100 100),Z7474,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z3055 121)⟩,⟨⟨(R Z651 u79 79),Z5231,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1458,Z6942,Z1458,Z1458⟩,⟨(R u76 Z2281 76),Z7659,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z916,(R (R (R Z5670 u60 60) u100 100) u124 124),Z916,Z916⟩,⟨Z1765,Z7158,Z1765,Z1765⟩,(R u116 Z2640 116)⟩,⟨⟨(R u7 Z315 7),Z4220,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1074,(R (R Z5850 u60 60) u124 124),Z1074,Z1074⟩,⟨(R (R Z1971 u110 110) u118 118),Z7334,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2854⟩,⟨⟨(R u76 Z478 76),(R (R Z4977 u60 60) u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1233 u96 96),Z6863,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2131,Z7516,Z2131,Z2131⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨Z689,(R (R Z5290 u60 60) u124 124),Z689,Z689⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6987,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2406,Z7704,Z2406,Z2406⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3786,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,Z5713,Z958,Z958⟩,⟨(R Z1815 u100 100),Z7204,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2665⟩,⟨⟨(R u7 Z337 7),(R (R Z4416 u60 60) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1108,Z6716,Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z7384,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2876⟩,⟨⟨Z535,Z5063,Z535,Z535⟩,⟨(R u28 Z1291 28),Z6890,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2189,Z7557,Z2189,Z2189⟩,Z3357⟩,⟨⟨(R u32 Z772 32),(R (R Z5338 u60 60) u124 124),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1597,Z7023,Z1597,Z1597⟩,⟨Z2461,Z7726,Z2461,Z2461⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3654,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R Z5471 u60 60) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),Z7075,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),(R Z7791 u111 111),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3866,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 Z1000 116),(R (R Z5786 u60 60) u124 124),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1894,Z7261,Z1894,Z1894⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u1 Z389 1),(R (R Z4666 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),Z6795,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2055,(R Z7458 u111 111),Z2055,Z2055⟩,(R u121 Z2957 121)⟩,⟨⟨Z611,(R (R Z5170 u60 60) u124 124),Z611,Z611⟩,⟨(R Z1388 u92 92),Z6924,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2239,(R Z7620 u111 111),Z2239,Z2239⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z903,(R (R Z5564 u60 60) u124 124),Z903,Z903⟩,⟨Z1743,Z7137,Z1743,Z1743⟩,⟨Z2596,(R Z7831 u111 111),Z2596,Z2596⟩⟩,⟨⟨Z295,(R (R Z4115 u60 60) u124 124),Z295,Z295⟩,⟨Z1048,Z5820,Z1048,Z1048⟩,⟨Z1925,Z7294,Z1925,Z1925⟩,Z2830⟩,⟨⟨Z457,(R (R Z4730 u60 60) u124 124),Z457,Z457⟩,⟨Z1205,Z6848,Z1205,Z1205⟩,⟨(R u57 Z2089 57),Z7479,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3059 121)⟩,⟨⟨Z657,(R Z5254 u100 100),Z657,Z657⟩,⟨(R (R Z1469 u30 30) u61 61),Z6953,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7672,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3754,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z938,(R Z5682 u100 100),Z938,Z938⟩,⟨Z1776,(R Z7167 u111 111),Z1776,Z1776⟩,(R u116 Z2645 116)⟩,⟨⟨(R u71 Z319 71),(R (R Z4246 u60 60) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1079,Z5857,Z1079,Z1079⟩,⟨(R (R Z1976 u110 110) u118 118),Z7347,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2860⟩,⟨⟨(R u76 Z482 76),(R (R Z5019 u60 60) u124 124),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u57 Z1248 57),Z6869,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7531,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3318⟩,⟨⟨(R u7 Z707 7),Z5299,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z7003,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2412,Z7708,Z2412,Z2412⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3818,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z967,(R (R Z5736 u60 60) u124 124),Z967,Z967⟩,⟨Z1820,(R Z7224 u111 111),Z1820,Z1820⟩,(R u116 Z2705 116)⟩,⟨⟨(R u7 Z341 7),(R Z4500 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u94 Z1116 94),Z6733,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2019 71),Z7414,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2888⟩,⟨⟨(R u76 Z576 76),(R (R Z5086 u60 60) u124 124),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u94 Z1320 94),Z6895,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2200,Z7572,Z2200,Z2200⟩,Z3375⟩,⟨⟨(R u76 Z795 76),(R (R Z5388 u60 60) u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z7028 u111 111),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7770,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z875,Z5487,Z875,Z875⟩,⟨(R u65 Z1703 65),Z7089,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z7799,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1008,(R (R Z5794 u60 60) u124 124),Z1008,Z1008⟩,⟨Z1900,Z7267,Z1900,Z1900⟩,(R u62 (R u54 Z2777 54) 62)⟩,⟨⟨(R u65 Z415 65),(R (R Z4685 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R Z6803 u111 111),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2070,Z7464,Z2070,Z2070⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z623,(R (R Z5188 u60 60) u124 124),Z623,Z623⟩,⟨(R Z1392 u92 92),Z6933,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2243,Z7635,Z2243,Z2243⟩,Z3443⟩⟩,⟨⟨⟨Z35,Z3722,Z35,Z35⟩,⟨Z908,(R (R Z5579 u60 60) u124 124),Z908,Z908⟩,⟨Z1756,Z7144,Z1756,Z1756⟩,⟨Z2629,Z7839,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z302 7),Z4168,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1056,(R (R Z5833 u60 60) u124 124),Z1056,Z1056⟩,⟨(R u54 Z1936 54),Z7300,(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z2839⟩,⟨⟨(R Z461 u12 12),Z4915,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1220,Z6852,Z1220,Z1220⟩,⟨(R u121 Z2115 121),Z7485,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3231⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5264,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u94 Z1475 94),Z6975,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z7677,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,(R (R (R Z5696 u60 60) u100 100) u124 124),Z943,Z943⟩,⟨Z1788,Z7184,Z1788,Z1788⟩,(R u116 Z2649 116)⟩,⟨⟨(R u71 Z326 71),(R (R Z4306 u60 60) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u54 Z1086 54),(R (R Z5864 u60 60) u124 124),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u7 Z1986 7),Z7366,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2865⟩,⟨⟨(R Z514 u12 12),(R (R Z5040 u60 60) u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1271 121),Z6874,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,Z7540,Z2164,Z2164⟩,Z3325⟩,⟨⟨(R u7 Z716 7),(R (R Z5305 u60 60) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 Z1555 32),Z7009,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2418,Z7714,Z2418,Z2418⟩,Z3550⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3824,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z971,(R (R Z5745 u60 60) u124 124),Z971,Z971⟩,⟨Z1827,Z7237,Z1827,Z1827⟩,(R (R u116 (R Z2717 u100 100) 116) u124 124)⟩,⟨⟨(R u71 Z361 71),Z4532,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),Z6755,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2032,Z7433,Z2032,Z2032⟩,(R u116 Z2911 116)⟩,⟨⟨(R u76 Z583 76),(R (R Z5100 u60 60) u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1346 28),Z6900,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2212,Z7584,Z2212,Z2212⟩,Z3385⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5407,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u32 Z1614 32),Z7049,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z7776,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,(R (R Z5501 u60 60) u124 124),Z887,Z887⟩,⟨Z1715,Z7111,Z1715,Z1715⟩,⟨Z2556,Z7808,Z2556,Z2556⟩⟩,⟨⟨Z270,Z3885,Z270,Z270⟩,⟨(R Z1017 u92 92),(R (R Z5805 u60 60) u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1911,Z7273,Z1911,Z1911⟩,(R u62 (R u54 Z2786 54) 62)⟩,⟨⟨(R u65 Z424 65),(R (R Z4704 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1177,Z6814,Z1177,Z1177⟩,⟨(R Z2077 u100 100),Z7469,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u57 Z3031 57)⟩,⟨⟨(R Z646 u79 79),Z5208,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6938,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R Z2264 u12 12),Z7639,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z912,(R Z5659 u100 100),Z912,Z912⟩,⟨(R Z1760 u100 100),Z7153,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R Z2635 u52 52)⟩,⟨⟨(R u7 Z308 7),(R (R Z4184 u60 60) u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1067,(R (R Z5841 u60 60) u124 124),Z1067,Z1067⟩,⟨Z1951,Z7314,Z1951,Z1951⟩,Z2850⟩,⟨⟨(R u76 Z469 76),Z4934,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1229 u96 96),Z6857,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2123 121),Z7505,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u94 Z681 94),(R (R Z5275 u60 60) u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1485,Z6981,Z1485,Z1485⟩,⟨(R (R Z2347 u111 111) u125 125),Z7698,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z948,(R (R (R Z5703 u60 60) u100 100) u124 124),Z948,Z948⟩,⟨Z1802,Z7194,Z1802,Z1802⟩,Z2656⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4364 u60 60) u124 124),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1103,(R (R Z5871 u60 60) u124 124),Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z7377,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2872⟩,⟨⟨Z519,(R (R Z5052 u60 60) u124 124),Z519,Z519⟩,⟨(R u121 Z1279 121),Z6886,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7551,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3351⟩,⟨⟨(R u7 Z723 7),Z5311,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1566,Z7017,Z1566,Z1566⟩,⟨Z2426,Z7719,Z2426,Z2426⟩,Z3569⟩⟩,⟨⟨⟨Z179,Z3833,Z179,Z179⟩,⟨Z976,(R (R Z5752 u60 60) u124 124),Z976,Z976⟩,⟨Z1836,Z7242,Z1836,Z1836⟩,Z2735⟩,⟨⟨(R u71 Z365 71),(R (R Z4582 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),Z6764,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2043,Z7440,Z2043,Z2043⟩,(R u57 Z2939 57)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5114,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1358,Z6910,Z1358,Z1358⟩,⟨Z2223,Z7600,Z2223,Z2223⟩,Z3410⟩,⟨⟨(R u1 Z823 1),(R (R Z5417 u60 60) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),Z7060,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7781,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R (R Z5429 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z7070,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2521 57),Z7787,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3841,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z987 28),Z5778,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1879,Z7258,Z1879,Z1879⟩,Z2764⟩,⟨⟨(R u71 Z370 71),Z4619,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1149 7),Z6786,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2052,Z7455,Z2052,Z2052⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z599,(R (R Z5146 u60 60) u124 124),Z599,Z599⟩,⟨Z1385,Z6919,Z1385,Z1385⟩,⟨(R Z2236 u111 111),(R Z7615 u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z897,(R (R Z5540 u60 60) u124 124),Z897,Z897⟩,⟨Z1726,Z7122,Z1726,Z1726⟩,⟨(R (R Z2584 u52 52) u58 58),Z7826,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨Z291,Z4108,Z291,Z291⟩,⟨Z1044,Z5815,Z1044,Z1044⟩,⟨Z1922,(R Z7284 u111 111),Z1922,Z1922⟩,Z2825⟩,⟨⟨Z436,(R (R Z4722 u60 60) u124 124),Z436,Z436⟩,⟨(R u32 Z1196 32),Z6834,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2082 u100 100),Z7475,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u121 Z3056 121)⟩,⟨⟨Z652,(R (R Z5233 u60 60) u124 124),Z652,Z652⟩,⟨Z1459,(R Z6943 u111 111),Z1459,Z1459⟩,⟨(R (R Z2289 u100 100) u124 124),Z7661,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3750,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,(R Z5673 u100 100),Z917,Z917⟩,⟨Z1768,Z7159,Z1768,Z1768⟩,(R u116 Z2642 116)⟩,⟨⟨(R u7 Z316 7),Z4232,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1075,Z5851,Z1075,Z1075⟩,⟨(R Z1973 u118 118),Z7336,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2855⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5000 u60 60) u100 100) u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1234 u96 96),Z6864,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2136,Z7517,Z2136,Z2136⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u94 Z692 94),Z5291,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6988,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2407,Z7705,Z2407,Z2407⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3787,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z961,(R (R Z5715 u60 60) u124 124),Z961,Z961⟩,⟨(R Z1816 u100 100),Z7209,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u116 Z2693 116)⟩,⟨⟨(R u7 Z338 7),(R Z4472 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 Z1110 94),Z6725,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u71 Z2010 71),(R Z7392 u111 111),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2877⟩,⟨⟨(R Z545 u79 79),Z5064,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u28 Z1302 28),Z6892,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2194,(R Z7558 u111 111),Z2194,Z2194⟩,Z3359⟩,⟨⟨Z773,(R (R (R Z5361 u60 60) u100 100) u124 124),Z773,Z773⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z7024 u111 111),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2463,(R Z7727 u111 111),Z2463,Z2463⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3656,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R Z5479 u60 60) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),Z7076,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z7793,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3868,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1002,(R (R Z5788 u60 60) u124 124),Z1002,Z1002⟩,⟨Z1895,(R Z7262 u111 111),Z1895,Z1895⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u1 Z392 1),(R (R Z4668 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),Z6799,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,Z7461,Z2058,Z2058⟩,(R u121 Z2961 121)⟩,⟨⟨Z615,(R (R Z5176 u60 60) u124 124),Z615,Z615⟩,⟨(R Z1389 u92 92),Z6925,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2240 u111 111),Z7622,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z904,(R (R Z5570 u60 60) u124 124),Z904,Z904⟩,⟨Z1744,Z7139,Z1744,Z1744⟩,⟨(R u116 Z2602 116),Z7833,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z296,(R (R Z4116 u60 60) u124 124),Z296,Z296⟩,⟨Z1049,(R (R Z5821 u60 60) u124 124),Z1049,Z1049⟩,⟨Z1928,Z7295,Z1928,Z1928⟩,Z2831⟩,⟨⟨Z458,(R (R Z4731 u60 60) u124 124),Z458,Z458⟩,⟨Z1209,Z6849,Z1209,Z1209⟩,⟨(R u57 Z2095 57),(R Z7480 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3060 121)⟩,⟨⟨Z663,(R (R (R Z5256 u60 60) u100 100) u124 124),Z663,Z663⟩,⟨(R (R Z1470 u30 30) u61 61),Z6955,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7673,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z940,(R Z5683 u100 100),Z940,Z940⟩,⟨Z1777,Z7173,Z1777,Z1777⟩,(R u116 Z2646 116)⟩,⟨⟨(R u71 Z321 71),(R (R Z4248 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u54 Z1080 54),(R (R Z5858 u60 60) u124 124),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1977,Z7349,Z1977,Z1977⟩,Z2862⟩,⟨⟨Z486,Z5022,Z486,Z486⟩,⟨(R u121 Z1265 121),Z6870,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7533,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3319⟩,⟨⟨(R u7 Z710 7),Z5300,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u94 Z1547 94) u96 96),Z7004,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2413,Z7711,Z2413,Z2413⟩,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3821,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z968,Z5739,Z968,Z968⟩,⟨Z1822,Z7227,Z1822,Z1822⟩,(R (R u116 (R Z2713 u100 100) 116) u124 124)⟩,⟨⟨(R u7 Z342 7),(R Z4501 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u94 Z1119 94),Z6742,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2022 71),Z7417,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u54 Z2894 54)⟩,⟨⟨(R u76 Z577 76),Z5088,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u94 Z1331 94),Z6896,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2206,Z7579,Z2206,Z2206⟩,Z3378⟩,⟨⟨(R u76 Z797 76),(R (R Z5395 u60 60) u124 124),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1605 u79 79),(R Z7031 u111 111),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7771,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z877,(R (R Z5492 u60 60) u124 124),Z877,Z877⟩,⟨(R u65 Z1704 65),(R Z7092 u111 111),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z7802,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z267,Z3882,Z267,Z267⟩,⟨(R u116 Z1009 116),Z5796,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1902,(R Z7269 u111 111),Z1902,Z1902⟩,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨(R u65 Z418 65),(R (R Z4686 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),Z6809,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2071,(R Z7465 u111 111),Z2071,Z2071⟩,Z3018⟩,⟨⟨Z625,(R (R Z5190 u60 60) u124 124),Z625,Z625⟩,⟨Z1393,Z6934,Z1393,Z1393⟩,⟨Z2244,Z7636,Z2244,Z2244⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,(R (R Z5582 u60 60) u124 124),Z909,Z909⟩,⟨Z1757,Z7145,Z1757,Z1757⟩,⟨Z2632,(R Z7843 u111 111),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z304 7),Z4172,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1058,(R (R Z5835 u60 60) u124 124),Z1058,Z1058⟩,⟨Z1937,Z7301,Z1937,Z1937⟩,Z2843⟩,⟨⟨(R Z462 u12 12),Z4917,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1221,(R Z6853 u111 111),Z1221,Z1221⟩,⟨(R u121 Z2117 121),Z7494,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5265,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u94 Z1476 94),Z6976,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z7682 u111 111),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z944,(R Z5698 u100 100),Z944,Z944⟩,⟨Z1789,(R Z7185 u111 111),Z1789,Z1789⟩,Z2651⟩,⟨⟨(R u71 Z328 71),(R (R Z4307 u60 60) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,(R (R Z5866 u60 60) u124 124),Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R Z7367 u111 111),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2866⟩,⟨⟨(R Z515 u12 12),(R (R Z5045 u60 60) u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1274 121),(R Z6878 u111 111),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2171,Z7546,Z2171,Z2171⟩,Z3326⟩,⟨⟨(R u7 Z719 7),Z5307,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 Z1557 32),Z7010,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2420,(R Z7715 u111 111),Z2420,Z2420⟩,Z3563⟩⟩,⟨⟨⟨Z164,Z3825,Z164,Z164⟩,⟨(R u28 Z972 28),Z5747,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1829,Z7239,Z1829,Z1829⟩,(R (R u116 (R Z2718 u100 100) 116) u124 124)⟩,⟨⟨(R u71 Z362 71),Z4540,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),Z6758,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2033,Z7436,Z2033,Z2033⟩,Z2914⟩,⟨⟨(R u76 Z585 76),Z5101,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1347 28),Z6902,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2213,Z7597,Z2213,Z2213⟩,Z3386⟩,⟨⟨Z811,(R (R Z5410 u60 60) u124 124),Z811,Z811⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7055,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z7777,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z888,(R (R Z5504 u60 60) u124 124),Z888,Z888⟩,⟨Z1717,Z7112,Z1717,Z1717⟩,⟨Z2560,(R Z7812 u111 111),Z2560,Z2560⟩⟩,⟨⟨Z272,Z3886,Z272,Z272⟩,⟨Z1023,Z5806,Z1023,Z1023⟩,⟨Z1914,(R Z7275 u111 111),Z1914,Z1914⟩,(R u62 (R u54 Z2787 54) 62)⟩,⟨⟨(R u65 Z427 65),Z4712,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,Z6823,Z1182,Z1182⟩,⟨(R Z2078 u100 100),Z7470,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z647 u79 79),(R (R Z5220 u60 60) u124 124),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6939,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2269,Z7652,Z2269,Z2269⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z913,(R Z5660 u100 100),Z913,Z913⟩,⟨(R Z1761 u100 100),Z7154,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R Z2636 u52 52)⟩,⟨⟨(R u7 Z309 7),Z4187,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1070,Z5842,Z1070,Z1070⟩,⟨Z1954,Z7323,Z1954,Z1954⟩,Z2851⟩,⟨⟨(R u76 Z470 76),(R (R Z4935 u60 60) u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1230 u96 96),Z6858,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2125 121),Z7506,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3255⟩,⟨⟨Z683,Z5277,Z683,Z683⟩,⟨Z1487,Z6984,Z1487,Z1487⟩,⟨Z2402,Z7699,Z2402,Z2402⟩,Z3503⟩⟩,⟨⟨⟨Z87,Z3776,Z87,Z87⟩,⟨Z950,(R Z5704 u100 100),Z950,Z950⟩,⟨Z1805,Z7195,Z1805,Z1805⟩,Z2657⟩,⟨⟨Z334,(R Z4376 u100 100),Z334,Z334⟩,⟨(R u94 Z1104 94),(R (R Z5872 u60 60) u124 124),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u7 Z1995 7),Z7378,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2873⟩,⟨⟨(R u76 Z522 76),(R (R Z5054 u60 60) u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1280 121),Z6887,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2186 u122 122),Z7552,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3352⟩,⟨⟨(R u7 Z725 7),(R (R Z5312 u60 60) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1579,Z7018,Z1579,Z1579⟩,⟨Z2427,(R Z7720 u111 111),Z2427,Z2427⟩,Z3570⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3835,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u28 Z978 28),(R (R Z5759 u60 60) u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1839 u52 52),Z7243,(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z2738⟩,⟨⟨(R u71 Z366 71),(R (R Z4584 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),Z6773,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2044,(R Z7441 u111 111),Z2044,Z2044⟩,(R u57 Z2941 57)⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5127 u100 100),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1378,Z6911,Z1378,Z1378⟩,⟨Z2224,(R Z7602 u111 111),Z2224,Z2224⟩,Z3412⟩,⟨⟨(R u65 Z840 65),Z5423,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),Z7061,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z7782,Z2507,Z2507⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36902 ok36902)
