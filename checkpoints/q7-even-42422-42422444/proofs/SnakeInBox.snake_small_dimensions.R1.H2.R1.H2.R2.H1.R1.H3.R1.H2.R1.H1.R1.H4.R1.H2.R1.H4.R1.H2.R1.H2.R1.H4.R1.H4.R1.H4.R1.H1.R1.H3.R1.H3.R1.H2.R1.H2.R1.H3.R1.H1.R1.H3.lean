import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s16157 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 84665214173210) (lf 1138821) (lf 1138821)) (lf 1126003273486450842) (lf 974947) (lf 112162400469046)) (node (lf 14295408787) (lf 1777861) (lf 3522845) (lf 126458199326806)) (node (lf 11208532131) (lf 53332287348821) (lf 918820095219302428) (lf 1130493676758532122)) (node (lf 11879686289) (lf 15772442787) (lf 8412724189696705167388) (lf 882787999732498444))) (node (node (node (lf 13221601413) (lf 855775199671861284) (lf 13221601413) (lf 13221601413)) (lf 12819292335) (lf 2056419) (lf 8486421110491804434490)) (node (lf 963870386419851410) (lf 112713566560397) (lf 3408183) (lf 9150639028225121796196)) (node (lf 125905692565637) (lf 16711885013) (lf 1008906381418037302) (lf 134705073340448)) (node (lf 12550824083) (lf 16577781927) (lf 112161729380396) (lf 972854491231813644))) (node (node (lf 112710479093893) (lf 14161633475) (lf 7986798647) (lf 8855446073854818779212)) (node (lf 1269787) (lf 1728595) (lf 3440987) (lf 16845684872)) (node (lf 162731479400484) (lf 6510338135) (lf 125359358771296) (lf 138003608223786)) (node (lf 11437512784544570728498) (lf 1126030764565946570) (lf 7527091336166825705524) (lf 91269397479444))) (node (node (lf 1695919) (lf 117111747289221) (lf 2056413) (lf 8855446078252865290324)) (node (lf 121506572230805) (lf 117112149942421) (lf 3359091) (lf 1103466581033435156)) (node (lf 846773498580074636) (lf 123709958095064) (lf 16644137080) (lf 134704670638160)) (node (lf 12416639157) (lf 132507192090855) (lf 116560312827956) (lf 104464745939006)))) (node (node (node (node (lf 1204363) (lf 738675004102967322) (lf 1204363) (lf 1204363)) (lf 12685107373) (lf 811059) (lf 8265105215404137693238)) (node (lf 12147925125) (lf 1663051) (lf 3195179) (lf 136353804124246)) (node (lf 15235080355) (lf 123709622509781) (lf 1080949681804935196) (lf 1130504671874973722)) (node (lf 1466419) (lf 195719848542244) (lf 9150611967044938924060) (lf 6051225687487578062860))) (node (node (node (lf 1187977) (lf 999889283538616356) (lf 1187977) (lf 1187977)) (lf 12819308721) (lf 1859763) (lf 8265105217603160948794)) (node (lf 12416376969) (lf 1062962225558880396) (lf 3440955) (lf 128658296356966)) (node (lf 1026915284114751620) (lf 6375956507) (lf 1008908580441292858) (lf 134701180911652)) (node (lf 1387139475112869908) (lf 1892581) (lf 117659287601196) (lf 909818393589792780))) (node (node (lf 7527046280383705464964) (lf 55531042086981) (lf 16712130743) (lf 125358016593996)) (node (lf 102814874558611) (lf 14430150867) (lf 3375461) (lf 138001058431032)) (node (lf 26941055131685) (lf 1008928926440472734) (lf 15033524320) (lf 1103503966845255736)) (node (lf 105015642742935) (lf 15906726117) (lf 8855274923874838855732) (lf 972858889278324756))) (node (node (lf 11879456905) (lf 13893165251) (lf 2007229) (lf 125358553464916)) (node (lf 990895282651873428) (lf 9002984002601856041108) (lf 3539315) (lf 137999045279770)) (node (lf 1062952877763625100) (lf 15101296856) (lf 8412526031313100505116) (lf 1130534363252768862)) (node (lf 16711622839) (lf 131407411994799) (lf 8412724202890844700724) (lf 909834886935298116)))) (node (node (node (node (lf 1597603) (lf 91269800214554) (lf 1597603) (lf 1597603)) (lf 1548445) (lf 2056437) (lf 9150593966940080570422)) (node (lf 7822230220957683957892) (lf 927853687049044106) (lf 3522861) (lf 8855473106447699329120)) (node (lf 6778363941) (lf 15101272279) (lf 819754097556504628) (lf 1130534358689366042)) (node (lf 12282405043) (lf 15369543845) (lf 131951865233436) (lf 6789095450437302304780))) (node (node (node (lf 1155085) (lf 108864000540728) (lf 1155085) (lf 1155085)) (lf 12752224432) (lf 2007269) (lf 125356808634426)) (node (lf 14564139157) (lf 13893198023) (lf 3342673) (lf 136355146301546)) (node (lf 127005875298467) (lf 15101305045) (lf 1053954472319729740) (lf 16845947046)) (node (lf 101716973625493) (lf 2040037) (lf 123156845821996) (lf 7969903243938975268876))) (node (node (lf 1302673) (lf 117111747289283) (lf 2039929) (lf 131955086458956)) (node (lf 837755303000948874) (lf 14430134419) (lf 3506533) (lf 138002266390602)) (node (lf 1351106279510458404) (lf 122609909481630) (lf 1117019160754192486) (lf 1130522266477199422)) (node (lf 9076653869361651826838) (lf 16175177933) (lf 8855355988668131672116) (lf 999883789738688538))) (node (node (lf 12013707411) (lf 15503843527) (lf 1126034063100707004) (lf 131955623329876)) (node (lf 10671579287) (lf 122610110881991) (lf 3473785) (lf 16845553706)) (node (lf 16040468655) (lf 15504023779) (lf 100066027552796) (lf 909828288926007352)) (node (lf 2039993) (lf 1080995317913600174) (lf 9150611980239078457396) (lf 118760544583768)))) (node (node (node (node (lf 11074084997) (lf 7969822186842263846938) (lf 11074084997) (lf 11074084997)) (lf 1564735) (lf 2056439) (lf 126456051843126)) (node (lf 12282224791) (lf 44535388921925) (lf 3473717) (lf 9150666047623862812768)) (node (lf 125905692565667) (lf 15101272277) (lf 1116991672963498036) (lf 16845946912)) (node (lf 12550856883) (lf 196820501061730) (lf 98967589650476) (lf 91268860608524))) (node (node (node (lf 95118293082253) (lf 7969849224932702535736) (lf 95118293082253) (lf 95118293082253)) (lf 13624713411) (lf 8121147495) (lf 136351925076026)) (node (lf 118759605059732) (lf 16040714439) (lf 3490133) (lf 137999045165082)) (node (lf 126456052375714) (lf 14832803997) (lf 1008922874092453972) (lf 138004682555502)) (node (lf 9002857884217955877012) (lf 1630363545429098570) (lf 126455380754476) (lf 6789095454835348815892))) (node (node (lf 1433739) (lf 15369674949) (lf 1121531563521802424) (lf 8855401042256591503444)) (node (lf 18143888236557) (lf 1531272257522516036) (lf 3359083) (lf 1130484879725854732)) (node (lf 130304007577765) (lf 53332690018337) (lf 15704612970) (lf 138003609075806)) (node (lf 66524279136309) (lf 15906480301) (lf 8265096207105371308084) (lf 122055857782816))) (node (node (lf 1220629) (lf 1630405) (lf 211114286514272) (lf 9150593984532266614870)) (node (lf 14966579351) (lf 9076798002144061571222) (lf 3383707) (lf 138003608682590)) (node (lf 1450033) (lf 15772475619) (lf 112160655638556) (lf 6789068428839538032652)) (node (lf 105015911276699) (lf 62129856716849) (lf 131953475846196) (lf 999917874599149656))))) (node (node (node (node (node (lf 1204357) (lf 828746997589868570) (lf 1204357) (lf 1204357)) (lf 1126004372998078618) (lf 974931) (lf 8265096208204882935862)) (node (lf 10537312389) (lf 1613961) (lf 3211553) (lf 128657222615126)) (node (lf 12013838499) (lf 66526426882133) (lf 954848892238331932) (lf 137999850618906)) (node (lf 16174686381) (lf 8634112179769926238370) (lf 8855446047466539712540) (lf 108861718626316))) (node (node (node (lf 11074183301) (lf 7010555471708161441828) (lf 11074183301) (lf 11074183301)) (lf 12819292319) (lf 2056403) (lf 112162668904506)) (node (lf 10134659209) (lf 130305886822541) (lf 3424567) (lf 128658162139236)) (node (lf 125906229436549) (lf 1843417) (lf 1080963975456096310) (lf 134701315817508)) (node (lf 1482805) (lf 15503777959) (lf 8486457131592242069548) (lf 6789140486433576091660))) (node (node (lf 112711552966797) (lf 15235375299) (lf 7986667575) (lf 9150593979034708475980)) (node (lf 3959660571) (lf 5839167571) (lf 3490139) (lf 16845439018)) (node (lf 58827831877675) (lf 123710025162959) (lf 1053965467436007520) (lf 1130507972423172152)) (node (lf 1396180759429439538) (lf 1126029664987136202) (lf 8855256909476329340980) (lf 81366679289876))) (node (node (lf 927837191354318986) (lf 125907840311429) (lf 2056381) (lf 9150593983432754987092)) (node (lf 103914386137229) (lf 121510330671253) (lf 3391859) (lf 1130488178797658132)) (node (lf 1062952877965025444) (lf 123709958095064) (lf 6641602571436743295004) (lf 134705073340496)) (node (lf 12416639157) (lf 132507192090831) (lf 8265105214304626065460) (lf 122056931983454)))) (node (node (node (node (lf 1335435) (lf 6493992588950267789338) (lf 1335435) (lf 1335435)) (lf 12685107357) (lf 679987) (lf 8412679167994082541622)) (node (lf 14295408773) (lf 7181279307) (lf 3375405) (lf 8855464099248444571744)) (node (lf 1017911383462019235) (lf 14564384981) (lf 10470121500) (lf 1130514567479771162)) (node (lf 3691421747) (lf 1603336999258325028) (lf 125354795368476) (lf 747682209934295052))) (node (node (node (lf 1155211) (lf 8191327236412815376420) (lf 1155211) (lf 1155211)) (lf 12685090993) (lf 1728691) (lf 117660227125306)) (node (lf 14564139159) (lf 1062970472097464460) (lf 3506491) (lf 131956831289446)) (node (lf 1026919682161262724) (lf 190221820510282) (lf 1080966174479351866) (lf 1103500666968145956)) (node (lf 1387137825643986964) (lf 1974503) (lf 8412724198492798189612) (lf 909804095509184524))) (node (node (lf 7527046286980976582794) (lf 13758931139) (lf 16577781975) (lf 126457528238156)) (node (lf 6862900449933387776138) (lf 14295916739) (lf 3391845) (lf 138001461084222)) (node (lf 26941055131661) (lf 123160269340830) (lf 1053967666459263076) (lf 1130511271360757822)) (node (lf 7010591510958326464662) (lf 15906726093) (lf 9150422829054728552500) (lf 7969732111551181389844))) (node (node (lf 96766755176584) (lf 14430036163) (lf 1941725) (lf 126458065109076)) (node (lf 990895282651873420) (lf 9003002017000365523092) (lf 3375481) (lf 134701181485092)) (node (lf 8707709976289488437388) (lf 6913040483) (lf 9150395794262824747036) (lf 693635715602530324)) (node (lf 1515701) (lf 1080995317913796814) (lf 9150593965840568942644) (lf 107762206507076)))) (node (node (node (node (lf 873787397950750852) (lf 792718200034115610) (lf 873787397950750852) (lf 873787397950750852)) (lf 12685058221) (lf 2007267) (lf 123157516910646)) (node (lf 10671546515) (lf 1053955576194228362) (lf 3375413) (lf 126458870415456)) (node (lf 6778429477) (lf 15101272279) (lf 918833289358835764) (lf 134701180551200)) (node (lf 12550840499) (lf 9003074083391570215076) (lf 136349911810076) (lf 7010456379322219577356))) (node (node (node (lf 42334217805837) (lf 909828290939273272) (lf 42334217805837) (lf 42334217805837)) (lf 12752191664) (lf 2007253) (lf 126456320278586)) (node (lf 14564139145) (lf 14966972619) (lf 3375445) (lf 136355548954736)) (node (lf 127005875364007) (lf 15101305037) (lf 1117004867103031372) (lf 138002266636362)) (node (lf 103915996881045) (lf 2040049) (lf 8634103141776224976940) (lf 6051225691885624573972))) (node (node (lf 1433745) (lf 125908377182403) (lf 8121147481) (lf 136353133035596)) (node (lf 837756402512576650) (lf 963886882651390098) (lf 3539301) (lf 16442785872)) (node (lf 1351104630041640972) (lf 1843297) (lf 15436177510) (lf 1130525565012131902)) (node (lf 9076653868811560468630) (lf 16175177901) (lf 9150503893848021368884) (lf 13288783904))) (node (node (lf 14161191059) (lf 15503909063) (lf 991345) (lf 136353669906516)) (node (lf 12819095707) (lf 122609976533143) (lf 3539321) (lf 138001461198910)) (node (lf 12819226791) (lf 15772459235) (lf 8855274910680699322396) (lf 6051198665889813790732)) (node (lf 34638576050203) (lf 1080995317645164718) (lf 125356405981236) (lf 111060741390410)))) (node (node (node (node (lf 13221568645) (lf 972867685371379744) (lf 13221568645) (lf 13221568645)) (lf 12819325111) (lf 2023651) (lf 128655075131446)) (node (lf 14429708439) (lf 44535388921869) (lf 3506485) (lf 131956428636256)) (node (lf 125906229436579) (lf 136904298930389) (lf 12080734260) (lf 138002265882656)) (node (lf 12282388643) (lf 15504007335) (lf 9150404810258172526636) (lf 76968632778764))) (node (node (lf 112710479126669) (lf 14161584323) (lf 8121147479) (lf 116561923440716)) (node (lf 972878684649324680) (lf 16040845519) (lf 3539285) (lf 16442785824)) (node (lf 126456052433063) (lf 14832738461) (lf 1117009265149542484) (lf 138001460477994)) (node (lf 9002857885867424645268) (lf 1630363545429098538) (lf 128654404042796) (lf 7010456383720266088468))) (node (node (lf 1695883) (lf 14295801989) (lf 2056427) (lf 9150548947436481200212)) (node (lf 15944730714125) (lf 1531272257522515988) (lf 3391851) (lf 1103466580496564236)) (node (lf 103915728511117) (lf 53332689952801) (lf 1117024658312331376) (lf 138004682817646)) (node (lf 8120639543) (lf 1957999) (lf 8486457135990288580660) (lf 90170020151332))) (node (node (lf 46732801187861) (lf 13356277897) (lf 3383707) (lf 123159664394326)) (node (lf 14966841503) (lf 9076770979996205891734) (lf 3342721) (lf 138004682424430)) (node (lf 7583703085) (lf 15504007363) (lf 8412670146501176623132) (lf 7010429357724455305228)) (node (lf 1126004373065261234) (lf 16175194289) (lf 136351522422836) (lf 1071978767172091998))))) (node (node (node (node (node (lf 1335429) (lf 855768595756744730) (lf 1335429) (lf 1335429)) (lf 1548475) (lf 974899) (lf 8486457137089800208438)) (node (lf 12147990677) (lf 1777801) (lf 3408169) (lf 9150666042126304673878)) (node (lf 15235063971) (lf 66526963769431) (lf 1008892087766876188) (lf 137999044395034)) (node (lf 16174686353) (lf 1876069) (lf 9150593952646429409308) (lf 909809597496770572))) (node (node (node (lf 13221666949) (lf 7969903257133114802212) (lf 13221666949) (lf 13221666949)) (lf 860289795624386718) (lf 2056371) (lf 8855392020763685584954)) (node (lf 12416376981) (lf 1062970472097464516) (lf 3326265) (lf 131956697071716)) (node (lf 810742502000967812) (lf 16711950553) (lf 1116992772475125814) (lf 134701180600356)) (node (lf 31339638464533) (lf 131407143297191) (lf 116559775957036) (lf 7010501415318493364236))) (node (node (lf 6346382602072256233604) (lf 8338874188302428700867) (lf 16712130791) (lf 123158993305676)) (node (lf 87421711769747) (lf 696403) (lf 3539291) (lf 138000521560112)) (node (lf 163834346438699) (lf 123710025162911) (lf 131956428636256) (lf 134702523088952)) (node (lf 105015777091751) (lf 1126030764498763978) (lf 9150404814656219037748) (lf 828743699054985236))) (node (node (lf 9731940489) (lf 125908377182341) (lf 2007277) (lf 123159530176596)) (node (lf 846763051944411276) (lf 9003002018649834406084) (lf 3424627) (lf 137998641659924)) (node (lf 1062946280693858444) (lf 15101313244) (lf 8412490002516081475612) (lf 1103503968992739416)) (node (lf 1515703) (lf 132507192090799) (lf 9150548929844295155764) (lf 999895884366594096)))) (node (node (node (node (lf 1335443) (lf 6789140494130157486106) (lf 1335443) (lf 1335443)) (lf 1548469) (lf 1666396739890462770) (lf 117659958689846)) (node (lf 14295670933) (lf 129206509478091) (lf 3391789) (lf 9150612004428334268512)) (node (lf 1351717) (lf 136903762043093) (lf 819749699509993516) (lf 137999044706330)) (node (lf 3959857203) (lf 195719848296484) (lf 126454307012636) (lf 693631311247785996))) (node (node (node (lf 1269899) (lf 101166210285610) (lf 1269899) (lf 1269899)) (lf 104466222612656) (lf 9224480056518695862450) (lf 123157785346106)) (node (lf 12416360585) (lf 8707854107422429315212) (lf 3350935) (lf 136354877866086)) (node (lf 8412526040113556504708) (lf 190221820510234) (lf 1116994971498381370) (lf 16845684778)) (node (lf 1387139475112755220) (lf 2040039) (lf 8855446056262632734764) (lf 7231952416195958210572))) (node (node (lf 7527046286980775231620) (lf 14295802051) (lf 16577781943) (lf 128656551526476)) (node (lf 711654513434574986) (lf 14295916691) (lf 3424613) (lf 134703328854084)) (node (lf 24741897609229) (lf 123160269275294) (lf 1117018061242564708) (lf 1130514569895690302)) (node (lf 9076653869361651925142) (lf 15906726061) (lf 102266661453876) (lf 91269801099290))) (node (node (lf 10134659219) (lf 15503777987) (lf 1941693) (lf 128657088397396)) (node (lf 8117414155484147122316) (lf 9003002018649834291348) (lf 3408249) (lf 137999716368420)) (node (lf 11879702695) (lf 7181475939) (lf 98966515908636) (lf 828747002958774298)) (node (lf 16711622837) (lf 1080995317913796782) (lf 123157382692916) (lf 111063963189322)))) (node (node (node (node (lf 9463472261) (lf 828746997589950490) (lf 9463472261) (lf 9463472261)) (lf 12685058205) (lf 2007251) (lf 8486529194683838267446)) (node (lf 12282159251) (lf 1053954476615417994) (lf 3391797) (lf 8855491120846208843872)) (node (lf 55528894341157) (lf 1777879) (lf 1008905281906409524) (lf 134702522892320)) (node (lf 12148170915) (lf 1892455) (lf 8264952087519248678956) (lf 7969687071156861091852))) (node (node (node (lf 147339658625037) (lf 1071957877524906040) (lf 147339658625037) (lf 147339658625037)) (lf 12617973936) (lf 2007221) (lf 128655343566906)) (node (lf 101165137297544) (lf 16040714443) (lf 3391829) (lf 134700107628564)) (node (lf 100067236438178) (lf 15101304989) (lf 13691347020) (lf 134704671277144)) (node (lf 9002857885867424759972) (lf 136355549855972) (lf 9150611975841031946284) (lf 747682210471165972))) (node (node (lf 1695889) (lf 14295867589) (lf 8120901689) (lf 8265105231896812109908)) (node (lf 1286173) (lf 48933972369477) (lf 3359079) (lf 134704671031384)) (node (lf 1351106279510409228) (lf 53332690018385) (lf 1080992562758418538) (lf 134703463563332)) (node (lf 1515577) (lf 15906676941) (lf 112162266251316) (lf 10066984992))) (node (node (lf 10403111059) (lf 127008023044291) (lf 991329) (lf 8412724221582542372950)) (node (lf 14966579355) (lf 9076798002144061571270) (lf 3219847) (lf 16443293846)) (node (lf 16040452263) (lf 15369789635) (lf 102265050841116) (lf 747678911399362572)) (node (lf 1414164371814629402) (lf 1076488969238724782) (lf 126455917625396) (lf 118757322850384)))) (node (node (node (node (lf 10000375941) (lf 999889283538255904) (lf 10000375941) (lf 10000375941)) (lf 12819325103) (lf 2023635) (lf 131953610063926)) (node (lf 14429905047) (lf 42336231399437) (lf 3522869) (lf 136354475212896)) (node (lf 99517413499013) (lf 15101272277) (lf 918834388870463542) (lf 16442327072)) (node (lf 12282388627) (lf 16040911047) (lf 100067101294636) (lf 828739301008474124))) (node (node (lf 112711552868493) (lf 15235326147) (lf 8121147447) (lf 117661435084876)) (node (lf 118759605059720) (lf 1071978770998051014) (lf 3359067) (lf 134701181370404)) (node (lf 162731479400484) (lf 1008927826794610844) (lf 1008923973604081750) (lf 16845946922)) (node (lf 1499191) (lf 9224444023324234498250) (lf 131952938975276) (lf 7969687075554907602964))) (node (node (lf 1433759) (lf 15369543813) (lf 2056379) (lf 117661971955796)) (node (lf 18143888187405) (lf 1531270608053633044) (lf 3211631) (lf 1130488178260787212)) (node (lf 103915460010125) (lf 53332287299617) (lf 16107266160) (lf 138002265931850)) (node (lf 8120639541) (lf 62129856929895) (lf 8855392017465150701620) (lf 11141300266))) (node (node (lf 10537312403) (lf 1777863) (lf 3195149) (lf 9150611998930776129622)) (node (lf 999903581552459926) (lf 9076798002144061472918) (lf 810733704162213916) (lf 134700509429786)) (node (lf 11879702701) (lf 15504007331) (lf 116558702215196) (lf 7969660049559096819724)) (node (lf 9224227824150620029082) (lf 16175177905) (lf 8412553067204515938358) (lf 738675003700281370))))) (node (node (node (node (node (lf 1597573) (lf 972862187813208090) (lf 1597573) (lf 1597573)) (lf 12685107381) (lf 811091) (lf 116560447045686)) (node (lf 14295474325) (lf 118760544960648) (lf 3457321) (lf 131955757547606)) (node (lf 12013854883) (lf 66526963769429) (lf 1053928084040663068) (lf 1130500273828397082)) (node (lf 1080961229026328720) (lf 195719848542276) (lf 123155772080156) (lf 82472767979532))) (node (node (node (lf 13221798021) (lf 972867685371740196) (lf 13221798021) (lf 13221798021)) (lf 12819341497) (lf 1859795) (lf 116560715481146)) (node (lf 14563860629) (lf 990904631520952460) (lf 3359035) (lf 136354743648356)) (node (lf 1026919682631049378) (lf 2040025) (lf 12214951990) (lf 1103483074781839396)) (node (lf 1387139475112869924) (lf 9076870067985174806694) (lf 9150548925446248644652) (lf 7969732107153134878732))) (node (node (lf 7526974222789667537028) (lf 1613893) (lf 16712130775) (lf 9150611993433217990732)) (node (lf 102815008792731) (lf 712787) (lf 3514795) (lf 134702523547704)) (node (lf 1417261) (lf 123160269340878) (lf 1080987065200279648) (lf 1103500668310323256)) (node (lf 101717107859607) (lf 16175177963) (lf 100067638165556) (lf 855765297221861396))) (node (node (lf 11879456909) (lf 8412670172895966150788) (lf 2007261) (lf 9150611997831264501844)) (node (lf 990878240020267148) (lf 9003002018649834406036) (lf 3506547) (lf 1103472078591655956)) (node (lf 1062952877965025420) (lf 15101313240) (lf 94568469331996) (lf 1130525566756962392)) (node (lf 16711622839) (lf 131407411994831) (lf 117659824472116) (lf 108864805716036)))) (node (node (node (node (lf 1597587) (lf 7231862351899992031258) (lf 1597587) (lf 1597587)) (lf 1548461) (lf 2023669) (lf 8855446061760190873654)) (node (lf 117110136348821) (lf 129206375243971) (lf 3440941) (lf 125359358771296)) (node (lf 3557138469) (lf 14564384981) (lf 11543863340) (lf 1130525562596212762)) (node (lf 3959873587) (lf 15906676901) (lf 128653330300956) (lf 6493947545257412608012))) (node (node (node (lf 1663115) (lf 130853024677930) (lf 1663115) (lf 1663115)) (lf 12752224440) (lf 2040053) (lf 9150611983537613340730)) (node (lf 14563844233) (lf 1062970472097415308) (lf 3547567) (lf 131957099724906)) (node (lf 1026919682631049348) (lf 190221015138330) (lf 12483387450) (lf 138001058676792)) (node (lf 101716973740197) (lf 1974501) (lf 9150593961442522431532) (lf 7453313345080875483148))) (node (node (lf 1187979) (lf 15369543875) (lf 16577650871) (lf 9150666036628746534988)) (node (lf 837756402579759242) (lf 14430134467) (lf 3457381) (lf 16443293832)) (node (lf 26941055082509) (lf 1008928926440472734) (lf 15301959780) (lf 138001460625470)) (node (lf 9076626847213796245654) (lf 16175177957) (lf 8486421107193269551156) (lf 84672462012442))) (node (node (lf 10403094675) (lf 14430101703) (lf 1810621) (lf 9150666041026793046100)) (node (lf 990895282651824268) (lf 1761367) (lf 3449251) (lf 16845684886)) (node (lf 12819243183) (lf 7181492323) (lf 8855256896282189807644) (lf 101166210940984)) (node (lf 16711622837) (lf 8855513644349823500462) (lf 8855464075059188760628) (lf 13288783952)))) (node (node (node (node (lf 10000343173) (lf 909811792090578970) (lf 10000343173) (lf 10000343173)) (lf 12684992669) (lf 2007219) (lf 125356540198966)) (node (lf 14429642899) (lf 1053955576127045770) (lf 3424565) (lf 128657893703776)) (node (lf 99517413499043) (lf 16711885015) (lf 1026919680415924276) (lf 138001460477984)) (node (lf 12148170899) (lf 1612353545167495266) (lf 9150395803058917769260) (lf 738667307118886924))) (node (node (node (lf 147339658756109) (lf 972878680487821354) (lf 147339658756109) (lf 147339658756109)) (lf 13356277955) (lf 2023543) (lf 131953878499386)) (node (lf 118757323341960) (lf 14966972615) (lf 3473749) (lf 16442900616)) (node (lf 126455515504802) (lf 14832804045) (lf 963886877818667092) (lf 138003608813662)) (node (lf 9002857885867424759956) (lf 61030076604459) (lf 125355869110316) (lf 693635709294297108))) (node (node (lf 1302667) (lf 15369609413) (lf 1693419988264353848) (lf 8412679184486756958292)) (node (lf 18143888236565) (lf 48933972254741) (lf 3408231) (lf 138004682309742)) (node (lf 97318390243469) (lf 6510338137) (lf 1117021359777448042) (lf 16845946960)) (node (lf 3825655861) (lf 15906676909) (lf 7896161325630509187124) (lf 118757322850336))) (node (node (lf 12013756563) (lf 1035945575865442498) (lf 925793) (lf 8855446079352376918102)) (node (lf 12819095703) (lf 8191327264458147414166) (lf 3416479) (lf 138002266505290)) (node (lf 16040583343) (lf 15369789603) (lf 8265060165114212745244) (lf 666609713483513868)) (node (lf 1414162721943142426) (lf 1974385) (lf 128654940913716) (lf 122055857782864)))) (node (node (node (node (lf 11074117765) (lf 91270471303204) (lf 11074117765) (lf 11074117765)) (lf 12819325087) (lf 2023603) (lf 136351656640566)) (node (lf 118209782145171) (lf 44535388872717) (lf 3359031) (lf 126459138850916)) (node (lf 125906229502117) (lf 1777877) (lf 954863185889493046) (lf 134704670638112)) (node (lf 12550824099) (lf 16040911015) (lf 102266124582956) (lf 855760899175350284))) (node (node (lf 95118293049477) (lf 13624729795) (lf 7986798679) (lf 8634085144969901506636)) (node (lf 118759605043336) (lf 184724396580940) (lf 3391835) (lf 16443031688)) (node (lf 19864682544) (lf 1826911) (lf 14362435670) (lf 138002265882666)) (node (lf 11437512784544570728498) (lf 1126030764565946594) (lf 136350985551916) (lf 738671705165398036))) (node (node (lf 1695903) (lf 125908377247941) (lf 2056429) (lf 8412724220483030745172)) (node (lf 1279038238836817932) (lf 119311307530389) (lf 3482023) (lf 137998104789004)) (node (lf 130303739076749) (lf 6510223393) (lf 2031736) (lf 1130525565817438282)) (node (lf 1405189058262908980) (lf 201218077835366) (lf 9150539922645040398388) (lf 101166211055672))) (node (node (lf 12147925139) (lf 1630345) (lf 3326221) (lf 125358687682646)) (node (lf 158336117121052) (lf 1777753) (lf 819740903416971292) (lf 137999044313114)) (node (lf 16174686383) (lf 15772442819) (lf 8265105201110486532124) (lf 693636815382593548)) (node (lf 1126004373065261210) (lf 132507124990128) (lf 9150422830154240180278) (lf 91269800132634))))))
set_option maxRecDepth 524288 in
private def p16157 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25445388b2812b02cc07b816f00d200ac031801508c6118421284210846055c051810b01d20254009804704d2092c122432986521c6c3ad83b70e590ca6231846101d61b0420c842505e2073c22f83290dfe1c3c36e82ab0e1a0d941ad829b0aee028c36c432986521cda178c2290167118c1188463045e02cc17881e501a6030406886f701a6128c378463f801e099a27ac3af00090bc605980d30ddd05161fd818681671b8c05982f1028a128e0b6845b073e13d2059c463016608c21d2c101025102ce059874d0e76128c3ad83b70d961c5c230845f08b61d3c14282830ea20da4152874b06ba0a6431f40b3874a1b0c36880b305e11b0e17883a509461b0c059c16d08c6118420c8423045e079405480b302760da41a386d784e60bea361c6d70e0e1b0a251c3a505e205b422d82bb09450e961d2874d06521d4a1d2c3a50ebe1c2c39f43a5874a116c22e83290ed21d040f98700874b0bc41d2846106ca117439e87590eae1c640f98708874b0ae41d244db856e0e9a178c6e305e2136c0a281790dd91b96191836889b70bc426d874d06521bca26dc73305e2017c38887390e0e1cb2178c70309b61cc417888ae89b71bec26d81458dca051226dc6fb0e5a214c26d873090a7214c3a6870b0ebd214e19487530e0e1da237dc71105721cc235cc6b90452073a378c6fb076e1bc23b3c863074d1d7627184d6852700bc149474386220da2397c45b052f00bc14b43a582ea0e92178c461056e0d44178834c8e370aec388c45b02e2128a178c2f106d11c2e0f9875d08c211741b2871b0e130d6c316470783e6116c22e87008dcb1b943884701876e18d21d2c45b07491bce3a980f90de51bb6376870689c713dc271840c8ddb017c02e845b09450e961d283f48dc7118c11846b988ba05bc38544f587f60fb2251c3fb07e1125644488ac891304044584411858e0d0419641a589ee12520a2c1450dc61ae405186e8828b03440f28463046a118c2308079028a1c2407481a50e02116c1ca83df8db2163a1cac02b00ce055c45a414580f210942318411036e116c2fb40d188c61184068814501d2116c251858f0dc608641178411084607ac2fb807b0cda0b9c18e830f0d2e0d1c3a183410e1d051625180d101a6118c10c82310822109422d872f00ba017c377813b097e0e5437881b90dda17dc08785bb028a060c24483f109ea0f7c37d472f81a6118c10c8231112a0034377816d0269137624c848789be121a1efc4dd07bd0d8e38286b081a3128c22e872f005a034c03780d1112a03d41b1474388b61a0a1b1c463043208bc230841908b6108c04381f101620be41b1866d0d621a0c34b830306821d9a397c4a304321ae423180ad045d186e052822e897f05b444e44a390a6116c251861a895313dc25f44a3831e116c39786b1087a07d60ed81f5095213bc25181be8e5f116c2ac84630822109420c845d0e5e07540eb84590bee0c5c19281b70d060d1c34b807f010a0d04068870e8e5f11740f887430e1203cc11281730e5d12d627b84b4918706340d448c1831a07d245fc4730d5d22b60c681a68e1703cc112470588ea1a5a069c0f101a51b9638283b70e1507160e2817911591b7e03288b2838b05e40e246d98dbe1b9436c80d70db91b9606e80d90dc51b7e37286ff01b61b7a45ec1b1024922ee0f58124838b071445d80a90d8122ee0e286ee894f13e425348b980be089224ac495034d11f627a847c916f0e24097c40d025e132245ac01f0089136e15b84da916700ac00a804489b70bcc1a840d3805a034a0e2c8ad02e611740e28225026a015c26d48b182e6071409a44db801a136c008845b00be03ec07b82970dd222be37b83290df122b623182348eb71b5c13f875a9157079411a48a988c6117c0b348a7814603a2067c02d019d136e0798894825f13e4270412789ee136a069c45d01a500160938005025d229601680d380ea034a451c45d114301440298224913f05cc44ec1010269226e0b98899820204da44bc0070022049244ac45d112700b40694891875e223e23985bc911b113c0f2809d03360732186c43304aa0cdc172410988660c3422c4107820e0424216488b813a073a444c4ed110f13dc24a4885886a06440db41e7889210bc0f3845891072164009488184160214440449f89f2127a440c42f032607bc0db487f810e03a243ec43305920c3c19c808705cd21ee2198193011a06da43cc2c505b513960c581be897b1394206447b88f612f419544c3864a0da2255c4c3098e12aa43bc4f9097921d606181f690e711bc1b441ff88ba07fa24bc4ef092d21c60f8822e90df06140bf806290db1084209884690d708442384869866e0f5412f82a490cf0b0c16c48658206218217ec23f05f9218e01782b1047e0a5a100c45d04120802430c45d0401217e028805506992176107847090b7081c0c981b490b3040c082842c90af0aec031407380e60b4a42ac333055d210e32988430b7d214e22d845d0c69214603f884f822e004a426c17107e50bf601782b105210bde17e841d05ed0d2e2308368868f0d2c02f83469097048c08d80129093108c20a88478422211619d8470899713dc265484387b20ccc23848418856107407880f3039920fe145832e8cb3196433083030ced196618283070cb120f616582cd002520ee1a082c70655) (ReplayFast.packedGroup 6 0x147437ec1430ab11b863c681f10ac21cb4290814700b2015c02783c7030e1b6e11282308a3b147436d80d901b61f0a36dc51d00561ddc06b879a8a4300bc23884130a420f0c36d800100161bec21a84fd0a0e043c0a187248db700ac01680c30db61b8406e86fc8f1b016402b802f044a02ca284c77b08e614223bdc02b005a030c01983170f1e05243c647718a3e016c02b836906ca0c241a8476d806604443c4476b8186141a396c211106e11d42a4461b821e0c5c3ed81f31041151e145832a8a3f002400081eb0121144616d81a90977127425d414f8f1a053c4094317805600b43c488090296202a0e0c02b005a1ffc3da80dd0f15029e053800900ae02840e083170ac1070602b80090142029c0e045058df605a20fac3d302cd07062b081f1088d029e05381f50a22070410c8059009e061c28f41c18a2214bc0e080a703ea142c10c846b005e141428f80c30a1e14740a1855907f60f022a1c11110a5147e23782308a3b00ac016878d100203743db4511814e144428ac4730ab907d60e081f50a151446237846b005614360c1816683eb029c02b8059044a07d4282c46f0c3513fe0f5822e83a311d42a140a78012015c0e880a10626070429d852f00ae074405380ab00b2089427f450388ea11cc2a344ff81861cb4117820d03b6077428841f5805607d43bd87c701b61e7a0fac02b005a07d20e8c36903a107d63c9880483a3015c00480a10a1a1cc40e0852f03a213fc28f80c303e9074602b800901421cc401681d1015207ac29d80c308ea14e428a807b0ed507d6015802d0a3a1ef20e8c1f5043208bc10685050eda140c0ed81d08edb030c0ed872d805600b4401879101ba1ee2282c02d0a0a14e428a80c300f607643dc41f5887a063c23a8505018607d2376c4350e59147640380dd0f29143602b8059044a186c0048057014a070429780a100021db427f80c3041e0834048851105920b940ee850d00560004005802d0f222054019814d0dda14723b6c52f0382142c06180a5014600b40ed876c8ddb203412f812c8a7711d428245218012000421a843301210746183881883831dc4376853b0a5e00ac0168219042220dc0698079010a070423a85208383070423a8514838310f40c781d9035207440e0451f8a3e0c1c2904837805600b419a80ea903300b440c883703e620e229dc2110a751dc6015802d014a034a29dc52f0012015c46280a110fa00ac01680d301d601e404280a501460cec22385330a4a14ec28c81d7058a00bc461849b09720b74124854d09ee155c1458770888f111c19448c5805600b405380d28f7711bc11a47938f7603743c9477b81ae03643bd47a181b61e8245ec447062e0ca244cc16d113122de04e82c905ca09e417d48b588e61aaa459c36d071522c61e583be915f01dc44948a786f61134216489d8302083c1ec803d02cd22560788075014122260c88215036d21ee033804890c7086c0cc81fa90b70cec02180ee90af05bc112485386d60e22428c2c306020b6a3b4c4a309911d7e26583888ebb0dac45b41ef83de1d6e04281b68eb302343abc1eb036d1d4e19884708ea30cc4172474f80de032a3a6c3c708e11d2e24e81a68e8310a41c9473f8326218239ec4b509960e1c20382d88e7707ac0dd4739889e073239bc2590e670b24174473185920b9a396c20d08e11c6e10681b68e33097c1c94717889e02740e64711889e027418782f88e1f0824238470d810e0b9a385c18304611c2605880e88e0f060c1ff4703858a0cba380c75d072d1bfe01080468df710d4218812a806f0a7401b46f7802a011a379c32306cd1bc60028215000a04a40ca81b689ef0f2427b4269870209a21c1c3830859056e19c847081c7056c07186de8ddf06440da46ed842208ba371c2b704ed1b7607b80628db30f2c1e1414582e20512365c28501711b0e10f806289f303ec27c46c187e60fc435cc379078515de18582c9061913ee1f18062890701b4050447d88fa120a27cc17710ad13de1b983c289df0f1c1e1439d873a09da274c8590251139e217847089c30cdc23844df8832124a0b2c3cd02c505860b2846d02c1136612b82a489ab11ec24944cf879a059a11ec23d047610b20aec15f02b9074624f84928397072c20f81d0899b022442844c7804622f225ec4ef097912be27784cc891b13dc246449d895e1272248c4af0921120625784808973131c25c44b189be133a20cc4f9083112b627c84d8894713e426a4463895a118a23cc4ad0961118e27d8478881b13a4206445989ce103220cc4e108190426223810887bf081c43d4291805e0a42026c02b009901260158048837310d40dc4295805e0a521dfc45b077d07f622e81fc85cf10cc17343c388b60f0a023c02b008d01160158044809700ac025439388620e4a176c43305d90ba621982e885cb10cc17242eb88660baa1e0c45b07810f1622d83c4877b116c1de41b7886a06da0ddc435037506d621a81b4865310bc22c420388ba080a0fdc45d03f5033601680cc819700b4065409585120252178c43510b505760ae847084d30dfc00940e7879611c2072c20f02c5034e073846f01c9025605984250832025406986b8812b02cc0b7845d012a089407b86ee812b1b0420c842505e2073c04a832908c61184075845b01460f7a04ac069083210940e7846308c2)) (q (ReplayFast.packedGroup 6 0xe2a46cc44b0859235e123807905d5235611381ac91a7087c0fd470787a61c1a468c46f066a233e0668860919b11d434748cb83ae069a295c45d0a55232641b85fa918f092439e48c584920e1a45fc18b0882106245ec18b034d22ee2c38592916f112c13982f490b70f6c1ff4845803e0132280c1d50a01143e287876c9073062c0ec81a684870904121467586060c1c33a483788ea17b22c3c4750b0d20d61028199043607f2419c01f008d102e26884d3093a12e40d5840b05b920be332882d88ea19ca411c24910cd208610c870b841e1c2a387c45d0e1d17f602a82968353230c0d4818b0bf9207e22583a6895712ac0fb46618cc211dc23986628cc3198423a866e903319c42398672902b19c423b86649027204434d84730d39204623b84750d65203634b880b88ee1aba404c5ed08ee17e2403c00702552016199836490030b743f5c4b909a11f8616880128fbb13b444384b50352102c16d47db856a0ffa3bcc77901791f460c0816a8f9f095c1c9426384c61f3609083928f8f22fc35847c588e617e23dcc5f908e617ea390c7b906aa0d7439047c3860e0c042f247b98e3e0d6c3b2450588ca14122aec30f0ab9148621985208f6f0cc4115456381ea158a3adc2150eb51eb60f883248eb308343ac41ef842a07ba3c7c1930f1d140e10985028a13021428447a583e222f23c6c45d0f191e8615982928f3f0c641b4479b822a054a3cac30b05c91e4e18a82f68f1f081c0fd478782da04ea3c0c00d000604aa3bfc10102711dee21581ce8ef3120c05f477381f60d323b6c24911651b8637087a1100d1dae19882e6887f10fc21d86ac8def019437b456986fa004a2b2c225040a21822b1c2b3069914d610985348ab7156c2b181130ac9156e08781110ad10fb619a82170ab50fae1f5806107d91d2e0b681368e830cec077472d866e0baa37ec2c505b11b8606e80d70f2900d606e80348da3109c17546b98416033231fc1ad0c3707441c6455d889e22da2adc3d308e1025604a86d08ab3109c20d82fa8aaf221c0d6455586d60e1a2a9c20f0aa3060c11a44df89be069a2a5c50f10a514fe0c5811306d6214c220812e8a77085c42d453587ae047c3a081b48a0b11a42824531854214b611c82908a57082c4224243848610b2294c31106c1149e102886289e7127427984568a47117410284708a430b24227842c8a3f0db41c3451188061014288451d866a0d92284c1e311110ee61ee836f0771010e10b83d90086059a1f7c24f04ba004a1dbc0030c7d0c5e010804c855700bc35c41f38aa6013c1db8509053a070402d805907de0aac18b800b026a029c02b82250fc215640f983dd105d07ce01681f30f9914262848500876f01640058135053a0704107804f00b600bc1da84f70a060fbc28e85230ab615540ed882d10660edc41a451d80b2002c09a84730aa214942ab851907ba075c41a451386da0e24287c74b09a5140e01583d7023e05a2192c32106510aae14e81c10a5611cc29682ab08ee14a214ec29d0a5d0aae192804f029a029c02c805700120004194841d044a02e411780bd08de083414182e501210a7614e82ab0a1e0534285804f0a06030c19283290a121bf401688108a13016c02c802f083611141e242ab85561582283c20d03690a761558561009e22f414e434982220e3214ec3490a7d0a6614e878705321e0214ec29b053a1faa1a4c3490422013c02c8057044a08ba1a4c2ef014e016c02b802d0692141c3e880c30a15141e1a085488a07016400581348a030c9c19444c7864a0ca2155c5270a1e1cb4281850b009e029c155853501861402155c473005a131c15585550186050c0ed88148a0300ac0168500855700bc01583cb0555140e28784750e5a1524199850b0186029c015802d0a6a1406019877e89fb09243d64459897211621e2c3c3078a0f1c1f943cf8f8a1ee406c8778809f07c42b0804f079e143a263c3d10eed0f3e239831783821572115c31905c9089e1c481d1896212620e0c20f0056060c0fa414f831606a2027c04f0a5d053610888368297112c36b414986620c2439841458f7e03643b9404f814e013c02c800b026a1f72027c14908d607c42b0872d00b2002c09a8147009e00bc0a1814b029a05141e0414d8a0e1dac0e0851f066207420a5c14908de016402b86da8293029c0f885610e5a051c3c6800b0a26052c0a4814d029e131c28e853a829f140c0a58149029a016400581350a420f3c40f81eb0f2505360a38059009e050c0a6822b044e061c0a7422b828607420a7c14f044f0f1c290414f8a12053c1e58520829f030c280414d805e0004005812909ee07420a4c14b028e0004005814d0286053c0a488bb062d053e0a38059009e00ac000800b005a061c29083d1078e0f3c298850702521db42a5414d805a1f3a0a5c02b005a08ac27e814b029e0526015802d029a05243c7414b841a089c11580c3029513f610682270456052c0a380010016049406183168297051c000800b024a00ac27e810f062e1f6c0f987a50296208a289c0a703e215843968059001604d40a380010dc20834113822b024a144c30d84fc8a271b84106822b08da051c000800b024a1dec06183170eee144a3c9c10f0222145a289c10f0a251dde017802b05551dc6088872586da0e22370c1f10ac21cb43b886e10a16) (ReplayFast.packedGroup 6 0x9241c3828b08f51e7601282e486f30de443f447d8f3a11f406d88028f2b0b243ca47b588d2119c074479d81ba11f23c8c0dd01ae1e2a0e4c101039204d60b981348efb0cdc17647758f221dd206cc77d0f7a03643e447918f6a03643e0447d8f3a035c3c840ff821e04442f8403581ba00d423e80fe928708340d8823492830844075452d856614b20e3c1c9038e08ca49fc3310f3d0ac6158823f04ed24f600283a5032207841068023036d03961e980e482eb05d409d493b8cae1e3a49cc07b029d24de04e80bc926b202c009807f036d249e10381b8914f078c0c888a7124d24ce046831f05d1222604788888d8b10d43624931866e0aba497c7db07c60ef2496c223046524ae106892983c21bba490c36d096224841c4492783c61ce2492c1130a95082e1bc891a83fb082c0fe470d86721c32208c0c308211da619c886a87331da41cc49238996214c490c10d02c5247e10481fa923b235c48dc3cd077d24660958129122f084c48ac1911117078c0db487f878e222a0ddc2150375139e19b84e684c70f64131471987aa1c620b2c20902c9131e103887e855311240f484c6854f0aa423582a692270064441417d830205f4031491189960e32461c07b11851dae18e876a8fa300e43e842ad805600bc156490b813e073a483c68306821a5a47bc065009123b616282dc91cb0b3444948cb868e0af233cc2cf048910fe21f8678824b0494453c1010e511b160c888a682a3050c0a841c5838a1b12459c25305960baa445c3e1077d220607d81fc82e305c41df487f832606da431c0f3112508e614a837504720e4a41dc18302d520460bb82248e5f1cbc059419980a2066239cc09d0e521ce4256c173026d0fd60bb83f4877712b41dd480d821e04f2405c195032e004a201c19b08051eb607c80bc8eaf16c41a085a88807067400942d988060b62394c44f11151b0e31388ad0bc106ee04281ba8cf310e4340465b866a11c232bc21d0d85186e1e6845b066a2172304c217007206040b345af85fe0da22d3c61b034d166e239861c8a5710ec343450f887a187225ec33506c112ee2768456895f0cd41b4445381820d7e19a86e4833301541a8412f858a0b1c32d40c1818223dc3478475025d06261828656825f030409788f70d4d0306097836309760d7c19c836d0182114c0cc8189085612bc2d88613022a076425e824705ca0c2c2d744bd9166069a25dc0c1025e1a721afc4af06be03042298199082e0624097882f102616c430984bb022a07642878644895f114c0c9812f11910306060852a888721bc11a40c188ea0d7c43e835f06720db42298199031204bc10584af0b36169c22182c7097a130406088e4895f082c09784530312064c0cc836d06be10ac3048339022a12bc26088110d1220ec46d828b0ca5182619c85c50bca110c16384bd09821044060c0c110fd114e229852b825e0d8a229c45310fa1ca429385b10eae0454295836d0e5216be304867b0c260b1c26f452b88a621f43ab8729025e16bc08a836d0cf20b1c29386110886062c2954569889610b41bdc37b0ad1139e1e882550549114e097836306be1d5c394812f04160db4273882f08a616c4162811509be218c30944e786da0d7c3ab8729025e082c41782c510c6184c21e84e68f4b0c0c33d47578e5223d42f6472988ea0d7c43e8527025e1ca410588610bf60304344841109821ac4163836d120e187a394c7570e511db618587308eaf082c04787568e5311d41af471385120caa1afc12f11ee1a9c097835f0d3914ae389840c86bf04bc2df852b11f604bc1af8189082e066446483631022045430f84bb0ca61db42698713893a232a1afc8fb025e232408a835f11d6187a1afc12f102223ec464852b11ee062c38980c1000a075c0d3849306be21dc4764713841621821afc4bb0e260d7c394452b825e20ba273c18b03b21064275845689bf062c0ec84de89770f44295412f825e23dc347812f11ee123e23b83b30d4904be3d687a5025d055625d82dc825f149c405815511020ecc2f6880d102a0b141b6867b0b62184c3228443022a062c097876c82ab202c293820b08ba0cec273880d102a0db41628881101207c411a81790cf616c4309890b088604540c5848f081a055424e8031035601e4077480b8f5a202a487c1151211202e3d2852711020ecc23b880910161a1c33885bd0c3a04540c5836d08860b0c48747eb8fd61db2459c1d1116511ee23d84c89217184c33d890b0bd9243e20c84c90e492436020874091e323c434d47ad86721eb2485c2c7120f062c22184bc8f5b1eb420e89069213044c2cc4907810e0c8417344e787a2139a482c36f08820f741cb490384aa2382121c2b504860a5a480c2dd0fd6147a47fc11511791bf612486fd11fb1fac1c648fb832623d247cc2f905f60adc1a648f7876223ba47ac1eb0eb523ce0c5810f11950ee614583b891e30f7434948ef875e204a38bc1e50e2d23ae0f288ea91db1c0c329828b0d6123ae10d820b045d06fe0c5843d037d23a601688608c3310f421c861891cf00b40ff48e58822169a0d0c19f0342004a076c02d005603b2471c06100aa061a304c43b087a1822470c339010e0c7c17648df810e03ba46ec239052920d606088348e1f0f4c38748db88660f44291c3370a45235e21481fa895f125c25781ab11ae))) (q (q (ReplayFast.packedGroup 6 0x1bca1fcc2bb06a10c061fc830085c302b4119407385c201ca192c6e3050d07a60f48449064919661ee82b512350c0632c86990d0a0c0433744cf8412133a101c6b9040507e6478869480ef03cc0fc8076892b125422b44e1886613820fdc20503f5242608889089323179c18185e081a7218c069498f88de1b92038c31f0ef9005e18a809d0172005c00682d100e21b5c39c498d856a0a424c5c0b7001e001c0484017813a02e449b8017012108de11b88028aeb17342ba807b0c4d255e16487508c4b10a408345c9831a255a2b9c6250ae601ec2e4464f88ee193a4c4c4750cf5261e040808b00251b5e22586d6925f0f1c49747d184221f4218dc3310635261618f898481cb060c0724803861e200a496c1e512591cde1858736887f114421f48a581e22292487c1a3121d220e19986e4837f07640df483b8f7a0012070c023110501260ab804880df03d403780e101991dee20e877a89b30ccc1ea84d882e705cc09d41f587a6060c0fa883a930b022c12d82e8930704c4085431b86360b9a4c0c36b10191d4e219875292ff0ccc1b441f7841e07da0e8c38903a206aa4bec0c30b2125ee0f189350112221246cc10f022217ba428c33705c90dc61b888d8835706340d54459858611644284107839a073c0b9810692f308340f681b5083e0ca24aec7310169254e1e48952824b027444b895d08060492271c18f09c525de453892a92eb045426588870cab19541c4497390de25520fac1f5000913be13484ee92e31144409496f882e079439445a7831a169a0bac39f02e91fa614c87e88a0f07ac283496d85fa0a1a075c0eb003a03a22a8c21303d615424b5c06f0199011e00e804691ab044c46a496988ea19124b3c5270c591b5e18a86d68a630f0c0b482b50a61259600680030251258e1e6820902d11d3622d874c92c30f8410544fb87ca13ea3afc75f09091cee106873a922b083449580231229257e10b80e885f702741898959026224ac4af82cf04ea0bea4afc1e312b6257601180190175256e009807f123125660c881e30e51255e08985128d731ae40fd4847840a08ba3cdc46f045d07de0c1822c81b7063408a81f702861e6c06d81aa8efb09543be48238606208a1eec3cd07850eee1ee836f07750126033801f0092211c1ca42a1854223724aac21104610fce106891487d70fac1f982b50785249e0c98926820f041c09b495386e60e4a179c2f3057209da050c0f7014125461098884929f00a4035494580d2018a40ec05300aa0fca3ecc2b312890d561ae835510390f3e23e83ce8fab1f541aa87d8929b16fc2d883070b491ff623a85b08403082410047cd886210d4080812a804f009c13347bf803a0242390c02501211a36015848b02d1070e2178433086a070c3468301060a177a346c1c3085e10d43df8720838710c421781c30e420c0c089868c838710c4217843306020c140e147bf860617aa3d9c3790f0d080610080f303f5033e07a80ce819710a42b2407780ee032a29ec28b00661ec226fc43d09bd03b60478215067203b229cc02f09dd14de29b8303060e14f229bc537060a14e216dc2c306060b6a370c3d50f65036637080d88f6b00ac016833912811ece19b825f05591e6612c879489170004005812a877705440a183bb09151e5e01581f48d831b041e0475580561d540b34145828a1eca3b1c7970ffa036c3df47558056000400583d70256058239fc0db0f310f1602d8059005e0f1238ec02d03ff08140ff4719805a081c39f46d38102025c18780ba8da30cdc12f86d10e311aee104816f10c203cc0314667810e14ea331c02f09ed09961eb82650f99180e10481650bd305a42e9c067008d16561bb81190e31161623482348b03119c3a145058a0a177a1dec28d0779141612485d28943105c234800b000200ac4748505053909be13782fa8387044c33340758bd204442ca403f85fe119c1b48581007e01d421a85ec80eb1aec1ae86d2807f128416b82ff00f2160423384690cc6070c077894d00ea161429d803f0d9a10c4219843504ce004409586bc8b0b10c421a80050d7901d617f80b70f6a03c403a80bf0b0a105c23481fb11251616086846908ca08a42c2816308621c742d5c113021e16aa2c2c229021a03c42098469085e11942b1816307860304112857b82ee0ffc40941c38cc6180c17f85810942070c4a6807b022615ea0e1c42f00f6070c1838592838701ec17f81c3085e25342c241c385fe01e40c580bf03aa070a331c07905fe16040f280be8c0712842178603060e187a32ac409034d180e17f846706d2184a250c2ff00f2160405b842f017e1d8c2508433105912860ea842f086610d433186550bb21c8404e86030316070e21e81c3034b0694250458185fe1d544a685808eab0b5c13f82830ea91d8e17f894c8e4310c421984350cbe044c2ec471d85fe1c8438e835906ba1d8a2bdc431085e15ec2c44581885e10cc417457b886210cc2bd83070b012536233836883a711340e941f7831a050c0fb494b84e6207a406c441072d137626e880c9293128c249415b8866085c0ad49478226075c0c58512928b090414b404d803a013247bc1950369220619b825f05c921fe07a888090070b243e4c44f013a0bea3e0c33501991ef6235846f02cd1cc600a88f68e230294398447b85921c421c3c2c506da) (ReplayFast.packedGroup 6 0x24c23d6c249100223123bcc7ad0ef121a631781430b691cc639880ee86830d04349409b84d6026a433c23f078517a62f4816290ab14e427d87ee81cf116c073485188b6138237ec6530d4e1bf4339484f851e1b621a0c3410d011a2634e83410d11211e1e583ea908707ac0dd480d851e13da3bbc3cb0eee09a21d2c3a512b11ffe0f582348ec703ec112444590c21d8c22247fb85ca11ac1c947f992560bc411247f791ba02cc45488a310651c6638c829c8feb226c44c822c8fe70e5411a41f38e3207ca3f8c33110b90fae1f583be8fdf0efc1e0802f04d107b610681ed04691b460f586d08dc30754368c20d04691b1623b861280c3018445c468d805e0a9a2cac235045e215c0b786c482671b44370825f066e0f5445982af003e04cc2ca804500aa0a5c43445e380f606b22ecc02b02d1175e18782c910a116a61e9868c8a6b0b1445f451f8b4a0c0c2d444d98cd20c0c33f42b187aa0c8c1d4825709b2215415886df050d09762f185d7060a1762127c087041223a428f8986836b047c28182130a6a06d4127825d10150986370859504c222023f6c2b1050d1fa6104851e8fcf0434289451f833e2184100896a85ab0b5428f47e5822622f232dc1a7080a115a271c2c509c514c621a865a873f2334353434b88b60d2a11dc209073d03761a280dc80e708ec039444b8a620efa17dc44b05f51f864ad812a8fb3077446a40cb82ee032a35dc02b0d75180e38c893a84cf0f34301423d847a009601282668faf114440c83030d0d1e96043833912bd1e4607d885682af055c43d4775817a01b4050460b858e1a1a2f1c3070606178a07ec43b087a182a036c0bf00da02f2062c30b0e65024e062809301f9185621e84390c29199633283070f49026e04d887f0f251cfe0c2894e8ceb1dd43c8873f0ffd062633a81888a8f0b142a3474f8cd60c1c349407780ee03cc3a781b68fab026c36b47d38c260c1c30342f781f603dc17b47cd80a6014402a822512e50e2e203838a8f7f00cc3d140bb8176058a3dec65704611ec60c7814310e91eae1ec84e08f3f0a2c3d8479d92fa18da169c43305a51e164c3876c8f07050c01987aa8ed70c744bf476988a220ba3b1c21f0f1d1d6623a8612816302c41174023803e008c07746f988a22062376c33510d51ba60c8808d11151b8e02e86c580a2061a32dc2150cb509be41e89870ed5072e18a826e8133079411180990395199633283050cb902ee41981668037006c05d40078022001c094465f88ea1a4a176c21111bd0b9e2c585b7006619220fac20f03e9071604a81c48313062432f4251866e098417382e504a2261a130c337059620f44c3826105d912ee0b184bb02cd1ae63ce82e68d330784444468582fa08c2314c21b108d16ae0cc86f28aff11cc35245698446018a139c2731005078e1098191122e078c26681b48a6f082448e453383aa154a27fc30912ad0fa617f84ae87cf0f9c1f4806285d7050c17544bb803e04aa255c18b0a950cbe219876885d70a2c16380c309560cba169c2c90ad10b3610982eb05a60b34165811d109d12b6063817c892303cc074447986721e7a222c0cd12d62594493406780ce012a216c3db10190f7e26b880c8743231c25d41518e4a0544269439f91ae0f721cdc26908590d8601587bf002620f41aec25110a10d661ea830086970f2c180c3330dd90ba61e884e085c301e41f942d3837210ac17542bf810a131a15ec44506510656181886681b7132426984a70922127406d40a7863e029a0a2c20d09fd029e3ac842b041a02340f5888507be0ba40a280a7050602ea0a2c759085607ac1068145130a24d41268300828b06543ac40dd86260d9a03ac5ab00e9035e0a2876301ba035c3c4429f844608ba14cc33105a50906233836082a312440a8420b92860fca101c3ab102507261018892838f0ec44094133907a0baa024c98705d100de08080370efe1d2c0e38037009207943bf40498d96040401b84ad0e960b8201bc029050a09fc00c810107420eb41d4839f074a04ac10981c906ba04cc48c807f011a00dc19f87930de601243f8869d067e078c0c881cd0a1214dc4bd820b0afe086c11188630c52018c06182bd0dd20902105c3030cc9012619f804906b21f52024c4790fe900de1ae81c9020200641d4812b0742246404683a5073e0e6c1d683ab050a09fc14187cd006e01240158157059e0d1c14f4049820200641d483a502560d740f182130092056411a404986ba040400c83a902560e94109828300920a9c157802f08c209044bd4049820200643e6828304fe0a141d083ab075a0ea41cd839f074a04ac0e4835d006e084c024802f12f6090422d87a10df101261ae81c905060a641cf810100320ea409581e3074206440e68133075a00a41d5827f04460afc16788cb00c500de0c88213028e1bcc1a5842d006e0564024820b10aa1f6414c884308ff11cc32842bf8a2a14ca01bc213028e00dc01587bd06d100de1a5850912f609044bf86f705321fbc15f87e70f0600dc3f6447986b61f5a1aec01902020ea4095889f097e0e9410981eb04590c0641e8932859f1b5c16787e0853f1fe43fb87e506021fea0e4c10100320ea409581c90146246425f868484830904362429985321fa43c2829f0fe50afe23f8479057e1fc41ae87d28d0b07ac119466f86a2)) (q (ReplayFast.packedGroup 6 0x23ac311413f90a60eac32540d981f2037448780d90ed211d412485a711d618b206cc0f901ba243c09f897509da0364269849d034e10141f48456827f169412485a711d6167a07cc0dd01f218ec2bc851106061b6c31e40f9921e03e4083849909620362083c8ad035a149c2ba40d98692092406c864081f316942b3824900f618fa06ec5e10b3217541248475069217b426884b91046179c36d83e904920b641d040d783f2035c228835f073d035e0fc802d1256035c228839f05ce16dc49585f3021e03740f287a281bb0c2402540d78b1617cc33485110db61362065c4330592113c04e8803130a041c1358402805b035c0fc802d0196233423a84510bda184c409894706f21a5a065c93f06be035c01681f9016e032c06c8249075611fa06cc45107562062065c1f9016e032c484838d09a612741d5845108e61ee447f861c8197159c2ce85a10b32169403d82490fb2101c0aa40b788e60eac352403584920e32016c035005a07e405388cd0123114423a875911921a4c48784aa80cf15b401985d4806b24fc016c0d7005a07e401a802d08a211d43ac88c909e616c201ac7dd119a1d3c4848852805b0d7c0fc802d08e618742de85f90d4a1aac46c84aa805b07e401a80d90dca11ac379802d09b2147c4c8811112ea121404883510576019c1ff40918dca11bc37980fb0462019e0bc8140805b1bcc1a18345016e019c437802d0002002414e871d012208a41e7850a816f1bcc1a283430dca11bc23583ff04620fd40bb8225016e00b406540d9806a07e406e85ab00961b9423586f30c32115c278848701b20aec1ff8179027d0366372846f0de60c8c1a880f501f203ec117823102f203644c5821481b302b40a080d90ab504fe30c845709e2121c09f40cb81960f1206ec313006a1b94379846b08de0d0c1a280dd10de02dc118881107fd03760168001001200ac04880d90a1502de379834506861b94235831310de03741ff802900d60a1c026826b05e602da06ec20510de1ef201ac0d7006a07e41238619060e114422b84ed09360e7a01ac03503f2091c1af80dd0536147c4c8834909a2134c25c849d11e6181c0ca860c81bb186422b84ed09360a6a01ac03501af114439d8507010a064c3df4035848e07e401a830703f20edc123835f0dca037439083170f8207e414d852d121e035c1c6858d0afa15c4264836b0a6914b62b685990222035a24dc4cb0aaa0e3448785f48537185c2c58669093617ca01ac24703f200d430c845709da132c44388cd0aaa1cf430285db11fe168a01ac315076e0d4c1af86e501ba1c8418b87c10de60364296855b0f4e209c3e5881b104a0a6c01a4307860e1f7622884d3093a1f4c4a688c911fe0e7a183c7dd060e19023eec075071a1a3a3ebc80307461ca2210c43105920c3c04e825908421fea312c01d0bd10126164830f009107e60fc84eb86be151a210c427084218920fcc547127e07e427583af06b21b6c398c4730fad1c062d5818689d724fc1ac83af0b8613aa36dc1e5002d1a4643988aa85db0ce41764661867208440f2808701d203bc452895c89d7114427545c388a207743dc44eb88e61ee440c85110b210c26198836506d20c240cc44bd8336260a225c2c9061e113c04e88f8815f02bc398440d842222aa11cc1e5126d07e61ac81f9075e0a020fcc1f9075e166a0fcc451081a0ebc0fc8479102507e6239844b075e08e417f840d0b86062c22884af0752198421e83070d2a1a44162836f03f21c0211cc40d089612f41eb84310b8608e421e845709d6127c36d86ed0a8d1b6e0598219037d112e20684bd07ae085c1b9844b12a512f625e8547875e25c225ec40d0db60ebc2e1888f11e613cc24982ff10ee12f4239833f0ca219c42a386ae8db710341d789710792116c21886ec8b870ebc445440d8b8610341ac88428b87076c206451180f614443ee845680a3014436d440d875e11cc30e88850df20d6423985f90b8611cc35784730b2210f449c849d03160ea4355836f058a10322e1c35911260a0623981dd03b6170a036c283050202fc0368720912711cc30e847312a6091c442888b11261be20aac07b02aa24e2449c591093701ec49c849b097223b2445c3590f8922161d78884911311d40ec44f3887a13cc47945c183b61702442c93f12e122060ed884383ba171a220c07b0ae107662f681d90c250086133802112c50d66440884312560d640c9850686b311443df83af088210841ac88128f7f1efc0ed88888f7f221423a87bf10b219123dfc88b08ea1cec0f58859009a22ec2d881110f7d222e42c839e911321643ac488591de21660f5820d046a1f3e0a287898f221bca381c4730ce20e8423f46418cd6190433446a188e618da1cdc45b073519062a185a4888b030c3c4444187aa1f3a1ccc4730c810e0e323828b0d410c9603f80890025080610080cc842b0c9437941978326081c222415790b20e0a069c21511ea02140f5873b032e08d411780d3003e055a0dcc4410732150a012c025004e06e227bc703051213da09cc1390efe23da1efc36d12460f7a12bc25712a522060f581b48c9f25943f746438c9e190a3d8c4a70f6121a643486a090ff099c00e8962909f13ec1df426984d2213c009487b8d060c0c33647ed8fda0a92428c3cb10a121d643088d312d521ae1e8880184aa) (ReplayFast.packedGroup 6 0x21b405889550f66010429c87cd070a001419d82110e9a105c0fb8093040f042c13441ff800a1c7c39587650ec20d6c03a41f7879621b429c84fb077a25ca058c02700420f2c43685390f9a0cec058805d044a03cc4a040b18042009c1e58849067608443a689550f66103c011802700420cec10887411282229405882f90cca1cd20fac0fb044a05dc458402386be009a010c02108a2204c01182ff095e009a011c02108a2008c40940d18022201a011c38500ce008401184730502143c06c870280471f14010c027070a00842198339002a019c3c081830e1e255443187a48043034401181f5004220da0fac0d10306009c4aa8385042216a40fa80390e0e13e428e4023870a009c10880d10b52060c00a8955004607dc38383e30cae07fc41b41f787a61822011c78108b608442d48183066a0fb401184130df624bc008829109dd03461c28067800a0052013c06703b6034401341c1840e0a7206ec8831025019e0138067087a0346441875880cf009c06883d900ce083422881f708ea204c3ac81830e0e0f6c1d5869306d60f7c4c0836309ae214406e882f09c618b206ec70707c6070406e878e81a3019c1c281f701a211d42c387590b62065c3b8862d0f621322068c1f7004e114423a836310261d641d585b10d260f2c088836b0a861d7c264813d094605e442d898080cf019c068829b128e1d6214dc83701a3009c3b581f700ce114414d882f05ba03442c3429b83ee20da068c18b087a0db449c85110932124c25882d508310246239856e80cf009c228809107b2019c19b829b0b1e034446d87c681a310cc31a885d0186034214dc0670122009c107885080cf024416c80670e0a009c199866d0b1e16bc28840678536009c15a82dd08a220bc03382c5075614fc3a742dd8ae21f4c288860685b302442fb87c5004e114446482b58382083c199874d0e0e105c20983e5022e1c2c3b188048123024414dc1f712e1024604881f79106009a048c3ab0121047610783d90306248208bc91f0cb2037644e8656804f0e14013811712d1009e013811703b61d62013c11708a2204c08b804b004e04341d586190cbe0dac42984c909460e5c1ed8706804f037405380dd0096001c42281170ffa009c22888bb05b220ba08bc117053611fa08bc2b503b6045c05380dc822f11cc15a843d01ba0834228804b021a07dc08b811d0aa214542c888190e0607ac0a283230ffe09241818935072a0e34343800f04d6134416282f7097206e4066847c85b300cc0f584fc83ef07dc06e42b58536166a14ec4c7032621d214dc0dd0aa207de0cb8858820f11d41cc40dd81ba041c23f40dd820e07dc06e40db81b61c9206ec29b01ba041c025810d0c02062c289864c8537012c14d83e10e0e001214dc10703ee0374083804b021a18040c5854b0c95041e440804b08a203740838813021a11d43ac818b0457152c0a041078096041c00280d904560a0623984510c3a251c3e3422b800a0364107833103060f4c3a984230fee08aa083c04b021a1144002829b020e181c0c589470a9619b44b0866a81bb0374025810d08a20dac42984c9094600143dc818307a60ffc21685c684cf0cfc379423b8c4a05a20dcc24905b9012e00a81dd009606e4495883683ef07742e041b9802a012c0dc88890aa2114402588128373005402581b9125607660ee883680bb0f1c02e884e80cf114423a88bb105e0764288404b802a07dc49585c3002a24fc0ee81f7125607e42f981f7125600540ea86db0aa60c8c3798199009616644c8890900ce1e9a10ac6f70dfe0a1a0fbc01503aa07dc140820d05e21f3c3ff41f7837214cc00a41b9802a0754440845105e21efa0cac1dd0a35034e47d80d282cb0dac0dc415583ae1f920a6c37d0979035e165835c803b00741b04021804207fa00ac01502a900b60898451042a063428983628043114423a881306c6251c0108612802b053423c8015029a05940ca802d01ae07da00ac165002a065401680e5047505360ca802d002a05940a6826708a2044c07286a1031a144c3e34267866210cc387823b88a211cc3e389470a4e18720a6c165002a0654016811304ce08ec0a68107031a144c336423b84ce08ec08984510537041c40c42678af218ec326807b06da1f6211dc113020e19b44a380210c0d041e0d18249071a134c24e88bd020e11040d641ff92d207fc10a4015802a055622881551025085623a862c83ff114408985a7049220ba00ac165032a00b406c801501ca07de350847f08a2044c2d38249103105360d185750c4e044c124863e802b00b40a6801482cb07e42bf815581ca00b20a6c14d0c36105c209815481f30f7432c82908043079410d81f6802b0594133802110fe258c00a80f8832b07fc2288813005a15440ca41ff832a00b410781eb028a1ffc191816f0ff203ec1b34155879a1f440b289630cb21aec0aa4195832a00b206cc43301b1065622880e50f710146029805082ab08ec0ff8537056a12b207cc323017e25b4114823a81b3116c1e687f081af0cd40a683d30e160d943e884f90e0d00b607c80d7005a243c06c847502aa134c24e88ad12cd055623a84511026243c429814187561a4a07cc02d1256114446480d983f200b449580d7127e036206ec5f508e60eac2fc40d981ba243c07c80d908fe04fc269849d115a)))) (q (q (q (ReplayFast.packedGroup 6 0x39c053807f0192220c11a8145064605bc1b485d30446086c03b846b0b561bcc03184f905661fbc1da855101060b9c351864909b21e7a041c5890c5e0e0c43480c3102d008e0ac813f0f6d006e0ea80230036059c1918367056e049410782350302220c1af8215045e149c10c8553127e0aa40b4810d0b861ee42c9863901062062092c01b05520004092416987ae05a200dc02303aa154c0e3801a816b1b2c05a4167841e08bc11a822302f905661eb837702320e4a09fc42704ca20f200dc01b03aa154c0114125827e1a9a06dc80304d6261a067c44f01b5014e198831d04de20f412982e48047038403a805301c207541af8883009600141d7835f1106008a029c0e106be033c1d480cf03aa014c22781250db5014e06783af01c207540ac80238646008c0298167030e08844c7822e82cf0c8c348405380a61c044a7415981c20ac40674075862612bc03a40cf81c2001400081d5055217c42da810f06be220c19186290b12008c323862f00661bcc067844480471b7c01140e181c20ebc064413f83ba17ca097c37307d50496210830f0249038607388128193039c000839e80db162c2f9807b0cd1006e000868f08ee1a92000c01b000203842b0401b80360e1403680c9125603ae17d88a68193006c03680e1034600041c281d5037a077c2528041041a1ffc0a2816f06a61c041fb846281330ff41da406d8036075403580eb075603ac0ea85530036142400080e112560e1448a80eb03aa08341f987f30e7e04a408287f50132029c03c84350b7e20bc344812f00da0cf4329874d070e0d8a036c3d1109e0d8c3b889010992091c43b8713054d01ae48a806b12ed013606581668037038400d80010ac1008e02680be8037006c1af80e10002008c2b5801b070a075429388830b96032449f85530de614140028597019e01b408880c3101d032607080230f7102c6205838c8047006c29380e100020754011820f0aa624fc117863910320864089808306be164a041c07b0356124c25380c31181008e00d80e1000207541af802300eb24fc36d40238046149c37286f308d611bc11a822f033205fc11184f900c60acc1e080b08047044c29386390b7e164c49f881900f606ac24c84b10692220c041401b81c2232407580e100020e140ea801b081a03242a98527030a21bc0028075022605e434e85bf070a18e40a88363078e13ec1e082b3051a1bf41ab802280eb154c03a401b81d6038400081d50aa6006c34e40938dbe1fb200dc1131176006c416807b0a4e0eac049401b82260e14002801b063e1a241a38023105503ce42088e481d7038440940e7864e079a070c4490a01024e31c80930d59036e0ce890a819711b411a40b18b7e1ac42c985fb016218e2064c211053d031e1e58867051e0912060c7eb037102c608a80da81270dac0e840898bd61f0c2ef40838ca60924339407d866e0a92011c355105100061c2802300fa000400581291256065203ec023070a075403e83f31256083448a80a700f201fc08680070fc224f4082852712b202640418145046a220c191822102f20da4380846b0b56215422a809301121692049c879096e12c41c68249027d022631381510cd9020e03e8023070a24ac49e895907e6029c293850908aa043403c845108ea204c41785870c5a030c1628879096e12cc258887710a60cb41d5834080fb01f41c2802303b20014441804a80fb0d7c0ec40758a4e240c330406b813a1b5c16781310ef501761ec8159009501560158166807700dc49b40238046075401d809d062601544958959006e02f202ac02300760c4c1078451070a075411a84af03061b6c13983b48077008c228838503aa00ec2a88515008315441da844d028a088c1918883042608d44a8807f011a02244948191086a078c1bd836902fa09b423086f3047a0aec0208037074d00ee0118451070a07541078235030608bc1da8223089a220c1af832300961e04068848b127e0da40be806d08c2119c14c89130081006e04e830f100600ec3eb82750336100c0248987003500ee06584610ab9008e29989708043009c01080d3070a009c0108211010a07ac0dd80550a761bc2010c881004e008401186670046009c23c8023004e10cc010833b0422039c01d80230042009c108897107a20ba442480b3010e0bb4150872c808720f41cd403b8046009c3da80210676084404382ed00aa03a4248803b00d6010c22980c90eee0172035c0270422008419d8023010e03a402a804308a6236c064821d0eee211a021c0270422008419d8023010e1244228822510ae15ec19d8211010e0bb407482a311ca1cb2020c3b504e20a1a016c0d101c1008e0138021005a114401188130306010a016c023004e01040608451005a232202ec3e711610156041890c8083114401188130042009c02083cb10da14e4108805d043e01d402a803b030a01ac22180ad0e8101d610f85390796195c27d83bc80bb0cec108874d082e25540fe8185018e07da020c02700420f2c436804103ea25543d985390f9a0e14002833b04221d3420b81f701ea03a4075807d040d01060138021070a008c002833b04221d3402087490e2a1c9c03a835b0e890106020802700420f2c43685390f9a017411280f304220cec03086dd00461d342078849070a1c2417c866503fd010601080270796) (ReplayFast.packedGroup 6 0x314006825b123217641cd4077889e01dc22d852101020dfc1b98381079a116c10782c9086600b42ec898680ef083c374400d862a0032039c3d110250036168809f029601cc110800d026e07940674073833a1c5a037c19f0e7101961ba8678807300e4032833d06160a1a027c10304022192012c1f1004900a6473804e804b0ecc039806f004a01cc4bc810d07620834194841f036e0af40f381f30162038c03d841b083a111c014868f0cf6184c1b588530992128c05384cd02e2241416186970f5a01dc322402988ee02c2012c07303da079c0398979041a0ca420f81b7005202e405f82bd088e0ec400388e304ee2134371834f090605e408681390162038c20d877503f61f8c14380251162241c3ab8477077618b2014c8e3041a00a43018594817f029c03940b980de01ca03bc24b018d01ce03b880901c601dc1d885f306d6111c2f3807b127e220c2f080730ba902c603b80bf01720ca420f80b103de0702058c0b100ee2022058c0e306d602c403b807b127e041c2ee80730ba102e603b81e7017225e4404836709861e6c3c887ba817301dc05c80bf817e04cc1d885ee826701bc1d8868a817f0ec424740b980ee02e405385f88173038c1b58329016201ec21b81e70172038c1b580b100ee01ec05f85dd03b20b0c08387ad0ba102fe071810d065202c421b81e700de183c40a862d0586063c3ae40b98c3a18dc338818f08b102c6223868680df0834194841f036e079c1b3822f046a130c07d885700de218203bc2bd03ce074403b81e70766187203bc0bf00ee111c0f3828308ee184c0de836680ef0ca420e81e700ee0ec430b81130d8a12bc3a885710c0e02c412488830c0101de071807b0652106c15e81e70762075c0c581f5029e05d405c846d041e01dc49283bf0b65038e07182bd0d2611dc1d986aa81c724fc1d880e300f60af422386810cd61a7c16181070c96044c0ff40e3857a038c33580a70265038e15e84470d0204cc15e807b07660ec44bc810d01c605420ffc24911fa06e20a8c2c30d3e1a4c0a884d1097206e4441864a82a30e3439282490d520d2c3254133857a17d2083c3330985038e23b86aa817305cc3c3822c80f702e403d80bf857a079c0e840b987660ca420f80790e362024194841f00f21c6c22382bd03ce12bc2b680bf0172225426183330f361bdc0b9867480f70ecc194841f00f21c6c0f385c7083a1874071857100f6181c18d86c481c701e41088329083e111c0f38871046a02e40b7889501ee1592060c0c1127e021a060c0e309b2021c08380c106060bfc01080010a4e12bc43d88830096043439284d3093a1b0a083c87b010e041c010852705fe12bc441804b021a1b440bc80c10606189c39881510306147a083c0e309b1030607184d9010e041c44182ff095e012c086802107e601e4341865d0c7a0b1406041078d06038c26c808705fe00840008527095e18ac4c8818d110607fa079c6d1028a05bc38040e3875e1cc2043c665010e008407188cc808b0cdc06b813304be0f54045804481c726241828473075e1a6a043c47308ea03cc17f80870d360c34211825501ae0cdc27383d105d221ac14b83ab0fda038c3ed408788a20d8c23a81fd03b200040798079010e012c08681ad093212c439284730a8a0ebc2a040f38a4e0bfc3be80f308ea18b410d810703fa13d4025410783fa11d40ec818d08e6114433b85830d2a16b403882eb020d086e23a84730d36081e0f2855283ff1f9c02540f385fe1c3419c81e5042203ca0fec0a70cc9024e1d58092825f008430840bb86e6246c097881d017503b639285f6811f03b4047415586d60554089822683ef04e40a741f583ae020a011c2590045041e083864283c710cc3f8400983d600220efc5030e3107664048837076617aa079c0f301d107460eb814f0f0e05cc119413d846208bc0bc81d50279071e2938020838b000444041bd86461de20ddc3f907fd06ce21d8494824b030c092419f88620dc20ccc9090b6e043c2f9419581ce1c9a01fc6e7007e1caa0c3c46904610616000861e82ff130427b417b84ae07e2022c2af008a17f403e40a1814202e20b8c82f076620520b4c333066a012a004c00f0012003440583250e35059e15d83f4829f053c0b3827f1061059e0b380be8113097404441678fbe028c3b7402d891600b20a7c27d106104fe05981c5113e122400086c8824b230c249887709ed02ee0b880ba811f0ce404782cc823f07842a941178f42147207fc2ab07cd02c603d80b081cb044c07240e781ca03fc089859681cb03fc2da40e186e6098c40681a1022d032608f8358810705ec26e88f2803f0f1c102818301ca133c25d878101a2007c082819f09de196408b829080ff090c3b34077920a25240a7407385861eb2031c8d3119d00ee16f8073050d006e15d84da800300040c881d50a0e0384191801b0076256200dc0e10036016c02b866e8003018c1d7800080c7006c03182a90b861582031c8130762000600d80010a2e0774073854c8083015c225401b8082006c0ea806a8083018c1d580630752006c0ea8063075a00041cf83ad041a010406440638036142403183af0036039c03f80830366018c0ea8077102603260a2823504421c02041c92b003501fe00d81d503221c6a03bc213023e1bba031c01b0002075448a820d07e6)) (q (ReplayFast.packedGroup 6 0x174217843500c617ec359861f010616fa031c43100b501761d5800a80ab0c543e4400b885e10c41da8431086a060c0028055001610bc02e80e70e45017623386e5004210c4217839e80ab25bc005c00b062a0152005c16d081e10543a58069001604ec04e888d039600e202ac16d047204ea014c02904120152017c02f0db10126443804788ea01da01bc755091601742ec4027804a139200cc3af0f89005e22880171026005c0f2851508e6000449f80190a561cc422b401980d601d200bc207002e009c1898027002e0ebc0f2897f126e12bc02580370032256439481030259005e23a8451002e16c4026802d875e0e7a00bc02708ea00b40c1854903ca01ac2068016804f149c01384750002011c33d843b08ae021c332845b078e029c19783af03b2161c347818d009216c410787ab0756012c34982c7021a1d72023c2070002011c22b83ab087d011e06083c705fe0ebc000897f00ce005448a86d107f6193a013c47508e600043168637004e1734023845708720eac319404783c214bc0358062804f11d431684730c6e0ebc3188027008e018e3158303127e189a023c1a308ea01d431640278226011a012c027004a018c0ed80510bf5021602883b480c7018c04a808503aa01441da81b501e6204a031c20d000602440c988fb00c502460ea8091012e000442b86d0812f0c5407b82f704fe02f204ac0970122000404a87890da102561d68094812f0eb40c98091043e000c0428097012a23441b440978646204a04ac085102502460a280510121006e18a817d003622da048c085004a1ee2042c3b3075e009c0ed808503061a9c1d586ad02ca16fa042c6e1004e00940ed83b30bf5009e01383af000201440c2806f8042185a02dc0210afd009e02d806f01a6009c000857080b701440c2806f0002009c048820d03aa02143ad82bf067602d407480f1115d009e028881300de08340008051030a035401381d5110608bc11a804b02de185c191800303be032442580f311c61b8c13583a9128a016a037c0250002071402885c4804b077402881d70309002619080248007000c0044065843204f2030c3c7069601ea02dc3b507220a1a02cc0010bfe075c2e5405581c202ea028c32700490136026804f80020082026c04d0042015434c845100a2013c46440558092161a028c45108ea0504409404f88a204542a58475031606344b3812e809b0084293804d0cca013c010800108a211d4464862d0cf604540d9404f804201242848586809b051c1c28021009a24ac48a83a4809b0084293800108a220dc08a8475102618b40c6822a809311d4088854901aa009c00081c70c5a012434984390a86134c258849d09e222b422b81d903c201ac0fe404988a2080a023c00108ae196c2008226808300844664039844215a2014c02f00b2016c36040138186172a008c30b0aee00b410782c910fa004c27f8795018a24cc23580110052010402a8039009205643f4846b041e011c41d80511065011e107816b00a2011a01cc46b041e09ac03280d102d600e410a40418616004c27f80250306204a014c2fd0f420a1c05187928023004c2bb801100820ebc1648933041e1e5423581830975004600880288083004c10782c9130a1e54499804d08d621f42bb804900820ea405d404180260b2449980d1008101360058663013d010600980b080530f341c0807a8027029c009824d04b20b244c2887d0aee0f3410785e9079a04ac082807a80270c2c009802500520cc40204029841e00b40098029009a14a41a283430d090136009830b004a01063858812805300a4117401390fa0c2c2bb802d04f20bdc0098095061609e4009804d011a21f42bb804b04b200b410780410016016402d85a911d20fc42148025026a207c35685250a9a055428c404181020b8c185824d04b20b244c2887d008215dc016820f130e068416985e9009e1c4408480990195013e2ac817302150136164898510fa15dc107806f0ed9004e185827905ee093412c82c9130a21f42bb802d041e0a0c026804f02921db41a680b300b601843698012809f0134185827905ee0964164898510fa00b40278061127e0d32027c08d0fd204aa026c30b04f20bdc126887d0aee00b410782c90f260bd420f804f014a093c45088570dfe0132027c097049a0964164898510fa15dc016820f0eda013c45088570dfe029c41d404f91d2004e02780128167217c37f80a7045220ea04ac8a110ae1bfc0b04041861615dc016820f0592117c230878d0f2a1ae4126887d0f0a17a422d88dd016611743fb810110ae025413d82f6805b11ec40182b7061e027405c8057005a003422782c908661b5c135815708c2010439740b9900609e4058c577061e21f410782c90e660b94045806f88d617a202bc06f005a02c429083770592113c39b825906161edc05288f900ae036a037c02d016214841bb82c900dd02c6230879880830da43b9402d805a02c427f819b0e6e010406d402d90fa02c40ce8191084a113c10782c908660c3c2eb80c505ca00b4235823a8163064403a825b0336067402082370025027e235812b0bb10036006819b033a027c058802f002608fc40140b1801a0f3421483c2813f022c4018279100609f4399407b877e26341e14077834e0762006c07708b614841b98381079a113c10782c90866) (ReplayFast.packedGroup 6 0x11cc23f87c70b220a2c019802f0efe053c3d48293052a017c0078897019a08340d7878b10c21e72017c3a900070004018858b006a00042db86a3000600bc018802508a200e402588450c920014003803305160a543d781b102920e7a01cc009000500be0608003006a00c4004804b000e000400484750096211414a86a30b6e1a3c32483190a79000e0178001006200d4001858b0b6e1a8c0158743066605a43248845000e0a2c14a81970f0618c2017c0010062009401a80390b1600ac00285f302d200bc2884039800219a2001c0310006030400b84ed096a0094000858b0cd219fc28882db05c217ca001c031004a030400080fd08ae13b425a858b0cd219fc28882db0be601e446681eb0006051419180a0806b00c401280010b1600ac01c8669006a030433f8511087617cc22b84ed096a0b6c03c8323122e07ac00180a1028900d6015803b041e00042a7803500e900ee018802b0002185c01c86690d46220c324828b007617cc2a8857e80770b14000858b004a24e413384d4807324fc015403581d624a2018c35f00571144000839e802b0ebc10681eb01e600542ca402182460d6200ac193075e08340018935028a1b441f7826b013605bc4718945006100060278035014e008400b84ed099600ac00a804b021a0e242048887006a000401c80d9008d00e6010801709da132c01580150096043401c40158042005c27684cb006a00ec0158001042e0ce401e803f00820e34123808f01da155c03c801502be03ba020c10d002900fe000803b0846056c01a40158056005201ec2cb084e03e201dc021006a029c0158035002a005c27684cb021a0e3412387b7071210240244039910e00e201ac021007a00ec00b84ed099600ac228803f006a0434025835f102500fe01d802b08fd00f637c803b8056005400b84ed110e043401d803d038e1b0a01ec0010306082a01dc10d0002083c00b84ed096a132c01d83f3075601e416d805510a61a0201dc02b002e13b44888249110e132c0e383ab10a6188445685ce805700fc0208001007600f4015802107b2060c1ff892d09f5010601f8021002e13c40008451110604741b1403b807600fe22880dc807700041ec820f0a190006010801709da221c00083850082071c2cf803b033222b42cc403b807600fc02085bb078e008400b84ed09960e144958915021a193c1f088530b71010601f803b0042005c27684cb070a0134020892b122a0434003812910a6041403083ab0d510106010803f0002005c27689750076132c1c281990bee214c1bc85f4807f008400b84ed09960e14392810d1256066201dc88f0042000400b84ed12ea013425a84cb08e617e449583f3021a01e43b886af0696194405380410ce100e632a80ec80630c44143402f8e861362005c00b0dd9007600584e88027002c2384009801224fc039893f003a004c2a38021073d004e0178071011a240c03c893f0aee00e40ec856b0b9617940098411098a120406f803110d6204a01cc03b04aa01c401c807d051200bc0468337063e0b94160807901ca00fc19584c1092e06b40d58058807f24fc2bb8688807724fc477403984aa0cdc18f82e50846083c270402f8ed601cc0058522803b00741e5880100e2022c18f80d7066e0954172808111c215dc3f7802f0dbe016c01d402f801600741e580710102022c12a8337054a0a34400831f05ca109c017841d0856010c2bb803d007e1fb405680a30072073201fc00b084605740a6401d863e09544708045007e0174002807100c6053406b8081130e0074346406380ba018c18f825511c201140f483b480c70954470831f066e15dc43583d10125017618f825511c2011419b80710aee0f6402e87ed015a154c042405d8016095418f833707b20ab412882e50856109c211841d026201fc152404584c2011202ac1e103061e5c0354053824204641eb81e30f1a014a020c249071606e201fc08d00e1006e22e83af0a62065a005c01b001602a413f86f48017002c2c2401b8036002c23283ff00aa017407d8041082e05dc01f856480bb002c0c340418082015407a801b001611940dd404180aa01042c085628083015407a801b08260eac23283c300ba059c031800b08d2119435e81630081018e20b8431086a1e040e4405d8036002c23283fe80ab015435b86d5001602ac2c2405b85720e7202ac2ff00aa1adc02e805b0d69017616b86cd04f21b3a02dc00b014a161202ac433048205c200dc01b0d7d010621884350331006e218842f076a0e8c367400b8016006c01fc00103ca1b1a00dc05b0016119c21880850dca060c020801a8017016c0058467086210d414286e5010a060c002805500ba009401f405d886210d402d80850306001405481990dd500fe2188433007e1d1c010818880ab00040f2874700aa1c9a02dc4670dca10bc1014055886210bc21984350112070c08981890cf9006e218842f086a001407386bc8017009400d809d00aa006c005840f082e073c11481d280ab006c00583a3082a015201fc431085e10d4002819480370174218805b00c61284218842f086a17ec3538113007e1c9c25f800b0826103c20a87d5003500fe21784310d4e10d42fd811300c606040058413082e119420a8229007e12fc0fd894b0c72172435887d501fd00fe17784150dae0c54052803e80c7))) (q (q (ReplayFast.packedGroup 4 0x160038009000a012c441802b0013001c00183c906e605ec44b8015001201ea00ac3af002a22440878473000e009400b8497000611cc22888190f3a05fa00bc8ad0ae606b200ac3af0a4e0814448810f08e6009430e8839031612640d281bf090e0192003c003002e003c00a800707920dcc10681e107d6088411740178026001e00a811f00060f1c00b804b002a116c1d7800700f6109c20d89150039005e001845b07960c0400b800108a200b200bc0030796116c1808970802b005c1ac811b004203240018663002a151c00bc00f004a005c10981eb03ed005e00088cd0002000c42c857f078e006a009c0010afd003e00083a9016d000e007845110260ebc001400f9106000c0fc810d075e003c064801300a61f1400183af08a211cc3e388190c3a0b1426f83a906de22d2009c003001e03240fc810d075e005c276812700260ea423f802f0bf217dc1dc85f4805f005c27684a9110e009445684730d5e182c31b8835107d004e00181f9001e04340018057002e13b444380c9075e0094228835f08e61ee440c85e30b21003e0078335000607e41088117005e0e3c09f8012805f084419a80af095d003e00181f9021a0ebc228800f002e13b4239847f111e1f1c24685910066054c0a185270c6d003e00181f9108a0ebc0128451111e) (ReplayFast.packedGroup 2 0x240018005079a116c0128001119a162c0f1866909b21442003c00d000a000401280110012001c001820f006e004c00f81a900de124c24f800f0c2a208401340118002001c002801100d900360018005001a001c36d4009800e00042f98007003100160008007001200142f94009800e11cc00283af0bf1)) (q (ReplayFast.packedGroup 1 0x14001845b00021a941e3800b1199001e2758005800e0ebc00180070cc6002400283cd001e00942288971004600a423988190c6e04942c84007800e) (ReplayFast.packedGroup 0 0x1442af8473000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16157 : (runProg 6 (evenMask 217) (s16157,get4 s16157 0) p16157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  intro h3 h63 h64 h76 h80 h84 h85 h96 h100 h104 h109 h116 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u5 := (R u7 (R u3 Z307 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u39 := (R u7 (R u3 Z313 3) 7)
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u20 := (R (R (R (R u3 Z4185 3) u63 63) u84 84) u127 127)
  have u45 := (R (R (R (R u3 Z4645 3) u63 63) u109 109) u127 127)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have good : Claims4 f s16157 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7295 u80 80) u85 85),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1498 u85 85),(R u57 Z2939 57),(R (R Z5463 u63 63) u127 127)⟩,⟨(R u76 Z470 76),(R u116 (R u100 Z1858 100) 116),Z3458,(R (R Z5810 u63 63) u127 127)⟩,⟨(R u65 Z840 65),Z2243,Z4080,Z6240⟩,⟨(R u96 Z1222 96),(R u121 Z2551 121),Z5036,(R Z6909 u11 11)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7492 u19 19),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1584 96),(R u121 Z2958 121),Z5537⟩,⟨(R Z545 u67 67),Z1957,Z3574,Z5858⟩,⟨Z909,(R u76 Z2284 76),Z4344,(R Z6338 u80 80)⟩,⟨(R u121 Z1280 121),(R u116 Z2648 116),(R (R Z5267 u63 63) u127 127),(R Z6942 u80 80)⟩⟩,⟨⟨Z291,(R u65 Z1703 65),(R u57 Z3033 57),Z5735⟩,⟨Z599,Z2083,Z3737,(R (R Z5980 u4 4) u19 19)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u52 52),(R u45 Z2402 45),(R u3 Z4649 3),(R Z6484 u85 85)⟩,⟨(R Z1364 u11 11),(R Z2769 u85 85),Z5316,(R (R Z7069 u19 19) u80 80)⟩⟩,⟨⟨(R u71 Z332 71),Z1756,(R u126 Z3198 126),Z5771⟩,⟨Z685,Z2171,Z3833,Z6106⟩,⟨(R Z1123 u85 85),(R (R Z2501 u104 104) u128 128),(R (R Z4732 u63 63) u127 127),(R Z6674 u104 104)⟩,⟨(R u96 Z1421 96),Z2852,(R (R Z5381 u63 63) u127 127),(R (R Z7218 u11 11) u19 19)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7308 u85 85),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u126 Z1535 126),(R u57 Z2946 57),Z5474⟩,⟨(R u76 Z480 76),Z1871,Z3519,(R (R Z5816 u63 63) u127 127)⟩,⟨(R u65 Z853 65),Z2269,Z4112,Z6256⟩,⟨Z1235,(R (R (R Z2582 u52 52) u54 54) u58 58),Z5045,Z6918⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z7558 u104 104),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u96 Z1637 96),(R u121 Z2962 121),Z5552⟩,⟨(R u76 Z580 76),(R Z1973 u104 104),Z3593,(R (R Z5865 u63 63) u127 127)⟩,⟨(R Z913 u84 84),(R u45 Z2310 45),Z4396,(R Z6382 u104 104)⟩,⟨(R (R Z1311 u30 30) u58 58),(R u116 (R u100 Z2695 100) 116),(R (R Z5284 u63 63) u127 127),(R Z6965 u19 19)⟩⟩,⟨⟨Z296,Z1729,(R u121 Z3048 121),(R (R Z5742 u63 63) u127 127)⟩,⟨Z631,(R u121 Z2112 121),Z3775,(R Z5992 u4 4)⟩,⟨Z1077,(R Z2449 u109 109),(R (R Z4672 u63 63) u127 127),Z6558⟩,⟨Z1384,(R u126 Z2803 126),Z5337,(R Z7078 u80 80)⟩⟩,⟨⟨(R u71 Z366 71),(R u100 Z1792 100),(R u126 Z3206 126),(R (R Z5778 u63 63) u127 127)⟩,⟨(R Z701 u80 80),Z2186,Z3841,(R Z6172 u11 11)⟩,⟨(R Z1127 u85 85),(R (R (R Z2506 u80 80) u104 104) u128 128),Z4946,Z6708⟩,⟨(R u76 Z1430 76),Z2864,Z5397,(R Z7266 u11 11)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z7320 u19 19) u85 85),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u126 (R u96 Z1542 96) 126),(R u121 Z2950 121),Z5492⟩,⟨Z491,(R Z1919 u109 109),Z3534,Z5844⟩,⟨(R u20 Z877 20),(R u100 Z2273 100),Z4256,Z6292⟩,⟨(R u121 Z1265 121),(R u116 Z2602 116),(R (R Z5055 u63 63) u127 127),Z6922⟩⟩,⟨⟨⟨Z247,(R (R Z7590 u19 19) u35 35),Z247,Z247⟩,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R u126 (R u121 Z2996 121) 126),(R (R Z5576 u63 63) u127 127)⟩,⟨(R u76 Z588 76),(R u71 Z2016 71),Z3696,(R (R Z5871 u63 63) u127 127)⟩,⟨Z958,(R u126 Z2386 126),Z4540,(R (R Z6424 u19 19) u35 35)⟩,⟨Z1328,(R u116 (R u100 Z2706 100) 116),(R (R Z5297 u63 63) u127 127),Z7023⟩⟩,⟨⟨(R u71 Z320 71),Z1743,Z3071,(R (R Z5751 u63 63) u127 127)⟩,⟨(R Z650 u109 109),(R u121 Z2125 121),Z3782,(R Z6008 u4 4)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z2453 u109 109) u127 127),Z4704,Z6588⟩,⟨Z1392,(R u126 Z2812 126),Z5370,(R Z7185 u11 11)⟩⟩,⟨⟨(R u65 Z421 65),(R u100 Z1797 100),(R (R u126 Z3210 126) u128 128),(R (R Z5787 u63 63) u127 127)⟩,⟨(R u71 Z742 71),Z2220,Z3862,(R (R Z6188 u11 11) u85 85)⟩,⟨(R u71 Z1165 71),(R u121 Z2535 121),(R (R Z4965 u63 63) u127 127),(R Z6842 u4 4)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z2875 u127 127),Z5406,(R (R Z7274 u11 11) u35 35)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7358,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1553,(R u121 Z2954 121),(R (R Z5502 u63 63) u127 127)⟩,⟨(R u76 Z525 76),Z1925,Z3568,Z5850⟩,⟨Z897,(R u100 Z2279 100),Z4308,(R (R Z6324 u35 35) u80 80)⟩,⟨(R u121 Z1274 121),(R (R (R Z2637 u19 19) u35 35) u52 52),(R (R Z5207 u63 63) u127 127),(R (R Z6933 u19 19) u80 80)⟩⟩,⟨⟨⟨Z287,Z7737,Z287,Z287⟩,(R u65 Z1692 65),(R u57 Z3020 57),(R (R Z5586 u63 63) u127 127)⟩,⟨(R (R u76 Z595 76) u80 80),(R u71 Z2022 71),Z3713,(R Z5968 u4 4)⟩,⟨(R (R Z967 u67 67) u84 84),(R u126 Z2393 126),Z4564,(R Z6448 u19 19)⟩,⟨Z1339,(R (R Z2740 u54 54) u61 61),(R (R Z5306 u63 63) u127 127),Z7058⟩⟩,⟨⟨(R u71 Z325 71),(R u100 Z1752 100),(R Z3120 u128 128),Z5758⟩,⟨Z654,(R (R Z2157 u46 46) u58 58),Z3801,Z6032⟩,⟨Z1115,Z2461,(R (R Z4720 u63 63) u127 127),(R Z6644 u35 35)⟩,⟨Z1398,(R u126 Z2818 126),Z5375,(R (R Z7199 u11 11) u80 80)⟩⟩,⟨⟨Z440,(R u116 (R u100 Z1847 100) 116),(R u64 (R (R Z3289 u32 32) u63 63) 64),Z5800⟩,⟨(R u71 Z749 71),Z2238,Z3881,(R Z6224 u11 11)⟩,⟨Z1182,(R u121 Z2544 121),(R (R Z5011 u63 63) u127 127),Z6891⟩,⟨Z1485,Z2888,(R (R Z5416 u63 63) u127 127),(R Z7287 u11 11)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7297 u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1499 u85 85),(R u57 Z2940 57),Z5466⟩,⟨(R u76 Z477 76),(R u116 (R u100 Z1860 100) 116),Z3470,(R (R Z5813 u63 63) u127 127)⟩,⟨(R u65 Z845 65),Z2245,Z4084,(R Z6244 u19 19)⟩,⟨(R u96 Z1223 96),Z2556,Z5039,(R (R Z6910 u11 11) u35 35)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7513,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 Z1585 96),(R u121 Z2959 121),(R (R Z5541 u63 63) u127 127)⟩,⟨(R u76 Z574 76),Z1969,Z3575,(R (R Z5859 u63 63) u127 127)⟩,⟨Z910,(R u100 (R u76 Z2286 76) 100),Z4360,(R Z6350 u19 19)⟩,⟨Z1288,(R u116 Z2649 116),Z5272,Z6949⟩⟩,⟨⟨Z293,(R u65 Z1704 65),(R u57 Z3034 57),Z5736⟩,⟨(R u45 Z609 45),(R u57 Z2086 57),Z3739,(R (R Z5984 u4 4) u85 85)⟩,⟨Z1032,Z2432,Z4660,Z6536⟩,⟨(R (R Z1365 u11 11) u19 19),(R Z2770 u85 85),Z5324,(R (R Z7070 u80 80) u85 85)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z1757,(R u126 Z3199 126),Z5772⟩,⟨Z695,Z2180,Z3835,Z6108⟩,⟨(R Z1124 u85 85),(R (R Z2503 u80 80) u128 128),Z4921,(R Z6678 u104 104)⟩,⟨(R u76 Z1423 76),Z2854,Z5383,(R (R Z7224 u11 11) u19 19)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7309,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u126 Z1536 126),(R u57 Z2947 57),Z5475⟩,⟨(R u76 Z481 76),(R u45 Z1879 45),Z3527,Z5840⟩,⟨(R Z859 u85 85),(R u100 Z2270 100),(R (R Z4120 u63 63) u127 127),Z6272⟩,⟨(R u57 Z1239 57),(R (R Z2585 u54 54) u58 58),(R (R Z5046 u63 63) u127 127),(R Z6919 u19 19)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z7561,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u96 Z1643 96),(R u121 Z2963 121),(R (R Z5558 u63 63) u127 127)⟩,⟨(R u76 Z582 76),(R Z1974 u104 104),Z3595,(R (R Z5867 u63 63) u127 127)⟩,⟨(R Z914 u84 84),(R (R (R u45 Z2316 45) u46 46) u61 61),Z4412,Z6386⟩,⟨(R (R Z1313 u30 30) u58 58),(R u116 (R u100 Z2698 100) 116),Z5292,(R Z6976 u85 85)⟩⟩,⟨⟨Z297,(R u100 Z1739 100),(R u121 Z3058 121),(R (R Z5746 u63 63) u127 127)⟩,⟨Z646,(R u121 Z2117 121),Z3776,(R Z5996 u4 4)⟩,⟨Z1079,(R (R Z2450 u109 109) u127 127),Z4680,Z6572⟩,⟨Z1388,(R u126 Z2806 126),Z5338,Z7091⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R u100 Z1793 100),(R u126 Z3207 126),(R (R Z5782 u63 63) u127 127)⟩,⟨(R Z702 u80 80),Z2187,Z3858,(R Z6178 u11 11)⟩,⟨Z1128,(R u57 Z2509 57),Z4950,(R Z6732 u4 4)⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z2872 u127 127),Z5401,(R (R Z7267 u11 11) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z7332 u85 85),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,(R u126 Z1544 126),(R u121 Z2951 121),(R (R Z5493 u63 63) u127 127)⟩,⟨(R u76 Z520 76),(R Z1921 u109 109),Z3563,(R (R Z5846 u63 63) u127 127)⟩,⟨(R u20 Z879 20),(R u76 Z2275 76),Z4272,(R Z6294 u80 80)⟩,⟨(R u121 Z1268 121),Z2611,(R (R Z5056 u63 63) u127 127),Z6923⟩⟩,⟨⟨⟨Z267,(R Z7591 u19 19),Z267,Z267⟩,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R u126 (R u121 Z2997 121) 126),(R (R Z5580 u63 63) u127 127)⟩,⟨(R u76 Z592 76),(R u71 Z2018 71),Z3707,(R (R Z5872 u63 63) u127 127)⟩,⟨Z961,(R u126 Z2388 126),Z4548,(R Z6428 u19 19)⟩,⟨Z1331,(R u116 (R u100 Z2709 100) 116),Z5299,Z7054⟩⟩,⟨⟨(R u71 Z321 71),Z1746,(R u64 Z3077 64),(R (R Z5752 u63 63) u127 127)⟩,⟨(R Z651 u109 109),(R Z2131 u109 109),Z3783,(R (R Z6010 u4 4) u104 104)⟩,⟨(R (R Z1101 u30 30) u54 54),Z2454,(R (R Z4708 u63 63) u127 127),Z6592⟩,⟨Z1393,(R u126 Z2813 126),Z5371,(R (R (R Z7195 u11 11) u35 35) u80 80)⟩⟩,⟨⟨(R u65 Z422 65),(R u100 Z1799 100),(R u64 (R u62 Z3275 62) 64),(R (R Z5788 u63 63) u127 127)⟩,⟨(R u71 Z745 71),Z2233,Z3864,(R Z6200 u11 11)⟩,⟨(R u71 Z1172 71),(R u121 Z2538 121),Z4976,Z6887⟩,⟨Z1461,(R Z2876 u127 127),(R (R Z5407 u63 63) u127 127),(R (R Z7278 u11 11) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z7407 u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 Z1580 96),(R u121 Z2955 121),(R (R Z5505 u63 63) u127 127)⟩,⟨(R u76 Z526 76),Z1928,Z3569,(R (R Z5851 u63 63) u127 127)⟩,⟨Z899,Z2280,(R (R Z4312 u63 63) u127 127),(R Z6328 u80 80)⟩,⟨(R u121 Z1276 121),(R u116 Z2643 116),Z5220,(R (R Z6934 u80 80) u85 85)⟩⟩,⟨⟨Z288,(R u65 Z1694 65),(R u57 Z3021 57),(R (R Z5716 u63 63) u127 127)⟩,⟨(R u76 Z596 76),(R u71 Z2023 71),Z3715,(R (R Z5970 u4 4) u80 80)⟩,⟨(R (R Z968 u67 67) u84 84),(R u126 Z2394 126),Z4584,(R Z6460 u85 85)⟩,⟨Z1340,(R (R Z2741 u54 54) u61 61),(R (R Z5309 u63 63) u127 127),Z7059⟩⟩,⟨⟨(R u71 Z326 71),(R u100 Z1753 100),(R u126 (R u121 Z3155 121) 126),Z5759⟩,⟨Z657,(R (R Z2159 u46 46) u58 58),Z3803,Z6038⟩,⟨Z1116,Z2463,Z4724,(R Z6652 u35 35)⟩,⟨(R u20 Z1403 20),Z2825,Z5377,(R (R Z7203 u11 11) u85 85)⟩⟩,⟨⟨Z459,(R u100 Z1848 100),Z3341,(R (R Z5801 u63 63) u127 127)⟩,⟨(R u71 Z751 71),Z2239,Z3892,(R Z6232 u11 11)⟩,⟨(R u20 Z1195 20),(R u121 Z2547 121),Z5015,Z6892⟩,⟨(R Z1495 u85 85),(R u116 Z2911 116),(R (R Z5417 u63 63) u127 127),(R Z7291 u11 11)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z7298 u80 80),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u126 (R u96 Z1530 96) 126),(R u57 Z2941 57),Z5468⟩,⟨(R u76 Z478 76),(R u116 (R u100 Z1864 100) 116),Z3509,Z5814⟩,⟨(R u65 Z847 65),Z2248,Z4096,(R Z6248 u85 85)⟩,⟨(R u96 Z1228 96),Z2560,Z5040,(R Z6911 u11 11)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7553,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1605 u127 127),(R u121 Z2960 121),Z5548⟩,⟨(R u76 Z575 76),(R Z1971 u104 104),Z3587,(R (R Z5861 u63 63) u127 127)⟩,⟨(R Z911 u84 84),(R u76 Z2287 76),Z4364,(R Z6354 u85 85)⟩,⟨Z1302,Z2658,(R (R Z5276 u63 63) u127 127),Z6950⟩⟩,⟨⟨Z294,Z1706,(R u121 Z3046 121),(R (R Z5737 u63 63) u127 127)⟩,⟨Z626,(R u57 (R u45 Z2089 45) 57),Z3741,(R Z5988 u4 4)⟩,⟨(R (R (R Z1046 u5 5) u17 17) u23 23),Z2434,(R u3 Z4661 3),(R Z6550 u104 104)⟩,⟨Z1372,(R Z2771 u85 85),Z5325,(R Z7072 u80 80)⟩⟩,⟨⟨(R u71 Z361 71),Z1758,(R u126 Z3204 126),(R (R Z5773 u63 63) u127 127)⟩,⟨(R Z699 u80 80),Z2183,Z3837,(R Z6112 u80 80)⟩,⟨(R Z1125 u85 85),(R (R (R Z2504 u80 80) u104 104) u128 128),Z4931,Z6690⟩,⟨(R u96 (R u76 Z1426 76) 96),Z2855,Z5388,(R Z7245 u11 11)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7310,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u126 (R u96 Z1539 96) 126),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5480 u63 63) u127 127)⟩,⟨(R u76 Z482 76),Z1900,Z3528,Z5841⟩,⟨Z864,Z2271,Z4196,(R Z6276 u104 104)⟩,⟨(R u57 Z1242 57),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5050 u63 63) u127 127),(R Z6920 u85 85)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z7568 u19 19) u85 85),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R u96 Z1654 96) u128 128),(R u121 Z2964 121),(R (R Z5571 u63 63) u127 127)⟩,⟨(R u76 Z586 76),Z1975,Z3613,(R (R Z5868 u63 63) u127 127)⟩,⟨Z915,(R (R (R u45 Z2318 45) u46 46) u61 61),Z4416,(R (R Z6404 u19 19) u85 85)⟩,⟨(R (R Z1314 u30 30) u58 58),(R u116 (R u100 Z2700 100) 116),Z5295,Z6993⟩⟩,⟨⟨Z298,(R u100 Z1740 100),(R u121 Z3059 121),(R (R Z5749 u63 63) u127 127)⟩,⟨(R Z647 u109 109),(R u121 Z2119 121),Z3778,(R Z5998 u4 4)⟩,⟨Z1082,(R (R Z2451 u109 109) u127 127),Z4688,Z6580⟩,⟨Z1390,(R u126 Z2807 126),(R (R Z5339 u63 63) u127 127),(R (R Z7175 u11 11) u19 19)⟩⟩,⟨⟨(R u65 Z415 65),(R u100 Z1794 100),(R u126 Z3208 126),(R (R Z5785 u63 63) u127 127)⟩,⟨Z703,Z2188,Z3859,(R Z6180 u11 11)⟩,⟨(R u71 Z1161 71),(R u57 Z2512 57),(R (R Z4951 u63 63) u127 127),(R Z6769 u4 4)⟩,⟨(R u96 Z1433 96),(R Z2873 u127 127),(R (R Z5402 u63 63) u127 127),(R (R Z7272 u11 11) u35 35)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7333 u85 85),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u126 Z1545 126),(R u121 Z2952 121),Z5494⟩,⟨(R u76 Z522 76),(R Z1922 u109 109),Z3564,Z5847⟩,⟨Z882,(R u100 (R u76 Z2277 76) 100),Z4288,(R Z6310 u80 80)⟩,⟨(R u121 Z1270 121),Z2613,Z5201,Z6928⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u8 8),(R Z7596 u19 19),(R (R (R Z269 u2 2) u5 5) u8 8),(R (R (R Z269 u2 2) u5 5) u8 8)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u126 (R u121 Z2998 121) 126),(R (R Z5583 u63 63) u127 127)⟩,⟨(R (R u76 Z593 76) u80 80),(R u71 Z2019 71),Z3708,(R Z5958 u4 4)⟩,⟨(R (R Z964 u67 67) u84 84),(R u126 Z2390 126),(R (R Z4552 u63 63) u127 127),(R Z6434 u19 19)⟩,⟨Z1336,(R u116 (R Z2714 u84 84) 116),Z5301,(R Z7055 u19 19)⟩⟩,⟨⟨(R u71 Z322 71),(R u100 Z1749 100),(R u64 Z3090 64),Z5754⟩,⟨Z652,Z2138,Z3784,(R Z6014 u4 4)⟩,⟨(R (R Z1102 u30 30) u54 54),Z2459,Z4712,(R Z6602 u35 35)⟩,⟨Z1394,(R u126 Z2815 126),(R (R Z5372 u63 63) u127 127),(R (R (R Z7197 u11 11) u80 80) u104 104)⟩⟩,⟨⟨(R u65 Z424 65),Z1805,(R u64 (R u62 Z3276 62) 64),Z5796⟩,⟨(R u71 Z746 71),Z2236,Z3868,(R (R Z6206 u11 11) u35 35)⟩,⟨(R u71 Z1174 71),(R u121 Z2541 121),(R (R Z4978 u63 63) u127 127),(R Z6888 u19 19)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z2877 u127 127),(R (R Z5411 u63 63) u127 127),(R (R Z7283 u11 11) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z7408 u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u96 Z1581 96),(R u121 Z2956 121),(R (R Z5507 u63 63) u127 127)⟩,⟨(R u76 Z529 76),Z1931,Z3570,(R (R Z5852 u63 63) u127 127)⟩,⟨Z907,(R u76 Z2281 76),Z4328,(R (R Z6330 u80 80) u104 104)⟩,⟨(R u121 Z1277 121),(R u116 Z2645 116),(R (R Z5221 u63 63) u127 127),(R Z6936 u80 80)⟩⟩,⟨⟨Z289,(R u65 Z1695 65),(R u57 Z3022 57),(R (R Z5724 u63 63) u127 127)⟩,⟨(R (R u76 Z597 76) u80 80),(R Z2024 u104 104),Z3733,(R Z5974 u4 4)⟩,⟨(R (R u20 (R Z992 u19 19) 20) u52 52),(R Z2396 u109 109),Z4596,(R (R Z6468 u35 35) u85 85)⟩,⟨Z1341,Z2766,(R (R Z5311 u63 63) u127 127),Z7064⟩⟩,⟨⟨(R u71 Z330 71),(R u100 Z1754 100),(R u126 (R u121 Z3157 121) 126),(R (R Z5760 u63 63) u127 127)⟩,⟨Z663,(R (R Z2161 u46 46) u58 58),Z3820,Z6040⟩,⟨Z1119,Z2472,(R (R Z4728 u63 63) u127 127),(R Z6656 u104 104)⟩,⟨(R u20 Z1409 20),Z2826,Z5379,(R (R (R Z7215 u11 11) u19 19) u85 85)⟩⟩,⟨⟨(R u76 Z467 76),(R u116 (R u100 Z1852 100) 116),Z3373,Z5805⟩,⟨(R Z754 u80 80),Z2240,Z4060,(R Z6234 u80 80)⟩,⟨(R u96 Z1210 96),(R u121 Z2548 121),(R (R Z5020 u63 63) u127 127),Z6897⟩,⟨Z1496,(R u116 Z2917 116),Z5425,(R Z7293 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z7303 u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u126 Z1533 126),(R u57 Z2945 57),(R (R Z5472 u63 63) u127 127)⟩,⟨(R u76 Z479 76),(R (R u100 Z1866 100) u104 104),Z3512,(R (R Z5815 u63 63) u127 127)⟩,⟨(R u65 Z851 65),Z2254,Z4108,Z6252⟩,⟨(R Z1231 u84 84),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5041 u63 63) u127 127),(R (R Z6912 u11 11) u104 104)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7557 u104 104),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1633 96),(R u121 Z2961 121),(R (R Z5550 u63 63) u127 127)⟩,⟨(R u76 Z576 76),(R Z1972 u104 104),Z3589,(R (R Z5862 u63 63) u127 127)⟩,⟨(R Z912 u84 84),(R u100 (R u76 Z2288 76) 100),(R (R Z4368 u63 63) u127 127),Z6362⟩,⟨(R (R Z1310 u30 30) u58 58),Z2665,Z5283,Z6955⟩⟩,⟨⟨Z295,Z1712,(R u121 Z3047 121),Z5741⟩,⟨Z628,(R u57 (R u45 Z2095 45) 57),Z3763,(R Z5990 u4 4)⟩,⟨Z1076,(R (R Z2448 u109 109) u127 127),Z4664,Z6554⟩,⟨Z1375,(R u126 Z2800 126),(R (R Z5326 u63 63) u127 127),(R Z7073 u80 80)⟩⟩,⟨⟨(R u71 Z363 71),Z1763,(R u126 Z3205 126),Z5777⟩,⟨(R Z700 u80 80),Z2185,Z3840,Z6114⟩,⟨(R Z1126 u85 85),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R Z4936 u63 63) u127 127),Z6692⟩,⟨(R u96 Z1427 96),Z2863,(R (R Z5389 u63 63) u127 127),(R (R Z7265 u11 11) u35 35)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7312,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u126 (R u96 Z1541 96) 126),(R u121 Z2949 121),Z5491⟩,⟨Z485,Z1903,Z3530,(R (R Z5842 u63 63) u127 127)⟩,⟨(R u20 Z875 20),(R u76 Z2272 76),(R (R Z4252 u63 63) u127 127),Z6284⟩,⟨(R u57 Z1248 57),(R u116 Z2599 116),(R (R Z5053 u63 63) u127 127),Z6921⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z7577 u19 19) u85 85),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R u126 (R u121 Z2992 121) 126),Z5575⟩,⟨(R u76 Z587 76),(R Z1976 u104 104),Z3620,(R (R Z5870 u63 63) u127 127)⟩,⟨(R Z916 u84 84),(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R Z4420 u63 63) u127 127),(R Z6412 u19 19)⟩,⟨Z1316,(R u116 (R u100 Z2704 100) 116),Z5296,Z6995⟩⟩,⟨⟨(R u71 Z318 71),(R u100 Z1741 100),(R u121 Z3060 121),Z5750⟩,⟨(R Z649 u109 109),(R u121 Z2123 121),Z3780,(R (R Z6002 u4 4) u35 35)⟩,⟨Z1088,(R Z2452 u127 127),(R (R Z4692 u63 63) u127 127),(R Z6584 u104 104)⟩,⟨Z1391,(R u126 Z2809 126),Z5368,(R (R Z7176 u11 11) u85 85)⟩⟩,⟨⟨(R u65 Z418 65),(R u100 Z1796 100),(R u126 Z3209 126),Z5786⟩,⟨(R Z704 u80 80),Z2189,Z3861,(R (R Z6184 u11 11) u19 19)⟩,⟨(R u71 Z1163 71),(R u57 Z2518 57),Z4963,(R (R Z6808 u4 4) u19 19)⟩,⟨(R u76 Z1436 76),Z2874,Z5405,(R (R (R Z7273 u11 11) u35 35) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z7337 u85 85),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u126 Z1546 126),(R u121 Z2953 121),(R (R Z5498 u63 63) u127 127)⟩,⟨(R u76 Z523 76),(R Z1923 u109 109),Z3566,(R (R Z5849 u63 63) u127 127)⟩,⟨Z895,(R u76 Z2278 76),Z4292,(R Z6316 u80 80)⟩,⟨(R u121 Z1271 121),(R (R Z2635 u19 19) u52 52),Z5206,(R Z6932 u80 80)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u8 8),(R Z7648 u85 85),(R (R (R Z270 u2 2) u5 5) u8 8),(R (R (R Z270 u2 2) u5 5) u8 8)⟩,(R u65 Z1689 65),Z3018,(R (R Z5585 u63 63) u127 127)⟩,⟨(R (R u76 Z594 76) u80 80),(R u71 Z2021 71),Z3712,(R (R Z5962 u4 4) u11 11)⟩,⟨(R (R Z966 u67 67) u84 84),(R u126 Z2391 126),Z4556,(R Z6440 u19 19)⟩,⟨Z1337,Z2735,(R (R Z5302 u63 63) u127 127),(R Z7056 u85 85)⟩⟩,⟨⟨(R u71 Z324 71),(R u100 Z1750 100),(R (R Z3095 u52 52) u58 58),Z5755⟩,⟨Z653,Z2151,Z3786,(R Z6028 u4 4)⟩,⟨Z1114,(R u64 Z2460 64),Z4716,(R (R Z6636 u35 35) u104 104)⟩,⟨(R u20 Z1396 20),(R u126 Z2816 126),Z5373,(R (R Z7198 u11 11) u80 80)⟩⟩,⟨⟨(R u65 Z430 65),(R Z1817 u67 67),(R u64 (R u62 Z3278 62) 64),Z5799⟩,⟨(R u71 Z748 71),Z2237,Z3875,(R Z6212 u11 11)⟩,⟨(R u71 Z1175 71),(R u121 Z2542 121),Z5005,(R Z6889 u85 85)⟩,⟨(R (R Z1472 u30 30) u61 61),Z2878,(R (R Z5414 u63 63) u127 127),(R (R Z7284 u11 11) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z7489 u19 19) u85 85),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1582 96),(R u121 Z2957 121),(R (R Z5508 u63 63) u127 127)⟩,⟨Z535,Z1937,Z3572,(R (R Z5856 u63 63) u127 127)⟩,⟨Z908,(R u100 (R u76 Z2283 76) 100),Z4332,(R Z6334 u80 80)⟩,⟨(R u121 Z1279 121),(R u116 Z2646 116),(R (R Z5234 u63 63) u127 127),(R Z6937 u80 80)⟩⟩,⟨⟨Z290,(R u65 Z1698 65),(R u57 Z3032 57),Z5734⟩,⟨(R (R u76 Z598 76) u80 80),(R (R (R Z2052 u8 8) u36 36) u39 39),Z3735,(R (R Z5978 u4 4) u19 19)⟩,⟨(R (R u20 (R (R Z995 u4 4) u19 19) 20) u52 52),Z2401,(R (R Z4620 u63 63) u127 127),(R Z6472 u85 85)⟩,⟨(R Z1363 u19 19),(R Z2767 u85 85),(R (R Z5312 u63 63) u127 127),(R Z7068 u80 80)⟩⟩,⟨⟨(R u71 Z331 71),Z1755,(R u126 Z3197 126),Z5768⟩,⟨(R (R Z677 u30 30) u46 46),Z2166,Z3830,(R Z6044 u80 80)⟩,⟨Z1121,(R u64 Z2474 64),(R (R (R u3 Z4729 3) u63 63) u127 127),Z6664⟩,⟨(R (R Z1417 u12 12) u32 32),(R (R (R Z2851 u23 23) u39 39) u63 63),Z5380,(R (R Z7217 u11 11) u19 19)⟩⟩,⟨⟨(R u76 Z469 76),(R u116 (R u100 Z1854 100) 116),Z3380,(R (R Z5806 u63 63) u127 127)⟩,⟨(R (R (R Z784 u8 8) u12 12) u32 32),Z2242,Z4064,(R Z6236 u80 80)⟩,⟨(R u96 Z1217 96),(R u121 Z2550 121),Z5022,(R Z6901 u11 11)⟩,⟨(R Z1497 u85 85),(R (R Z2928 u104 104) u128 128),Z5429,(R (R Z7294 u19 19) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16157 ok16157)
