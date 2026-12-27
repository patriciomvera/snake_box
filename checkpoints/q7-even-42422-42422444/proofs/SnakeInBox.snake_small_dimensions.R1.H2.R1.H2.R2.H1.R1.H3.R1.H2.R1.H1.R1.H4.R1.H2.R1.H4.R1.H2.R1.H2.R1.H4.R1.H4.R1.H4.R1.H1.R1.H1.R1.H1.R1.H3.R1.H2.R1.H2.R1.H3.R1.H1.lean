import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s34185 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391851) (lf 5682272791614206427148) (lf 90117)) (node (lf 11476983971) (lf 981902372551442443) (lf 11476983971) (lf 11476983971)) (node (lf 14564253893) (lf 963870381587218472) (lf 14564253893) (lf 14564253893)) (node (lf 15369789603) (lf 8043744288718243676218) (lf 15369789603) (lf 15369789603))) (node (node (lf 95118293049477) (lf 9060565016) (lf 8560054943508725055508) (lf 95118293049477)) (node (lf 11068262641749675245580) (lf 819749693805658136) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449862223) (lf 1035922479140732972) (lf 7449862223) (lf 7449862223)) (node (lf 1630363545429098538) (lf 8412679184486756958292) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 117108525670533) (lf 837764092583575563) (lf 8560036932408750424090) (lf 117108525670533)) (node (lf 12550824099) (lf 116555346771992) (lf 12550824099) (lf 12550824099)) (node (lf 990910679573217476) (lf 1035927976698888244) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 15973728446) (lf 96766955749396) (lf 15973728446) (lf 15973728446))) (node (node (lf 121506840682651) (lf 1026920779659116598) (lf 7674755358550294872112) (lf 121506840682651)) (node (lf 105015911309471) (lf 8412535038512355262492) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832853205) (lf 8412553067204515938358) (lf 14832853205) (lf 14832853205)) (node (lf 3211583) (lf 104464745218086) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1204359) (lf 3391859) (lf 7453205258689818394636) (lf 1204359)) (node (lf 94569074278532) (lf 1026943867054456843) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 918839882200645672) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307766132901) (lf 8855473085556978401338) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1695889) (lf 864776894657298443) (lf 8191048005539336503318) (lf 1695889)) (node (lf 1433647) (lf 116553870114840) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 8264979109117012951084) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194287) (lf 1035944469642133588) (lf 16175194287) (lf 16175194287))) (node (node (lf 84023517546408279781031942) (lf 1080958476085461003) (lf 7305658340891777351716) (lf 84023517546408279781031942)) (node (lf 101717107957911) (lf 125351439925272) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631495) (lf 981890277923356724) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162383) (lf 12349259798) (lf 3162383) (lf 3162383))) (node (node (lf 4228128799) (lf 1026922978950807610) (lf 4228128799) (lf 4228128799)) (node (lf 106115624206496) (lf 8486367050803601473564) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101321435) (lf 8486421108292781178934) (lf 15101321435) (lf 15101321435)) (node (lf 3195211) (lf 12349472816) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000375941) (lf 9060024344) (lf 5903633724897170210836) (lf 10000375941)) (node (lf 1035927981061849222) (lf 131948912394251) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 1008922871206674472) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407277777123) (lf 8855401031261475225664) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5436219409) (lf 3489988619) (lf 7969741119849947774998) (lf 5436219409)) (node (lf 16040452267) (lf 100062672109592) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353681) (lf 8265060173910305767468) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074417) (lf 8412724223781565628506) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1261056276323049494) (lf 117656804573236) (lf 7674755351953225105444) (lf 1261056276323049494)) (node (lf 11584834533905444192282) (lf 1035913683047612444) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1549291054346960920) (lf 1008922871206674484) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3178785) (lf 108861986488346) (lf 3178785) (lf 3178785))) (node (node (lf 14966579351) (lf 1026926277217255488) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 8486466129995403804700) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 8412697182392592056374) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408215) (lf 108864402407486) (lf 3408215) (lf 3408215)))) (node (node (node (lf 221195) (lf 116557292929048) (lf 6125057704176870785044) (lf 221195)) (node (lf 102816082665643) (lf 1080949679992307736) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898132676) (lf 123152416636968) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454243941) (lf 8412670172889455689804) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161207443) (lf 119852807553035) (lf 8560199059796312801302) (lf 14161207443)) (node (lf 106114751766673) (lf 1026926274868150296) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 8855419034664868462636) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 91268860657676) (lf 1859763) (lf 1859763))) (node (node (lf 120409073868947) (lf 9060565044) (lf 7969885243834116915238) (lf 120409073868947)) (node (lf 532509) (lf 864776894657495068) (lf 532509) (lf 532509)) (node (lf 1558297154224209946) (lf 1026943867054456884) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211569) (lf 91270471270436) (lf 3211569) (lf 3211569))) (node (node (lf 864779649745649808) (lf 112157300195339) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377247941) (lf 1080958476085461032) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714764496) (lf 8265006138411358617658) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408225) (lf 122059750096976) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3539307) (lf 6051225687487578062860) (lf 155659)) (node (lf 15235113123) (lf 1026938372113596502) (lf 15235113123) (lf 15235113123)) (node (lf 15638143175) (lf 100062672109608) (lf 15638143175) (lf 15638143175)) (node (lf 1876069) (lf 8855401027962940342330) (lf 1876069) (lf 1876069))) (node (node (lf 6346382602072256233604) (lf 131948911722507) (lf 936849887495585812) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 954857684640038936) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 7084369473998944649260) (lf 16040730831) (lf 16040730831)) (node (lf 16175177933) (lf 8265123246295321624660) (lf 16175177933) (lf 16175177933))) (node (node (lf 116558232961156) (lf 864785695783780396) (lf 7453277323980437848090) (lf 116558232961156)) (node (lf 1387137825643986964) (lf 1035945568885194776) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 990910679573102740) (lf 918836583665713204) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3227907) (lf 108861583835156) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 864793392096739386) (lf 7969930296323065118788) (lf 88521223348365)) (node (lf 12819292335) (lf 7527109337371195686940) (lf 12819292335) (lf 12819292335)) (node (lf 15101305037) (lf 7822284278442500816950) (lf 15101305037) (lf 15101305037)) (node (lf 3473729) (lf 118758396592166) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335435) (lf 3252619) (lf 828752500785184780) (lf 1335435)) (node (lf 1368103) (lf 123152416636939) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 1008911876090232872) (lf 120410416455883) (lf 120410416455883)) (node (lf 1062977070778040484) (lf 7896161332227578953792) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1302663) (lf 954848892238331932) (lf 7305631311597431685142) (lf 1302663)) (node (lf 7449485359) (lf 125351036878872) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 7527136367765052981292) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974385) (lf 8412697199984778100822) (lf 1974385) (lf 1974385))) (node (node (lf 819742003734659206) (lf 100064886702132) (lf 828755800930730020) (lf 819742003734659206)) (node (lf 105015642841239) (lf 131948912394264) (lf 105015642841239) (lf 105015642841239)) (node (lf 999917878962176150) (lf 105560230330420) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3293455) (lf 111060741341206) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 1080966172666970123) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 8412634117704157593628) (lf 5033746499) (lf 5033746499)) (node (lf 15101321375) (lf 8265096208204882935862) (lf 15101321375) (lf 15101321375)) (node (lf 3457357) (lf 114361021104176) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221666949) (lf 9328558104) (lf 8559964871516177481748) (lf 13221666949)) (node (lf 57727112241189) (lf 85765396856856) (lf 57727112241189) (lf 57727112241189)) (node (lf 1495239061920055308) (lf 1080980466318344232) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 131407277777063) (lf 981890278997311552) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879587985) (lf 100064886702120) (lf 7674611229068567592982) (lf 11879587985)) (node (lf 1450033) (lf 954865381221548056) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 7896161321232462676012) (lf 6107603027) (lf 6107603027)) (node (lf 132506789224625) (lf 8486529217773582450784) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50031738724379) (lf 119852807651339) (lf 7305676356389798494246) (lf 50031738724379)) (node (lf 102816351084699) (lf 6715389547731715719196) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272279) (lf 1080980466318344244) (lf 15101272279) (lf 15101272279)) (node (lf 3260711) (lf 90170691190816) (lf 3260711) (lf 3260711))) (node (node (lf 53328528777241) (lf 1035933476740448320) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953868503918561476612) (lf 1008892085552283676) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1585320401457315872) (lf 1008906379203444790) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178841) (lf 114362363281476) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1269899) (lf 117653515730955) (lf 7305649324896429572116) (lf 1269899)) (node (lf 837764100167843978) (lf 102258474024984) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8707854107422429315212) (lf 126450951569448) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404901) (lf 8486466156383682871372) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1220629) (lf 125353386082344) (lf 6051252716781923729434) (lf 1220629)) (node (lf 864788446912544912) (lf 954875276826345496) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522516036) (lf 1026915280154820652) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986798647) (lf 107761535320076) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618171440365453450) (lf 131950724382772) (lf 8781559997477323096102) (lf 8043618171440365453450)) (node (lf 1564735) (lf 981870486713958428) (lf 1564735) (lf 1564735)) (node (lf 122610379350219) (lf 1035953265466703924) (lf 122610379350219) (lf 122610379350219)) (node (lf 3473717) (lf 104464611000356) (lf 3473717) (lf 3473717))) (node (node (lf 1008911880453079184) (lf 981901276059746388) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 112155286732840) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013430876934635680) (lf 8855301948771138011194) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3514795) (lf 127557845188696) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3342703) (lf 7453178237092054122508) (lf 548899)) (node (lf 29140078370853) (lf 117657073172566) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638143185) (lf 954865381221548072) (lf 15638143185) (lf 15638143185)) (node (lf 1603338648727339076) (lf 8412724206189379584058) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 7527046286980775231620) (lf 774704907143184412) (lf 7969885233938512265236) (lf 7527046286980775231620)) (node (lf 130304007577765) (lf 1026915279751708696) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972615) (lf 8264961094718503436332) (lf 14966972615) (lf 14966972615)) (node (lf 15906480301) (lf 8855419056655101018196) (lf 15906480301) (lf 15906480301))) (node (node (lf 30238247673875) (lf 1008900880973791243) (lf 7231862355198526914592) (lf 30238247673875)) (node (lf 65424633159703) (lf 1035947767908483096) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775720983) (lf 1008908577555300404) (lf 52232775720983) (lf 52232775720983)) (node (lf 3482023) (lf 127553281785876) (lf 3482023) (lf 3482023))) (node (node (lf 720662262378037388) (lf 954865381221548043) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362477601) (lf 8264979100320919928860) (lf 4362477601) (lf 4362477601)) (node (lf 14832738461) (lf 8412580088802280210486) (lf 14832738461) (lf 14832738461)) (node (lf 3227973) (lf 96768432144426) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597603) (lf 3416479) (lf 828755799320117260) (lf 1597603)) (node (lf 56628540153895) (lf 125353654567012) (lf 56628540153895) (lf 56628540153895)) (node (lf 927853687049044106) (lf 963882476215304232) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1892455) (lf 8486457142587358347328) (lf 1892455) (lf 1892455))) (node (node (lf 1695903) (lf 1026906486276390940) (lf 6272631657866327261206) (lf 1695903)) (node (lf 4228243495) (lf 864791188308672536) (lf 4228243495) (lf 4228243495)) (node (lf 15101206733) (lf 8265006130714777223212) (lf 15101206733) (lf 15101206733)) (node (lf 1657386792662138960) (lf 8486511197877514797142) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7896026205551422750854) (lf 105562176487476) (lf 828759099465662500) (lf 7896026205551422750854)) (node (lf 855785096552431766) (lf 837755296490520604) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1777753) (lf 981896874993221684) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 127553416003606) (lf 3277079) (lf 3277079))) (node (node (lf 10805829787) (lf 954868679756480523) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 8043735265026314502172) (lf 14161584323) (lf 14161584323)) (node (lf 14967070927) (lf 8855392018564662329398) (lf 14967070927) (lf 14967070927)) (node (lf 3342673) (lf 130853695766576) (lf 3342673) (lf 3342673)))) (node (node (node (lf 188423) (lf 102263641554968) (lf 7969687075554907602964) (lf 188423)) (node (lf 1333122667058085924) (lf 918820090991050776) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 112713566560397) (lf 1035945568885194792) (lf 112713566560397) (lf 112713566560397)) (node (lf 127008828350631) (lf 1008911876761583680) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1204243) (lf 112159246352424) (lf 999900282413105174) (lf 1204243)) (node (lf 62126769446957) (lf 1026922976333217816) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 8486457131592242069548) (lf 14295916739) (lf 14295916739)) (node (lf 1085498367650955440) (lf 1080987063388291168) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 85232590957989897410068490) (lf 123154631229492) (lf 7969786164642314584102) (lf 85232590957989897410068490)) (node (lf 102816283967642) (lf 7895981168451274506268) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101272277) (lf 1035945568885194804) (lf 15101272277) (lf 15101272277)) (node (lf 3522857) (lf 104464342564896) (lf 3522857) (lf 3522857))) (node (node (lf 87045020344130017658339344) (lf 954875280517398604) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111747289283) (lf 837764092583575592) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025212121) (lf 8855464076158700388406) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391835) (lf 118760544075846) (lf 3391835) (lf 3391835)))) (node (node (node (lf 42334217805837) (lf 123154362794008) (lf 8191093040436098662420) (lf 42334217805837)) (node (lf 3288703019) (lf 117653515862040) (lf 3288703019) (lf 3288703019)) (node (lf 5436465223) (lf 837764092583641132) (lf 5436465223) (lf 5436465223)) (node (lf 16175145191) (lf 8486511192379956658252) (lf 16175145191) (lf 16175145191))) (node (node (lf 29139004497941) (lf 126453166161960) (lf 7969714100451206758426) (lf 29139004497941)) (node (lf 1080969475564863632) (lf 1035940071326973976) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311307530437) (lf 837769590141796404) (lf 119311307530437) (lf 119311307530437)) (node (lf 1900728) (lf 118756651761676) (lf 1900728) (lf 1900728))) (node (node (lf 18143888236557) (lf 918834388870463542) (lf 828759099868315690) (lf 18143888236557)) (node (lf 106115691405495) (lf 85769020932124) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245001371) (lf 1080990361923141684) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408183) (lf 114360215797796) (lf 3408183) (lf 3408183))) (node (node (lf 2885984291) (lf 1026937272333533268) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 123151745187880) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778806307) (lf 8412634134196832010298) (lf 6778806307) (lf 6778806307)) (node (lf 3457381) (lf 5534689831825006821388) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 8781343810401557757964) (lf 1204357)) (node (lf 55528894275589) (lf 1035947767908483083) (lf 55528894275589) (lf 55528894275589)) (node (lf 127557846040774) (lf 1026922976333217832) (lf 127557846040774) (lf 127557846040774)) (node (lf 128108474425541) (lf 8486529196882861523002) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1187979) (lf 819740897712504843) (lf 8191327227616722354196) (lf 1187979)) (node (lf 1062946280693907620) (lf 100059182432280) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750412365) (lf 7527109346167288709164) (lf 53331750412365) (lf 53331750412365)) (node (lf 110620845065368920025317422) (lf 8855446078252865290324) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47832447000599) (lf 1035922479140667403) (lf 7453250305681208459296) (lf 47832447000599)) (node (lf 11437512780695877238806) (lf 1035951066443415576) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151126) (lf 1080966172666970164) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195149) (lf 90170020102166) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489035404) (lf 981886979388424203) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115691323553) (lf 7822284264148849655836) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690001999) (lf 7896125297933001785398) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227975) (lf 114360618450986) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483134469) (lf 85763786211335) (lf 909828289194442764) (lf 2483134469)) (node (lf 100617059360931) (lf 126450951569419) (lf 100617059360931) (lf 100617059360931)) (node (lf 1679437) (lf 1035940071326973992) (lf 1679437) (lf 1679437)) (node (lf 61029808136231) (lf 8265105220901695832128) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731789) (lf 1080949679992307723) (lf 7969732112650693017622) (lf 2214731789)) (node (lf 12819243183) (lf 981884780365135896) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556881) (lf 8855301941074556616748) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107241) (lf 8855464093750886432854) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48930482233365) (lf 112159514787892) (lf 7969786163542802956324) (lf 48930482233365)) (node (lf 1531963) (lf 963856087935942684) (lf 1531963) (lf 1531963)) (node (lf 53332287332377) (lf 112157300195380) (lf 53332287332377) (lf 53332287332377)) (node (lf 3522841) (lf 91269800181786) (lf 3522841) (lf 3522841))) (node (node (lf 10671579287) (lf 981890277923356683) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 954848890023739420) (lf 15235342531) (lf 15235342531)) (node (lf 8265145767599913156766) (lf 8486466144289054965814) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3473749) (lf 13960151120) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1368199) (lf 112159246352408) (lf 828750302298767380) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 1008892084880637976) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301325) (lf 1026940568519524392) (lf 121510062301325) (lf 121510062301325)) (node (lf 1044962122311188646) (lf 1080969471202246720) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 12013707411) (lf 116557561364520) (lf 7674728322658879438870) (lf 12013707411)) (node (lf 91882494649641645491191824) (lf 918839882200645656) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430134419) (lf 8486466138791496826924) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 82472767504396) (lf 811059) (lf 811059))) (node (node (lf 120407060603027) (lf 125353654517812) (lf 7969876236634862157862) (lf 120407060603027)) (node (lf 483373) (lf 8486276978811053899804) (lf 483373) (lf 483373)) (node (lf 52232909840411) (lf 1026940568519524404) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 114359947362336) (lf 3309867) (lf 3309867))) (node (node (lf 106113677893777) (lf 1026932871938015243) (lf 106113677893777) (lf 106113677893777)) (node (lf 13758931077) (lf 963864884028997672) (lf 13758931077) (lf 13758931077)) (node (lf 123710025179297) (lf 7527136375461634375738) (lf 123710025179297) (lf 123710025179297)) (node (lf 3539291) (lf 114362765934666) (lf 3539291) (lf 3539291)))) (node (node (node (lf 86321394720901) (lf 125351036649483) (lf 8560036929110215540756) (lf 86321394720901)) (node (lf 3020251149) (lf 126450682626072) (lf 3020251149) (lf 3020251149)) (node (lf 6375989323) (lf 963864884029063212) (lf 6375989323) (lf 6375989323)) (node (lf 1908965) (lf 1035940071595622476) (lf 1908965) (lf 1908965))) (node (node (lf 46732801155093) (lf 131950724382760) (lf 7453223280784909303834) (lf 46732801155093)) (node (lf 3959873587) (lf 981901273039798296) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 963870381587218484) (lf 117112149942421) (lf 117112149942421)) (node (lf 16040845503) (lf 87970862596116) (lf 16040845503) (lf 16040845503))) (node (node (lf 18143888187405) (lf 963870384875814966) (lf 7674728333653995716650) (lf 18143888187405)) (node (lf 12953575607) (lf 7822239228152575868956) (lf 12953575607) (lf 12953575607)) (node (lf 999920078253801626) (lf 7822257256844736544822) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522871) (lf 130852890460196) (lf 3522871) (lf 3522871))) (node (node (lf 11208532131) (lf 116557561544788) (lf 11208532131) (lf 11208532131)) (node (lf 15503843527) (lf 131948911951912) (lf 15503843527) (lf 15503843527)) (node (lf 7181459523) (lf 8412670162993851039802) (lf 7181459523) (lf 7181459523)) (node (lf 3408231) (lf 7453151215494289850380) (lf 3408231) (lf 3408231)))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 7231799293808627335180) (lf 286725)) (node (lf 12013854883) (lf 1008923973335646294) (lf 12013854883) (lf 12013854883)) (node (lf 15637995717) (lf 1008906378532012072) (lf 15637995717) (lf 15637995717)) (node (lf 15504007363) (lf 8265105217603160948794) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479093893) (lf 7113736203) (lf 7969786154746709934100) (lf 112710479093893)) (node (lf 97318390292645) (lf 837764092583575576) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 94565113954348) (lf 14027448523) (lf 14027448523)) (node (lf 1630363545428901930) (lf 8486466160781729382484) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 85771907383428) (lf 837764098019508268) (lf 6494019610548032061466) (lf 85771907383428)) (node (lf 12550824083) (lf 1080980466318344216) (lf 12550824083) (lf 12550824083)) (node (lf 990910679573217428) (lf 100062672109620) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 15973728446) (lf 12349243412) (lf 15973728446) (lf 15973728446))) (node (node (lf 86322065875085) (lf 1035927978913873974) (lf 909834889216999492) (lf 86322065875085)) (node (lf 12819325111) (lf 8486322014807327686684) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 837769593363054646) (lf 14832853197) (lf 14832853197)) (node (lf 3244351) (lf 108862791794726) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335431) (lf 3424627) (lf 7969714092754625363980) (lf 1335431)) (node (lf 125355869642914) (lf 1035951068658057312) (lf 125355869642914) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 954868679756480552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108474179749) (lf 7822338327135587500096) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1302667) (lf 918820095219302428) (lf 6051252714582900473878) (lf 1302667)) (node (lf 3288719403) (lf 117653515960344) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502292496) (lf 8412553061706957799468) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040911055) (lf 8855473099850629562452) (lf 16040911055) (lf 16040911055))) (node (node (lf 100615985488019) (lf 1080958477897957420) (lf 7969741127546529169444) (lf 100615985488019)) (node (lf 105015777091751) (lf 1080989262411497496) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631447) (lf 1008911876090232884) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211535) (lf 104463671476246) (lf 3211535) (lf 3211535))) (node (node (lf 6375612447) (lf 1035930175722176523) (lf 6375612447) (lf 6375612447)) (node (lf 106115221553312) (lf 864776897476165660) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101321431) (lf 8855355989767643299894) (lf 15101321431) (lf 15101321431)) (node (lf 3244363) (lf 104465416306736) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11074117765) (lf 9328459800) (lf 6051207677487115059220) (lf 11074117765)) (node (lf 1035927981531652230) (lf 131950724382826) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495239061920104516) (lf 1026937269984591912) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 128108608643271) (lf 8265123235300205346880) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10805715085) (lf 9328558120) (lf 8560036930209727168534) (lf 10805715085)) (node (lf 12819226791) (lf 1080963973643681816) (lf 12819226791) (lf 12819226791)) (node (lf 8855446076609906966672) (lf 8412634126500250615852) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507191877809) (lf 8486529214475047567450) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 117653515960331) (lf 8560226089090658467876) (lf 1269787)) (node (lf 105015911276715) (lf 85769020833820) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709622509781) (lf 1026937269984591924) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227941) (lf 111061009776666) (lf 3227941) (lf 3227941))) (node (node (lf 14966841503) (lf 1026926274868150283) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021443) (lf 8855401011470265925660) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332287299617) (lf 8855419040162426601526) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424599) (lf 118760007204926) (lf 3424599) (lf 3424599)))) (node (node (node (lf 352267) (lf 116553869885451) (lf 6272631656766815633428) (lf 352267)) (node (lf 102815948431523) (lf 94560953106456) (lf 102815948431523) (lf 102815948431523)) (node (lf 8117504253868195217548) (lf 1080987063388209192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 57731273498665) (lf 8486457149184428113996) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 12013756563) (lf 123154362794024) (lf 7969930271034297679894) (lf 12013756563)) (node (lf 132504104607917) (lf 1035933474257109016) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972369429) (lf 8412724198492798189612) (lf 48933972369429) (lf 48933972369429)) (node (lf 1728691) (lf 93467883945996) (lf 1728691) (lf 1728691))) (node (node (lf 6862900449933387776138) (lf 7113965579) (lf 8781541983078813581350) (lf 6862900449933387776138)) (node (lf 434221) (lf 918820090991247388) (lf 434221) (lf 434221)) (node (lf 1558295504352788506) (lf 1035951066443415604) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244337) (lf 93469494558756) (lf 3244337) (lf 3244337))) (node (node (lf 1008894837821505680) (lf 1080976068271767563) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111747289221) (lf 100059182432296) (lf 117111747289221) (lf 117111747289221)) (node (lf 1013431976714764448) (lf 8412580091001303466042) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440993) (lf 127557308317776) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286731) (lf 3244399) (lf 6125012663782550487052) (lf 286731)) (node (lf 8338730055520019054755) (lf 1035945571099918422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564335813) (lf 1080963973643681832) (lf 14564335813) (lf 14564335813)) (node (lf 57731139264581) (lf 8486484160886587736122) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 7526974222789667537028) (lf 85764591550471) (lf 1044936278552674324) (lf 7526974222789667537028)) (node (lf 130303739125925) (lf 963864884028997656) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893198023) (lf 7527091331768779194412) (lf 13893198023) (lf 13893198023)) (node (lf 16175177901) (lf 8412697198885266473044) (lf 16175177901) (lf 16175177901))) (node (node (lf 954848892909928580) (lf 918828887084204043) (lf 8191210137324945391642) (lf 954848892909928580)) (node (lf 1499191) (lf 117654858416152) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 954865381221548084) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 111060607123476) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682645) (lf 864793387331960843) (lf 8560226106682844512324) (lf 121506840682645)) (node (lf 12819292319) (lf 7822257242551085383708) (lf 12819292319) (lf 12819292319)) (node (lf 15101304989) (lf 7896071254737473241142) (lf 15101304989) (lf 15101304989)) (node (lf 3522881) (lf 122056931524646) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597579) (lf 3449251) (lf 8560027917512914272268) (lf 1597579)) (node (lf 56627600613411) (lf 1035953267681312868) (lf 56627600613411) (lf 56627600613411)) (node (lf 120410282221763) (lf 1026926274868150312) (lf 120410282221763) (lf 120410282221763)) (node (lf 1044961022799544484) (lf 8043735284817523802176) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1433735) (lf 963856087935844363) (lf 7969714098252183502870) (lf 1433735)) (node (lf 3154468903) (lf 126450682724376) (lf 3154468903) (lf 3154468903)) (node (lf 15101206735) (lf 7822284272944942678060) (lf 15101206735) (lf 15101206735)) (node (lf 62129856913489) (lf 8486484176279750525014) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963857191810515078) (lf 102263641554996) (lf 7010528450110397169700) (lf 963857191810515078)) (node (lf 855785096552530086) (lf 774704900767809564) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 972895731106496662) (lf 1080969471201902644) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162391) (lf 114359276273686) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 1080966174479351866) (lf 4228112407) (lf 4228112407)) (node (lf 6644392003) (lf 8486421093999130017820) (lf 6644392003) (lf 6644392003)) (node (lf 122610245099727) (lf 8412670160794827784246) (lf 122610245099727) (lf 122610245099727)) (node (lf 3490125) (lf 118759067680816) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221798021) (lf 100059182202887) (lf 6125012668180596998164) (lf 13221798021)) (node (lf 57727649128487) (lf 819740897712504856) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082885) (lf 981902372551442472) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608413863) (lf 8855419045659984740416) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14027071633) (lf 102263909990440) (lf 8560054944608236683286) (lf 14027071633)) (node (lf 35737416622121) (lf 963872580610506776) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107619411) (lf 8043735273822407524396) (lf 6107619411) (lf 6107619411)) (node (lf 1085498367919587536) (lf 1026943867457142880) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 50031738740763) (lf 119856096297012) (lf 7453250308979743342630) (lf 50031738740763)) (node (lf 104466155454634) (lf 6862963500321660567580) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101272279) (lf 981902372551442484) (lf 15101272279) (lf 15101272279)) (node (lf 3309863) (lf 91270202834976) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293661) (lf 105560230330379) (lf 53330676293661) (lf 53330676293661)) (node (lf 13758931139) (lf 8855446047466539712540) (lf 13758931139) (lf 13758931139)) (node (lf 1585320401457250336) (lf 8855446061760190873654) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211609) (lf 118760409858116) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1400971) (lf 119855827861528) (lf 7453223277486374420500) (lf 1400971)) (node (lf 837765199679471754) (lf 105557411561496) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8707854109071898083468) (lf 1080990361923141672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638257893) (lf 8855401037858544992332) (lf 15638257893) (lf 15638257893))) (node (node (lf 29138736029715) (lf 125351036780555) (lf 6272613645666841002010) (lf 29138736029715)) (node (lf 1080969475564880044) (lf 963882476215304216) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1531272257522515988) (lf 8855464070661142249516) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 7986667575) (lf 108861046964236) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618172539877081226) (lf 837769595309211702) (lf 7969930279830390702118) (lf 8043618172539877081226)) (node (lf 96111964126363120197550110) (lf 1008892084880834588) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610379350171) (lf 125351439925300) (lf 122610379350171) (lf 122610379350171)) (node (lf 3506485) (lf 107763145932836) (lf 3506485) (lf 3506485))) (node (node (lf 1008911880453062800) (lf 981901273039798283) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1630279) (lf 116553870114856) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 7822338323837052616762) (lf 1859683) (lf 1859683)) (node (lf 3375461) (lf 130856380121176) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 7969687071156861091852) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 1080981567373705302) (lf 55528357437477) (lf 55528357437477)) (node (lf 118761216065732) (lf 963872580610506792) (lf 118761216065732) (lf 118761216065732)) (node (lf 1603338648727339044) (lf 8486511182484352008250) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 139275) (lf 85770967089180) (lf 7674755343157132083220) (lf 139275)) (node (lf 130304007577741) (lf 1035922479140667416) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 8412535047308448284716) (lf 16040714439) (lf 16040714439)) (node (lf 1080994217999302828) (lf 8412724220483030745172) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 47830433718291) (lf 1026915282100977708) (lf 7453223284083444187168) (lf 47830433718291)) (node (lf 11437260579116744491030) (lf 119853881704472) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 48934106488855) (lf 1026922976333217844) (lf 48934106488855) (lf 48934106488855)) (node (lf 3514795) (lf 130851816718356) (lf 3514795) (lf 3514795))) (node (node (lf 990879889489084564) (lf 954865384912748602) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1441187619047604256) (lf 8486340029205837201436) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8265136760400524181660) (lf 864791191127326774) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3342661) (lf 12349423658) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7453250294686092181516) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 1080989263955099748) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 981897982156300426) (lf 981896874993221672) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 61029942616135) (lf 954868681233039424) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695919) (lf 1035913683047514123) (lf 6493992586751244533782) (lf 1695919)) (node (lf 7449468967) (lf 918834384642424856) (lf 7449468967) (lf 7449468967)) (node (lf 16174948557) (lf 8412580083304722071596) (lf 16174948557) (lf 16174948557)) (node (lf 1657386792662138928) (lf 8855446079352376918102) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 18143619768341) (lf 105557411659787) (lf 7010555471708161441828) (lf 18143619768341)) (node (lf 855784546461073558) (lf 864776894657396764) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287348821) (lf 1008918473160097844) (lf 53332287348821) (lf 53332287348821)) (node (lf 3408153) (lf 130851950936086) (lf 3408153) (lf 3408153))) (node (node (lf 10805829783) (lf 954868683447631936) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 8265096193911231774748) (lf 15235326147) (lf 15235326147)) (node (lf 14967070879) (lf 8043744286519220420662) (lf 14967070879) (lf 14967070879)) (node (lf 3375445) (lf 13154844740) (lf 3375445) (lf 3375445)))) (node (node (node (lf 319495) (lf 102258473893899) (lf 8559982885914686996500) (lf 319495)) (node (lf 1400875) (lf 954848888546885656) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 117654858416168) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407143297191) (lf 8855446067257749012544) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812127763) (lf 112155286634507) (lf 1044936278686892054) (lf 1812127763)) (node (lf 35737416572945) (lf 1035930175722176536) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916691) (lf 8855392013067104190508) (lf 14295916691) (lf 14295916691)) (node (lf 1085497268139327664) (lf 8855473108646722584676) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 102815008792731) (lf 125351036878855) (lf 1071957877524906022) (lf 102815008792731)) (node (lf 855786745484361882) (lf 8043555121041219354652) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777877) (lf 117654858416180) (lf 1777877) (lf 1777877)) (node (lf 3162411) (lf 107762877497376) (lf 3162411) (lf 3162411))) (node (node (lf 106113677910173) (lf 963882479772155980) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377182403) (lf 864785690750451752) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025212113) (lf 1035927976967716918) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440987) (lf 122059079008326) (lf 3440987) (lf 3440987)))) (node (node (node (lf 80999653353768227677749252) (lf 123151744958475) (lf 8560027921910960783380) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 119852807553048) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 864785690750517292) (lf 6376005711) (lf 6376005711)) (node (lf 1908967) (lf 8486529206778466173004) (lf 1908967) (lf 1908967))) (node (node (lf 46731190542357) (lf 9060565032) (lf 8560009910810986151962) (lf 46731190542357)) (node (lf 1466419) (lf 112157300195352) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 864791188308672564) (lf 119311307530389) (lf 119311307530389)) (node (lf 1769656) (lf 127552744914956) (lf 1769656) (lf 1769656))) (node (node (lf 2214830107) (lf 954863185621057590) (lf 7453277332776530870314) (lf 2214830107)) (node (lf 106115691405487) (lf 1080949679992504348) (lf 106115691405487) (lf 106115691405487)) (node (lf 120410684874907) (lf 131948912394292) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424567) (lf 118758262374436) (lf 3424567) (lf 3424567))) (node (node (lf 2886000675) (lf 1026937272601968724) (lf 2886000675) (lf 2886000675)) (node (lf 13893165251) (lf 125351036878888) (lf 13893165251) (lf 13893165251)) (node (lf 7181492323) (lf 8486421110491804434490) (lf 7181492323) (lf 7181492323)) (node (lf 3506533) (lf 6272559594774731063308) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 6051252709085342334988) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 119853881704459) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127557846040772) (lf 1035930175722176552) (lf 127557846040772) (lf 127557846040772)) (node (lf 128108474425509) (lf 1026922976736215098) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1187975) (lf 837755296490422283) (lf 8560262109091584475156) (lf 1187975)) (node (lf 1062946280693907596) (lf 102258474123288) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192783) (lf 7822257251347178405932) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503516619794991923246) (lf 8486529211176512684116) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84022336846697872777953286) (lf 1035922481624170540) (lf 8560081971703559094304) (lf 84022336846697872777953286)) (node (lf 11437512784544503480342) (lf 123152416636952) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511405016791359471638) (lf 918839882200645684) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244301) (lf 91269531746326) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 1008908580172857402) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 7896071240443822080028) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690001951) (lf 8043699250522946633782) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260743) (lf 118758665027626) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630618117) (lf 85770966892568) (lf 936849886958714892) (lf 4630618117)) (node (lf 127005875298467) (lf 1080990363466727526) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 1080976068271767592) (lf 44535388921925) (lf 44535388921925)) (node (lf 108203214782563847118798918) (lf 8412679173491640680512) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473613) (lf 94560953106443) (lf 8560027923010472411158) (lf 3288473613)) (node (lf 16040468655) (lf 1008906378532012056) (lf 16040468655) (lf 16040468655)) (node (lf 16175079633) (lf 7822338316140471222316) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107217) (lf 1035945569153761366) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1261025489527685140) (lf 116557292929076) (lf 8560081973902582349860) (lf 1261025489527685140)) (node (lf 4228341803) (lf 981870486713860124) (lf 4228341803) (lf 4228341803)) (node (lf 1549291054346977364) (lf 1080976068271767604) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3195163) (lf 93468823470106) (lf 3195163) (lf 3195163))) (node (node (lf 12819095707) (lf 981890281211904064) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 8855392004271011168284) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 963870382929657910) (lf 1843297) (lf 1843297)) (node (lf 3490133) (lf 14497022040) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1630343) (lf 112155286503435) (lf 7305631310497920057364) (lf 1630343)) (node (lf 90068884532267570048622602) (lf 1026906483658555416) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323533) (lf 1080983764853276712) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071984270166769830) (lf 7896161338824648720460) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 14161191059) (lf 117656804573224) (lf 7969876227838769135638) (lf 14161191059)) (node (lf 106114751783085) (lf 963875879145439256) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569923) (lf 8855401020266358947884) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 84671790792716) (lf 679987) (lf 679987))) (node (node (lf 120409073885339) (lf 126452897726516) (lf 8560172046994641551398) (lf 120409073885339)) (node (lf 483357) (lf 8855211860285916020764) (lf 483357) (lf 483357)) (node (lf 50033349713947) (lf 1035947767908483124) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326251) (lf 118757993938976) (lf 3326251) (lf 3326251))) (node (node (lf 123705863938193) (lf 1026932874555457612) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369674949) (lf 981879282806915112) (lf 15369674949) (lf 15369674949)) (node (lf 123710025113761) (lf 7822284280641524072506) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244383) (lf 118760812511306) (lf 3244383) (lf 3244383)))) (node (node (node (lf 95118293082253) (lf 125353654517784) (lf 8781397857995132813332) (lf 95118293082253)) (node (lf 3288703013) (lf 7113867288) (lf 3288703013) (lf 3288703013)) (node (lf 7449731147) (lf 981879282806980652) (lf 7449731147) (lf 7449731147)) (node (lf 1974505) (lf 8855473095452583051340) (lf 1974505) (lf 1974505))) (node (node (lf 46732801187861) (lf 94567060111404) (lf 7305658335394219212826) (lf 46732801187861)) (node (lf 12550856883) (lf 1008922871206674456) (lf 12550856883) (lf 12550856883)) (node (lf 121510599237829) (lf 981884780365135924) (lf 121510599237829) (lf 121510599237829)) (node (lf 1949918) (lf 90169885884436) (lf 1949918) (lf 1949918))) (node (node (lf 2214830101) (lf 981884780365135883) (lf 8781541985277836836906) (lf 2214830101)) (node (lf 12953575599) (lf 7896026204447548293148) (lf 12953575599) (lf 12953575599)) (node (lf 990912328639266970) (lf 7896044233139708969014) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391803) (lf 93469628776486) (lf 3391803) (lf 3391803))) (node (node (lf 11476967587) (lf 1080980466318344199) (lf 11476967587) (lf 11476967587)) (node (lf 15503909063) (lf 837769590141796392) (lf 15503909063) (lf 15503909063)) (node (lf 7181459491) (lf 8486457139288823463994) (lf 7181459491) (lf 7181459491)) (node (lf 3424615) (lf 7674512144379207122956) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 548869) (lf 3457387) (lf 7453160222693544607756) (lf 548869)) (node (lf 15235080355) (lf 1008923970718318603) (lf 15235080355) (lf 15235080355)) (node (lf 14564335815) (lf 1026920777309929512) (lf 14564335815) (lf 14564335815)) (node (lf 15504007331) (lf 8412679170193105797178) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552835717) (lf 131948911722503) (lf 882806691967041556) (lf 112711552835717)) (node (lf 97318390292621) (lf 864785690750451736) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 1080958476085526572) (lf 14027448519) (lf 14027448519)) (node (lf 1630361895557480490) (lf 963886875604074580) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 954848892909928580) (lf 864785695515344940) (lf 7453250302382673575962) (lf 954848892909928580)) (node (lf 837769598262853778) (lf 981902372551442456) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 972894631594852500) (lf 1080963973643681844) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162371) (lf 104463537258516) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230805) (lf 1035927979182309430) (lf 936856486981271620) (lf 121506572230805)) (node (lf 12819325103) (lf 8855256896282189807644) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 8855274924974350483510) (lf 14832853149) (lf 14832853149)) (node (lf 3277119) (lf 111061815083046) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597575) (lf 3473779) (lf 8560009903114404757516) (lf 1597575)) (node (lf 125355399856260) (lf 1035951066443415563) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291179273090748661770) (lf 963875879145439272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307497435301) (lf 7896125303430559924288) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1433739) (lf 954848891969896476) (lf 6493974572352735019030) (lf 1433739)) (node (lf 3288719399) (lf 119852807651352) (lf 3288719399) (lf 3288719399)) (node (lf 12396716465226540220432) (lf 8486340038001930223660) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16040911023) (lf 1080980466318524500) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145171) (lf 100064618266676) (lf 8560036937906308562980) (lf 118209782145171)) (node (lf 105015777091735) (lf 126450951569432) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976533143) (lf 1026926274868150324) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244303) (lf 107762206408726) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 1035930178205564986) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 8855301932278463594524) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162911) (lf 7896161326730020814902) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293515) (lf 108863462883376) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221601413) (lf 94567060045848) (lf 6124994653782087483412) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 85764591550488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495239061920104460) (lf 1035944469373550632) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 128108608643239) (lf 8412697187890150195264) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 11879456909) (lf 100064618266664) (lf 6494019608349008805910) (lf 11879456909)) (node (lf 16040452263) (lf 864793387331960856) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 8486421102795223040044) (lf 1728595) (lf 1728595)) (node (lf 132507057856721) (lf 8855464095949909688410) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 50029859676187) (lf 117657073008692) (lf 6494019617145101828134) (lf 50029859676187)) (node (lf 105015911276699) (lf 1080949679992406044) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384981) (lf 1035944469373550644) (lf 14564384981) (lf 14564384981)) (node (lf 3211559) (lf 114359544709146) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 1035933476472012864) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 8412724189696705167388) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457315920) (lf 8412724203990356328502) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490135) (lf 127556100358206) (lf 3490135) (lf 3490135)))) (node (node (node (lf 614411) (lf 116557561364504) (lf 6493992585651732906004) (lf 614411)) (node (lf 783720904639398026) (lf 3489988632) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707800064226900869260) (lf 1035953265466703912) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454243881) (lf 8855392030659290234956) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14161240211) (lf 123151745089547) (lf 8560226081394077073430) (lf 14161240211)) (node (lf 132503030833297) (lf 105560230330392) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734814781461) (lf 8486511174787770613804) (lf 46734814781461) (lf 46734814781461)) (node (lf 15168323762) (lf 96766418878476) (lf 15168323762) (lf 15168323762))) (node (node (lf 8043492070650799079562) (lf 9329000500) (lf 7674755353052736733222) (lf 8043492070650799079562)) (node (lf 434205) (lf 954848888547082268) (lf 434205) (lf 434205)) (node (lf 12765570287405265141786) (lf 123152416636980) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375413) (lf 96768029491236) (lf 3375413) (lf 3375413))) (node (node (lf 1008911880453079196) (lf 963886877550231636) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125907840311429) (lf 102258474123304) (lf 125907840311429) (lf 125907840311429)) (node (lf 1013431976714698912) (lf 8486367067296275890234) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473761) (lf 130855843250256) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 6272586616372495335436) (lf 548875)) (node (lf 1351717) (lf 1035945568885194763) (lf 1351717) (lf 1351717)) (node (lf 15638077637) (lf 864793387331960872) (lf 15638077637) (lf 15638077637)) (node (lf 57731139264549) (lf 981886980462428218) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 7527046280383705464964) (lf 85764591550475) (lf 7453367392674450538516) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 981879282806915096) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 7822239236948668891180) (lf 14966972619) (lf 14966972619)) (node (lf 15906676941) (lf 8486484175180238897236) (lf 15906676941) (lf 15906676941))) (node (node (lf 116558702747780) (lf 954857684640038923) (lf 6125057710773940551712) (lf 116558702747780)) (node (lf 34638307680295) (lf 1080981565829988376) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106587207) (lf 963872580610506804) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293443) (lf 114359142055956) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682637) (lf 864793392365174842) (lf 8781560015069509140550) (lf 121506840682637)) (node (lf 7084410014100092207262) (lf 7896044218846057807900) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832804045) (lf 8043645207327418089526) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 127554489745446) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3187075) (lf 6272640659568023879692) (lf 1335443)) (node (lf 30239724216359) (lf 1035953265466703883) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416439491) (lf 1080969471201902632) (lf 120410416439491) (lf 120410416439491)) (node (lf 1062975421309026468) (lf 8265096213702441074752) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1695879) (lf 981870486713761803) (lf 8560009908611962896406) (lf 1695879)) (node (lf 4228243499) (lf 7113965592) (lf 4228243499) (lf 4228243499)) (node (lf 16174948559) (lf 7896071249239915102252) (lf 16174948559) (lf 16174948559)) (node (lf 62129856716849) (lf 8855419057754612645974) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 963870385950048390) (lf 102258474123275) (lf 7231889378995314442276) (lf 963870385950048390)) (node (lf 855785096552530070) (lf 85765396955164) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 999917878962077846) (lf 954875276826345524) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3211543) (lf 118757322850326) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 918839882200645643) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 8855355975473992138780) (lf 13356277955) (lf 13356277955)) (node (lf 14967070935) (lf 8486457137089800208438) (lf 14967070935) (lf 14967070935)) (node (lf 3178833) (lf 122057602613296) (lf 3178833) (lf 3178833)))) (node (node (node (lf 882795696851353733) (lf 100064618266648) (lf 6272586620770541846548) (lf 882795696851353733)) (node (lf 57727649128485) (lf 837755296490422296) (lf 57727649128485) (lf 57727649128485)) (node (lf 121509793849541) (lf 1008923970718318632) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407143526599) (lf 8412724209487914467392) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14027202705) (lf 105562176487464) (lf 8560081966206000955414) (lf 14027202705)) (node (lf 35737416605737) (lf 981886979388424216) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430150867) (lf 8265096202707324796972) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919587504) (lf 8855464099248444571744) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 85231410240267290920763402) (lf 123154362794036) (lf 8781415882289246978086) (lf 85231410240267290920763402)) (node (lf 104466155454618) (lf 7084324429206577840156) (lf 104466155454618) (lf 104466155454618)) (node (lf 1777879) (lf 1008923970718318644) (lf 1777879) (lf 1777879)) (node (lf 3408169) (lf 96767761055776) (lf 3408169) (lf 3408169))) (node (node (lf 53328528744465) (lf 1080969472745799744) (lf 53328528744465) (lf 53328528744465)) (node (lf 14295802051) (lf 94561490010152) (lf 14295802051) (lf 14295802051)) (node (lf 12986944728738332016672) (lf 8486529194683838267446) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3277145) (lf 127556503011396) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1663115) (lf 119852807421963) (lf 7674584206371291693076) (lf 1663115)) (node (lf 1417261) (lf 112155286634520) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 131948912394280) (lf 1695823) (lf 1695823)) (node (lf 15638257893) (lf 8412697194487219961932) (lf 15638257893) (lf 15638257893))) (node (node (lf 46730922074131) (lf 125353654517800) (lf 7305631313796454940698) (lf 46730922074131)) (node (lf 1080961229026328720) (lf 1008918473160097816) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531270608053633044) (lf 8855473077860397006892) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 15638143161) (lf 111060070252556) (lf 15638143161) (lf 15638143161))) (node (node (lf 1286173) (lf 837769595577647158) (lf 8560226090190170095654) (lf 1286173)) (node (lf 11732417495893935505438) (lf 1026906483658752028) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245066955) (lf 1080989262411497524) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522869) (lf 108862657576996) (lf 3522869) (lf 3522869))) (node (node (lf 1335331) (lf 1008922873824018516) (lf 1335331) (lf 1335331)) (node (lf 12027664488512300269574) (lf 117653515960360) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 6913040483) (lf 7896125300132025040954) (lf 6913040483) (lf 6913040483)) (node (lf 3391845) (lf 127558247841886) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 8191048000041778364428) (lf 1106053)) (node (lf 55528894308389) (lf 1008926169741606923) (lf 55528894308389) (lf 55528894308389)) (node (lf 127557309087940) (lf 981886979388424232) (lf 127557309087940) (lf 127557309087940)) (node (lf 1603336999258325028) (lf 1008908578226700346) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385035) (lf 85765396856843) (lf 8560199058696801173524) (lf 385035)) (node (lf 130303739076749) (lf 94565113888792) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 8855256905078282829868) (lf 16040845519) (lf 16040845519)) (node (lf 1957999) (lf 8486511196778003169364) (lf 1957999) (lf 1957999))) (node (node (lf 30238650343447) (lf 1026915279751708683) (lf 7674584212968361459744) (lf 30238650343447)) (node (lf 11437512784544503578662) (lf 1080983764853276696) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232641372183) (lf 1035930175722176564) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 84672461881366) (lf 3547567) (lf 3547567))) (node (node (lf 990879889489084556) (lf 963872583899070522) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691389105) (lf 837755299711893532) (lf 106115691389105) (lf 106115691389105)) (node (lf 1826911) (lf 8855301946572114755638) (lf 1826911) (lf 1826911)) (node (lf 3162439) (lf 108863060230186) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 100064618266635) (lf 828759097855049740) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 1080989262411497483) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981896882577490058) (lf 1008918473160097832) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61029942616103) (lf 8855392024062220468288) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7600842271574581133446) (lf 1035913685531148316) (lf 828752501456273430) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 954863182198259736) (lf 11879702699) (lf 11879702699)) (node (lf 14027432081) (lf 8486367059599694495788) (lf 14027432081) (lf 14027432081)) (node (lf 1657386792661942320) (lf 8486529212276024311894) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 48929945346069) (lf 105562444922932) (lf 7305703376888051138596) (lf 48929945346069)) (node (lf 12953526455) (lf 918820090991149084) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603545) (lf 1026932871938015284) (lf 48934106603545) (lf 48934106603545)) (node (lf 3424537) (lf 87971265249306) (lf 3424537) (lf 3424537))) (node (node (lf 12819112095) (lf 963875882433953856) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 8412670146501176623132) (lf 13624729795) (lf 13624729795)) (node (lf 14967038159) (lf 8265105215404137693238) (lf 14967038159) (lf 14967038159)) (node (lf 3391829) (lf 13289062470) (lf 3391829) (lf 3391829)))) (node (node (node (lf 581639) (lf 102263909990424) (lf 6125039689778361270292) (lf 581639)) (node (lf 58827831877675) (lf 963856087935844376) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323589) (lf 1080981565829988392) (lf 130306155323589) (lf 130306155323589)) (node (lf 1071984270166999238) (lf 1026926275271098432) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 10134659219) (lf 112159514787880) (lf 7969849206241004863510) (lf 10134659219)) (node (lf 62126769446953) (lf 102261695397912) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698602707) (lf 8043744281021662281772) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 1080989262411546724) (lf 974899) (lf 974899))) (node (node (lf 120407194837147) (lf 125353386082356) (lf 7969849215037097885734) (lf 120407194837147)) (node (lf 532539) (lf 8264916049926136627228) (lf 532539) (lf 532539)) (node (lf 1843417) (lf 1080981565829988404) (lf 1843417) (lf 1843417)) (node (lf 3195179) (lf 108862389141536) (lf 3195179) (lf 3195179))) (node (node (lf 123705863954589) (lf 981896874993221643) (lf 123705863954589) (lf 123705863954589)) (node (lf 14295867589) (lf 918828887084204072) (lf 14295867589) (lf 14295867589)) (node (lf 123710025212065) (lf 8855473083357955145782) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473755) (lf 127556637229126) (lf 3473755) (lf 3473755)))) (node (node (node (lf 81000833945388945089052676) (lf 123154631229464) (lf 828753600833699860) (lf 81000833945388945089052676)) (node (lf 3020251173) (lf 123151745089560) (lf 3020251173) (lf 3020251173)) (node (lf 7449747535) (lf 918828887084269612) (lf 7449747535) (lf 7449747535)) (node (lf 16175145189) (lf 1026932872340865100) (lf 16175145189) (lf 16175145189))) (node (node (lf 29138736029701) (lf 9329000488) (lf 6272631660065350516762) (lf 29138736029701)) (node (lf 3691421747) (lf 1080976068271767576) (lf 3691421747) (lf 3691421747)) (node (lf 121510330785989) (lf 918834384642424884) (lf 121510330785989) (lf 121510330785989)) (node (lf 1941725) (lf 82473304375316) (lf 1941725) (lf 1941725))) (node (node (lf 15944730714125) (lf 954863182198259723) (lf 7674638261661448142890) (lf 15944730714125)) (node (lf 106115691405471) (lf 6863008536317934354460) (lf 106115691405471) (lf 106115691405471)) (node (lf 999920078253867210) (lf 7084387493895012302902) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3473719) (lf 122056797306916) (lf 3473719) (lf 3473719))) (node (node (lf 6644097059) (lf 1035944471588290644) (lf 6644097059) (lf 6644097059)) (node (lf 14430036163) (lf 126450682724392) (lf 14430036163) (lf 14430036163)) (node (lf 6913024067) (lf 8043735281518988918842) (lf 6913024067) (lf 6913024067)) (node (lf 3539301) (lf 7231790286609372577804) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1597573) (lf 3506545) (lf 6272613637970259607564) (lf 1597573)) (node (lf 125905692565667) (lf 1080983764853276683) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 102261695397928) (lf 1663051) (lf 1663051)) (node (lf 125909316706469) (lf 8855464078357723643962) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1302673) (lf 837755301926486044) (lf 8781695095570539806740) (lf 1302673)) (node (lf 1062944631225090188) (lf 105557411659800) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 7896044227642150830124) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 1026937270387376212) (lf 16175194343) (lf 16175194343))) (node (node (lf 84023517438318590189256710) (lf 94565113888779) (lf 6272640672762163413028) (lf 84023517438318590189256710)) (node (lf 105015777091763) (lf 1080987063388209176) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441748119) (lf 954868679756480564) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293453) (lf 93468555034646) (lf 3293453) (lf 3293453))) (node (node (lf 2214846491) (lf 1008908577555300363) (lf 2214846491) (lf 2214846491)) (node (lf 106115624272048) (lf 8043645193033766928412) (lf 106115624272048) (lf 106115624272048)) (node (lf 12913148743045081579550) (lf 8265060179407863906358) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3293511) (lf 122057199960106) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483200005) (lf 85763786211339) (lf 7969903243938975268876) (lf 2483200005)) (node (lf 819750800901554310) (lf 1080990361923141643) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921869) (lf 963886874261880872) (lf 44535388921869) (lf 44535388921869)) (node (lf 108203214782563847118798886) (lf 8486466149786613104704) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957261) (lf 94567328481320) (lf 6272640665065582018582) (lf 5435957261)) (node (lf 11745452199) (lf 1026920777309929496) (lf 11745452199) (lf 11745452199)) (node (lf 15101206673) (lf 7896125292435443646508) (lf 15101206673) (lf 15101206673)) (node (lf 132507192107185) (lf 8855473100950141190230) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10330573015638421454868) (lf 116553870114827) (lf 7969849213937586257956) (lf 10330573015638421454868)) (node (lf 34638576115755) (lf 1008892084880736284) (lf 34638576115755) (lf 34638576115755)) (node (lf 1549287205854937112) (lf 963886874261880884) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3244315) (lf 96767358402586) (lf 3244315) (lf 3244315))) (node (node (lf 14966579355) (lf 1008911878707740736) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 8043744272225569259548) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018385) (lf 8855401025763917086774) (lf 53332690018385) (lf 53332690018385)) (node (lf 3539285) (lf 14899675230) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1138699) (lf 112159514787864) (lf 7969714097152671875092) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 1035913683047514136) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 1026943867054456872) (lf 121509793800333) (lf 121509793800333)) (node (lf 1071983720075411622) (lf 8043735291414593568844) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10403111059) (lf 117657073008680) (lf 7969885235038023893014) (lf 10403111059)) (node (lf 132503030849709) (lf 981890277923356696) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569875) (lf 8265123224305089069100) (lf 14698569875) (lf 14698569875)) (node (lf 1666396739890462770) (lf 87970325725196) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 102815008776339) (lf 126450682724363) (lf 7453376409769309945894) (lf 102815008776339)) (node (lf 532533) (lf 819740897712701468) (lf 532533) (lf 532533)) (node (lf 1558297154224275530) (lf 119853881704500) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522861) (lf 122056528871456) (lf 3522861) (lf 3522861))) (node (node (lf 123708011454621) (lf 1035940071326973963) (lf 123708011454621) (lf 123708011454621)) (node (lf 14295801989) (lf 1008900880973791272) (lf 14295801989) (lf 14295801989)) (node (lf 123709890896033) (lf 7896071256936496496698) (lf 123709890896033) (lf 123709890896033)) (node (lf 3318163) (lf 122059347443786) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112710479126669) (lf 126452897726488) (lf 6494019607249497178132) (lf 112710479126669)) (node (lf 26941055082509) (lf 131948911853592) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1008900880973856812) (lf 6375989319) (lf 6375989319)) (node (lf 61030076604459) (lf 8043744303011894837332) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46732801122309) (lf 94561490010123) (lf 7453232287984164061210) (lf 46732801122309)) (node (lf 12282388643) (lf 1026937269984591896) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 1008906378532012084) (lf 119311307415701) (lf 119311307415701)) (node (lf 1949886) (lf 91269397528596) (lf 1949886) (lf 1949886))) (node (node (lf 88521223397525) (lf 1008906381149601846) (lf 7674755355251759988778) (lf 88521223397525)) (node (lf 12953575583) (lf 8043600157037493141532) (lf 12953575583) (lf 12953575583)) (node (lf 999919527894007962) (lf 8043618185729653817398) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522875) (lf 96768163708966) (lf 3522875) (lf 3522875))) (node (node (lf 12013838499) (lf 1080980466318344203) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 918834384642424872) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504023779) (lf 954865382698156090) (lf 15504023779) (lf 15504023779)) (node (lf 3457383) (lf 7969660049559096819724) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 548871) (lf 3506539) (lf 7674521151578461880332) (lf 548871)) (node (lf 12013887651) (lf 1026938371845161046) (lf 12013887651) (lf 12013887651)) (node (lf 15638077639) (lf 1035927976698888232) (lf 15638077639) (lf 15638077639)) (node (lf 1035953273856082082) (lf 8486466146488078221370) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 112711552966797) (lf 131950455947288) (lf 891813891221798932) (lf 112711552966797)) (node (lf 130304007577771) (lf 918828887084204056) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966989007) (lf 6863008545114027376684) (lf 14966989007) (lf 14966989007)) (node (lf 16175177957) (lf 8855401042256591503444) (lf 16175177957) (lf 16175177957))) (node (node (lf 116558702747794) (lf 864785690750451723) (lf 7674611231267590848538) (lf 116558702747794)) (node (lf 3557072917) (lf 1026938369496236056) (lf 3557072917) (lf 3557072917)) (node (lf 990909030104334484) (lf 864793387331960884) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3195139) (lf 107762072190996) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230797) (lf 1080963975187660854) (lf 936859785516154954) (lf 121506572230797)) (node (lf 12819325087) (lf 7084387479601361141788) (lf 12819325087) (lf 12819325087)) (node (lf 15101305045) (lf 7527136373262611120182) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 114360350015526) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3506547) (lf 6272631652368769122316) (lf 1204363)) (node (lf 125355869642884) (lf 1035951068926492768) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291233317385855918090) (lf 981890277923356712) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1062977070778040516) (lf 8043699256020504772672) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1695883) (lf 954848888546885643) (lf 828750302432985110) (lf 1695883)) (node (lf 4228259887) (lf 123151745187864) (lf 4228259887) (lf 4228259887)) (node (lf 14027448525) (lf 8855274919476792344620) (lf 14027448525) (lf 14027448525)) (node (lf 1080995317645164718) (lf 8265123247394833252438) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 118209782210711) (lf 100059182432267) (lf 6494019616045590200356) (lf 118209782210711)) (node (lf 101717107859607) (lf 1080990361923141656) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917878962176198) (lf 1035933474257109044) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3260687) (lf 108861718052886) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 102261695397899) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 7822338307344378200092) (lf 5033730115) (lf 5033730115)) (node (lf 15101321423) (lf 8043735279319965663286) (lf 15101321423) (lf 15101321423)) (node (lf 3375437) (lf 111062486171696) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11074183301) (lf 9060122648) (lf 7969669061156398088212) (lf 11074183301)) (node (lf 26940786663461) (lf 774704900767711256) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495237412451287052) (lf 116555346772008) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407277777095) (lf 8486484164185122619456) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14026940557) (lf 100059182333963) (lf 7453250300183650320406) (lf 14026940557)) (node (lf 16040583343) (lf 918836583665713176) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 8855355984270085161004) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856689) (lf 1080983764853407834) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 50029725442067) (lf 119855827861556) (lf 828755801064947750) (lf 50029725442067)) (node (lf 105015911211163) (lf 774704901304713244) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384981) (lf 116555346772020) (lf 14564384981) (lf 14564384981)) (node (lf 3227943) (lf 118757591285786) (lf 3227943) (lf 3227943))) (node (node (lf 35736342732825) (lf 1035933474257109003) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042021381) (lf 8486511165991677591580) (lf 55531042021381) (lf 55531042021381)) (node (lf 12986944728738332016672) (lf 8486511180285328752694) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3539287) (lf 111063828348996) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1155211) (lf 117656804573208) (lf 7010501419716539875348) (lf 1155211)) (node (lf 837765199746654346) (lf 100059182333976) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8707854109071898132620) (lf 1080989262411497512) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454227497) (lf 8412679180088710447180) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7748434236364146507923) (lf 123154631229480) (lf 8781623039076013375510) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 1080969471201902616) (lf 132504104607889) (lf 132504104607889)) (node (lf 48933972254741) (lf 1008900881645305900) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798679) (lf 12349177868) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618172539944263818) (lf 131948911951883) (lf 7969903258232626429990) (lf 8043618172539944263818)) (node (lf 368669) (lf 963856087936040988) (lf 368669) (lf 368669)) (node (lf 122610379350227) (lf 1080987063388209204) (lf 122610379350227) (lf 122610379350227)) (node (lf 3391797) (lf 12349374500) (lf 3391797) (lf 3391797))) (node (node (lf 8265006124671624773776) (lf 963886874261880843) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377182341) (lf 105557411659816) (lf 125908377182341) (lf 125908377182341)) (node (lf 1013431976446263456) (lf 864793390150582330) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3490145) (lf 122060286967896) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548883) (lf 3309935) (lf 7305604284502109274124) (lf 548883)) (node (lf 55528894275619) (lf 1035945571368353878) (lf 55528894275619) (lf 55528894275619)) (node (lf 15638143173) (lf 918836583665713192) (lf 15638143173) (lf 15638143173)) (node (lf 57731139018789) (lf 8855419042361449857082) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7527046286980976582794) (lf 774704900767711243) (lf 7674728321559367811092) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 1008900880973791256) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 7896026213243641315372) (lf 16040714443) (lf 16040714443)) (node (lf 15906676909) (lf 981901274113589332) (lf 15906676909) (lf 15906676909))) (node (node (lf 1237015) (lf 981879282806915083) (lf 7010501426313609642016) (lf 1237015)) (node (lf 34638307581975) (lf 1026940568519524376) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 981886979388424244) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 118757188632596) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 954865384644313146) (lf 121506572181645) (lf 121506572181645)) (node (lf 1581121) (lf 8043618171436002656284) (lf 1581121) (lf 1581121)) (node (lf 14832803997) (lf 8265006136212335362102) (lf 14832803997) (lf 14832803997)) (node (lf 3178821) (lf 130853024677926) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597587) (lf 3219847) (lf 7305658327697637818380) (lf 1597587)) (node (lf 56628003282983) (lf 1035953267949748324) (lf 56628003282983) (lf 56628003282983)) (node (lf 8043708269824413548682) (lf 954875276826345512) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1062977070777794724) (lf 8412670166292385923136) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1433759) (lf 1008892084880637963) (lf 6125057705276382412822) (lf 1433759)) (node (lf 7449468971) (lf 131948911951896) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353743) (lf 8043645201829859950636) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 8412724221582542372950) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963870386419851398) (lf 102263909990452) (lf 7453250307880231714852) (lf 963870386419851398)) (node (lf 828762948696850582) (lf 819740897712603164) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 999917328870719638) (lf 963882476215304244) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3227927) (lf 122055857782806) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 954868683179196480) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 7896161312436369653788) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099679) (lf 954863183674900534) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244369) (lf 127555160834096) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1105927) (lf 100059182202891) (lf 7305604288900155785236) (lf 1105927)) (node (lf 10920940892388331929636) (lf 864776894657298456) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 130305886871749) (lf 1026938369496236072) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407143526567) (lf 8486511185782886891584) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 936845490254913676) (lf 105562444922920) (lf 909828289865531414) (lf 936845490254913676)) (node (lf 62125695672361) (lf 1008908577555300376) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698586323) (lf 8412670155297269645356) (lf 14698586323) (lf 14698586323)) (node (lf 1085498367919390896) (lf 1035951066711900256) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 85232590831888008332066826) (lf 123151745187851) (lf 7305703377987562766374) (lf 85232590831888008332066826)) (node (lf 104466155389082) (lf 7822194192156302082076) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101272277) (lf 1026938369496236084) (lf 15101272277) (lf 15101272277)) (node (lf 3457321) (lf 12349341728) (lf 3457321) (lf 3457321))) (node (node (lf 53330676293657) (lf 1080969471201902603) (lf 53330676293657) (lf 53330676293657)) (node (lf 15369543875) (lf 819749693805658152) (lf 15369543875) (lf 15369543875)) (node (lf 1585320401054597152) (lf 1026920777712959542) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359067) (lf 114362497499206) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1155085) (lf 119856096296984) (lf 7969732111551181389844) (lf 1155085)) (node (lf 26941055131685) (lf 116553870016536) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 819749693805723692) (lf 5436465227) (lf 5436465227)) (node (lf 16175145191) (lf 8412724216084984234060) (lf 16175145191) (lf 16175145191))) (node (node (lf 46732801122323) (lf 126452897726504) (lf 7453205266386399789082) (lf 46732801122323)) (node (lf 1080969475564880016) (lf 1026932871938015256) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1531272257522401300) (lf 1080958476085968940) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1900760) (lf 114358605185036) (lf 1900760) (lf 1900760))) (node (node (lf 18143888236565) (lf 864791193073483830) (lf 8191327237512327004198) (lf 18143888236565)) (node (lf 11732412989545260630046) (lf 1035913683047710748) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245066907) (lf 126450951569460) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359031) (lf 111061680865316) (lf 3359031) (lf 3359031))) (node (node (lf 2617548835) (lf 1008922874092453972) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 119852807651368) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181475939) (lf 8265060181606887161914) (lf 7181475939) (lf 7181475939)) (node (lf 3424613) (lf 130857453863016) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 8559982881516640485388) (lf 1138821)) (node (lf 55528894341157) (lf 1026940568519524363) (lf 55528894341157) (lf 55528894341157)) (node (lf 127557845958852) (lf 1008908577555300392) (lf 127557845958852) (lf 127557845958852)) (node (lf 1603338648727093284) (lf 8855446063959214129210) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 81605370723245044590002182) (lf 85771235524636) (lf 8560226080294565445652) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 1080958476085461016) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 7084387488397454164012) (lf 1712209) (lf 1712209)) (node (lf 62129856929895) (lf 1008922871877861460) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 47830836387863) (lf 1026915282369413164) (lf 8560036935707285307424) (lf 47830836387863)) (node (lf 11437512784544503578646) (lf 1026943867054456856) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151174) (lf 102261695397940) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178765) (lf 87970996813846) (lf 3178765) (lf 3178765))) (node (node (lf 990878240020267148) (lf 963872584167505978) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691389089) (lf 8855274910680699322396) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690034775) (lf 7822338321638029361206) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211591) (lf 111062083518506) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409392645) (lf 126452897726475) (lf 882806691430170636) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 1080989264223535204) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982089117834) (lf 1026932871938015272) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 57731273252903) (lf 8043744292016778559552) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1187857) (lf 85769020735499) (lf 7674584207470803320854) (lf 1187857)) (node (lf 11879702695) (lf 963870381587218456) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353741) (lf 864785693569187884) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792259289136) (lf 1026938369899003990) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 48930482233367) (lf 112155286732811) (lf 7453277329477995986980) (lf 48930482233367)) (node (lf 12886417590) (lf 954848888546983964) (lf 12886417590) (lf 12886417590)) (node (lf 53332287348761) (lf 1035940071326974004) (lf 53332287348761) (lf 53332287348761)) (node (lf 3490073) (lf 90170288537626) (lf 3490073) (lf 3490073))) (node (node (lf 14966595743) (lf 981890280943468608) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 8486457122796149047324) (lf 14161600707) (lf 14161600707)) (node (lf 14967038111) (lf 8412679167994082541622) (lf 14967038111) (lf 14967038111)) (node (lf 3424597) (lf 13557497930) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1237127) (lf 105562176487448) (lf 6272613642368306118676) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 981870486713761816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 1008926169741606952) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071984270166999206) (lf 8855464081656258527296) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 10403094675) (lf 116557292929064) (lf 8191210135125922136086) (lf 10403094675)) (node (lf 91880723694654925561987088) (lf 1080966172666970136) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430134467) (lf 8412679162496524402732) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 81373255860236) (lf 811091) (lf 811091))) (node (node (lf 102814874558611) (lf 125351036878859) (lf 7674728331454972461094) (lf 102814874558611)) (node (lf 483381) (lf 8412490002516081475612) (lf 483381) (lf 483381)) (node (lf 1794139) (lf 1008926169741606964) (lf 1794139) (lf 1794139)) (node (lf 3260715) (lf 111061412429856) (lf 3260715) (lf 3260715))) (node (node (lf 123708011454623) (lf 1026932874287022156) (lf 123708011454623) (lf 123708011454623)) (node (lf 15369609413) (lf 954857684640038952) (lf 15369609413) (lf 15369609413)) (node (lf 123710025179345) (lf 1080963973644107830) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490139) (lf 130855172161606) (lf 3490139) (lf 3490139)))) (node (node (node (lf 81000834017446539126980612) (lf 125353386082328) (lf 7969741118750436147220) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 125351036780568) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 954857684640104492) (lf 5302214727) (lf 5302214727)) (node (lf 16175145189) (lf 8855464088253328293964) (lf 16175145189) (lf 16175145189))) (node (node (lf 46730922074117) (lf 131950455947304) (lf 6493992588950267789338) (lf 46730922074117)) (node (lf 3959857203) (lf 963886874261880856) (lf 3959857203) (lf 3959857203)) (node (lf 121510330785941) (lf 954863182198259764) (lf 121510330785941) (lf 121510330785941)) (node (lf 1933532) (lf 84672327663636) (lf 1933532) (lf 1933532))) (node (node (lf 1946378261) (lf 954863185889493046) (lf 7453340383171314171946) (lf 1946378261)) (node (lf 12953575611) (lf 7527091322972686172188) (lf 12953575611) (lf 12953575611)) (node (lf 999920078253867162) (lf 7527109351664846848054) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3506487) (lf 127554355527716) (lf 3506487) (lf 3506487))) (node (node (lf 3422904355) (lf 1035944469373550603) (lf 3422904355) (lf 3422904355)) (node (lf 14430101703) (lf 7113965608) (lf 14430101703) (lf 14430101703)) (node (lf 6913024035) (lf 8265096210403906191418) (lf 6913024035) (lf 6913024035)) (node (lf 3359079) (lf 7305577262904345001996) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1138823) (lf 3359091) (lf 7305631306099873546252) (lf 1138823)) (node (lf 125905692565637) (lf 1026943869403299936) (lf 125905692565637) (lf 125905692565637)) (node (lf 50032947060803) (lf 1080966172666970152) (lf 50032947060803) (lf 50032947060803)) (node (lf 130307766132933) (lf 1035930175990972474) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1433745) (lf 864776899422322716) (lf 7010456384819777716246) (lf 1433745)) (node (lf 1062946280693858444) (lf 112155286732824) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750395921) (lf 8043618180232095678508) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194319) (lf 8855464092651374805076) (lf 16175194319) (lf 16175194319))) (node (node (lf 84023517546408279848181766) (lf 1080958477629521964) (lf 6494001601647080685604) (lf 84023517546408279848181766)) (node (lf 101717107957927) (lf 1035953265466703896) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881943) (lf 963875879145439284) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326221) (lf 96767089967126) (lf 3326221) (lf 3326221))) (node (node (lf 2214846487) (lf 1026922976333217803) (lf 2214846487) (lf 2214846487)) (node (lf 106115624272032) (lf 8412580074508629049372) (lf 106115624272032) (lf 106115624272032)) (node (lf 123710025195735) (lf 8412634131997808754742) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162443) (lf 127554758180906) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630814725) (lf 85771235328024) (lf 5682272796012252938260) (lf 4630814725)) (node (lf 1035923583015338118) (lf 1080990363735162982) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 981901273039798312) (lf 42336231399437) (lf 42336231399437)) (node (lf 108203214755541699262988326) (lf 963875880487796800) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 3288604689) (lf 9060122664) (lf 828753600967917590) (lf 3288604689)) (node (lf 12819226795) (lf 1035927976698888216) (lf 12819226795) (lf 12819226795)) (node (lf 16174948497) (lf 8043699245025388494892) (lf 16174948497) (lf 16174948497)) (node (lf 132507192074449) (lf 1080981565830152278) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1261056275853262868) (lf 116557561364532) (lf 7674728330355460833316) (lf 1261056275853262868)) (node (lf 34638576050203) (lf 1026906483658653724) (lf 34638576050203) (lf 34638576050203)) (node (lf 1549291054346977304) (lf 981901273039798324) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3277083) (lf 12349292570) (lf 3277083) (lf 3277083))) (node (node (lf 12819095703) (lf 1008911876090232843) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 8412679153700431380508) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 8265123229802647207990) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359063) (lf 15973417070) (lf 3359063) (lf 3359063)))) (node (node (node (lf 106507) (lf 116553869885447) (lf 8560009907512451268628) (lf 106507)) (node (lf 96218878664867) (lf 85769020735512) (lf 96218878664867) (lf 96218878664867)) (node (lf 130305886822541) (lf 1035951066443415592) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908841) (lf 8265096220299510841420) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 119855827861544) (lf 7969903249436533407766) (lf 12013723795)) (node (lf 132504104607919) (lf 1008911876090232856) (lf 132504104607919) (lf 132504104607919)) (node (lf 8043744303020015894674) (lf 8412697176895033917484) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 90169349013516) (lf 1859795) (lf 1859795))) (node (node (lf 120409073901723) (lf 126453166161972) (lf 7674737338654227218470) (lf 120409073901723)) (node (lf 532525) (lf 837755296490618908) (lf 532525) (lf 532525)) (node (lf 1558297154224275482) (lf 1080983764853276724) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178801) (lf 127554087092256) (lf 3178801) (lf 3178801))) (node (node (lf 123708011454609) (lf 1035940073810214988) (lf 123708011454609) (lf 123708011454609)) (node (lf 15369543813) (lf 1026915279751708712) (lf 15369543813) (lf 15369543813)) (node (lf 123709622460577) (lf 8043645209526441345082) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375457) (lf 118761215164496) (lf 3375457) (lf 3375457)))) (node (node (node (lf 112711552868493) (lf 126453166161944) (lf 7674611227969055965204) (lf 112711552868493)) (node (lf 3020201997) (lf 94561490010136) (lf 3020201997) (lf 3020201997)) (node (lf 7449731143) (lf 1026915279751774252) (lf 7449731143) (lf 7449731143)) (node (lf 1630363545429098570) (lf 8265105231896812109908) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 117108525670547) (lf 94567328546860) (lf 7969741122048971030554) (lf 117108525670547)) (node (lf 12282388627) (lf 1035944469373550616) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 1026920777309929524) (lf 121510330671253) (lf 121510330671253)) (node (lf 1818814) (lf 93468420816916) (lf 1818814) (lf 1818814))) (node (node (lf 88521223397517) (lf 1008906378532012043) (lf 8191264189316566958122) (lf 88521223397517)) (node (lf 105015911309487) (lf 8264961085922410414108) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305051) (lf 8264979114614571089974) (lf 15101305051) (lf 15101305051)) (node (lf 3162431) (lf 12349390886) (lf 3162431) (lf 3162431))) (node (node (lf 15235063971) (lf 1080980468130512980) (lf 15235063971) (lf 15235063971)) (node (lf 14027382981) (lf 954863182198259752) (lf 14027382981) (lf 14027382981)) (node (lf 15369789635) (lf 8855392020763685584954) (lf 15369789635) (lf 15369789635)) (node (lf 3359083) (lf 8559955859918876213260) (lf 3359083) (lf 3359083)))))))
set_option maxRecDepth 524288 in
private def p34185 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8de0298236846b014c11a412180a2048208ec0510239047e028811e88470194211442780ca109a03ac05f00e91fbe24e844284bb018c12e425b80c6096a3dbc82b0f6d1fa641587fa8f8720ac3e1477390561dca39ac82b0e691e7e41587ee8e1320a4384474390521d0a390c82d0e411e36416879e8f171e343c5477d8f1a1df23b6c78d0ed91d763c6875c8ea31e343a847398f1a1ce23f3c7e90fcd1f5e3f487d68f8b1fa43e247bb8fd21eea3d5c7e90f55201640d88048ffb206c3fe47a990361ea23f8c81b0fe11c36419870c8fff20cc3ff47f790661fda3c3c78710211e4e3c387928fbb1f7440747cd901a1f32383c82f0e0d1b7641386dc903f209436e470d903e1b72009c70d00251c2e38580128e131c2400947078e0e004a92ac05924a9477e03591dea3b301ac8ec51cd808e4732217c06d085d02460338090811b019c046423d80b208f2218c06d086110d60368434848b0164122424180b2090211fc059047d090e02c824284d701ac135426580d60992133c06b04cd09a603582688253015c094412f80ae04ba098c0570261022e033808a8113019c044408f80ce023a096c057025904ae02b812aa32f01a48cb416580d205920b1c06902c505a60348168a32701648c952939e1605d47765291836648be02b922ea51f030c033808b0112467c0f1528d80ae06cc094528b8d220a623b0c54d0ddd1d563b08754a4531a4423051b58bb646d23c1c1b70bb2078a1fec05b07f91d1e15881a7067e48a41b7874710521e0a944c05f017609f401c8072a50f00bc1f451a387f614aa393c06b2345025e39380968237014c08d5285819a4a0e24380b4a50312ec2f4527f818e066293ec8210ff149ee3cb87a1905e1e82219c06d086549e617280b4a46f025c91b811ca4ef031493a443780da10da93ac059056e02d2923c1a700c2034c1879246a4e712d405a522b81420bba390c721012d20c69158234904320c441086dc8f0b1b24177473d808e040a397c80d0f09046e06981a500c60cfc187814d02361cbc39e41d18026025c0e887068eb31f743ac479580d61e52938c0570382147c095479190521e42937c1fb053549b606a922c8e470cfc04b8723029946be04b84a3235e1c82935c2bb0d954936023924c8237034c08d4257867e095a934c4cb0b2e157a933c4c909d149960318256a4c70d6468b526186ae0d746f3477b90621dea92fc2e304411ec63d887870e3d1c763ac87dd0e394976062828f05d1496e1ab8b94a4b3495c5568d4701e62dc292bd25701e203e45dc5257960203ec52f5255856e08f23a7c81b0e9d494e14781988fa320c43e847298e52025a3dac8310f69307660e835717ed49460ee83a09033030c40c524f891202d2926c1f90441492e1ab8b4aa45b015c0df922c8ea720b43a9524990521d1a923c051012e48dc09045df8196177c0f44719905e1c62922c61323771b748dd87eaa4871d14920c82f0ea948f6029923c8e4b1c9404b523f812e0fbc392879990521e6291ec1f3046948ee12a8e2087e30ea428a83f0a47301cc16b87190ec320bc3b0472f90521cba91bc72f10521c9240cc06703122062395c82d0e5548d602c832304791cfe406873ea46708547575227872e078239dc82f0e751e560fd826a8e8320b43ca47238e7607464178722817f02fc0e88097244e1d020b3c06902cd48c604e82e8a45f035409451bb9066207a113c06b044d1d2e03691ba8e1f1c3c3a5480190622002916c325025148ae3a580970e1e1ca2113c2bf04cd088e111801b044d48a60f982328ebf0b5c04b875f244f20b4390481980820222388c7111031489600e8031044105ae034816aa44719cc32b52218d3a1bf290fc3d50ef3163428047158e2a1de290ec5470de5486e10182050dc947762c891dca433154c90bc6730ddd48560e485c88ecf20c43b35213866a1bca908d1bd0065483e2e484c70fc6483639b84eaa4170b54675476f90661dba904c67b0d95481e2e292058f6a20c43f0520386ba31fa900c4c909d547fe2c186f6a3fb131c8ed51fb82320c5a411c2f504620c523dbc8230db91cde41587b68e271c4c39b51f9872a1b428fbc7b30f9f20cc3e751f58cde1bba8f9c67b0ddd47c60ee85e8a3df157c36e87d31056208a8f6c7b30f7f20cc3df51eb869a0d3c1808264a3d3478c37251e78742479617382df0169478e016802f0c0d47862c8807d03b606528efc209058209928eec1d900fa06528edc6eb0a6e046428c51d9857a09928ebc58d0d1a0f8423047058792004c3c7882d0e09475626384e8a3a707f40fd8350a3a30d341a8806b03f60afc13251cf86ee0d328e6c0d90205472e036848b076a10da8e4c0d50205471e081802d04490b6615382d906da1d7c3bfc82d0efd471605080b103c5470e29591b2a3831e6c398c80d0e6146fe05380ad006546f60fe81ff0dc946ee2468436a3731b2c36982bb092a02d28dbc0db09bd46d624391b3836e16e20f5c58908d507960f5809d03c946c634886f6a35f20b43d651ad8bba1bda8d5c1b703c6175437b51a980da0ebc2258483085d469e34891a58b221bda8d1c2c104cd468621086828fdb20c43f6519f8d2246762c486f6a33710842b15199895612f405a519781ca05928cac4d109a600ca8c9c201057a09128c8c597099615728c7c231049d) (ReplayFast.packedGroup 6 0x26341ae892ea6eb0d94497502382ea408a9b9c2bd040208fa9b6c2b726d94dc6022808ca6df081c10486e48e53018c1518728a6db07e411f536b819a130a9b4c041018a0a14046536781924d960da80b4a6c703249b0c1b701694d7e15a8264a6bb06d415c839907194d6e264855ea69f015c9a7535989aa28329abc5ef0c294d569a680b500d20d427fac43d08763fd26e7c5ed0be6373a9a9c1b503d2152c9a8c3370de54d3e02d852c8637124c37d431386261b5418d502d887a01d23c3c2a3054a40b23adc7870eb50976023810882970694069814c80230ae41c6400788f619f415780bd087a01d438b87530f1a1094213800700224bec0a5825c921324241ae88fea69b01ac15f80b4a6970b0c11e53498b5a05aa22dc45b011a1a2c261534781c605aa91bc051246d4d16025862304494d0e0f8827724c94d0630186e48eab0a8c16b875524c911fe23f863307dd4cfe0dc80dd02614cf60dd8347057e0e32178c293018a0232175c2f1013e0baa99dc29905364ce60c69294a66f0dc417d834aa66b16440438198a667199435953319a220d8c650530186d24c02907c533241d4cbe2f68612a65b131c29984eaa6571fdc3f552458bda4912994c5870a014c9e26a8576821b035c0b14107821a00640835325899e487a991c4cf0a014c862a89314a63f184498ec79f10054c6e34386d2a6331c4435b5317818e023298ac581099e140a987c7b50fda184436b84e8a61b133c28353098cee189a983c15b032d49e62668504a41b1334281501587c218b2800c585141928963ff87a694331f842e24a0d82b615da4eec06100ca4bf426489a3a41a1f4a4aec1cf0b9d22ce0808506906f18042ff80328efb133c2ba44c18efa1bdc26087d5100a4c323bec77d144a162c98442dd85ba49e2260c06100ca22cc26284c10ac62862260d3070efa289498788b30df61a7c35086ff12ba20dc02e806100ca017c03184db09aa13741fe8a0d098215e421884b70bca06d497c9015201e145409590008983137437d869f0d421bfc2b981bb134602d40b184c1068e179497c903293471a8434f80b503aa13042f249198d4202d20eac1db03aa02d2459d3070efa2894987895d0dee27743458a19123215dc1ac83671346056c459530f80c201942ca85a10b46286450684cb0ac94c1e3be8a2512ba277450c85a10dfe1bec16386a7091228f62aa85e094731a9c516c2c70dfd27de2a785e093bb1df4512895d00c2019497e85610ac627dc2ca84c5099628342a185270bc2271e1ff850092bb0184032857f0b0e286497e89f68fb30b8c1d0477da60e1bdc983806100ca018c3ec8809100e1df43d587d712ba28642b0856325fa165436d89f70dfe163c1b488b306820d84987495d80ca017c2c085850b0627dc45989dd06c20d9c9888445088e271c48c8a3d092e0f141718a2d0da51f6651c806100ca018c34186850d2a17ac36c86fb0dfa16541b49315143215843ec877d0682268c1bb89c706ba257298ac06100ca018c2c285670ad615a445986e5220a0d6c1a189a2945b19dc516530991660d944ae46cf85c61b3a983d307147a1a2c98453138aa647ca983d30726194c46032805f26094c360328063261a28b4347891914721a0c34a86fd06b20d7c987c9a306ee271a986ca392617019403192fea60f019402f88070f564c1c348930992320d8c4ae530793ba4c1624e8444a6070b240e283a0a60307141cf52ff8bde1a1297ec4c90ac54bee032847b0e414be603380c301694bde00c8220a5eb16448ee80b500ce065293ec5830af5442e93e863ca1af011404550a1867e0dba84fc047044906be0d781a521ad06be0d7909f035a442a0d7c1ab034e06bc85050d78352069c86b52f38e321e5a941c1b701964a0a1f8c0510a2a0fc48e08120a5e31cac38b52ef8b160662976cf5701723bb2975c2b9072a1e12974c2bb0d86122435352e78b564b9626a8574a5c71a4423452e18ade465a96fc1b902514b7606b81b102fa058a96dc0bd0076110403b52d982c6059c0728574a5af144409052d58c9a1b92969c6070dc94b460338196a59f163c37b52cd8b461782965c3b9076e1b92391c063055a1c8a964c459031a022a923c293248d4b1e3db87d30ab94b1634f86faa5870aec37e4785819a1e12960c49107f94afe2ed81e8a57b168c37f52bb838204a295cc715062d4ade1ca82eea56b0aec36082eca5670a4437b52b183860e32957c6890ded4ab617d8350a5570bbc954c68b05394a9e1ba80b4a54b0ae40e19284a5471514266921ea5430e941f6529f8b1a140a94ec64707f94a6e08e87310e154a66063818f08b2022a947d28f07194a5e1d683fca52b0a5437b528f858e1bea242c48507f9491e22d808ca47312ec36951c789661b4a419c08d0b22064a418c68d23491f163e286dc905f1f3c2ae482d901a4734081861b1057036c37248298c46088a22bc0c708ae0232413c18d0ded0ece1d983b10dc920962d186fa903704242c781948f0301040c4928e8eaf49043c0436b8eae1cbc1b5481180be48e2407c05310611d1e029874684af018c12b44798562491a1f8c47907e1203602391c68ff7011c110414d80c20532119c053046501de02f807684b3018c12c414f80c2053a0a8c06102a10fbe02a83ee80e7017c039442580ca10921f6c05507d9)) (q (ReplayFast.packedGroup 6 0x3be41cb81e30dfa1bfc2dc85850dee1aec26188310d22089477d891392aa23ec10882151225171ea0085c7129a03e443845c78b8e1f8c3e18357124a211c8fe8940a7f3008400a81090152026c0f48337240e4ff477c940106aa4fe2a00c98f125603e442853ff8b0a1bda9fed3fd13360d5c4a653fda7f2073c9fdc35d108d4fe649893f786ae2622903c05900ae0e0c17d8332935f1d84054809b00b6008400a841507824fdc19a81e902123d64903886113da073c4d75207a40e25349fc8870a40f4fec43384c7240e13a29fdc1cf12624fe607c8f0ca7ef0f049fb88db11ae23149f986eb098e47b628c91ed09d1497e00a802324be0cda9fbd3f71fc64fc402d805900ae3f3c7958f870c6e282c43e811913054fde9f68fe31ee201641248f86a7eb1bc42088fb8a7e7210446d811911894fc602d805927df17f432c53ed802a008c11253eb8f7e1f7a9f4c05900ae0de419853e791c60cd44628841117e4f942a988d69fe303c47f853e5898e4f848f691daa7c702b4055809b27c60bb49b591ff8d2247fa9f1c6c30d924f7a9f0c0f926594f7e37e83950de1082e36f86e304154f7607180d903254f6e17d834ca7b3042408193d78b1e14023d1c01d004a00ac01891950a091e46237843b08460f243c887a2a7ab02c405081e8a7a70ebc21753d18ade05aa9e7d21b04794f3621286990fba1e929e5c1a501a604829e4c39706954f1e061817f01114f161de86e4a787006c0814237855608da9e0c18302194b9e2c1842925cd4efe1ae8d18a77b077c25c85e4a777065497780d702d5271e2d185430bc213344e38526a77346849dbc8050fa94ed60958332a7674ecc9da8a5b01f22ed29dac0f101f62bf29d9caa916da03cc6a153b19076218407d8846a75f4ebc44980f911494ebe07980f1127525569d788e9042225529d7c217042622fa834d06920de144c82151ef85f205248f746b98dfa1ae437753ad8d3a1bea9d2c4cd0dc9121620b848508354dde2a9921ea63f1b6418452878bde18428abc58b0bc9451e1bc86fea28b06d49a650d3842a0c243b4876b0fe21eec30986d709d542fe37a81950326010404650038bfa4e92508c7ab0fe528262f7931f0cfd276e2f787eb0ffe19fa4b6c6970be619fa4b4c3cf07be00ca494c019250d240e022809090cb21944b6890290cb2194494890290cb240c432835712bd21964548865125f19e4378487b8d2e21d62f9910a90cb22a447f8903125e25a40528029047a4ddc82680a7014a1a9c118806d00d61bc4379854d081e10442aa855313b61a4443d88651f6e451c85f91530cfa2842432c85d10ea219424e83c522ad276e118806d00ce01ac14d829d08ca0b24106887b265e434c3fa487b80da019c43d89db1412400c7db50d38ea2093a4cbc69722a5264e3cf881692db0d5c461492f915224ba481c8a9120624be32f86f09207240c4b688a926ee02940138017005208f44658305044a3dfc11889a50bfa24bc33690d2925f24bc42a8027002e04644cb86e5099a264c08480f91e05240e47f88a900ce01ac14e868f119626847b38215125d23fe47f914512054eae2ca85caa7531ecc3df8518a1a3165c86850038232400a9d3c0f322954e963368626a06309f481853a381d213aa9d0c23122154e7e2a686f2a00f01b403485850af1400e9cf90070876400a9cfc43d087e43629cec2ab0e41434608c90d0a73700a411e53998a961bca47fc35911fd12de2c484b6a72f12c42f453958dba4e4e3dd84e8a723019c013801700d24e3e0848196a71b1eec36e538b88424642806c57f201912de34484b691ff0d5c47f53898d2a1bf29c2c067002e01ac0148225053925a6826835712d14e0e033806b05360a5c347937aa677153c28051758fe21da2826c06700d60b8c82651738dea0a6a804c06700d240228a2c363125d44ae2c3854324194476862830f2289415e2bf81e294230464508495992b2084410b88ec92b3230c1098958896f01b403384b708cd40fe109901d8bde184a806c06d00d216842bc4ff380d640347f9817102ea415a7f9d00d00ce01ac7f9816f203940262c581dd032922a69bb80a500da019c00b806b005208f481f881b07360e5c0ee88a9225624bc461911d044223fc804821312b2259412a91750dee16442c2893912961084819827d22e545d64a880a7013201ac34686871272130c4b4849d059e45d2804c06b201144761cd806b223a4cea895c81b07364e142c786f706c644741ab8902a23b005c01493830d1e0892858c4210cfd402680490b1067e3da2858d12b21620c3c88e53878cce184a9c2c067004e005c03580690212065c37a829b06ae0d8c4815375884215728fdc539240122a6494896c912f225c454884901f62192454c0f301e224fa44bc83f112e03e4454503fa07e4de444e503f86b64dd27f8d03f1fe205c482051778dd647ea8a5c4c70a6a13aa87ac6eb023214d4079851923da13aa863c255084245dc863830f2295206e0338027002e01a440d8190a013019c0358069201243d413990f6a707019c0358069052e0a741cd93818dea06529bfc01700520882875c6410dc94136345829aa01b019c0358069201a43ac0bc904ca6fb029404c82eea6f7005c01482248afb01b403484d50b5a15f29bcc357112d24a61ab8928a6ef009c0518128931b) (ReplayFast.packedGroup 6 0x1bb419a88711082211c42682f50a9a154c20a886710c20f0426386eb09d21ecc3de87b50eda1f84250885907d2127444386870da6497c31485eb0e19128601080150212211c1eb8877042a0c241b193b10b9221140e29334845708ac378449b8d0e189a1e3c5ed0c2108be17183a28457044c05680ab00b219ec339888710fa08ac44086a7132d08ae08993e913d9044e089897d11c61bb49f4411392fa154c47191210b8e19e44be86ed0a9a19ec339840f282e045446b8fe70942126c4c38a2b23da20d44c1822f0456015c0278f211f66045c08983c7078607428f6c05702323c824c3c05727e63c8246bc98711ed0456a1088d68223045408881d0a24325f447186ed00b23dfa519d2f300e9238e4be85c7092e02b4054805b143e15342a984150de2238c51994050b72016401080150212015c0118f8d1dfa3c6c09993af1e9616141cd86f71efa09347b08625044928ce50f897d0a9a154c37888e31466092c471824900420054084805b004644848f68f011e123bec1ca8637044a3c149f8830f130547b689080ad015200540118133275e47b4a058f650b72088411292538b0a26028f6c0ad01520054011839b1eba3d242dc82210b0a4aca890c021002a042405680a900ae008c77a8f2f1e3e3c649d785b9073608842c292529467015c5198f3091c7238c46288db280e235a519ca3300b23e32519d3f300420054084802314664fc41128f111eee04cc1238f5f07363eba519d3f3004200540849417224204644b980f91e21288e4c189f51416131c08c91ec943f0cd437849f1844a260634786f692fb25f405580a90136016400a80231f121bcc377898103d23d6c33d867905de3eac1128f73048e5024420498180ae3cb40108015242626049f98841117e508c08488d701f23c3a4c0d21300b23e2402b8f2d002a008c33c82251ee6091c7d583951f860c3c4928215130125f64be941f1081275e78d81371e9525f64eb92130dde288c4be49d78b8e125c02d8015004627c420c867b13ae19e4112942a93e3211c4a685370a722504a11893a93af125c02d8419082619e450f8a33093a275c1ea89f10a7221daa15c215092e016c20c80a90136015c78c81e91e9204dca154987930e08c451d50af85ea42baa1ac931042a2702a19c0591f0d50c610a9244a85f25bc16a8986945726041188a2aa2432494118895a92f3091c7d545c7a242171c4bc86ef2857210442b80ab01360054011884723e619e41778887044a21dc16a82151ec9507637c865a92f3171c4bc94198cf21bba4bcd1210152026c0f489790b8e02ac00a8023044a5064a0e8f731fbe3d6ca048249048e3fa43c28faaa83b506400a8023044a015c010941f283a50ac084942d9df604d478c542b815a02a404d94230b72133c8f9921f09863dc2a0fc8e3283e14dca1188daa83b02ac04d805700420054123941d021247cc17794299e3e04d4780541d815a02ac054809b284616e426791f3243e0bbc2618fa8a8330054011822500424f8ca1394250212508ca0e853711c6253410a8a1ea7c701647c45121a832171c02c83350dde4f8c7c4897d8cbe016c02b8021002a25f42959423098a0424a1386730cf24482a13c05900ae3c6c02c81351df9509602c8f60a2432104426884710ee21f417a8215215f17b499786e9237525f602d805900ae00540118679044a50744be8841108e21dc10a90af0a2644824bec0150046089402c80570a6e25f4471894d143e046410a90aea83b0054011822500b2236c4a08a07042a3d829f1c5c70dde506419a93e31447288ca118673283a505aa11c05b00ae13342954a238ce627b4a0f8a230a7250864fa823112e5288e4be82311445507e471853911ad4f8ea0c83350b8e015c00a80231e5a3f7ca0f93f327c61bbc7d582471f5a3dcaa0fc0571e5a0cd405680ab00b6008400a852b0dde13340848f0f0ce627b40998f5b072e1bf435f86a69fa719cc4f649798b8e3f4c4bc541d93da14dc7f3c97d144608c447149ed908227b44264fd380b6015c7f38f2f0a263f4aa0dc0a90136073c0f48f5c92f301644bc8f8a9f5b19e411249798b8e1bbc37f86fb00ae016c29694191fc21afc975867314263eb446d8a0b05aa08c44da833512f150662e386f2a82f282c4bc823111b550567a78f0300ae504e0998f20a82327140e78a22a81f3cac0998f0ca81b008400a8108a817015c7978fed1f5a092c9f9540991c6073c4665407a7ca22faa02c0591f15500e1238faea7fb16140ad8192a7d74fac8ed53f99406073c4da53f580b6016434e865aa7cf18dc77e49ed846221f24d7c3690df91736466835d117d171e9fa86ed0a621d842a985c71082236c47188d727ce23340e785cd0fc21ed49f088be8d773d2c1258f4c8b8f26bc3b080ad0152026c010801502124fe419a93e30d76171c1bb86ff074216e40f180ad013600542c2815b0dee116c0cb46bb93da071435d92b986ee0e824f6c021002a042402b8a0313da25f44a6887101f2046477a46bb838a4ff495c86bb06ae25ac9f28994a7fb211c428c35710a14ae64928941127624ac08c82f90dd6131c8ed83a10f8e0da495c53b1a75e4ec29f1c0ad01524f8c1ca89558b721bfa35dc357131d171e3b089af27f20cd4010801502121aeca0085c706ae24ea35dc761015a02a404d80150046))) (q (q (ReplayFast.packedGroup 6 0x22da447c363111d1a161b189108d070d5c1ae88c106c6019403186850d1e241c48083770dfe234c40393890d05234e2ca806100ca1eac3eb93110ac224442d0890e8d0b0d5c1ae88c100ca017c031894f0d0a200c403879f0f561f5c9888445092e234c47089bf133a267e1bb86fe92cf07748ab48e582b64aca470c6f51479234e03080650b2a1584469856511ca1684470494f80c2019403186d70bde267c4e183770dfa1bfc34a8683100e1eac3eb93110ac6234e4698a208caf19ac37886ef0cae19541618323080218ac485c1f904792306460868f0d1a242a460c8c113b21a441b1891491a7168450b48c19182234c4a7868912c70d8c490494f91a6242e1b1890a91a71a2c34889e291830d8c460869113c24c2c2f788030f3e159446948c1923a4c2c2f788030f3e159445d480985f60caa3d3c0f92295159610a938687ff154437942819012259c14083ff126e1a4446043ff87fe50844ab806500be11143d387ff26650ffea1089571012259c2b28937093a0ffc4a74565850220244b386af0d2223f44b1930b0bde200c13d879f0c250ffe24b83ff0dea1592a10c80912ce0a0434788c191fa0b3c46045658b4228f21ffc80912ce0a04032805f00c625242b2893707fe1f543d484450d5a2014a1743ff929250ac4a79421127a153c37a806100ca158c2b084c50996165499489430bc20ffc2934565a856253c4a49421127a153c37a806100ca1a3490f84b112ae258c26285e12616165440387d70ac95086030806525fa1f54402942100c2019497e87d5100a1ea440489670502017c03184450d5a50be8d08962a8572524030806528561f54a1792fd127950be4a4806100ca50ac3ea9191128615842ca8563098a1bd42a985010a4e100c377542b9012259c3d488052622508649b868d12ae4cce985896290131bd4030806500be1a243438963126e255c98588070f561f5c22383c1078a24f4999894f101225242b19191098a250c881c5450a01202637a89630d0e255c98588070f56019402f8689126e111c1e2893d07821d7626785530a010a0602f80632206259c345868711fa258c4ab930b10121d74140821311814cce030806507820f1449e854f28561402881c963284220243ae933322061302999d421100220544608697266550ae26284cf0ac62522881d42110061e7c460910311fa1a3c3488957126e17bc3338611078a486449e51039182017c031910305021bc4109866b12ad5086032896d261613044ab866b0d1e1bc488188fca7a30de437e5103918209b437a806500be018ca10833522062024403875d0f560a041b38213112a255c3468937088a4c4424b894f03ba15542f4510380c20194031868312da4c2c34286950982255c2f5866b0df64f7c37e865703860ddc1bd91d9047a486c881802d27a150861af8932a83f198c109932ea83b0adc121541b8cc6084ca0ac251265e1fb43a65411805a0064112540b863e0902a04c1f904814d4e1cb9352a80f0e6c91e540585821a9a11bc1f3046d4c9e2d69326a8070d5c1aa8a9ca1e3011c0855023878a4d5a7a8cf51204643c29fdc5870a054fe65918af5078a2c0a9f8c0cd0192179a73cd32f0c2617bc73c538b8bfa19529a1c0e527a14ace2678576a4bf1b941d9925d8c0a00ca211c3a70876108a8ecc20123b12d5e92e925f168e08545ab525f8422084c5b6525d96562cfc10b8b2ca0af060482b8164a47b03240f081e905d20bbc8f6c58b12f9448636f90eda4360adc11f501f8f320fb2809c59502253f9e2c881989f8316342834faf8aae16e2394d2650eb21ca27aec4df0dc93d460bc816f20253cbe37183329e27160c2334a2b8b124aba511c6df0a0d280e2c684cd0a0d27d615282ab1f21265e77e86391e25261e155934293070aac91e497d8d161bda4adc38d1f81238e055809b05dd04767ec843f1ddd00263cd87990e621c94004811c8e9f1da43a7825091af17f431448878dbe14aa440d4031f1921de43b90ed02ea407a43bc17902de403a28bc6db0daa145a438c45d0ded2186348808708d521661cb81e8909b0ea421148458b021bda420c8351df23b5c0b88ef6906b20d476e81751e6920d60bc816f1db508ae054809b03d25052089c22b0226171e9fd8856845725f411586ed022602a404d8021002a07a4a0a83118aa60422115c97d0a9a02a4089809b045607a44be80ad0156016402b8021002a0c447988f2f1e363c5c2dc85530212502477a824b04924ebc78f8f190b0a49740cc43118152044c04d822b03d225f429885c7092e016c02c8835061604644da8a0327f2154c20a941b1ebe3d2c7aa83c10c6e0c3c1888a23283a3d4241ac0a90226026c11581e912fa20d47ae8f5f00b63d5402c8f4b0c6e02ac04d80571082196432d93f50dc21be417783331e9a50bc9f94841804200542a989f50212256c07c8ef8906b044c04d822b12fa02ac02d805900420054099855302123c4477e8f090c6e50241258f0105de4fd4a08422b92fa044c29885c7092e016c43888570a9a154c20a886710c20f0426384e90f661ed43e787e10b92072c41d884100b6125c20a88570156026c11583d710ee128417788870cce0b547d744a18b224aba115c025002a21641f4849d110e1a1c37b858510d64e2c440411392fa14c42e3849700b6009400a81130456) (ReplayFast.packedGroup 6 0x247447094a1891e1beaa40d4810fe54cde17d933706e20cd48ec832a84ff0f1413f549f86ce2d72a4ec35f1a354e3e19a832aa4d70bd4374870ca3a308545eb5145a4d61b4a228c58328f610a40ad88b90aee1b7c37191d1069a18b415f845107ca09940ca938f00464512a4dc5eb041a18a2a4cc35f1a51525e1af8c7ea71f01f49c7549585820d2aa49c1190f7a1ce409e520989664822a45c36316994f165a3835f16c124462aa91f291731614488468587764f1222dc3612915111e34288b908b6111aa48c363169d201e1ae83631955111e0ad938e84ff200c403879f0f56408c13f8446a91f0bec1b8834ca91b0d8c65b548b86ce31ca342c02d005e1a12a44c6770c51521e021808aa90b0d745b55483818e022aa40c7bb09dd2ee65dc8d46a8ff17f43348628a8fb25a4313547b89ba05842bb5479842a4cbaa3bc3830dfd51d61e291d4a8e70ed42458430a8e31b8c1a6546f869606ec0b2489b86ca0d5c44d546d8cee1b2aa35c1cb038e2c5aa34c437090611aa850d0a1173d519e0e58a5e916716341f188b2a8cb200c3cf9286a8c7035c0815461a5ba178a6fac3571be9517e1ab8de8a8bb0ad41354a198fa22862a2dc3551a1d516668883551a4538361ab8e0ca8af0d74725545581f2514e17a8308a88b0094a2254518dbe1952a27c35d1c5d51361ae8e2aa8970d747245449805e511e00e8108a88b02b421b5443877a10daa20c40f0bc150fe24b86b0a87b0d6c5b4543b89da50e63dd87f2a86f4edc2b1542f877a0ebc3134209841207ec314542b8dbe149aa11c3d7200550860dc80dd02c947de8c891f72659502e1b28bbaa79b19ac9c553bb86ca2ec29c3c80126e3205435853678bde15929acc59727c94d0e2a68526943b0334177489f943a227a99dc4c925fa47dc274533381f603e4527531d870e1bfa988c01d04494c2e0fd92df84d60afc96bc2c10df94b269b7826aa533385c48a8e12a4b7496c1ab835d1bb5496e68583551a39491e05781e8945319ec4b14a179452285a8e3c0ab006528f62588a3ca2ff087c316517d896619dc1eb8414a2430854839511996d60d8469151079a820d945d94a5981f203ec52c4bb986ca2ee287ad31d0c2528365108a0ca14307245705057a0ae0d941ae8b98a0af2d941b08d1c913f2dc41b08d289127227c4495027839e292280cc2c10d99403e10082bd04d5402e1ab8a4c970f2e1c5c8c36506ae2e425c3cd1106b62daa520ca4106ae0d945c54a4196ca0d6c6854a35900a25b2514c36524b5227e1b2835d113d28861ae836506ae2e1a50ec35d06ca2e8a506ca0d14370d841aa8b5e942f345c1ad8b70941b2d841ad8d069127224c1b0893093fb11ec9e649e38b164eea391c1a70e45204605d88108f230e9c3c843f1835a0fc24f0c2ad21412766370834c939f06c482b49bf835a4b5a4d4c2b926cd267626390f492c71a248e34257855a095a4a7c587267524862c2894e8407080ca05442388de108a430c59110c12456330932e921f16149ac490d81ba4b7a480c0c7248d239606192c891a706f49a148c18c8a448245bc54728451d760de92e08d07010494c44c188a60a3422dc8d311720232047c08f08b6017c0328eec88b70a0422d875d0d0613044b1488f886610c426783af0a0d1306343828108b61d74341808f118210e437a805f00c6223c45b806100be476447080b3091e122c13282670062082421a815b20164064260900e91c310cc218803107762834134488f8502116c3ae8683111d22de11188b7204d22e600d801d0d0b099405984308d071a0c46084390dea019402f868f0d1628d498588070f56111c1e289fd06ca0d741ab88e51171023e140845b0eba240404780c70dea030c2f280c51242019403188e122fe45f488c85c10d09238604f82672572241a047c6831242258c4608439011a010404793710dea0184032868706c6238448a894f2616243c40387d70ac64bf426285071219253e0ad857892430194031828d1f2d2406140845b0eba230421c8901014210cc218801d129e234c4908090929f1a2c03d83651171240646084391202023c046801b003a10d421880b304ca2486470891d8dea24460ad85770dc60d4245bc8b7042a084448a49018d06230421c86f500ca017c347868b146a4c2c40387ab088e0f041e289fd1202022c1ae835711cb273c4d488e50866123c1bb87008d070d8c3414901803a0104986843491d71bd44fb48d3813e0284132803108611d7622d82810b2a1d7245dc495058202d245bc8eb042e22ea32ecf6f048e3e9a260c6390cba13023aec3630d06230437a806100ca017c45b89210d0e245498588070f561f5c223856107820f14487875d121922de46086f500c2019402f868f0d1628d498588070f561f5c223856107820f1450e875d13f91a0e520868b1239116e14088c10dea018403280630d0624442ca894f133a158450d88d30f521f941b188b7120224740ad85a1145212742e581c5032a0a3403d8081220a441c246845a934f12742e248d38d0601944a788c10dea017c469499d8d06230437a806500be1f543d488d3a622111451484970aaa234c2f44911850224444a7498b86ba0d5c4c5490786ba0d8c483494f8d060d744e5491185021a0c4cf890186ae269a470c35706c62402447c365111d234e0ee88b786ca)) (q (ReplayFast.packedGroup 6 0x1baca934cefa93a13842ab91f71a352a5626495450cbe19ec19b86f30a6255649018cef093a2a54abf8e552b062c84556821514f5560e1af80f91905395672a93c51a51480e19b86f30a6213242ab84212b0a52ec1af9202a97752ec57080f91a495566aac949d86ba5272aaccca906c6346aaa2c337273d535e26594d6a3371084aa2919b26761f4c3ef83c50f865564570835f1521556626495592b0617241af859719ad5636a658351005a5632a6bc59729ae49a2ac7d2cb07f9563601884df26dd466e3e787ff23352a5654a85392b1633a41af8e54ab170f149339589a872185a672c3c520461fcc3dd84e9098e3392ac3ccdf06be3912ac2c3c52725560e0e795599c7655646c84ccb99960d7c71555819c460d7c65d4a9595ca0d7c54a557f89d61ee43da87110fc21ac4abb85c4aa77006c016953aaafb064c0ca957980820422a74c2c5279d4ea6313804b04414c9e26393a8888f4c9ca74844729d6056ca7b953ca64f4c9ca74844702b653dca555327906253a422393272ad714c4a0c53278b0a53840ad94d929ee4c9c37b956b0b2a55e41af8c6f18ea321463c849d098e17143f187c32af7476c53f55799a3634ac6798d1f093a131c2e287e30f86476c54e556b8b0a056c4708578a9d320c4a7447898e221e22a74d56b29d219d437891d9066d11162e08444a9d3111ca74956b295553a6ab5948b29d252a232bc5fd0cad53a6a8f949d08421274abc835f0cf255d437794e918f155e633c95750dde347ca74c53129d155de34a85950df555d633c8760aae703840964e59a7d61712677ccef06be3962ab8c0b1098526be34a89aeaadb53548c855618b2e2c3265fccbf06be389a670cce106be392a50cca190ab9546e26b86e499cb38dc1af8cd4888f53ac67288312ada056c2c284472ac2532ca8d956f803600b408455618b0a056cab0556d99ca55ae33c876129f1477e3f3881c99cb53ac67285850cf25334800901323bd53360ad8585299933964188ce529d619e48fb55698b2a0da437f5567808a065aab2c4cb2ab3165c8ed51f786c60d74403948d195e32a42108761195a2a1407c91f6a33710848cd85610dae1654aac867eaac70c8c1a555618dc60c0c2bd848d08620074a9dc1092a8d545e210896ca9bf006c016951699cb47649da94f706ee267c0ad86fd29f21d8424a869529d6197c33a866b0d4e0b041a582f306c6339c6668c9117ba339466e82310be61ba4264910aa99b1b8c26e94cb0036545a8efd50d02b654eca7586e529da400418194df12d253f412e862aa3b30bec1c194cd08a251dc37e91d923be148c372555f8fee204aa7bc37729ed55762468430888f056c2c284470af1556e2ca85c4aab31a5437d53098d0e4c22aabc0f923f5555634f84ad0d95554e0fd935eaaa317f4315554f87f61952aa6c5950dfd51fe343947eaa5b1084a96554b8f521ee2aa4d5130b89551e0c9819701860232aa2c4c92335550e2fe86e4aa83201ca9e43e58b221a3400e808307ca51a2a9fc301069554ee3708601299554861a6834f2a760c04a9055178212545aa9ecc7706be3472a6fc0a329bd54ee034801f2a2954e6a82834aaa435484a85553780d200a4a65553586be24c2a99c12b066153e61bb899f0dfa12542dc80a329f154962cb94e90b8a10843f187c32a4954c69348597143110ce21994a1891a5282a92cd53155a340ca92952f8996476aa4ed49d18e954b6a89855caa5717cc34b8680aa5302bc1c391eaaa4f31e41af8d1eaa4b35742cb8d52aa33016c04d80ad2a31548e5f3835f179954860558264aa3f32141af8d2aaa3b4f240cc551ba996064c0cb801b03b20232a8cc4c30829545ea7e834d036a064aa8ac34d069e01aca8255138b2a267aa88c06900d60d3aa87c4952365543604c80a303d2206aa85d505006654260ab94caaa0f02842dc550586020c0c01952d180d24b42a81c1e9032953de1a7806b29ed540605980a105d953fe1bb839ea9fb064c0cb80c303d153ee21094e8a8d351a423454f9837a537aa7bc37723d64b5c1a754cd85f60e0ca668332a9eb16e424a86fca9e702cc2dc54f18696477c37254ef875e10c2a76c3010c021b92881c4cd0b1e440aa75c553283153a62cb8a192321539e0ec83a0a9cb13c437754e3899a440aa70c6870ded537e05781c323d5508e346942299730d7465c54dda37a08829dac36306ba32c22b1c1430ac5476617d834b069a47640a981572769536e0378196a9b30bec1c1834c88a30bec1c1834a888f161445c84470d1a1142a6bc7d30f86476aa68c4cd29a153563e187d2a91b0d74a4654d3842e08545ee54d18a8e149aa67c2b70d9953368ec834aa9970d441a682bf04c92f6e10b8bdaa9931a1c2fe86690c4d531e1088c5ca98b0bec1bf834aa9871a2c42254c18096011c283546d8d0e51b2a5fc2fb0dc933262658cc88d9f1a2c367435385f60d4aa4cc35f18ed522ea4c8c82a7274a1c9c987f288b7522c22d53c5842e08545e9445b88b64f12a45c35d06ca522aa5ec3c5267552ee7268e3b23ee39123eec7dd0f3952e607c84eaa96f17bc8dd4b5386c62d4aa55d4ab1a4552d61b18cdca9670f1498754b186c6337aa57c35d295b0d8c65754ab86be31f2a54cd2106be31eaa53c02d04c952960618088a9470844621491d98ee0d9c5b248e18dea) (q (ReplayFast.packedGroup 6 0x4e4e13f85a3257a51dc0edc58b0a964e642f181db26a5201e26386eb0232201c28c81430f82064c3da93a2a3c3132c40351d98aaa485a8abc1dd1b2715549cb4cc98cbe32e62aa86ee996f46ec48a4cb5870e054c1a64c89870a241635086fc8eab1d54470c27f0b161bdc48886928eab238413f948d23c2364c9c983630eaa0d74482475584fe162c95791d92a6e5234470958d29561b942f5815328ca0e141b18c8919720ce4a5491570c0e32dc0f6875499131324664475586ba322465a8cad05ea1bac90186610d2e442c40188170d621a0435982310ea94e4e6c988e1295d364e470827f291a364c8f0c1dd06ee0e841a582b504ca00c426f94649b27525c470827f291a54dc2c592af2b1a050c0a994ab28ca1b941c285eb2962320c63b88fb190a1324a5491571902198434b939323c2364aa58c27f2a6e5234470958d295651941c286e50b164abca9a94b12a3d47861e0841d23c152c60a9827f11c254dca54915706be34a4a568d26a2af09fc0a984b90c0a542c04191570b4e0754a218fe7009247828abc6fb22ae1a8c0ea54a987660ef48f0549791c209fca4695372b1a52aca4b94a8a95b198434b8270a957054c26f802507660eec8f0949d870a4b5c1a551e18b1612e4231817f00fa455c2d380b4897312e425480b491c309fca9b858b02b616841a694cb263a248437b8385004623848f0927301694ede2c78502a6b34d6464945618cfe4edc2b0525d8c064972a4cc15b069932de1ae8cb697a70d741b18bd2a92f0ddca32d4f10df94d661b18cfe8eab03043aa5357a872499a99bc69d275a1b3495286ca84eb1f3c9ad427184e220543f68801203a09d434052ffa8ca1a02394c2a30e5148361b18d40900f1bac403519b8cde1bc2403c119100d1b7637582f50db9463e35091e519bb539c05a4cbfa872408a417c2312185201e8cd855e8f3f1fd43a8918e888f50e49ab4345905e1faa13fc447068a09fc67183631ac109fe1a2827f19ce0d8c6b2427f8f3e483440393590bde0d1422394f706ee267c0a186fd197e165434a827f19ba330466684211b2509fea4b83631a82132413f48078f3e483499b94f702ae054c403479fa6b253e4906427f98fa34cc6a08421078a157413f87d325fe1e7c13a9356a92f52d46ab548d805a5422a0dc70d0fd640729dad4f50dfd4d660ad94f7241b0d149da920ca4fb0cdc378525f86ba38b2906c34529552f6e10a8bdaa4070bd437587b6a1a7199c86951f78cbe1d828e1c547241946463398760a2a74774176511ba962356287ac53328e943462a691f284f70b5454a42718bde1acc138827b21ea1a0254ac6670d65273e376911a8d0317bc3404345a3b2273c1a294f702b6055c0a994f9100f04a4403495584262992403c377288e1bf40ad899f234a1a242c887610a9a19cc35392d705760d2c1d086e302fe470c20384032396118a3c4c7890725114e118941a868b0d144e791a523b255149a8855308a6201c1ae8a9506c632b454293591911114e2c8815b299a47dc93e90010606114c2ca957d032e0714074880706ba0d8c9078cac868b0d14a45448f8be61ba434b83f3846218f21a2d20302a6056c03489cf23b25514868848f068a0fcc4aa50d181665232247d20302b64764aa29191139e46949a885532a7a055c09681430d12123c19b86f10ce652a412184c924be33cc6938be71a5643441188697092a454a868ccf31a3e434454e54478dfa4d5624a86fea4bf549c2cb92690fa61f0c1af957b18dd464608989470b2e2502247c15302b6123c0ab8069234a1a242dc94470dfe46441e583d909be497a8c8c15300d2164472a919126a952361c2895487e70c0c18094a107e60f2c1ec91be87e7129c05686e10dc6164423180832a0a0fcc1df54478b721a9c37d52738b6210a42bc5203939e46942c891d92a1a55149a8855323ee0c0c90195290b2255f4a7e81e90bbe04240c480a1003a0f6421b8462a40716448fb83032afa0714371927d2002114c2ca819701d254f49079526a3ef537ca65519ba9aa14628c8c07d08c5123e24786fb091a16e2247c48f0d0a10da72ac4a724e5364e97e8cefa76e19fa672c03109bd33861fb86a6999713b4a1c9286997f163c2a386f70d721a4a221c42108852a56a568d20939f111c54a94f706ee267c0ad81570dfa53e424a87610ce619ec3538693013e0aec37b89cf074132bea46948a952b32bc54a8447197e1bbc2a98ce5199532fe33d86930dee163c2c28cca995f2a548ec9545088e138465f86ef0a62339465791f71ab932be657835d295132be6708e45195e389a672c15b0b0a5334a9d90010af6532c2d885b3060610c4a2394fc995f32bc10b8ce499c3138468d8d2519e6347c69083c50bde131c375815b0b0a4e54a9d82f3299532fe33d8693066e1bdc37985850822103cac38ce1197e0f1424e9184952b47642238a9519de1bbc2a985571b2647dca4c4d938aae47dc68e4cefaa8a19ec34983370dee1bcc2c785312b02201c2ab8d491a7a1274a924a958aae55142708a951b2633bc8fb948a99df1bbc6778531084239548c883c5292d464693387b32a4e1f3c8c84e5589c2155c8fb4d939caa364c5728e3f26b234a272ac4e10aae39548fb8cf29cab1bbc6778531099213842ab919b0842050ca5d958d078a17bc179939523ee) (ReplayFast.packedGroup 6 0x16344869105d5000e33e82a908f610f40038273000a000c21282590eb21e92003c43d04e619f415480c108f6001c03b87170ea61e3412d8149084d1dde90d82408b7f01ac0338297117916f6101958e8a1f11dc1d483ec86231604959422b8a1e2504433894d0226165437f85bd0622154c4f280f904561bc44238ef90b2a073c4da899f132908ae02c86ed0ce608ac9f4941720e916f64a6850f1282044c2de80150046506450388db044a08547b945bd8b2a1bec34a85310b7a1bbca0c91f30cbe19cc5038a1311b6282c2f693710ac9143e4a6805b00ae16fc3bb81130dde1bcc2ca86ff108e143c089830b00b6016442881190a2a3f4c8b0485180ae3cb2423c0a9013621623bbc5bf0dd60c2c4a680ab015214c408985950b2e1bfc37d884702321ddc4a383110aa624ec428838d125625ac3b887b5265a47549d783c10b0a1bdc42b835911f5215e348868b2bf619cca8c48518152026c4cf81e927fa224a3bbc8470232044c2ca86ff06d225342cb86eb05ea0c5c3b887770f6a1c4c9f085310622154c4f4885106ca04f41ab88a5038a4ff44c7485182261654054809b275e0d5ca00899f03d24ff2423c1130b2a1bfc18588470622154c42b899f10a1215e4a6859710d602ac054809b00b6015c0f48857071a4ff441d93b10396416c28a904092d71bfc4cf836912560be418b49258b2a17222dfd0130b7e267c8a3896b124916fe2df90ad12de481c9fb50ad86ba16fa854c6ed215916fe49292072a110c4601080150621143e288850f0b7e42a2a38c15b28e157ee05680ab0d161a9aafcc97d04fd25ae1ab896a932b0d5c4ca55f783924102afac2f9062957ce0998f5eabe31b8419755ef9efe18e47da55ed8a9a4d3aaf5c7ed10024cbc340820d04a60a62a93c68b05c61b324dec1192185266e2fe805b00b2549a4a6c1130b2a1bfc4a6835713360ddc1ae89bcab83194ca9e4a3d8b1228f24f0c1a713c14b8e04392e29b2716246c948b38b0a22ca939c58324e54056346901494370d7450d41598b0a0562991c68f2b81271e2c0932288cb161c4e3411180a20442004c0510011118e23286f508c557a617082db016928b651686faabcf152c37755e58fda185a405c69b10161e641f755e38d4a1bf2af0d3ad0d3a488433492a50d99577e99b92208bcb16a42f255dd8196493a071c6fd058252741a780e302c9246634f8918885310a42ba55dbabae1bf437f839f2bb30e749b1c2bb26c5575e1be837b016957561bd86fd05764942ae9c4890df5574614f829d05b609aaae7c04500920642a81c06900ce540a234c06700da11a2ae6c06900da15eaa85c06900ce0264051950aab9717fc1e98626a38f02948e355c982663c7aae3c1b103d14bbe0ee92eeab8b132427655c386ae2feaae0c601043a18a2104c20904d5491e04f9246ab7f06c40b555bd8332065406b825cab7706d40c855b98066055ca8a55b789ae0efaadac35d19ed56ce6a092671aad56c65f7842117d1504e1aa8c709e9f3d3ca098f02ab5f06f40c8548987a61344283517180d201ac1a851298d0e5222818d171206244a2a81c0990146540aad6c1c3069956ae1ab8ddca99b026405282e882b30564a6655a9856a099a0dcc1b90255569e0258626a46302bc918426983f609a29d4c6e103fa4ea2ad2c1bb02d54bde01692f699430d8c65055a3ab3a3c3aad0cc4104623a52acfc2e3053d5676796959b82663d6aaccc2bf04d5565e33e8258ab2b0b0c11f559386ba3442ac8c16b2af946fe2c284dd02b246fcac6d55d0af546fe2c295210aee10c40ac91be82ab05542bb5587aab21b92a9dd53b1ecd560e1ab8df6ab030cbcabfc0e10dc9556617e955888af011422b451d8a3a1b92650c357194155ee26a9520aa7754ec7d0555985fe00ca7eacf310a2a3f52a9ec2c5047d060e2c784cf0af6060c98a553b848e3dfaa9bc58f232a00cc07f8502a96352c41aa835d17c952c6a588be686571b8c195553580920422a94c1270a5d20ae06c882aaa4f19ac32c552585fe0caa971c59125c554862c28574aa3f0bdc17a8d7eaa1707a40c8550992560d5449854f98dda4612a6fc07b032953560ea80b500f6278aa66c4dd0aed52c61ab8c0c985b0d7461652a786e64a9a9cbc58b0ded248600a802500b60fa42094755a002248426d84308d7309fc2c584550a621ae40ee93968d731ae422a85310ea952a624884188eab0beca9b827f08a20e0c37e8cb5058252a235cc4550a624d4222ac27f0b161d5435c86f708aa1a4c2a7827f03ba162c940445584fe153c13f858b0dee07742f484550a021b8c1bb94cca57714ac95d85269167056c2bd46b9a96222cc13f858b0dee535435c48b3a96209fc2c587550dee1a4ca6f94cd0dc6140c28088b307a21154a90817d0bd1533613f9537196a0d2c96b94a9a9525332a6fd4b129ab0e0c9a854cd8b1612e4a5dc5e10bd2169c0ea54b58bde19faa58c27f0aa21d52a57c4bb0831455e8ab86f6a95713242638eaca953008c1325497898e312aa46c3832441238626484c71c6d1d564708754a8cb056cabe515786ee0e8435e86fc91c3455c47051d1842e47420edc5a303b64af29d1c1dd28c9455e13f858b22ae4e8aa32c58b1b254e8e13f82fb0aaa4d429c9c5a120011d569c98754a5ff094c97f53718fda4dc2223c44724cd))))) (q (q (q (ReplayFast.packedGroup 6 0x283a0a6c637130a028c0368067004e01ac285813110fe046476c8f1d1e5211dc1d483ef0f3a1e6438787af1306199c1258f1f25d23cac05e843d0949025e0528029048a028c013809702523c6a04bc0a5005209140368f8508ee019c77080691e7201ac7bd8055014e028c02e80d3034a16747c586f91f020ab419f814d0a16144c7c4836d0b72155c0a8873f012e02ec05e8f7d25d23e1a1b6c5d70bb23e1c7a580bd02e21c8a0a6c06b1ef601a479c8f81067e0ab40d280d300da3e1423b80671dc20154051809900ba143c3cb879b0f321cec3978725029a0db405c816d071e07847a5459d80d23ce40d2806d1f0a0ea423b85150ab2167480f87da8b7f3dec33e8f8e87e3015405e923e83e75444b0841a9835201ac034865f0de207cc19a834f115107ce32f86f12442029404c8067002e01ac0148069044a0bbc14b833706a616fc7b18f9112b2093445e41a98cbe1bc425b81a9066a0ddc45441a98cbe01ac0d481f300d23cec1f880a5005208f432f86590dc2203a1f8c63106160c8c192865b1e3a1be406983f11f3907ce32f80a50132005c01481f30cb6196437c869d0dc20bbc4079477044a16fe033806b052e248c2df86671462245c12a89a08b7f23d42df82551195248e4918a4304aa26aa407c0a5014658020f9c0a5005248d20d4c65f0dde0294014895b246a01ac0368f9700d23d0c31880a50132017432f8f850cb60aac0f986f90d3a3f740d4847d101e092c95b8fa692b701b40338eed014602f49768fd9072e177a46ecee31ec609f47c844b7896e197c3788067014a026400b806b0052197c46e8a1f044a3db44ad92ab052d256e0338eeb00d63e5413b94cd117a09347d248dd8c620294035802900d2197c11e86590dc223741a888a891bb0294014823d1f06005cb10806b1f2a092446e9243130523760358f9503e601a47a080671dd602940518277130e095c19c895a896f197cb128a372a12198c051802721a212dc46e96230262232479381191085588e47380a30132287c467884303d2073c7aa5509814a005c014962311d928de51b86630cc223e251bca370cca23b225bc02b002e12ec25b84192a121052b12c8f1014a005c0149623847e3e0c1249621844a3db23a7c74f0611587e018802f060958763468626a407132c2109203100619fab0dc58f29c1288e2c683e114464052854d0ab2152429a8bfc68f07ce45fab0cc29d2c2f031404552cd8c02087480a434986921b92943c3c5250d15262a492ccac2b2a6455a80fb1495584e1bb9611a09a23fab04d6091a85583e1b28baeac1b2fc46b0821318f9531ea6994c719c548ce9198c4c942311245088616ac170d5c6bc5609842631dab03c4070bc13376af48cdcac0b07742f151bba3761842b01c5ed24d528ce05e850f087a28cab00d171071957fe2da92c4abfb12fc36955f5818e17a2a1bcaa314aa03ec57b51a18ac210848d086d7286d1586210856087e71ba41f9546d8cea1a1ca3693d30d99578646d941d0d9950bea50942f0861577e0db899ea9ff0ddca2386ff29fe1bf2aecc3490eba53c2a7fd5d929fd572603d829ea9f319cc37843bb877615b421b5189a9f24622ad6c531242d55ee1b18a8eaa971a2c33895deaa331a3c31446578cae1bf29b1c58d07c21402334c69d0cd21a1caf086caa2c712549b1515f8b6e1bfa8a7c1bd2b5940be11895f4910322047bb4003a2be458c8a78003205d54262a783e8a8032f5c16a8cd2a7fb014402a8f26833b06940ce8f16a7ef09341238f8ca7d307e484f53d38df64a9437e53af8afe162c0b2436b8b1e0daa9cdcca318e208545e85387850e0baa1a2c4c90bde0f14308842106894dc689585870a864d560248500a567132c9ba518d8d1a18ba8b4c0d701b615da8aec58f0a0d43ce03582c12bb9216613b843f10b142b69aa86a6a0eb0b04135505babae1bfa82ac58d0a11414e2f080cb0bc541462a886eea09f413c8ae863322d1413e31b863523193fde8278ff69ffb3ff4828817120b9413e82d8171209d412e825817120a93ffe82f8fff02e2414a820c17902ea43ca7f9cff319fe08446494ff3842a084c63748b19162245c13b8ff2a0274e6c05a4fd39e3e04dc7d54cc79ee604dc78c4cc1a43608fa65ec02d020532a68de909e9933161c37b4bc7891a4f4a5d0c55702c92a1e15887209427120ca774a07838204ba3c9d5c91e011c7e3c9871e93d31a3c3134995978e29740e78ba0857b17f433586288403080415e823c931f1ddc12180e1015e04a24b5c1b3032506e606e81b88917122c1da83fc928f23049b6862c92830ebcaae4475890211d42e2493b80a2014c18c492b8d160a62492c57f0b4215da47dc0d50259236e1628242914b06fc09748938f6a1e9a435c5970b91216632f88590ec232f242cc859197631d432f886b1916287c65c8ca9150e33040e7853506ae4f8464c87b50fc22494a3b486b90b232ec63a865f06163324660927d150e0d5c9f29513193121665ea9313198e199490c8cc490af03cc27743bd8dbe15dc2bd83bd2ab9214637d85ad091a10ba423c6b1132618421b5d1950a010cf61a783a1036257720fbc33d03ee0dac9324473818211cc3af47a5a70e19fa3acc5ad2af5109e29987ef2a964752183c7ed0f6a185c18384ec84b70d3c03591a50d2247aa003c1b102c5) (ReplayFast.packedGroup 6 0x457c48c4fdd8c92236a7ebc5a71f8f1a8c37d4fc187ae46327ddc39f073a458c37e4a37891a28da7d3c16302d206f42ba4f9d9f9210f47e3427380de09cc8184f6b807200ec7b5480f901e3e7407980fb15553e7657f80f11a893e5e94786fe8907120c2174f958162027436484c29f23065402081929f1f011c021819683cf026405181e699970f146654f638082520a0d8c0d70362059279dc0c31e6701040454eeb9e923d341238f4a9a0f070c9104cef893a1ac264bc7ed0ece4c7c309479d9fde1e747c747db992e1f6c7a48f750b823dc23edc7db04923e2c2e08f86992f3f8c7af85c11fd932461bb944697771a2c17186d294870f1430843e387c63f0251fc691053d28de1d78436946300bc00e8102945f03cc07c8b6a944f289c07980f916e5289e5dd80f11a91286e07980f916d1284e036848d26c107ae25881ea941f078c064839c93c306f40b549df9f763c8409a8f0291830b8c1ce451d943e484c9c7832d073a230428e81b8908f19842f6884693a70f5482a49c98d1e18b20abc15706a20a240c849ab99220d8c67e4833906606424d2c3591a210b1e1639364934706ecadd49a18ad6059212cc67d04b1248e15a892292b703344ad498d880e1bba4c3c5251235194632886e4930b04848e0850e9307193c372497185fe55fa4adc2bb249d0abe157959692b30aec353400980120fb249ac1bd0dfd248e14182ec9237124c1fe475b81be55fa34cc1c10255096615782590eb61a621ddc48d0775112e2258a12922f22f41ac835f1a0d2426290921a91eb3bfc09a8f1c91bb237447a8b4f01f22d1a47ac0f101e631da46eca89148e03ec53f41558b0a0552465c4cb048922f61ae836306ae325a45ad403158a0d7454d48b19fea423a451c8a3212610fc7fd48a3888210ec7fc48918062081489483e88ca7124cae0865300620ff208fc19f0a26047a440c5a7258921fe02583e890ef0124085485997ea0d5c60d400fa46e002400783ec906b0d440dd834a901f29745db80f916dd202e7798ee504963b8235dc6bb1ebd1e761248f788f331e743cc47dd9e921f6e1248f4a8f5f13244d1855c8f3b1e740e781c916651e7661481c716791e6653a8a6b03962912397cf011e22092c77e456991021cbc2b4872f1ec91d5e5f393c518551cbe440824d04923df22b4c24b1ec111362268569178d0fee00b802907f51c8e34593848d37029404c806700d60bbc14d4633893a173a2cec68d0b39183e26480f309d5007e259801e8baf3d447fe45bf8a9e4a022cec58d07c211a223fc06700d64aa21fdc22128fd0fbe25986890d9509162108cef0ab9007e036806707ae118a001c003014e00ac32f801f0ec20ff2098d3830441007e001801f00da019c0158027002e01ac01480690cbe0fec1f78a1f0de21bbc90c88a906a25454202840102121b841cb839508c606441229383112e0884315813087df486423f83ef014602640338027002e01a40f481090322288450d893488ff197c23f44a592960d744dd447f829a49f20d4c27704e64192098c13103510fbe00180a70056197caf391d907f90aae3708654812f197c2a986ee8007025c2ce82ab0b7e000c32f8687029a028c0138017143e1b4c37785df0949000e15585bf0b3a025c32f8cb90cbe287c05380a50d4e00a411f80a30132019c013801700d6000c2eb91730b2216340f3822102160fbc23f891a8baf1a3430740038052029411f80a70132130c00188f1147e272451389df05aa12747d440038006175c7c7460f87ae11a2001c06b0c1e01b4827806700d218d4319800321f5183e30786350c664522307d17b0c6e45322ebc6371fad16fe155859d014a028c01380170cbe287c91e814d094b263440d8103094a22d44af89c910fe03c42df44a5802e009c0818029014a08fc9bc806700d20fc641a93e709490aae2ce8097014a026432f82ab07e2287c17743f1812e005c014947f0442025c2ce82ab209a197c9c586c3299217f432c8631014a028c036806700ba009c00b806b00d21bc4191831f2a8648f4a72881b0212225c7828ed71dfe3c247858ef71e1a069c156847707520fc2155c2ab002e00a432f8a1f04420fbc484459d812e197c2ce80a7014a028c00f809920264fba2dfc1c71df111fe033806b00d211fc2eb86371f2a3db42df8f088baf019c03580691ef63d8477e85bf84ee20d4448459d896e21941bb9510896f197c93e44a590ee3fda23fceeb0c6e3b821f7c06700d60db646e836d1dbe09bc772436d84e609dc7b242ab80ce01ac347829a848b005c0138103014604a4033806912e2274c451885d127204647f841a980ce01a40c8806d20d6423430788b11ff104c60338ff500da019c231806b026105462bf857a826341b483f8ffb10b2423a04bc06b00d2025c9568097035212dc09886330c6e0c2c0528067002e01ac01480690cbe1bc411f82251ec23dec79c8ee11f1e07c413b81511f0227843ab825682a30c9437c8f1b0b3a3e2a098c65f134a287c098414d80d601a495640978352025c25b413186aa272204bc0a500520914036806b012e04c47bd8f850b7e3e3c23b83a90c660abc4054131814601b4013806b0c6e26140a6850b026221fc08c8f1d1e523ccc1558477075219f434d87dd08fd053631b865f02a1025e32f80970c6e28bc0a681518ec2)) (q (ReplayFast.packedGroup 6 0xda41bc92aa8c1f183c6578d470a6247dc90995752322340c5fb8d6b1ade1ba42f6902f0d2a1bf41bb88c11a2e1dc41ad87ed16e20e4c308502f8c1e14c49098d0323ee32bc6a392a31a7208bc6b98807258a3592670d1910df628b46709342995f32bc307c60f16e240bc91bc591246d40be1178d73100e359469c91f7205e1bec8a386951a064b1667788170fd247dcaba91911ad635bc8e08bf6a05f34e48fb88071aca08bc6b9849d0b2a17143f187e50ee61c4467786950dfa4f441b483771a06345c5fb91911ade285e374902e8c1f05b44038d65045e35cc4b089652292285c1bb899f0dfa457c2ca85ad0b6a1a54af48d5d074207142e48aad0fc21f943da87110c1e351c9628d3923ee33ba962c58d246d48d633a8a1ea2df08fc9b686010c5123061b48377205e345a435c2e70d0e19dcafe422f900e35948a482e30d1643446a9923f045e1f6446081c510d6539c0e98aad22de17243f187c3066a4ffc681952f1ab945be4b089650b2a2464380486b845e2dc4aa68807229208bc46087d9038a43446a9923f1aca17243f187c3066a340c556899d23b6351c26594c31ab908be91a880722921a2c11793ff1ab91b3e2d892c4845f43446a9923f100e45246b28597262e17144358497038a2eec367822f0df219bc8c6833517ee3f746b7916f0462340a98bd0d11aa6132c4038d650b2e1f8c3e183791a06476c55652ed8d160b8c80f959ea5d319cc93e514da29a2ab246bd3cd27de235c95bc2c5121545368a691911aa545364038d65229a165437d869525d235ac95b8d3921ea1ee43888bf70cce33ba974c8071aca45342ca86fb0d46165c6ae942325d234a44cf8d1706b62dc42c2898122914ba61c7889f06aa1d5468b514d8ce6131c4038d650a7245346b594231a7212742e287e10fc61ed43e191d523b60f046819003143e1a3ca45514d8ce6201c6b28539229a34a466487e10f6a452ca3a91d506be03a40798d390782320c5b8859110c2021c99a84b52b8e065a8a6c4c7100e359429c8a1f17ee340c33391db0f821f0ca59930f0fc634e41e085c5092e453295bc8071aca165c6ae92ad8b0648da8a6c8071aca14e43e187e3242a45345b8524f88364a5c20c523f900e359429b8aaca2cb1b5c28c514d90c24522829c75d0a5533260e785390b9132be4038d650a722ab2403d053229a15544038caf1a06484c44f4caf8aaa1bcc65c830b066e47646b786e70cf235ac2f6880716e2414c2ca89110b4216a46ae84cb23de345c1bb80e3139f42b437e48079992201c657858b0dee4ab48b24807a0a616846ae85a31aa6169c2d492ad0b1616544b08965155a575405a89cf29fe0ddc19a83a11a0603342f485310aa2201a4e7d0530b4e16a44b089650b16575405a8aad247e168c92785a117ee4ab44888d7329aa05ac64180d7059e4bbc06380c51e9e1e4c4e785e8a55b4ab49278d5303ba34a44888d7317ee0b5482985d90de60cdc377865f12c225948ec86791ade35ac2f686e70b42169c6ae81d509960e2437e8695058a1acc199881505e62082956c5a320a54aae68192a985f245da91fc58b03ba3e440ca90530b2a25844b285a30b4216a42d386f71aa6357491f95d5155a4bd41789317074217a41bc85310aa2340c403c8071a8d4a3e2a88502a49f414c0e0812b01be0384927928f2832162c82985d91ff649c406a8192a51f414c0e0812b0dca47648f1524fa49e227a931c5510256035407093faa49f414c0e0812f0372523c50b5243a8420d3291fd5e903ba0e840ca807b2bad48de37b92370d1a1a446b58c830d72498a8f8c58b23e11df62c596048897271c225877c93ef161c4fb523796e20d9c37b8691190547062f683f2a0a7155437f91c10bc2178c829896112ca1bec163c489058d47062c591c0a46b0ddc50b51c1942e267c44f518d97761bb411751818ede1eca8bdc3c528ea50e430851658dea25844b285550bd2178c25e84ab0b521bcc8cc91652bae57a41d051659a520cdc1c486fd06aa0b042288d16a29b168c6a9514999060d641b38d1704fe2dc28a0c66b143d43ee0ff861b213d16be2d78154a1271814135508f87ae4c2283fc0c903d14156b0f92ca9f7714ac06a92ba99a308c408c8318992f090c161834a891f1994247432f865a0cbc1618cc0952717b4521417b8fa21f840bd85c889c73eec37f43938782440a127c4e3072614e4127867915211e2e90d953c849f14e41278539150a1d361ae8a7e849f14c432f9213150229fc5318673049e08c4549439389c6197c33c8673199e2f5c66885ed192e1a5437e83690e9a1adc2e18c770aca1fd43c583570726326c1bb8caa992f17b4359874d902a1fb42b28c76849f085464b874d049d138e2719054992f57942738c96a0db0be441047038d2a1ab49d5870289c714e4271506b902e1fa41f944e38a62197c33c86731522298c54982d50bda2a149098a810dd229fc10a856505ea49143fa84e320cb1db418450558a621aa45eb9401195619e43399213199e334464685ed0dd208c45448c77042a159417a87eb0fea1dbc3b68319026a0c2238fc3eb0a5501d601d83c90e3e01d2827c0f9199d407e11182250d1649ba7fed1812282091c8b24ffb8a3e06e27fcc357183d3fde28f8a0689371b8417f82fd12d2126a7faca310c0e478c9e14ff1abae) (q (ReplayFast.packedGroup 6 0x16ca5751ad80b2091c7c44f758d2e08ba51fc087147d27363479396938b0f5c261402580b6009400a8419082e12c48d6862507d113f627e9534916f22dc11549c18de626de2a68555045526d62c385e0926319ec37848cd919a273449891bf129924c649885bb045524c646690d11399233649888cc93131a5c35849319312044c2aa8931136a25be2d1934e926326240898555283227048ec89c50dce3dd42d089b7099624c42f685650fd61c3493582f712dd3dd60898555283200540118225286a3dd24c4c0ab0d52165437d80ad28021a9a4b7c96f240e2622a00c5952bda476411553f58bda198430851bf897619ec2aa91be8b7f161c2df53e783b2537a9e6c0492acd465e267919696b72d6c1b28c84a7870ddca8894fe85571b84371865929d20aaa15fc2bf1e7520269b98808a77b3fdc45286fea7570f5cb0e538f81ca551a9c5c48f2abe1aca9c2c58f0a114e0e41584f9113d4de630081f90c514dc61c5915e9fe33fc4aeb86fca053531cb06426f86ae326a007c26f20510036015806709be45cc2bc4009801e0034004501180be019480847b188de10f425187b100ed4d962a793638b0e14229b0d1950a0d4d0e2658e2aa66f1b94979c4dd25e50b6606086ad05b14bce26d803283d71a440f5502d806e05d481652db893a1adc35a865f0d2a1bbc37d85310b2a269a8dbc5e9036e1782878c4f9236d3fb62f9869704890b1e37f85e3058e178243bd0f110ee18b27eac6e7286111ce0218224833f3f547f6419d833a3cd40cf8f14835b06b423940e782c213740734d539aa64bcc96d48bb80d622ea98fc37706954c7634c8332a4970d941b1924aa633168437d5317944e298407d8aaea58b0d945a841a983523b5a8b1c6fd22c61bfa392c19103321614ad242a380c60a8c392527b999a093c669484d909a49ec28752098d1e19dc904932312d14afe1e294811485223e518888ea55b0e24af152a189a6040a80ad3630dbe4052947c49d0d6d41063388ba2a04b15140835017a08240940b7901688f311bc23c5277827248fe09b8ef4a46f019c14b5211847e4dcc15b8296a413189c41b821f0c5d47ae991947ca37f016c20c4b8ba37e2e2c54d51bf81e203cc685514d899a4ca28a4c7b5240139461778296865f1b841974bc98dc20bfca3e4b8b97922e2c07c8a4c979303ec0788ac88897112c7288bc9038e2c6a7d3cb1d15ce072c5304f3b8dc64b226b9cfa70af535be6b78d0d06b62d9a6b7c365171b0d5c5c64d6baa2247aa163c0cb058d047e09b811e9acb06dc95f4bf7805a2fda35cc6090d711156304845497472e8c910484d88ee21326aec587251d354e23892a0922f09b448b4d4780ce49da69cc2e3125534a6345959e9a2f1a249044d038b124ef2670c1891e7506c60be81b0995f13349b840e3870a038a416c0471059320e17f958097ef00648df4ba3a7ea4cda572c37b25ad2ab609a959a876f16cc98e43ad875a0edc28349a1844608940fd917292cb030c86b489f808e484240ec103020e01244e348078b1217a22e5c1bd01ae06144d042c38586090a225c44b0392073c5d1444ba8ce2b921c9d01f053d08be1178d2906aa345c44f8807229235941c98d53089635cc34593ff262635746a38aad0996165c66487e10fc61f443e189650abd112e1c98d53100e08bc44f8d2906aa345c3078d39089635bc8a485cb1aca127440e8d47098e25846b5868f155a1bdc0e785850b9e35743f185972a621f0c4b2c14323b6536468149618bda43d43309439148520764038d65045e227c69483551a2e183c69c849d0726354c2258d6f2292172c96785530d1e1bbc6b5865f0bda2fdc16a86b7102a20743f687e70c2217141e08597138e35721c9c807045e227c69483551a2e183c69c844b1ade172c6b290d10ec255d46b9865f1ad612745fb85ed05aa1adc40a87ed296618441c98d468897201c8a4896112ca112caa58d72889745342254b718b0a57e2460c68b259d183e8d3827e8b9748fc6a990d1155a201c6b28d73247e354c29c8d47254634e424e84cd045e34a40e785310dde338432f859517ee172c16a93190fc9112e90c8d46845f32bc3078d53045e35cc4038d65246e34e424e8b710b2a165c37f91471aba340c55688a5023223046a385810aa6112c87148c1a46e34e45b88595155a23043da91471a06267c68b82f90c1e354c37588071aca32bc26391d521ea20841e08d6b229217ac34786790c4d2dc655688071aca08bc6b9849d195e17143f187c30c1e354c9568b710cbe287c681855323b6131c6a34b71900e35941178d73093a32bc2e287e50e221f8c3e1860f1aa633bc34a93d10dfa340c1bb91db1a2e132c1ad8d5d19062dc2956c8071aca08bc6b9849d195e17143f287110fc61f0c3b9860f1aa61bbc909865f1a0633bc8ed86950db61bf41b49176995f183c91f8d529907161437b837706f6201c6b2822f1ae612744b0896519de1adc65786950592320c37d868f0b62575c03d81d9270206642b78ca925574b2414b5237a55a48da460c99f1a2e1bfc3b888c0a46f4aac91b8b70a5574aac1ad8d16a557201c6b2860f1aa635742cb84cb12c22594a7f8c9106ee267c19a85b91a062ab405781bd0a6e476c12d87c316e21f8c90a502f8dc6267c2b791ce995f08bc6b986b7059e2fda460c60f1aa6) (ReplayFast.packedGroup 6 0x19a600a86689dd300549e94e55802a51b21b5c01506d5339600a90f2996f0054a9c4c99802a404a51dc0152bd1282e00a95d693e30054aee4919802a246219ec015067927b600a95b893cb005495349df802a54da25cc0150971275e00a9558938b0054a6a49c1802a463a4dbc0151ca926a600a950493370054a8a4969802a25a24c2c015269925ce00a89a885bb005416e496f802a4be20eac01503a9253600a92f492430054941491f802a4a92489c015250923de00a91e491e700548dc40b5802a02d2477c015233100ce00a803291d300548ca48e38d162e8a46fc7f907e5234640087f8919b0e0c95e48bf917e437a2e6c0150b46152c2e648c582b6536245fd0e10dda433a45cc01529751ae68d886b8907716b441d48b78bda1b9c65b487d8bde506a433c325114920ee26a86ff06fa451c0ac8759025251cc297475ba5b215e2396c99319dd1c8636b8a428ac70f1498782758fc2205431c417b842a198c8574177810e4b8c0cb841d0ac505ce2cb81772402483c3d9817304e905de0bb817b26b51c76348808705391b163ca829a8abb1084504434588420f1426483450cbe1bbc29892670f721ecc40287cf296a55dc2ae4345878a10841a29577141119760168ce48b9b0b1c41245c7a8e222ca23ec15b069d105e00a85a1201a0b1c98c43d18afe178a12bc49d108d08aea1c94748313477c67741158b42178a089c0151172400413192f2815756fc0cc40a987a21de204dcce10312040c08380db243d016601c827703e201cc38e825680af14546a9404f819a49d2012c0d50255008e3ad812a80433e747744015804a00542a5896e802b0094027805900ae270419a801510ce47644f680210046016e2898f1a8047013c4e08335002a00948ec89ed136e4f8a010c05b00b23e0a00ac04f004a016402b8021002a02ac08181dd022a275c1158115004a013c00a8021138202ac0819397013602a42c389b703ba17a4362877d0b2a0cd4089840d1b264f644e384c5082e008c47788f711a2237c7f688f2882f016c09b85131ea9008e01280150042013c4e080ab0206026c115867903ba4e5c4db80570046244c12395fb1e3e0e5437e40238046015c66390a2845719cc04d4115813619cc02789c1066a26dc0128015004202ac08181dd27c6044c3be85950152161c2f4809b0cf210349ec84c5022a22fc46288ef27e623a417a86eb0bda1f1428c4115936e026c01280150042270405581030cf24e5c01185cd06d23dcc37e95fb122502ae01280a90b0e26dc28489c10136013c0558673122210342f48397139d02a604d89c1009e0cd40108015021202a4a1381130a6a19cc20b4113804a4764a0b40a9802a013c4e08021021226dc19a80250046015cad1865d03ba4ec482385c727e5026e4db86ee804b044c2ca95ed0455008e00a8023044a0094aba822a804b008c00a8221044a266c23e802500b227342c3940d2762026c43e88ef136e19e432e872e813711f42c38023002a089411089cd27625034012805b00b226dc33c909120ee18dc84d40258a6200940898595269e08aa012c04f0a62484c054809b00b2008400a80230442089423e899b139a161c2c493af02064ec40458ed7022a20ec39089ed004a412a08ac99b009e14c49099427022a14d4aba94168e4300540118fac8cbb013c02b89df0736568a31cc9a72aee33ba23ec015004611f411045cd809e3f0c7b98395235a3eaa2e3c0590b7f3bec77e82471e0111f600a802313e111c632e8f84882f04544f2897300b2015c174c1191e350b4e2c986f6815b14d48ea404f938202b4376804e85971604986404f916e013c2e689c1015602a47b991ad1f56501c20b404f815616fc2e680a9116e48f402c8057009e3c7c090cf1b048e3c62027c0ab0b7e173405488b70b8e48f404d81e1031205f40b682e9119a016c02c804f02423df47c18f391dc2509416982cb00c2069494487170e4211c423e85db2865048605585bf0b9a02a445b85c7247a026c0f0817d02da02b44e0805b0c72091c7d28f3d0a2604841858231061e3e8c33993531415048606981a500b63e942e68121130a1cb432e873b029e155ca224639815616fc2e680a9116e48f404d81e105d202b44668f6505aa0b3402d8f6d0cf619cc9cb891f147657ec31c8f788b8f171c2e680ab0152015ca13923d11c6091ca1648e380ae50a245bc023002a089433c80ac8b7f02b42e38057004622dc2df9277240d22de20b85c70b9a016402b87dd9dd63f4c09b8cc7048e3c6a2dfc679213d105e17480ad0156238c3c28677250216fc2c4892085d302b42e385cd119a02a404d8059129a07a40e782e9240e22dc775867b11c50ba646685c7129a073c054809b03d23d6a056c023002a02b42e68059013602ac17482210ad102b605685cd0156105c054923d138a1f7445b80570b8e481c4db95a2916f008445b825c8fbb0164082c7dd1ebd02b6056868b272e02b420b868b1932271405580a9247a008400a810527623be24e2c8cd0b8e073c4a680ad0aaa46fa20bc0ad0d1648e420b40ad8b9a02ac04d805905de15a405693ec882f171c2e688cd0152026c02c894d03d2073c35d40ad813602b402d89b7082e106465c89c49f17155c217447d80b601647c5847d1f05500634792cea1570464855520780ae3c5c09a8ef8a37f)))) (q (q (ReplayFast.packedGroup 6 0xd945ab53c586c62a4298bc361149131ce9e28757042631ca711ce23084238aa513d317144e2c0a8c1c5b723054c1e03d80b4969f0d841af8b4e92d704bc99f88fb12d54a962f9926aa413347c1b28b9aa1430d945df4e4d91d2098c1054ba5974a073c5e54b9f973e51ac8508e4ca2df543c22d415d804e05721c0c3812549401e1bb92088227401c08946b98b221ae2816c0bd205922460fc889089f313e4a4150f18b0a4c1a808c3b121e135960658d6497ef00bc5fb434380c2404215fc343057d409e1a395d88a3b0cd428e433daa220cf2071c0af01c5235e33588d6996f0adc8b741578606055a139c2c904e5224600d889083ef0ab40fb449b8cee126a5e2d511196d2e7e5cf8a5b039e2f12655c361204e2daa5ccccab06ce2e62addc04907d10136041804cab7301f47f355af9d0a046458055ab870e453c37f5343a68638a2acfcd4906ae37faa91c35914d12f4e5e995228b6b1bf42da8a0aab370ddc4e7538f8dea1b94415938ea9eb09bc63b83591a1509be1b1826ea89f513c6a14ca784fe329a0bbc3c102ed329e65394f4ab2f09fc48b545fa77e517c69553bf86aa4efa9f6d3ed1bc60d5c6925587825a23ec26993faaa132f5c1688c22a1bf108486f4b47aa122d1c1ac8b5eab030d9459b549186ca5242abfc0d710392f0e1b28bc2aacf07242e75559890e574aaa5c2f51b0911ee2a2927884b311ec12c553987ba011c28441bf838206fc37f415d805e006465b899b04c2057405a5537ab5e16e2a97c4ad0d3e1b429e9c4bf27a5457e1c3915eaa370d64689537589924dd2073c30301cd5456a8a8b2b06c62cb2a8ac36506ce2f32a87c27f117953a6a74835906ae31baa74cc8706c633c226bc02f09ae4aea48bd4e91a260d6463f48bd917a245ca098c72aa130d9c1ad8c7087f30fe42dc550586f64d84368540796560d945e651ad85c646b2652d40705312d665ac8ca4a9ff030c14d54f5990a0d6468c54f3818e521aa45c365165d4bbe8f8845725dd2d6e5ad948b06ce2dca599c3651665238e001865f11c553a61ab83631945537e5ef836317e553565f98365167d533e05794f2a82f1874a0b54cd92364b0437d54c781c20cb2a61c043008e0662a5dc1c1066552d601988372a3552be4e786fd058a0ccaa4cc38912094e0e1e99382a5cb16b4972548b86c62d6a652cc8106b20d9c68a827f16dd2d661b1835706ca329413f8b58994f0d8c1ab8b5b04fe329a315c25d2a6a18aaa41c0db2a6952066168bf8a8fb00c4a3e4ff18d1e3fc2a3fc0af013a0bb27fccff917f151f6017801d244a1a3ca30547197f251b61b28b44a8cf027c05984c2a70717f41f393828baf06e42eb54618006197c4b488370c4d51169b086d29c030d5c700543586ae2dbaa19c23f2a7a533aa18c969082950b604f808aa84f56ac68f542592361b2a8bed17d008650862458462a83726540e381cb1631505e27886e4a81b2fd41b28b40a80f521c14d42d38d0e0b4a9d4c6e1275218a2a01d1e31055481e1c59206a7e7007448d53ed86aa0d7468953e3879a277a2d7c4d50b5d4f667fd83329ae735cc06b857aa7a70b9c3694bd1a7a60d5c1b18bd0a7a72f941ac8bcca7872f6c5f753b187160e249b053af899e1b929c1c8e91ec94d8625684bf01694d6e1aa8d0aa6ab0e2405a437f86fe4d52930d261045d4d561c080b4923f247c3654473853211cc14d5353a6aa140a9a7c6f50bd14d3637a86cca66f0f34019518f91de463c05a530fa28e12549e844178afe105a921d24306654c362d488eea5eb0bec97a834ca5f30beca6c838325eb06e419952f38476196296cc49519b91a9635286a301694b462c791c28baf03542eb514d8a86453295ec0870b2206520bbc59102ed223e447955ca3670ddc4cf9195236606f43ec94f6a54f0a6c8de8472a54b0bec0de834c8f3f1e7ca0f4fd58cc63f527cbc5b91f2d4a26265817aa50b230413f491386ee544416385a906ee038c05a81df0bd20e840718912a5071fac3ff8680a4ff16348d852778dea0a7a492c587099e4c5449285a128c145a68b4881ca4eb41d414d525d836604ba91ec58f0a12066402282f0a30f22ec37e5185a5720ddca8890db032a054c51d447d83b2074c8d988bb08f9460e2da80b4a1b70ddc149828d257205fc1a7503b83b2074c1cb94472bc602d281cc58f262a140c26980aaa06f331c7a44eed8912118a1ccc3992095110687190db0876437a08ed03b023a10f421d9036823b460c22090388043008408e843b08823bb281dd03b230e10fc8c2520991fe282a903c5a90dfd02ae0558196a3d71bfca8786fca3cf169c2d4837b1389479617d8383196a52649da41d5a5a202d40ea927f117112e625c88b8858f0b1c37d51df85320a748dfc0c505dd46e604484629efb57fc7be51ad86ee54441d094e703a6466648c86fca32b0ddca7a899ea31f077c2f451638efa22e42d48912a1e716844cf48b98b1622e200ac0152705433e00a93609177005445d50af802a576a851c015266d424600a92f2a0b700549e142c7802a0b1a44fc015113d412e00a9162a02700549044ff1802a47aa5e4c01517913f4e00a94fe89c70054271449b802a126a509c01514253eb600a925c9f3b00548f34f7d802a3fc24adc01512b5337600a8cdc9ecb0054ac34837802a20da7adc01520b5) (ReplayFast.packedGroup 6 0x28425a960498e7182463941eb810a0f640f5523780d648da8b1d3e306d5402690f92a113a5259e0438591266a259c0ca44298b6210a27e3c377196a52744cf92d90df9340e2d88fc692cf035ca9a489fa3ce227a254d00912ce340c2548f5a822b045416d9162a3cf00c4988411583ba40243be9251022a4ae48f3569da52a56f2aa8c40d082214024a7c2e312c52066258858907aa27dc2a7894f26ca17a41dd881908c52d4eaa8836516a65542b2cc7f7057d552e017816485ef0bdcaa553cb846235a2978d65928b913b61e284ec80ef01dc97893caad370bd48dd5699a016598ab4bc9c71aad4706554836514b5461686b8412a05731e41b38b66934b085c038902a922732844d242bf8cc64702103c207057d0ebe2c083ae82470bfc09140a989a202a2006c069001907562c581d488fb125423e488f9922244a246c48d111d06b602881ac994f1bd48c249c18d3e27025adcca716b5506e1c7941aa2c740248b1409b8082026a5c5c16d17152f2617e8bc8a2d316048b49314ad2b0d94b49c357166151962c29464860f1fb41835691842a5792b47c215181d402e1b2900aad1b0854642568b859e4a3a183c3c5060d5a261e28616ad0f0d8c5eb568591ba0d9c5ab5683ac3e1a12b40c01b048159fe59a836517d159f6a8388ba8f6302f43d8523ba47617a2b3dc3551a35525617d83830dfa52544e75659808259620b0c58102c20eba404c38310121142b3ccfa51ed958ce2c781dd2012153cb1956778d1e2d1a197c6df065d26d61f383d3136921de4158876a49706cc1984b47a4962d1ab3ac3712b3159cea928699066159c61bc84e2ac43103cb10566f84fe53a2b36c4c92a592b965728266a8831034a20566b83220a141d04c7d98ea0d6468449a5934a31f2b34c5ad133d599e34782bcaccb0d945bc566395360d6c524566186ca0d5c5ba555198f60d9c5b4466d8cda5542b2ed65d17e12dfe1b28b7e97970d945e5565d86ca2cf2a48d65d16d52476a48891cacbf597c1b28363148d597e53f8367149159761b3836518f9596e0de80b4acb351ec799809f04d5558e9b99562aae30274ab852d5a1d64b5420a41418e6a0502235c9b708d5589e32e921a910f20dc85146438c86221a195c32b2c4e0cca957c583255d4c7698e86feacaf0b3c89c4e5180d6019c04c80a51ca15956014802b0c0d594e057838b139d5946013802b09bd0fe634e867107f14d561c5935482470e2c0918332aa0f0274a83564fa8ce2872b26c33324e21bfa380c489090e1c027c6cf8d1f893e967c182471f49592e53e849d14d959261c2834aa5074a0c80e5647a37a4b4ab22c6710da13e3e7c79546aa9f50741d0459d8dd6167223fc68b08fd195650b89af23810fe637d954f0dfa19540e183f8ac871a5c21087a4ac834cbc99591c0ac7f4dbc96f563d86f6578a9d0c2f9274158ee21088d0ac7308c47054bbd980612745fe496d977a2ebc2658bb08e97153c3a548d192da234424754978992525aaf5c4c70a66561246fc5ef2bd6237ab1bc8a5025e06cc3ec563585b60e6cb19c8ef0bd158c624e916a977b13242638bbcac5f1ecc3b783188f8b08c44de459d8f8a5592165c2cb0b3942f6118811921794d3648c88f7269906260c48632a95312c42414d73a952493a086cd7308625574058810d0aed0cb619686990dfd58b626c91e8946b1ee42108a348e4f1c9c11386fcac5706d437f56298bda50eab13c4d90a4648b437f562582ce24d60dd893482ab16cc0aa4f4d9e663d8c05096048f271e4c7a650638352418ab11c3b31eb9071e0e781c716a950ee1e2943b148557ceaf98f10ac4310342f441e1a36e07842f45619956e2ad45618abf15662af44b08aba8c2717b431d932b0c250efe37183bea8f7586414c4b998afe51ea5a7cb4f173127f635689fcac1b506c5714e7b8c2e4cbc1e28e7aac0b0ff42095601a8ce104a8fdc7b523f54236371852f8a52102429748b184622972451c8a311624232afec725074157ceaf98f309f1b3cc41878f8ca6970ae41765255a4aa4d2c1d049799f1225e47b95553813e02bc0f154898506554a7ccc2771dc1276e4ed901c8cfb3f947ec867d1f3148ee24385e2877f1b841df4ceda47633b2a34c8a52683281c37f52cd97fe046461e51d78196130a835d06b19dd433e2c385552bce13348e194e308063eea511c6610bda4afa4dac83713ae4e922ceca230b3a0f842c6868d291251a402190cf259a022405080c7086e475a1d7c4cf136a0ebc2bd4fada6823eb47b255b5ab6a362208ac57f02291b5e36b84ec8e431a2c82043078e420c1a05fc49d19de18cc4d386b708ea0aa40d180be82ef480493380e902ed5726035806705392e76690836517394d0e1ab8dd888ff11fc16e95c901690afe83a82bf0df93e4e7db8fbf0cfa3e4a470c8e1268556362f791ba85970f8416549b5899e5634188474b8b0e274c992921f07aa12c426889b5236e17a43c0874b08c557ee1ae8cf8abf3347c1b18cacabdb19dc7e0548586c25212af4c35d1a81293e98b8a4e9963072465855dd838e2e92aedc36517f11d361af874cabb32c6424e8af0abaf0b3466d55d3859e32b2a32cbf728c9517614e945d053d4c5e1ae9316ab8f398424e8e92a6674ccc82b55bf86c22cb2527ca4f06ca2a72a87c2311a4d520e2f9906ca8d7)) (q (ReplayFast.packedGroup 6 0x13437b404f85da282c961404d80b612a430784dd099e16449c88fa3010658f4681804d047a006c02781b30742055403e8a0a836707640e98c9882ab0424afe404f809a020c681963d0b22016c26786910d1212a4307939128fe0e640278d47129a05547f3404d8106340cb1e859100b6133c34886890952183c9c881b31062088c39386e30dbe082c91190a3009a093ca3f839912b605544a6424f8ce615a2041c59100b6133c34886890952183c9c88fa3036620c411187270dc61b7cb55820b2146020c21491dd24e63e4485783990ad21bb44bc8b5b12260db412744298ade15cc37d8eed147106ce34884a90c1e2f420aad3c10ae6118a02dc05b23ba01f42c884290d12055406684630ae228e437f839529f1055602d81d900fa05542c8809f2b9a26dc067405ba6161644ae68155085212a434486911062282c05a95e31fde1bf47d183bd0d2a0b144ac90af074206cc7d8884d0f16339c32f86ed0a02016a673c78b0dda25e202dc5310dde5b044ed805b2052084c12793c293b73a0458385391d5d213648d961f2b1d016e2ab843919ce3afc2f7901d13b61fac3fb805b250633b415f863b0dce36f202dc3eb00b6213275fcebf165214dc7684ce7a72608bc6738363049d339e6e48ce70f3e3b3a9c9c591203a276c3f6841d102a15ec0bf943f08c53fbe7f7930ba726183a7f7c69117a13ec641891a704453de6985829a8f1715a43c58fb11fde09347bc534b87464d2c1cf45b58b6a1beab61c191168d39266c68e49091e392a8d7c4030ec110ee032846f087646baa99ce3d0cc638ea9e6c49501694b9e0db81e282970d5c0a552b1820e040c06d850093931bec95886fc8f3f0b3c109879e910f54cc1ce43bda5ce16b451c43518cf24c8a131c15b05f60d445fb83bd04c6221c10f93cd139107a691f81e8a3531e748d48568ac1b2cdc5f580f114dd3e9e1ab8bf8974b2e947d34995932a5832848c20b2121461e4c291868daf18543dd86d6840f403ca4c8207261e451c96f8727066607040fd87d912de34a2832c7f505ea4192b4ed69d0445149e293852d09b24a32b60c05b12f148e62f086f524721b0437752398cf648e2b5fc555058d54161ca9504ad7b2aec559849d15855a2eaf38555147a12c46b9561d95522aac3308aaea0c714d42998aa6848b132c12241a98352418a65ec01b197920ceae78832abbb20dcb0e54c383b202d2110d4c30441528e131827e93cb27940ad93e687a3152c1e8542599221a3c905941ba0064ab620088d6a4170ddc34786fd133e273c4ac809f05820e8414d8827235546a691589589faf162c2e64fa3866a59c272bc2fb2ac64bd2659c6d90ac930ae9058e5718560b3c65941e7aa1a079a5e3cfd7240e4ab405a4b99978e46a42f049258b42133c98a89251732400440e4e539dbe3b941238ee09a4b3f147d1824b1f0131ce061948685570b1466089830c920c7c155461b8c3650423abcc730eae34941088cb2932b2654a0d81c91c9d2e965d281c92bba394a562c35f158940fe66794a31a85408e025804528b93cfe1ab8be8913f4dec44f4a259f6e3ef42ac8f3e8d03509420a426984fe09a2254c5a1095111262f783c51486408c32f820d1776549c69c8d29092e1a54129806f0d02289422449938cce5a2c4c9903e8a9f153c4e956b78cc617b431f43d18b3e0f42ad1c52323794e7629091bc871b027c04e838c9f4b018c9ce4f8f8cba46f278fd2951f1d0b36b5e82cd1509016e78f95a3048e016c7d255a39eda144c78c523f836a06dc37f4f17815e5ada556d5a3247e2ab409c8f16a47f48fc77c42cd85aa0b3454b56bd859e0b3457356bba596533289ac5350a6e310278fd1350a263c7ab5cc4130bc21244ac756b7813a0bba3eec7dd12f1575e14882ea85a3574c5ec8c2505a23152ae9d5d72ba63902b5ac2010ad148ae059922aa18f1b0c7744fc394c629a45338a6d14e6431c53d48b19162292a791cfc31e0a04d4791507fa0fe02bcb574fe98e5e3fa4b5a81351e3e092c78d56b59f12092c7d54fe99fd204d479856b38402507414b56b19806046462656af81920bba474c8e90a095ab615c86fca26b3e9489a55d785aa575ab55c2c311b61bf2925c7932be61cbc35d824b02663c6a822c231023241128f4c2ff23d140461bc924a89e713cc8088412a4175aac166920aad572f7c1688c66ad5329f453182d114d55a9e2a99212947328e437d56a5ab2a54f437e4a0f941e0e7ab51c679143d57b651887a2a9ff53fc65254c7a3ae104a8bec493230932de8de92a092cf531c37242458b2e09124a3c96710c122463438cb7128e224411f508f8966508c1eb95ed211e4bdc8be8836a91b17cc122524ba4960e7a0d9c1b30a392026a468808ad431f844d3407f80fe033ab46c2d5059a32129e1d3c32d1a2f829e1c213042e2fe25edd3c317b6084c63d55f1a8721e9a83ec6e305fa0bfc9a9850322c6040a13ec6452be106a676b81a904fa41f2a3dca4506ca2992925d24b28f55a7e53683c514dd25564aa8a63042a29fa196c02d05fa0cb2a47d50d1419147601191e302550dc617d83710a3a523ab3ac685086954ce14d829f03f659d28aec54522c604041ee915ca8f75494a9953e3997e13b2988c96f05354b6626386e727294a869b7947a92ab085c4aa44af819a02d425782ec896b) (q (ReplayFast.packedGroup 6 0x1a542f988a5154a0914aba8aa2914b212472a868727fe4c5c54e886b102f1a7c48c85b31eb51fa611782df153e2a841a28097154a2a7445a8b71262d1d3613f965e8ac32a7445a9285262d05ce04b8172882f19ac3774271812e05cc55388a526a2154c4408531154e2a8445a85630d722a7a0b9ca9d0e9a2a742aa86f3082e0cda04bc60914ca05cc55586630ac2025c54f82710d2a264c19a8a99057e1fe43f487ed102e507c53f86910d660b2446f822e932709c434a8a6502e62aac33185ed10923f4c379939f1536154c5518aa10dce131c9d08a9906f22496808832d2a7909c63048a6502e62aac3318097153e1bf41bb8bb314fe469cb31417394ca1824424867329f205cc54f80970cce2abc910869d06fa54120b9d1911546486455086730dde14c48ec8aa7188209c453f91a723fe29240b98aa484e329943338bb30d2a09c411745619882025c54f4417845e4c5c2b085ef1092162c7eb91a715462a7c46286950aaa5afc20b859511962a92462d2070df61bf498c85a707120e0c4e248a58b7615862b08e7f1169158611785ef07060dc437e86ff153a1a542ca931707060bec117827f118a0d348d38aa50286158454f4097924a0ddc5328aa906e21bf454c8695012e020c45292192c822aaa452c09714fe0ddc37e869506e22a6455083c5078e2aac8ec869d045e2a9c4c98aae812f025c4528aa0924b29945548e89010639fc54c88a515422124989855324322abc55585ed1d262a9c2c3892508ca5afc1178aa51546165434b88ca9d2722945509219155617b49898aaf1eea41aa452c849114a2aac39091d923222abc5538aa320c6158a744caa91d122a841e288a50c2e2aac3f991d923221eec55390f515453a2654d8a65155239fc90c8a9915564cbc3f5876f0fee195273fc8491f45025e1b8837715321bf45328695012e39fc1e093130aa6486455789c7155617b48358aa70b0e04544474e7f86ee1bf434a83c724322aaa1e3c2bf26560f1a452c5ed08720f1452187eb0fee229454d83770dfa1a544668a99057e2992466c45125fe08ba452c8491f460ce42f68a990dd20be438684c709922a8c552883b2cc50d4e4c4955f091d0b0692e88a507410536a3b8383119a0bec0a694af0b4e1bf485681b9013e0b041a941318052005c0984e5fa8ee451c5064e57864204b26d4cebb1d56108473445d1ab4e18a225dc5d10cee12ec34385551b5138b61248ee09bef0bec92145d18d0e19d437785d10ded36a691c86ca86ff0dd41d0435386fe0d4a6a3c1fb04c925567f98be3179e085c602408392aa020a132c26526be40626a0d3270f4d23ae2c386f71416169c25588ea9a0703cc0788cf699db34141188bf899cf16b437f437384c20dcc1a74c4185be2aba094c12901be58b216fc2df1451220698b8a9c85bf1a2442482df0d82220454c90410dfa2aac53296ab04623dfc1ca833695f708c47bf42df910249f4344884917460b8c1738f7d05be423c554488195f6287c54e88812462469c98b488191022bec50f8849218e1a24365869f05ba45ba57dc6c127a21bf41c188b491032124903888111ee0b7457d42df95322aac3048a2905be090c53289550446198c118867b22491d561c78c41153a48646668aa923b24644339869d0d462abc3aa88b50d724c5a3aac22f154e1bbc2988aa315422a7c24e90f506aa0d143da8a9b154a4c5c3f0955b0ea9333633986ef23b246443788ccd153a4c5c45a91e5066d333650f8c990d1e29fcb2f835904fe2a6a64cc5fd255a189a620c65715521bec2ca838f154221248c891d915462a9c8319317116a1d343078721153e2abc87a9205134d2ece13686fd06b22a6c1bb8afa87731a1c984841507721a0257dc74d153927be29c8562929b154c43f404faa02013a0bbc4c902ed21f6af78fbe8f173504174d25f03671e2c0c5cc41241a33346d48c9903663a54ad082e91d26198c6a0821510fa0b8c345818b0cf65784892487d988236a46a081b31d2a0ba474985ed19323a642b283570fd637dc3fb837727120afa174cd41241a33343478e9715f60ba4aba8e7e85d306cc74a85f31b520bd437495a102320c643b8882106ca132c5d993ff1d1106ce1748e991b52350417a920d199a310433987611cfe1bac0d9942323fe3a4c7448667042a132c43e8e9683673a5c1748e9915f636a433987611cfe04643758c411a820bd49068ccd220e253437a868f1d26199c10a85ef26ce1fac3fa83570e1a1db46fb84cb28a63a2407481b302b643c478f90ba929b0ba474c8e5f220e2bec6d486730ec239fc08c86ef18824ffc7448421277a10cc870866728363a4a174d20d199a27bc390418b83160e846a0835706ee37da0c5c94d1b525684a048afb0316153473f925d05d1062e620940915f648346668ce71d2655d44c0867924ba3fa40c5810699cf31046d495a128122bec7bf8d41072e3a5430485ed28224a3412e8fe90cf63a642b286fd0fd61a54b2c4c99abd238b24a6d20d199a27bc1bc930f1a820d5c1b28df717660beca4e95ab19b9081e171868b06f24c3c8a394990fb206dc10393108f170dc4ac14573a6c20b7498d44a98706395a214c69705aa4e2a0d9c90d140e55cc2bb4155a0825aaa08dc02502560384282408395222aa41088a7680b743dc88f91272266046c859404d8b22) (ReplayFast.packedGroup 6 0x12de224821c82bb006424482e30fb20574472927488930d5c0c5441d8be642c21a8d409232634e2115c39705863d2c7c48139026e3bf49368f1a843b2a9c10e81771ace0b8c3458aa11452434433d8cfd012e58dc6998d4d02320d446b191f52432326411785310f163584115844886a333f45f88aa702ee359c34586310462578478d417782ee08ba131c7710a3505de10e89511f462a9c0bb8d610d1e12dc5f8826320064ab437742639ac612dc0bb8d61083a2a9c13183511a661e2c67e88d10462199412084211aae494c04b8107145e41e225bc1770cf23582131c41d0f1608740bb8d6119fa2a9c8ff8d5717e2132425b865f0cd6098c6b187f90be61a5c37493a1100220840c5952b05e6094c98f44b7883a1e2c553821d23fe355c26481771ac22fc43478cfd0d5212dc80186271ac617ac34b86e90cca1bbc9d09425031512de0bb83d71ac110760bb8aa884c705dc6b08cfd0cd610720bbccfd04c605dc25b8d33153e48646b18bf10d2e23441e38421154a355a25bd27f154d05de54f8d4d096e34cc6a6878b098e1bac10e8aa723fe355c04b9063023205dc3e085190b2a469c5b5899f06b6062a0bbc78b154e1ed40bb93a716d512de3c585ef20c645ea20eca7f17e1098e10e809719fa1aa45538761273e46442a68bf10cbe358c34b848f11a208c41e387f9083a0f043f68801265e54ac106825304c612dc69992a325161e2c08382db072a507451790ad20f512de54984211555098e55392e3220634cc549878a843b087425b92e91ac508761178b710ae6359c6918bf1043a3584333867e843b348c2b98d67096e358c32b8695043a20541b08b6b152a4794a2c421d92a22a9c34784b71ac60af410e9003270619ac377853107822dc469187b52b665214a2c858504c505de3da87d102ed15ce55384b71ac6254439044b7954e25443188a990cbe12dc5f886650cc6359c2b98d60877343441dc44b7896e2a62554d4eb1ac12a666918aa71552359c54c91a70cf64c4c04b8cab03ca2eca54ccd331552359c11785f3172243449898acf23e6353454c878a988319d493e4b919552359c553863112a22e4460bc6750ae73954991869f2d4a526480981230ae52e4611785f31a662aa46b38d6117221e2c52183c50fe61eec86891f31a9a14c48ea4bb38f16041c517905e97232aa46b38d23154e2304a424b71954e469c88c4aabad2e1e2a554c6a90c622aa45558acf9ac22abe33c927c955317b4354863115521bcc19b8aaba92a5162554cd23154e14c42a685531a9a1e2c8bd8d33234e5212553d49104fe244a352d4e7074206dc3524aa587822a8e2a989c68cff34cc33f838f0d2a1bf41c19458919b13348ae467f919a17bc2a98bf105aa1acc40a87ed1002184433f83c108425a5a466c38f0f160f144669458953f199c5f84a9597e255d416a8a951ac129fe2478d628b8f0e0c17d94f125c25362260d3ff0b8e056c87884c1069d285e9dc92b286931d741a442cd859a5aa228dc3f3135e285a0c5cd11154635fc53f8c1703163844a7595750f162b3c7018a9f0dd6131c08c88931c26244c3e0868f0a360fac46b418b954634440c58c1694ff305c6888a7f1c222a8c0c5cacf1c2a062c70b8d7f042a4d9c55287f50f161db4a2a4a7fa9d629fa552caa324322a7254dc667042a185c8ba830894ff1e2c56795750a6a380a0c5c18b182e2a8c68890d114fe48647018e151c222b3c3c58a9b042a03e426393e31bdd062e60b8e1321a24c4c701878b098e2a8c6bf8d1102f638440c58ace95472924ac98de1040e4cc2550c67b143d29266888aa11c225a8c5244aa19a22564c6f083352d4e305ca7c939f0f162b3c10a92992be2380a54fd575031735fc11886e92a3e380c08c83190ee2224ca75818a953b4c4c54e8e171afe384c37485ed159e305c11885531a22547c10a8a9f1722491408781190b1e13147018501235e14aa54fd51f0aca0c643b787ea953b384c70b866129d6384254dcd11149228a41718ca0953314c48bd4a7fa3ea299634392ad29910ee633a83d7284612cc1dc4a4986ba3782480d1f1272e240492849d9899e16042bd844f075d271699085512afd16861b68bd68aff40342d0857f2d7d237e9998b60914b4d84b224881aada5592424c363012d1d3604b83630e9a2a0a3f4c35d012d0c6e248831a8eab556426142df8de60e5c37f4097812e05cc5544097812e15820b9d56b02e6508c0b9883114920b7c1b391ff14fd0b7e0b9883114920b7c54d8aa5029258944978a6515561d542b0833515325aac11890ff0dda440216fc56102e620c416f8c912416597a3aac173114a31022b0c17318820b7c2b094eb24322aa4b0e82708ac32a740b98c4105be158455482710eaa58722b0c173106222020b9c8491552025c54e8173155e09c4b0e92190ea905ce4248aa9012e05cc2b087e89093212455784bb29d61fa2424d4eb109219e437785310de21aa454f8aa1199a2aac65c8a65154e199424e957515461b9c263899322da237ca338a99066e566c13a822f29062a6a4c9c6f104065aac1918327295d212666682290cf22aac42488df8dde287c45a832ba8ee0e0c17d80e106663fec4ec40e1a97e0e0c17d832b1e5e038498e48a58cca2992424ca99046229923f4c22f154e212416f8a9f0fd22aa43348e551556)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72c54741c7838e32c45a649d99ef63e647b049ab9eb202f476e483fabe620fa3ffd4eb0ffe3712424c85510921ffc3c589ab242e371a4d5cd9d078a185c3fa876d0bda238c07c8aba91c70c2436d943a90ab183c22448498ffe15343c58abb1b6a03e41ab914b03161ee435c87f12d1236723ffc9ab043a154c6019219042a371c3318b7f1b9240743f587ff06ae062c94291a7259e372c6ce832b0d2e10746df45ada6ee2d8a213c3772b364ae437e809f08fa078a1f2c5371cb10f8633c92d287af030405d8eee85970f841659015008e2622122c24503161554122818b012e22d4b4c8363022a2a0a122d69915aa0f5c1228ad287af0f5c8c88aca87af21541eb8ad10cd22b5c4ec868f2802469c8018ac9158e0f0421343d78b76282447195eb24322b22122c5ad159a212456584cb0b2e09145688a43158e0d147f68ac926262b5a122c5ad159a21245658597099617cc42a824515ae3fb4563867907ae3f048d383e525ee5772122cacb10aa39541dc8695048a2b1a424c5ad159a55d44244a09958e469c3a6484991c62b445218ac7068a1084564910307824344504869715ad16b6318858510922b2c97285ad2942434451c4431a94210c2424c585109226044ec48498b0a2b444248a83234e25f45638ad7093a1a5c4b08847154a2b22521d1a714c5238e52188e329d62b42521c0971486062c4718a4515a1290e5328ad71592290c4718ad10b7605cc3328ad328462b1c21383c120061a3c3a6442795aa025c1b28a4d0b76109c3a6842124a62b32532ca4311c62b4456a83b9158e299456985f30976062c3438855012e0d945268e550d2a09149ff8acc94cb21543344a43a3ee2b2a471c8e314862b5a471c1730cbe21543318ad32336238c9d692210d3a2a0c0e195051589298e4248a8294a757fc9b89499016929161b1900b139a2a0a521c66702e527662dd874c885319942144989a562142247cc7eb0fee5ada467c35d2665210e1b28a528657056c1954457ac1a03cc07c8b2c87a30e24a574307a3e2077422b819482e729ec04b835d14d60d5c5348365148a0d8c531884314ea0dc453382f502e629dc35c8a6d0bde0f44537969f060e197c3b08a71098e1bac299939487a305cc53b88c124320f4453c4307812e0d94522817314ee0d5c534884314ea1ae45368307250e20543f987bb21ea29c486891910606592c4c48a789087025c1b18a6306ca29141ae8a6b0aaa04523e8c3770df905ce04b817306ca0d8c52289cd14c51e962aa94188b3f19e4521417382e620c4a3d4173a8f653ac537957514e205cc53686a914ea592ca0c85310f4a17143f087d114f64dd42cf47a594ea165c2cfca7324a6298c13f952282e729d4a0c81732aea29c21e8c3d114e2151c1818661087217b434b859f14ea592c42387a507821084421459f8b0e579c8a694410782167c2ae8a7287a3154c53d88cf07a229d2467c3030872592c2f68697108e09141e08843938e29ca1e8c303108615fc2a8858714e60b1c26585951fda29ea195c9d9138d05ce18186870cea05cc1e888f906ba233c5d18357181a0cac9bc943291f3142c5f38361165a4794a5843d187a20c0a40bc7bb0db90f4633a86f102e60cda104c337126105ce1e894eb246a1a1c0b98c0717ea503462293ff04110f4691a8a6482e721ac1dc923507a2230c5f1817317d2205c1178bef1177108444043d190d648d433a86870a160f4446483572aaa205c8d98bfa87a353ac1e8863110d61a1c285820927fe041c34393ff246a19d49de88170146000c42181e32be5205e40b8e5484130ee433a8687285e48d433a86870a1655548d9820910ca3952104c687246a19d4af0886b0772142caaa93bd0d4246cc43282091232282c7ad81b70b2a1f649f28fc287a321ac1dc94eb246a2ffc46c8c2f1caa311c34a88170be6480c61f430397f251b4a408fa7183e0ddc37e88f91922267c53e83d104fe3f1c370830106062a6484f8a93259e329c86d81d903a6412c45d8296952729f47d38c1f11f20f4413f8fc70dc20c0c54c8c670dc631b44cf8a9318763124a2483452aba22cc62d4a99a8021a3c12e95350c592a5621092c695273fe41e8860e94fb2a4ca408ff928e229f42c783d106ee267c37e84c108fa46540a98192952729f4968947094ff0b6c4e74a7d97f230b462495db168a3fe45fc83d118c60ddc4cf860f0982165461d8a7d18b603e429c87af084231b2521d1d92d1528be0298fa492a35024b594901a8fa479a06fc0df1cad181630292f28cab198c32a400d804e0032235c46908d523ae332906a88fb077423e488fa1e6223a472c31f2ac5152e2aa86f287a35204a388a7d0a96484c47283d11815152e2a88c490a962fe2472d47114fa23e45fc854b189219fe37784af8efa47c49098a070b16077455680ff020219fc37184cf095e27840ca8901018e23aa257c77d23e207748a781152baa12bc95c467f8b160774b1085008a97239462a854b242629f433f8c0a91cb51b463684c706c63fe45f08371234e27346058c3b18ce0bd437583c50bde4e5429a8a7c8cff51c41e8c30b03ba162c1e88193121a152c55643d18616433c62480e903ba579c1e8865f18b613248ec95751b2631ac63396291875195e29c8a43078a4d5a2d7c5af121e16ac0ad837319b9146e264938d2b89) (ReplayFast.packedGroup 6 0x17b42b185b59586368c07c932f22ea238a2b1c42527f24e241e3442584620bd410a80f90e9d08ae31892131d3e2c8c6e882310456469c212422b8de6484c11544259cee20ec37e86ff1d8a1a542ca8ed509925232114d2130dde0e942f286790cbe47cc0bb822905e6158c8d384248ac708c417a86e90c620da418a87750ffa123c379921304562c82212c83b04620bd437484251cc239b426486fd0d2a21d473a4425a426109431885b50ac6076c37e94471d821a9c29c849d28ce3f7a309d5111151158e2128231242616d4aa685628b6b076c37e878b0d2a3a742f988ea8ac718c490984c91fda076cb5589cf1d96519c29c9630884b2bf4577883b0dfe2c3c2ca84c91fda2c82114d213045236ac55e80f903b6469c6e28d9f107614e46e091fb04e908a608a82150bda15943fa876d06ae1fb440a87eb0fee484c424842519de08a436a83090ac603e4122860f1565158e8d38d96884b17b42b283570fe61eec34a86971582109407c853909d61b6c86944258fa235e2114c5ed2426184c31e86b319de1ac41f582290592125c26b8413084a469c6cb85392d7910964bc91a710fd0e9637786790cbe47cc0bb9213074a36f475c8231042a50521d2c17724260e949ff842505e62c1c75491a7259e4e5c73389db1d023abc241c27501f24522212cdb7156e08548d392cf272e21246cc89ef1b490e960bb92130d220e946db8d991b9e36ec10a8565022a1a5c3968848874b1a440bb82f31d6e399c08a85f30d2e23ac75742f3846217b410a856504a31fd43a8825082ef05dc86882f286a71bcc1cb839512f2504412e922d15590bce0bb86ef0cbe025c90981db043a50642f282f30a721d0467b8d430bda1e7c93d91a7107634b469f849d13510bce90981770dde18c42d094190bca076c1a9883b05e50d4e31886f32426469c3078223115225e41ca804f013e273a179c1770dde18c490985a12832076c10e865f012e195c2b1893919ea34b469a8d31046213242f6879f18ea0d4c8b582f30d2a1ab42da82e122a10bce11886e91272442c9d082f31f8e34221a9c2310cbe125c203840d09ae45848ac8483074a459c23b850f0f2e1e841a984248ac7025c377865f2426076c10e94190cae25146ac85631a7d251690981db043a1bbc32f849d0c621684a0c89451a8617b44d4d643045d251610e8097242627bc67f82311f11195e69d8d491abe35b42f686569223100c95d4741812e14e43a04747a426162c0ee8193121a2ab23a0cd490bcb440c26693b7080629122d0d2132d5505de37786791a9e197c33d8d55242633e43cf8c79234e34bc7ba867b1aaa17b432f921319f2251404b83c711d60f140bb84af1a791676a08825c8ab70d9459c454f86c62f3a2a4c36516f514fe8d38bd08a773b2429b8b1e89730f14ac484ec88c30d945e043ed86ca2faa1a8c53309c2484c1a884b9087614ec23091a707d914ee21d85bb26b24f944ce8c7f16da183ca8d4351a42614ec8fa835126b2131c2dd86eb02324f944ce91db1ad22db43e382310e2a0c6417c827f1a2514ee60293e517e50d4690991f506a2142cb1b82e30a66138429d941104ba19ec7f4453ba42647d4171835112f112e66b693e51ba111862859213140e14cc27085bb23fe1a44a8391a72356041c9d9905d208e072408c8b808877131c21d8cff148e34d221dc53327c24f943da96a11b3d0fb608393b321310f864b9904a877756c41174307a5263d0a166d02b06c64b12138d4d907061144a3b81bd2cfa1bf200fc01f211d016ea6b88810ab61672002ca3d145609c42588555100e152c002809f03be0cdc18e89ce800b09c451584b10b1215242d38555100e152c10183bb0dc2008c2a7857f0b76461c1f0830708c61184914841312de088c96082a1003a4f1ca52816d2baa001419b830b063a016c166897908763c3a166c4b907d9016e11182cd0106016a25cc121087710ec18143ed8b7e05cc79188f51dee1d1c77e430784e2162425883bb0aaa201c515854b0a9e0f2c1ec919d0d220c1c0529391244e273a183c57f1352275c9a38337060e2d1a1f0c48b146e104a1ddc5a92c561792138c54f0b1212c42a4857f0b76152c65c85551b2628f4488919d2d76197c8db85950b4e1a4428e83bb0dca5954a2184130766117c1f0820526de09c419b83ed07a212e2138c22325de484c98f82708777467434882230b1212c42a48555236e147451e85951972197cb5d89111b26153c2bf85bb0dbe594432e83bb2d4a104c22f962301ca065ca6592df07da484c138c3990a7e16fc4bc96c1144e4ecc0908acb06ae09c21f6c691044600141f6836d11ba16fc7878bd90a6a16821f6c22302e60b3404183ed226d0cfe29d88f5067e3d042898f148a773e6c19f8f4689cf50a47d5447192f259e4b60853b0f921d0428784708877139c7ef8fab01823e247968fcb1fb63d1c029843a89cf04d4a148f2509ce5422090c5bf285204d4090443b834a10ea531cf371e7a091c79c453f82e616841b68bcf17b2267459543edacf225e4b60847707520fb4ae9879b0f9a50a429f47c58cc61f1215dc2bb2d5929365fd8c1323fa3042523c49d07c9177e91f85de937b51a44de4a45899a3eea12bc1371e49072e0c58c191836095c60741c7838e072a521cf7b04923e7a504c2490c6e3db20e5ca47150a)) (q (ReplayFast.packedGroup 6 0x484c037803d0072291420189c714620fdc217840700421bcc0379575000e484c86792a3007a00e452287610806101c65e8241138e28c41fb842f0252203426684e10cbe434401d8edf00ea16b45bb8ba917560bcc5d6407582e23cda01dc343221a26ac88a90e922223bac889901b08de00ec1ca83a70f22443c1e48075028a01dc3c74129899a138401081a9038204a40e481468383087410a8e6e828f0d0c7a98f4b1e6a3d6476e8f570076014c0f78791074e051c38241a9812e085457741298b5a08545d44039a5461334aba87610de6484c8e1927908060f743bb82510a56534495d81c1089a009ca0884e507360e54b0b88411e0a3b5c1a18efb00722d5c1368a3b08da3be40d080b900e63bf438b807780a62a1a003d21300ee01bc083803d2aea43444c78007044616fca3f8128800f01dc01e806f000e098c90986f3115255d408381a9072a0b8416d91830dfd0a566768d7083530e84272922c80ef001c131806f020e1c7a003c06f04c62d1c037826324261bccaba803d020e0e6c2728007060a06a41fa940923ce3bdc14a807710fe3bf4083823109aa598467b8cff078a3c1a26accf506ae35da03bced704da10e48d889a1006a3bf47808ef5046202ec03b4295a4261bcc083839b07ea0e5c14a80c323561bfa1fac5bf2326090412189512516006ca16430589ca4a320d4cb470352484c379839b020e0c14b5585be860b484c29384d72aea43441fa8691060a030c32b43f590fe104c24385db23ad0c16379839b0d223de20d4d2130de61d84aba810707360e5c201840707ea13940d484d5060a591c37983970a421bfa26ad39d0dfd06a62df91930482090c90d89090036027caa984d50daa28f48e58951114606a466244e5805a504412085be84c701bc868816e84a32434829852c80ab464c1018c96807b1d8432f957521a201bc90980e9007a49e4407872d144e4ecc179805502df0ddc67380e3139d015604b95752766484c39687610cbe01540798a4081a30df4477405596ca2d7c17c85ed0dd201543f5861109ca207c41087fd04c501563b787f70ca900f63b0865f2aea43440379213078200f4407872d144e4ecc17985ed0c220f1c3f586950ede1fdc37e865506ee2e2c5af403d8de6484c3b08403081a01bc868957504a203a427084cd2546470c1ee94d1257614ac37a844d01a224343bb87190e8200f41cd896514c60a7c729817516ad00f601e96171dd6298c09c816f012e085452d403d807a03a442083430e9e1c0c02a850f07521d443cb87071f0d1c0e7aa87031f051d4602a850f075228cc3cb8ee10e0f07bc383474f9f0a1c0c7ab4741807a25e41cd96171ea23bc47e88fdb14663f7a38cc06f1ee63db47b88f6f1e6e143c3cb879b0e321f34816853d1dbe04e44b28f4884a303a432f820d28220944266891124f10946407872d144e4ecc118825112291cb6b0a8d0316f203e45ae471f955a5a62381c13911611b5e35680968dab0224945808a8d5b0d5c1224657a42646ac293463f9f1204e409a8f4b24ba3c6a2dac54919f111866a8806f08c116862308d5086a71894111406fa3e601ba18ac215078a0c243b4876b0fe21b5a037c315232201ba174c979027216fa12bc12112f105dea3f837e80df05dc18a835304ae1bbc32f92132aea17942b1806f05d2076c76442e9aaea484c37785e504ae0d4c32f856300de3a6c7398b1f0a720ef42418ec280df484c37785e50cbe08540378abf1b5a368407c83c509721b6c54d406f842a484c37785e500de0ba4a2987690fe24d9c75042e995fe398c377865f01d21d1c17483571bf63a849b387f30fda1f9c40a827525b60ddc67781390e0501be10a86ef0cbe168407480f915e20f141ab8617048a1fcc3d585a5163257643f78a1100de43c458884211649169690981da8b430bd410a8a9b28a60f143b487f11cf1158e6ea8b271da63a8c10a80f920ca39ea1a9d3a3234e2d6212bd1912aea35a412b86b91a2a0d648d38c8084af464490986ef0bca3514aba8d691ae2257c04b8d37078a0d4c29c821d0b1607743be87472c42169491782571ea50d4e90986ef0bca55d48c885a1012e197ca5987e1102a0d4c2b1821d0b161df48f886f724a2169447782db0d25158e24e85cf26064a3a18ac177062a485c6a8431582ee0c54377865f0cf219cc75a8ebd1612469c08a8e691d6227bc1ab8e831c0e4b3c6488377133e329c294c47d0df90c560bb86ef0ce60d8c66c42298586553a0bbd1f302ee484c11486ef0cbe19e421285e506c60c5464a8cd319d62a5c11880f90bda4f0ca29863f0ec90c560bb91f30dde19e41149213084a17941b1865f0ac616d433c8363062a17cc6744315a426179433c8363199e324c1ab8ca304620bd4374865f0c7e1f7c32b831506320da40878529098a4e2488546578dd218c43b8882109920ef466f4529a426179433c8ccf0a5614a4203859523e2338c3078539134e330a31fc2f50dd21dbc3fb926b063218fc262810f0e3d16d62f682150aca0bcc3fa8c8d0eda03e41ab88e3190e1ae4645456395020bcc54843bd877a20ea212c363074b336c6478cd7045719941794229a3e605dc90986ef0cbe19e41d285e5045208ac8d382150bda18f42b183690b6a085437482f50462109418a93f92bca1dc231ec2151b6208c4a0a4563842a) (q (ReplayFast.packedGroup 6 0x142c90981451e5a01bca088223000e05cc08c810f006a2ab412e92cf052202ec1d0406f800e05cc909806f022a051a037d213000e05cc08c803501760e8403782e1022d01be01a800702e60464909806f17fa142cb5880bb028e1f64181849d1fbe1c0426141478232045e4aa8f728177484c5f183772b8500d6379806f02e6001c2859213071e0e5c1cd925d03b207740a38f2d0232045cb588be3006a02ec0c6817f0dee0a341a795c28177001c28592130de605cc0ee83970736497479696b100de04645fe8be30c26074c0e28d29052e0c0c1298c090c661f84400835720760b7c213952b183500d65fe88c700a209b40b693391f563bc401a82a1054a0a9c4859154806b02ec408875f006a11b424c901f09863f7a0a3c50b24ba05cc79681190a9e2f8a037c831234e01ba038c2272b520e82037cbd10d72537a003c007007a01c4003803d00de5064627406f807a001c6188bed02e601bc61e92131802314c0b782f5078a03e41b18bd90bde1ba40a3851b18aa312c34593ff0ab505be90b8c50828f03e433085ed144650ec29c94970afe3132037c007007a2fb49098c0105ea01bc0a38303243253ac6288c4f0dd205bc6188c530bda198434b81b127ae0f042ae8c4b27fe0cac1ab8c128363131426787b71896200c20e416f800e00f4038c06f17da469c038414780de001c01e858f17da25f4038c36317b101be003803d0ab62fb201ec007007a01bc0384129869a5a4a038d19121a205bcb4a406f807a001c03781292426076c0b986ef028e0d8c5ee8c3518c2239c07c865f06ae062c0388c570992332c33c8c5c828f484c0a381db0f15051e2f286ee825301bc01e93a310a901be01e80070b7601bc307853e80df434418192130dde179433c91910cbe05cc0378539188a310c46c8c2f0bda12741b1835717ae30440388c472c8630fa037d0d10dde19e418192130bca46440b9806f093a30bc5fe8c37187217b446a836306ae2f540a38c0e80df434437786790606464432f817300de03e40948c6518724afc2f78c68825305cc377865f24260d8c1ab812917fa235461b8bd5181e17b40a3c0711866555c264926b0f6504a61ab836301f2288c4768c1917be01c42418c5880e316142d7890f0b562792037d0d10dde19e490985e52322310c62285ed185e0c0c377865f188e590c1de8c3e807b001c03791f324261bbc01e8be900e20874094865f060609d432f86790bca2fcca598bea825305cc29c85e517d501c62d2803c80df001c01e84a1283200f4037919117e901be5f98303045e52b48d38bcc807b43448c88b2d06b605bc5f24007a42e001a017c36311b9001e01e921300de001c01785b504625024038863f2832001c90991f3007101c601e921300de001ca0c802f0b6a08c4a04880d1df900f60038460805f001c03785a1000e01bc90981290a9208c409486f3242601bc0388cbd0482001c017803d2832051c0a281c11e960e6c2b481b10cf610920e0cf89026e3c6a0d8c02f0de6484c0378071197a09040838007007a50640a381450fba0a7c1cb86f51fea20ac081881d26a606c4371834d1add04a6909806f00e232f41208007005e00f4a0c8cf91a5e353c1188663025234a46aa8ee1045e1a5c468843f078d01c690986f300de001c017803d2832051c0a2807102521bcc9098951007501c690986f300de001c017803d283205140a381c1072e01c4850821506ca2dec0d4c231035101c65e08d511b7239a475a80f1042a3b5c821906700e20c3c66c895120c1070690986f300de001c017803d2832051c0a28aac8353198ca0a4147812e29545848aeb160e00e43318d290cf62694545414590ce4d0201ed419000e01bc909803d101a088ca08812d028e05140b8c67b129d051e3798007007a088c348806f23ce00bc1cd829b03f608941ec81eb096a48fc0f1412999f2354463c84531a9d00f690986f3000e00bc03781470d2247fc14f839b007a55cc99f88fb26ee21045b38b7b17822efc4b6817a807b00bc0a39213000e00f493f8128828f001c03782cc807b236c8c99409283a254468b836d19b20e9463c402f80de484ca0c802f23260904a048243283a006c04f86d4805f001c0379213005e2034111941123ce010c112812d03fa07fc01e8c7323e605165568038807b001c4e991ff1eb900e65848b070cc600f2017c00700de00e4017812913a601048044129800e01bc3799213020e00ec04b8ab714aa2c245838af70462085407d906080772ab41cd8256805f484c096812f003200bc04e80b101120ff434891b110e211642094039800e01bc9098077000e01bc909803912ca0114b0b85690fba47cc32f803c80731bcc003806f242600e401d839b12f204840948568807700e401d8aad090a04a632f867b007901de09682c10032585a01ec097156e2c2458382f3161900ee017801d0f4604b4b0b8aad286e16fa01cca311e99001e03792132aea00f400392a3007232f440682410076338403b403ba4261bcc3b08007099a01bc01e8039148a100ca7181290dea4a8c4e38a3107ee10bc65e8241080e55d4406803b072e0e6c948829f0a5e46ac05b8021028a051c63a82131a69051e10a82111985051679b8f191ede3dc47b084791ed104a648685cb0a5d01de020961723921f7403ad2b90dad00ee00392a30ec2) (ReplayFast.packedGroup 6 0x485c08680f1015200d4003850b283201dc0a2867b1a2e12cc20c8493249d051690986f3283a0e54003946b0a1651fc097814520de44f489190b9061e1cb203bd217021a03c405480351452001c03b8145822a597a03bc0130de6484c0a2821111ba420c1268247213641dc33c805500ed0516837913911ba0b3c51340dfaae6037c372410d81521a4408691ff01e200d4003850b24261bbc33c86731f1e479c9bd9411044a04b49a28043096a051420984a71eb6282c8d585b9155a0e840de8283069e5a620a2c4072841043634895c923fe03c40548035000e142c909810d140e541c8d5813b028a051e009800707425b0418d8a0a828b1bbc33981710de60e5453f413bac4e4952086d419021904a6100941d0531043600980070de6484c377865f0dfe1bec1ca8fdd021a16fa08ac5350a6e06ca086c50b27661cb492c82150dd60bd42f7901d06ca1fac4b6870c81e302a437985910c1e20c4078933523fe021c1cd80ab282228fa078c60f0d5a1bcc00980351062484c00380a90b22183c285896b01e2043411180f9036614dc85c959d094204641cd8c8d2cae36c2086c211042a413c04140f18446142c03b906f20d2410c288907120aa02ee90b92c0815300d408391a7000e183c05489130a6e1ab2054c035020e1644418860f002602a48d8807681533dcc083825d234e4bda01ac58d0026001c90994eb2432274c90f80e9098a1bbc8d8865f044600d430780771ee653a437582f528a61da43b287f10ede1c34054853b203a3b3c29b8b2481530bd437582311faa17cc18c8119164101de10a8916806b53ac2c691b1000e142c90989d311f603a41ea9313243202a48048017096a00d40039213197a090403b85372cbd01de1118013009e25e2037c1191e5900d6a758223242640a43ff94530ed61c4cabd8007198e046409d4013800e05cc01a80bb002614dc037858d23622064b2e406f8176001c0b980130a6e00d403b821d00de271c4e283ae80df02ec0038173002614dc03b821d0b0e484c90c8bf529d62fcc2f68be3006a2cb40378bef099603c48f7888f17c903c64618595058d01de90980070176486403794eb006a01dc078836505ea2cfc5a08b3516762d0c2f684cb0842480cabb92c681e302ec086931480ef00d4909948a802701dc08a80bb24fe043401a8a31197a001c285921311f605cc90c824100262f8c5fa8119218204a41dd8435117d004e1b2801280ef004c05d8035000e142c90980f12ae64a7c03b40f1800e1bcc05d931502e6004c0a28119208e03c45f784cb022a49fc5f49213155a0e5c86a86eb006a53ac90c8bf317ea17b40a383c107ba2594976895106064304330830d2375051e98a93630dde1e8c8e2867b085e475c2204145a426004c1b28be2825318dc31a90dd1236439a08ac0352a29004e05d803502e6001c2859213165e046400988fb197a04543fd90b929d62d5a08ac035022a2cf4003817324262cbc0098a31165a0bd405d927f021a2cec02d94d70bd6050cb4a812922fe0ddc4cd4129967e17bc5a1410d806a28c405d8581103a133c4e38161021904560038173242600d459781190a16004c47d80bb0b0e045459d9169138a133c0a894eb101a42e45ab91b10919045601a95150aae02ec2c3800702e6484c01a8b2f0232142c00988fb146246c459a8b43086a437a009c6f3006a2cb49098b2f05ea001c0b980bb0a164c5459d811501ea03ac0098b3d2b0e357437184d3155a0e5c0eb81650251004e08c86eb111a222cab2805b11021f1c1d5871522ee0c6415881f500261c3c11a85ed29d62cfa08ad315167605cc59781190a16411c50395872132165c59e40bb806a1bcc0b980070a16484c0838457017644d408a8b2f165a2cf459b811927ca411c2ca811790ce1bfa08ac0bb000e05cc89a803508ae041c909836502e6142c5f1821d02320724823925d20b902ee0b9803508ae041c003850b2426045c08a80bb17c62cb408c899d208e1654096812f24ba051205dd2130de6001c2858035022e04540b98457020e1e9c1ab87b30ede0d945978b3102320bd48bb904706d202ea03bc0070a16484c096925d00ee175a0a2c5d70bc6006404e85890115045e0b98035000e14d408ac3ed166d00d60b980070a16484c01a8535022a44d496688d92746162c0ee877d24764a048ec896b0b2a0c0c622874728924b04793850d022e06540de95d5231d045e617957917ee311c7f68c3e822b001c0b980350a6e484c2c794eb243201bc08a8503270a13141e094e50cbe1d1c62e8c03043a317c2f6969a822b001c2858173006a486429b811511e219fc62f4115a4261bcc003810102e600d490c94eb0a6e04541cb81dd02fa184c62e821d22c600c44cd83571539045608b81152426001c285858f12d64b3c0808173006a486403794eb0a6e206c11491630062051410e8147098a132c2868c571e4e122c9609520828f31742f680e9028e49ac18187650d1640a4a2941478cc20bd42f6810102de051c8dd416f85ea131445b820d29a60d5c726818a828f0f049eb41459036001c285867f02e5045e0038173006a14dc2859213119219fc6014115800e05cc01a921929d6163c29b850b2426046409b96b11192301460381dd25020c0c25786611ebd02ee99f80df069901be37386eb180d00d6a0c86f3000e)))) (q (q (ReplayFast.packedGroup 6 0x4e047e395a48157104c4e380070a1646d416f40778de64dec8f38223282200ec2c7804b044a07ec0fe81ff275e005494a951d015500ee03b86f3007645a402680070a16484c1c7814700961bbc311880d2822088c112812d04da07ec0fe81ff242e100c206867b0dca13d437b829102c205a436b8aad09ce0e5caa98f23035e42b419f818b0a6e3f7c16c8fea82c307f40fd946f23a5051e90980070a1600d40268077028e57b490b94eb090a2034a08867b025a2ab48e283fd298d051e01d91690026001c9098097242e53ac1b28a5b14ae29749448a4a828b02a432586ee81a340a404181c916ad01de01d8013000e142c37992130dde1bfc37d899f28d20e547ee96c10636191c426403ba42601dc0a8803a80ef013406885810dde1bcc37a80070a16541c8d594cf2426281c0a28395276a1bf40de86c112460d3c0a3880d00ed051e20b89ce828b1bd48d580070a16484c50392b9105a1c7a01dc6f301a21bd4003850b009a1604a8391ab2426281c01d92b91152051a01dc6f301a21bd4003850b009a1604a8391ab24260e54309814500620074518803b11d1051602680d10b021bbc37980070a160e5401a93b51f2a02ec0a284ff08250516003850b0176013406885810dde1bcc1ca8035276a3e5437a95072356104c01dc04d0dde1bcc003850b2a0e0e5437e92b50d2a4ed40de9213140e165401a801321ae00ec420829d14ae29441298a1714bd034637986ef01a20e5437b94470dfa1b1c90b895881a3001c285804d028a133ca6786ef24260344485823d02e232f428440d1800e142c0268145099e533c37186f301a2473c37784d109a6484c503817f0e7a05844be9217139e0e5c03b417f800e142c05d9213140e5b040094171800e142c9098a070026100c0a896c082c3088c39e86230a1105169a98503020620ac90b94eb23c503463ae935328c6140a027cb631a5a267467a404d809e161c8ec8035000e142ca0c804d028a479c9bd887f0dfe28b4a6680d108250136003850b24261bcca3491d92d56013c2c3858b020e004c01d804d299a0c6c0159055133e0ddc2ea85a9074228ecb2f404d8de6506400980070a16484ca34804f0b0e162c08391d92d565b041ca86130dfe511c2ca85a9147601320a2c58723b2174c6b9867923ce21fc078c0bb082501de55686d6809f01dc2f4923b2832013c9bd84bd04461bdc1488a0b0741013e0b08077000e142c90986f301e2476400981452d820e54309804e82df40dc36b4145a42608a2086cef31c5a3b7a026c10d01063fcc0a2804d16ad013e03b85e9097a178c94086f30b5258d4027416180ee26342f441179dfa092477d4077a8321bcc90991d902c201dc04b811700aa1ab208bd2130de6001c00991d90a1603c41cd816f02e2058403b8097072e5b0437b8223022e0a2ca9c8bc50d5905c601891e704825b020b7c6f302c201dc04b81dd0736476400980070a16484c1f580a902de479c1d685bf0ad21cb440793b30cbe1bac118821511f24cba0b7d1d9000e142c0b7416183ba1bcc1cd9213000e142c07891d9002628c465e880d04825b042b480bb2c0d01de3799213000e142c07891d900ee02a40b0816f81760ff425585e082c3004c37991e7007502a612180b30b7901de0ef81dd0de60e6c90980070a1603c48ec8035002601dca43808b2d025b0203bd2130de60e5c0eb81dd000e142c07891d9006a004c054850326c6414498a8077098a1b8c8cb83c11732510432f867b268a0d34791859503f60cfc0b0816f1be6387c5c98e0b08420c1a0b7c6e702e205bc70e82f72b1905be34b816f1be20f1c6bb41719b0605ec70d416f9fda0d945c74161845e342468c8d151fda343a054d1d90de6484c05489510736001c28580f100265b0408bd2130de60e5c309803523ce21fc20985db2d7d0436834872d101e06a49d940a9844601de90986f3000e142c07891d900265aac01d404d933a582201ac0350b3e013401a91d90009013603b8035009a2064083404da74600d6003850b0de6484c0548a07006a025c03b8013009a2ab41cb810d0dee1a34111803b022e0e5c309903b2d55045eaa982430dde192437e410d8dea16442c195072355013602685910b1a041a026c0070de600d404b821d0a6e142c90980a900ee004c0269507022e088c086860f094222a4027897902a3485cb55410d8446142c50392e702190136026811790620b2c083404d822e183c0264117a64a041a026c035043a001c28592130152281c03b8223012e14dc00993ff009a13e4227857b25ba045a054c077000e00d404b821d0a6e02a441882230b22484c285896b00260b7c08bd03700de3fca054c0070de600d404b821d0a6e01dc009850b242602a447d8107197a1fec80a810d0736554c11e8978821b14dc81b8b571fe6072485540a9800e1bcc01a850b022e274c05440778de600d4003850b236216442c68077022e02a6083809705be2ab203bd1b10b221634083919f23fe1a4401a8097000e142c9098a072a0e46ac5564035806a16248d89213000e142c01a858901e2004c03b80a9021a476451e8d93096216540ef8819028a054424592c1003a0f2c8dc4151820e00bc8344145842a2d5c0418ff3133a40fa086d3a3006903c692e8a070bc502a62cf803480ef167c1114035821a00d4a0c8222806b) (ReplayFast.packedGroup 6 0x4f422289d482ff05bc50a8183140a001c2988061043a0d5c0c5837112fe267c2ca817e8307001c2988547043a06cc43980f913b905fe8f0887282e3115c0b9416f82de05c414093ff112a0d6c496809705024ffc44a837106ee267c422892719ce165449e899d128505c6047805d27fe0d947d188451132229c41e889b06ee267c673859527ca22aa0b7c21d02de0d94457416f811e4ffa0b4c35d1a89058ea97900682c30d8444a4147a81e3d62053d2a7053102165e2954b069d020e937829e807b142c01e4075a982089201dc08507b6119404184cd010a151c05393532386049c1d9921d007625f46548e5113be4dbc38e86ef080614ac936834b274a50ac4a0840d040a03fc7d68147052e026c0c1807512820f0437e869502c209140b181cb0605058e4bc8eeb0b86073c7fe8de71bb210846ef416186ae517c9f694b106aa25e47758d270b86211a0a3c083099a02142a380a726a6470c093921d007625f46548e510dde100c295926d01fe3eb491589590df901d603a821c824f051c08140a7810a020c26686f50b1a163c9d283b32322181cb23801b254102162a38083099a538c881877924f2271c37a921d0dde4e9465e90fb25e250647fa86450c8649b46fb40838106049c17f82fd05f6151423d9103014e040a041c12705fe0bf417d80830b1a1a442348085140600cc08183b525c5020e093808305fe0bf417d86e1099a16343488469010a280c01981032b6e4af42158160824f049c17e82ff266e0f6c17e82ff024e020c40d810302d2470a093c2fd05f6049a041c2fb05fa020c093c0850a8a029a042c4cd0d2202141f1804728b9029e26693530dea163c8119279239a4bc2041c0a70106150c2c3907c81070bf40538083119a0792041c0a72ce2020c17e82ff014e00cc93f82fb0736479c09386f5119a133408195530a0e2594955412785fa0bec26692cf08e6554c9644083814e49fc17f82fb0dc21a3ca0089b50c5a31cc093839b2aa6020a093c6e10d1e029c17f89b50c5a49fca008c7305fa00ccae58887019246ac093908c814f058c0f3904d014d05a637a82252b91029e05380a527a248643534163814a028c17f912b0b0e1bdc4c0868b02c658cc081416385fe133444f8e5082c30bfc17d89e12a5205aa093c12706520c845074151843a158465581c916c1051e812810707b6049426c91a323d105165cf866717490456ad2875902c502ae1df89d681073cec14d40778bfa0fe203ac357149101c634e88a480df074c1d04035836e4f32003d2170dde19e400340138dd60bd466840078dde197c8f9803b009a00d40098007242601c40418075012e01bc05580771ada33fc6b481451a6902ae04b8cf71a8a34b40a28d4880ef01d49098007002600d4026803b23e61bbc32f808300ee33d468089611a0901de03a80972426001c0098035009a00ec8f986ef0cbe020c03b8d7113de34da03bc0070de601d404b8119009a00ec037803523e6484c00986ef0cbe142c2f6823122f634ec05587eb27ea0f0403b8f88815708c43b787f7062626bc15f4075a426001c0098035009a00ec8f986ef0cbe02ac08a80750de6001c026803b071e484c009803523e61bbc32f8083015604540a3806f0bda142c31e856506ae1fb40a88deb1b2e015408c823128d243020a8c007009a00ec0378274828f0854373850b2c3201d4a3c82f50462218c574885f16061fac3f987ed0fee1f9c40a8365248a5adc28680be822b02ac9098007002600d4026803b23e61bbc32f808300e2142c08a961916462bbc57e8231093a14ccb55916a822b02ac9098007002600d4026803b23e61bbc32f808300e201bc08a8dab1cc23a7c0a2c11904621274871898f22d504569098007002600d4026803b23e61bbc32f808306a20d5c2ca8115133e387208ac007009a00ec3d387b50fc21ee43889213002600d48f986ef0cbe020c1ab806f022a18e46f84115800e013401d9213002600d48f986ef0cbe020ca8983508157484c0038013006a013401d91f30dde197c041856301563a6c58f843b06ae16544cf8e188157484c0038013006a013401d91f30dde197c041856300e202ac57f95d90a663f7a055d213000e004c01a804d007647cc377865f0106158c038806f0156398c24e8fde8157085426380f921a612e417a8da0810708740d984c701063b247388b19042a03e425c40838dce01d458b8dc50f4e0bd408c82312c5d01d637384c70a160854a3c87f30f761e9cb0c82f5248901c6003850b242600d402691f32ae204bc01d807128220974aac936b23ae2ab403a4071800e142c3799213006a01348f99571025e519c12186ef080e004cb608395288e4daa037c537022a087201dc071009a01bc4e3803b0de6001c285839703a64ed203bc1452c02090a038d21700ee00ec03793d7270a040440d836b242608a4105804d294601dc01d806f27ae4e14080881b06d6484c114820b259e1344003850b0b1e25ac0098071050e5334b60406fa426054490b86f30dde01dc01d9213000e142c2c7896b009a00d400984032d824b3c1cd83950c3e1b1c40d923d020213e41e6916326de2f140b78a7f1fe640a4041853700dd01de03b803b0dde188496740778076163ca08822323ce4dec03b92cf252a0a44003850b242e533401d93d7259e1b8c4e380ab0742)) (q (ReplayFast.packedGroup 6 0x34fc2b99475240a25720d9d31323e614c48688d21137638dc7138e2b11c23914820947506ae17bc0d98e468383072c365869d03ae34847238e371c4e38ac4708e450be60704a3a41d783960d746988d591a96356c69f85732bd6198c5f74095a62632e40e590d107de1a7404a41cba89608ba04ac0951a42390c7238e3715ba38ac47085f327c207061ab81b38f66377c93582711b1902561ae836109422da203bc095094a01dc0d7c4bb22dd01de33b84bb00ee305c93e40958276059c47f86870cee5554435900716a653849a6961b015e12ec03b806f1efa007c448816715ca2a84a348095048a0d645464095812a343c6a58d5b19f631ec1178bef04aa42f20b3c6870cee55544359007097654447be91b282bb3e3ca18413b8d0e19dcaaa886b13024134a938bbb2646282c0ae9012800b00143a5810682271ad416492b8812b0d5c1b18c9e809b059c026894b17de34fc04a8d21000e15342aa8097036251a46a5821d19f6131c08c81b30de2044c6ac81af1a6212741f285950df61bfc4cf8d0f03960e5c1ad866502762da40e08d5a8397127429886a904ea43943da94672ae24cb407489f12be506be003854d036233ec6a59469012e34fc5f788312846041c50d8d5b2d564112089c0951a42001c2a681b10366155410e809719f6352c08c8d3f28d22fbc354866713de34c40898d0f035e0b3c63d91a7287906ce67d8bef0ce61bb40b78d5a835f0874003853112961bc4866839507321bfc9da90a9037a51fc0e492bd16d1044e003854d036251a42aa83390c1e06cc0838a1b209102565f7838f012a49f467d86731ab65aac11883371efd025635480950ce65254a2d409599721d841aa82711a1d01361ae8167009a0254003854d036205cc57c886f160a2ae426386eb05ea044c37881af16260d9452b903b0276070458794b726cd07062a693ef1932100437a868f0cda3e3c11041af800e15340d8817315722be458284c70d522c441b18a8d02f62c3ca1286ac82272ae433986ed02de2c4204ac16715ba013604a91d90aaa01342a589bb066e0d5c5ce8ddf11ca3f5c97c4095812a390c3c580070a62153475381b106ae36fc0c586eb0232267c2ca8d40812b0254aba854d0ec2001c32f8e2b1c8a27bc1ab8b9d1c4e183c6ef4095812a39f471b8c4b01f214e40d88db305ea434c75480070d520d8c66a94251c0102560d78113187e38ac9dd94691b4e025400381190cf20704b558e8d0cca20ba0e0c67919321a3c13f94f4835f14dc07c87a706ae1ecc3de87b50ede1ce43f081af03620704b1e81cb1afa04fe08c813e839714dc4cf919506ee16540de93e5242a269c6b58d9b234e2df20e0c6a90026267ca67959a802735f460a80131c1506ce00386730dda5aac82d8f7f1afa58e460a41b186f2287c19a8673030106be1ab80f91bbe09c4613927d1b1a19e417a90d31c89060637f832d2d4a59ca0bfc37927a20cd4492416fad562bea0b3c5532432001c0b38d2117de356c35483551a1e525467d8429045d059e2a98007243253ac354835d06ae309c7238e451bbe021ca4a87eb0fee39220b0d03104e609dc89841538b6216cc47b41398d164ffc65241139a7e513455096a31d2234fc04acdf51d16044c3c5835d1c560d945d886b90129044e2aa80072899025600385311d1e30fc72e866726ce1fb413a4093890e596a047c0af06ea054c1bf8193032a096c9b4834e810b059c0b280190109021e331947880cb554c4904063872e0792030c45f2702066406b84fc80bf1a1c10691290cea1804a19826514850176a6c856b28ed0006000816f00ba22841b2893280bb00041ae8160800305bc0bf8000801703e43c540018002002c1af890711f9002e000890712650006005860f00ba10cc000805f010e3b5c02e806500c640cc1a1834702a60d0c030806500be018c9da86ff0dfa165434a808f0dee0604810809310da216c8d088828127019402f81330272401428f903c810f021c0008343030a06ba043c43300bb00042c2800b02b60d0c0ca860f27aa53bc551860f00ba43c40ad8343011e5124aae858502b6065487881590aee0974371829f12e60d32000c0010017262c4998355125900060d8808704da024c0058001012a0174030806500c653640898433220a0a3414482850366209c87c966722121824877919321fa091c10d87430ec60e4416b41b380ba06c408981c10365044e03d8081076e4ffc089828d0b620d3c1c280b48383021c030806500c610cc882828d259e209c030806500c610cc88290ef050a44241c889ad137226c41a289ca8367270c1ae89568363061c0d7c08f0ded06a62bf843282df05bc0c1c555000d05fe047939682df05bc0bf8183011e06a40d781b110c64b3c1b2883c836306a40d78357000e01942a9854d1322279c1b8888112e906be0038553127906a604780070a6227740d4809701e622540d791a5126d06be003853100ca0184a5e89570a9a5a8c4a18881124d06a6032806125fa1f543d487d30e6e001c298933b07821f5c4ee84c900be555c07d835710a620f41b8860f109e216ca5e930510f222242a6930910d217ac36e4183800e060c2a68a0083072524436818313d60d94456808f259d060e003853100ca017c07c87a706ae1ee43de89990f521ce41b8836512f622b408c93e50c1e) (q (ReplayFast.packedGroup 6 0x21941cc953b23ce10c41ce837b0df21e547c981db035d00e60b9961915f600e45928b1915fe2c7caf58af0801f1bec00386ff072e1bc4208914726ba28b4014923f071e090c43281611eb62464a5084930cf215342a9854b081e4ef40f180570dea06342c2811d03960a6c111953b001e2f5202bcf7f0de2104437b869304da3ee47de81ad2a763ed47908fb3252a015c77341ad9f723e847de82a5035a3c820b0c6fb0dfe0e5c5168029014224c435340298052058437f40298052058437e4029ac7a07cc0fb823d00520e64485900f247e1a8c37c86a512de0a5c5a3422b852e095a0fbca1f0c924f420f9c00703e60cd41bc83312a4a49c20f9c0070bb21654b1e923f038a058491086fd288e475c4b781f307321a94a7c86ed243207dcb3b941a83ef041c29881f728e61004115824f0e5e083451392592766199c80e87f30fce17245c3422b80425a545f441f78cb2105436f8603212621fc955856904ad07ce45494f882c30e5ca7c400fa0620584007903483b754ec7bf8223267204747d08fb9054a3edc7df8fb510fa0ea44fe41af820e3c0c43e880e83371bf41cb892e82bb1cbc1818f011e1a1abc78841559be20d5c69a413b86ee0cf495c815519c902e6b418436803f007c0ae85fd0cee057c09d86f1066e12ec05c4167a4a6057a0aec6770d1e1744991816729d605740cd8877035e06de00188971e2106be24d90a2833704ec620415d82ce1a3c0ae86f682cf19dc25d813b2a1a49f425d86770d1e18a44f4813b0dde404c24d840b26360b9414786e5105603940f4819082bf04ec02e8a0c82bb12eca7583b90b25024e04981bd11e5054e36686fd123e1bea02ec67700ba04ec93e4035806a2f9a045c5b30dfd006e65290750036022c04140b9aa1a305a04ac08d1c7a0d746a8408d800e155475880070a6235442dd8553161205fc6288e8301f236e417a836506ae0d8c5e08e0719b2324404691ad284a3ad2046cd5103d6434c7348ebd255e46ca02ed57500b902160468e3123b2025433987610109023604a808d0c62525492d4095955e02549748e30812b38bc6c4808d1c6a34741158c22811b02e492d808d04fe2d3a046c0b902a6362404a8e3112fa347482b82f50c1e161404641539a3a0d5c6ed82fb012a20241c194d928ee47cc47293d881735504345939720ad02564d990410d165502046ce2b0f16434471488e11c661b9c2cb85f31c464b1a042d05723ca496a02fc6eb02321dbc3df91772ad2146202cc59707c9013608c85370c661f8c39a87730f8604f48bb956501d20da4260804c803f19d425d801f22dd00d6a878cf2803f06bc1e086872752098c12d826b04a212ec1c780850dde5aecaaa85310816007c43583df200e1bfc8a2931b0d9602340ed81f30b2a054c0de80350dee1a540cd815f15ca02540ae859302da06440748bd129ea043408280b9225217ac25d84c924ce1ebc3d987cf0f7e157c36b84b7036e059c7e28f7700b2017a0dbcda92aca36844658dd282cf499c3d984c902ce06dc50489d8836f323c9358c7882cf499c3d987bf25b2559428b863713b23e040fb8f7a82bf059c0af94f6810b12ec04288ff10d63df20d7c26b0d0e18bc9bf81b7035e02747be927c835f06bc343862f26fe21ac12941b7803e06da129d555016a2464b5686cc836f1a1c3138251050612ec0db826b2aaa18bc36f825326fe4bdc41b804305a609fc14289a31f2d0a1637f91eb2a6d06de11a8687275218bc6a3931f0c4e55549bf92f7106e010c36f8253244a096c34084bf26c23d6c04981b72d850a0e343862f1a8e4ea40d7931f27fe2d1a140ccf904623542139c15322dd057697b815c84d712ec91a916e82470e2c091931c84cb0e2ca5d86fe84c71a1c9bc943304b70fec334425184a206ba12bc36d280d0946343884504a1094e02394dc84a31a1c96784bb04a21a7c5a38085236509463e88687259e2d1a11ac37b1209089eb3d8d0884432eec4f89526810b267ca7b83772cd209fc07185b702ca529c042400180024a6a05fc001017d06b600081ac83a300040e841118002044210dc0010e15082e0008708840b00043af4127995e049a0fad1c7047d07be2d3918683d70f1410a83150db21b6c30a943909d9017625d94e100ba09c2094d4090251077e33386651b99077668393ac83b7401c0f9919883b348fc1be87d883af481c19b41cba592197413541b392b63ba20b1c007066d01de0039350802701340098d5f00ee15540b140779abe01dc76294192aea0d741ab8e4b1c1e5a8c1bb9195284a47ac0bb40779abe01dc2a9816280ef3b1c2f78d5f1d2201dc0b1c00728ad01de6af854d1d5a52ac58a835d0f4e392c3dd81b10dba370a009c67b00ee0254344868b2236434465c816317b6004a0b1c1cb036632448d9401399724c4c86880131a9634fc10e81c11a61004e65c9313126243440eb8aa103b2058ca2392212366004a0b1c39502c5076604e9507275a465400941d786ba390c71b8e2b1c4e070665f90f4812b01dc04a4155abbe4ae204ad55521a247cc9898cb9012a2a848d993bd2c2241040aa80131ab2352c04b8cfb17de1f146ad40139c0237d4263801316222c3c55c817b14e5004e1ab87a72302004a0d9ce0d045d02569898cb9039647cc29890d1012a070424b81b306ba34c46ac8d4b012e) (ReplayFast.packedGroup 6 0x3c220edc1351db23ca40d4c0370f61030e23292630afe01dc2aa86f30dde485c33d8225237a13140fe800700260cdc1e881d5018503365c98b89172e3fb45ca40c9900e17a42c383e880ef155403b81a9018a033406482e105764fc42f4934f053a485c2c385a303be1bca0d4c0770576155400391f305dd01de91b8077052e49dc0d496bf0b5207ba0d4c4bd0351030e0618a5e8353155404f92371172076a061ca5d14c23fb452840778aaa1bcc00380770dea0a642c58589246e04840eb80c30352169c8be86fa8187155400386f3246e01dc09086f50b0e0a648ec809f0186179c2d186f3000e077e2bf9373066e4be40e541a9816a261496b4121818e174c37f86fb0912038e9aa833680ef155491b80070de60b1c2d485a703be027c03b8bc7066d01de91b85cd058e169c2d481df013e038c8c3871d23da01dc0d48081139a1bbc37980070242101c055c51d01560cda090c0e3139a48dc2e682c70b4e16a40ef809f230e01dc37980070bd25ae428e83370f020c7c22894b112f2048445a4077a46e0b1c2d485a703be027c8c386f3000e01dca62833680ef001c8ec94b101c648dc2e6857f058e16a42d381df013e461c38e81a9139a1bbc00985bb080658843c0851d00ee231416289792d8211c40908aeb160e0d1458540e3a46e15fc16385a90b4e077c071817a83bf25bcafa80b4815702ac1e841db8dde19ec03b9217292a05ee0038a0c80af347c71f8057003e38ecafc868b03b638941b28b9b27fe230400983450109015e9048d1f06ae37740bd8d8b23ca015c612417b9a3e077c71d8e3f1c8230940bd87f9091e02540ef8e3b1c8205ec40a87e10cce076c71280571c7233bc34a86fb0b2a56b44d3405780ae077e90481df284e19e48f2927c83bf2734afc41db9a3e0d8c1b28cad234e2e6a02bd1d900ad06264d38cef251e1204154818882f71ed43b3821502f6197c3338e410dde4c4c298808515b652e407c86db061105ee10a87ed203a38fa02bc057012a38ec0ef80850aa2078c07493fb098a05ec37981db1b15078e71d953303be021410a8095265e0d5c3fa8ddd0eda514c6c584a907fd077e04a84c902f6362c2aa86f303b70d5c2548ddc800b476400241af8aa6001c9a8927f2d4e20648b741ada3a240fa0d1c9e31419066e2c180128313269c31980c1034608120bfc4c7102e1e9a0b0c3d307ce275a093c587024e538a0aec68f02ab506c00340c1818207342e741138f16296410e40e789264a72043c23115f61bb483c404da89e060c6a181551b560bd43c5804d1d36021c74f90d115fa3a7474083650be62ed402d83630026333c2c2897c810f310c0aa8dab009a3a6c11896ab0226199457e8337000e1bb42a689bd1d0101366a180e713e6044c0aa867324fa021c74f921706ee267c37e85950d2a0132089c1131bf2416ca274155a89e27cc7d1411386ae350a026cd430a62153402680e786ae37e2026ce8115fa350c3c58365176a47943078dab2b8e398417a85c5009a1f940e287110226513a046c843012d021eb1e92210d3a07741ca88a480f71a2ca4c8a532bfe4dc4172807b0d8a11fa032c22706ba4d0a02bc57f0025013e00792b880730ddc294899e80530bec4c192f4801f001c91f800f06e20ddc82d899f0c261bf41cd86ed0bb23fdc2a68553232a11f4817878300ca041caa980c301ce4f3c014842700725094a7693ef29ee409c4b49473009e0084b3f404f820e3494405872f144e237439682cf04f2447201cd05b020e267c00383711fee0ddc37680390e5e4ecc513872d0cce3e3201cd05b000e1bb4083817308ae0572014c007133e176491f9195205e0dc482d83770dfa11f4aa993cf0f06030c376839b0c26007c110822329ee409c2b4822a801f001c00785d9005248fc01c801f0cf255d4b51892f0336264c1cb839b092a42b49da884d23ae554c92993ff17a215a431284148073001c00785d9005215340bf96ab10ca00e41cb86ed0dfa511c426804f02e6021c8f3894d082a475c3508920809f00a401c83970dfa001c2a6817f288e213400785d9247e1bb443283992d56154c02b804f010e479c2ce894d0e5e10549d989c123ad021e1cc8568809f015c01c80070dda00a42a6817f10ca0e64b55804f041a15a2027c007001e17642a68553007212dc0468057005205fc43286ed072e1bf434a96ab0b2a48fc043822f02aa013c04a8d2f19f2198c1e283c6809f070469d89c1009d05566a48d4519ee1a8411086630462088c89240878d2a003c2ca8029038a021c0aa816106ae37ea0b0c0f9241d05562f68663265e1fac3f987f70f760fcc3d3960a810f02542f68663010e1fac3fb83f306ae35ea046c05700720e5c37e8695000e003c2ec854d0dda00a42a98595038a12dc0bf96ab000e14c42e487e10fca1fb4388808d03121acc0aa93f71cf10236333866503be3a6c04693e51ad1015e01c8397288e1bf400386ed005215340bf88650732003c2ec85530b2a14c491f81c5183a12dc02b81af060606b40b041af8d4208844e0896f04ce088c12b41ad8cc2216202bcc4f17e630149f28c42807300a4003854d02fe5aac00785d90aa6165429881c50de224c432f803900ae0c0c60e84b702c3172442c87e30d2e1f0c0c48f3f1499015e01480070a9a05fcb55800f0aa61bc4204840f0822))))) (q (q (q (ReplayFast.packedGroup 6 0x287c0159499000a28348b7948f118201ec0e5805d0022287c37780170d161b4c2ef801f0056206c460807b12563e3c2394017803e0174008800500e2017400882e50d16555400b802b26260b7449a8005040e07a40098a0d257a019493093ed068a496a03cc1052be6045c0998f1904923c6a00bd31300ba004400282e5040e07a440d801680574c4c02e801100561a2c0028071943e45ba015c05d002200ac0b3826a805701c4391802a802f005c013810b036d01c6015805d11fd00ae015805d0022526403886ff0b664d82038c05d27620042015c0710da600ac03c800504e501c603c805d002200148a3916e80570174008807904d61b3c03880170056019c036857d07fa3c4c1f4841480f31b4c02e801100f21bdc2c2815f0e4501e617286cf26aa022c16e405d80f20224345805d0d961b4c34f82dd070e022c04480790d161b4c002805d0d961a7c16e915f04e20422044c089012249f434486f5001e455a048c00522de01e43698c8906ee53dc4cf82e72a22024a044c00504fe0e0ca3b86fd0702171a03cc0790112024465a91ad05f649f2048d313000a01e41c3808912fa1bf437f86c30b66258c2c9408980f20e1c05789351ad501e66449361000a01a403580bd22de017602e8722802319ec00886f0803758fc0534011866e4c4c33d801b0966001c00d86f10022030c05c96110d12054c34a84a12c4a01c4b55801f000a1b4c5dd83e105ce1bdc47b8f7d037e01e422e8089003a1a0203cc1070a62118c1e08401012201e439693b3101e198c1e34091820e004c0b9940d2be60fc45ab8b43166e111c59f4079844604140688efa8037003c0038011000a006c04e893503b20df437e81c30d7a1b0c37b85930cf6434403880791066105482a868080f319ec868801f00e2500c27e94490d01006e498867b018600448688005046a003cb08801f00e216e447b9361016a1bec0b286d3019e006c481809127e6105200dc6f500f256448f193dd271d004600f80710d9e006c09c92af02ea19ec0c6801111fe082400788f70452088c7ce8a0b097e1b4406786f900f24244a904011827223fc0c6867b0d9e004425f89190dfa282c93e40118346063433d92af0352004436886f90412070e00783a08023063436786bd00221bf20d4c67b11e64f4c93e41a3831a19ec957817502721b3c37f8a2d0eb623fc00886f52889063633d85b30d9e028c04e8f5b24f9004647b801082eb5a0c2184139a55e04e203ad1bd00e904e633d813905c649f209cc165097e006c09c41658cf604265dd927c803758fc393868b00361bfc2b386f680374abcb1f872725be097c03581fb0212272437c933d071a1a2c26d84310af2161400d86c124f904263678a0b000e47fc0078d29018e4632038d22102ca584c08481dd2c7a01c20b2c69d02120594345866f0d990596002916e82131a74002867127be0424390916e82131a7433893df2626007c31880050d5201ac00b802700ce01b4001937b0212542c44b9073212a42748408ed704ee07c412c41618d160e4a09dd04d05c61a2c25684bf14161f6403794ff0036098409d406f8dee01bc0c68ce522e5056600790db032905360ac80128293133c009413584020904161953e80ef13142648077002504869ff801281c715d400940cd8622004a064c161282d030ea2395590d3e47e205ec377069d02ae07993a70a6a524a03bc58502b64004459837327ce284ca3240378a9a001a002c5550009005630f86f6800b1bcc3778007000a0cdc33d9217029a22f2004c00708b5001603b8555000e1bcc002800900ce048494a40098012209437d86fd038601dc2aa801526f615fc00291b5000e4c341c281a2802b001400486fb0ba62602004c005002a174c4c080150b4616a403b85550de61bbc00291e7080e4dec35f80070afe485c986840d2952002402380aa8013001403b85550de61bbc00a840d242e168c2d494110256174c00486bf000e4d9455683372b7a025ca4a8a20802b00242aa86ef000a1afc24486f3000e1bfc2f186f50d3612f407140098aaa1bbc00286bf091201dc2ed85dd145a0b1c9bd84170d4d001603b87a526f600142aa80770dde1e948f380090df6039c00382c70b16397caa240098b4602ea002c555082601dc02586ef0c461bcc8f380c9044a07e40fd81fd03fe50449bd800703ae15fc00283e92cea161c4fb8465002a498c94a85a707c2030c0b280371fbe3c347958fcf1fb23e1c7a28fa9026a144c23b89f5034a0f5c00440378aaa01dc37784130c464dec025822503fa479c00283e903fe00542c392950afe59d413680370179030e45c9649207102f62dd8ef11e1e06a47ed400580ee15543778623234e001201bc555082601dc02586ef0c461bcc8f380c9044a07e40fd81fd03fe07b4a08937b000e075c136857f002616ec1f4967509c2161c4fb8465002a498c94a85950b4e4ff41f080c302da059406685410f96490405e80371dca3b6c77187870292499201bc175006e1ec47a140bd9dae3bdc7858f011dfe3bd405e81a5029211bc39440cd82da16ec18381db03c211bc76b80b7087a128c3d68ef711ea3bf477a81a5145d030e232926300ee161c94a85550dde19ec2bf86f3044a07f4b3a9217237a13140fc800704da004c2dd80c3066e0f44a4a81d503b61a9c0669435132e) (ReplayFast.packedGroup 6 0xdc69e80631a5e060c10e8d55002e0f146a796a319f208bc05580950be61a5c4758bec815700dc00b83c1036e34f40318d2f078a353c0c190030d1e31e41b3813d16cd005e0c1821d006e018c6978d55093a001c0578bed0156101420580171a9e199c7e640ab806e001c0c1821d00c634bc24e80af17da03cc20080171a9e199c7f14017800e025c0c1821d006e018c697849d015e02ac50f81b71a7a14c400b8b6711ae1a3c63c813d84fe0d6468640f3806e001c04b8183043a018c697849d015e02ac5f681b71a7a14c400b8b672316199c6a790030cda1a3c134822f04fe31e48bc82551a1902be298840f08224622055c037012a2fb43328183043a018c697849d000e287c14096ab22da102c8ad406380c6469c0c184a116b602ac0db80631062060c30791a7045e00dc0578c7718fe31c426385ef01e6320437386610d2e06c463793a1179903ce031822f234e20c40578c7f0bde02ac0db8c77098e060c3078c71012e164401b8673179a287c333896b18de0464375906d0ee21c9c954833b219502be0c180631062469c3078917030602ac04b80630c1e20c48d3822f0b2200dca5683591a2a19cc1118be5143e084c333896b19e2046485d40ab80c6060c30791a7006e34341ac8c7880c700dc0db800700c6025c08380af038a007cb51867927563f042f59409045e02ac69e8b671aaa02545f68cf901e6199404340ab812e060c10e8037036e02ac5b28d4517d6352467b81c90cca0464118911724ba430a055c097006e001c0558b2d16e62dbc5ae8665023208c49de90c28157025c0c1821d000e14c40e4817d274e02ac3dc8d011a0a1ff437386650d2e04f431d41c5812e060c10e8037036e353c6a18b6d039202ac0d88cfe815f025c0c1821d00c600dc0db86732846287c6a78d4316da02bc67f417b80225aac14a8f7e80c7004401b81b70306087404b80631aaa35245b981c9015606c46824063812e06dc0838183043a001c298817b00c6071433381e1039203cc82c908b06ce554c8e28409081e10448439085211204f46a98ed7247e25ba09ec0f303924e9c3de920f0e72145409e41e1a9f200dc5b781b12d562bec5ae41c5965a05f60c1821d012e072401b8bed015606c45f14063812e060c10e8037066a018c5f68b2d17c602be0e480aa80c70cd400386ed030608740db8107012e182401b85310cce05f45b38b5d098e018c2ca8ff723b61f0c3f185c9038a57ca031c097000e1bb40db810700c60714af98037000e0cd49de4063800e1bb419a803700c604b4097957324ba504405793cf0209018e04b803716ce0cd45ae8119000e060c29890a900c61bfa0bec0f302f905ee0db8beb0cce025c0db80371a7a2d940ff833519ee04645f580070dda060c10e81c9020e18242989469209242a48e2923f00c61bfc0bd8faf03c107fe0db94f91a8a00dc0d88cf702de2faa0fec0070a6206dc27792670242289a0fdc1b72add07de7dc86ed1fc5002e005821c83e7001c3768cb91679045e08b8f1082fb06dc08380070dda199c788417b836e289c46e82cf143e041c111968522760d8c1cd947f012e04bcaf94163809653720b0d5611639049e1219451279d046e90d925482131bac08c82f5000e14c407c88930e661dc409e9301062d020e65990d2806705f40f2401d8dde1bcc33d858f006613dc00e80088067001c2c7858703ca00ec04187a3242e042401983fc8213020c003858f0b0e19ec084858d0076104cab881a91cbe0cda041c0070b1e19ec27a801d08b500ce058811b155a293a00ed4eb242e001c2c6801d01061bd434d8163196e0f348f480328107140437a93290ef214149eb801d000e049c7b194eb02c2593c041909f053d0586a758f6302c21b2437741278a0204249eb801d03e653ac112812702f507ce20d877927ae141401d921703ee3ccc05081f283ef19ec280921727ae141401d800724ee48ac0f9c41314620ff200ec03b000e00749a986f5242e0f7428280470082121493b829d0cf60ad43c2922b2c0907be18182151c3901b6034806c83d303940c641e38bd627a208ac6df022a3fc20f0c19b2361077ea238fae83a7028404f809903a656e20eec2fb0126536422883830dfe1bf41a486410bfa193c37794112c99004e0b3955d0025076e348819b08d5049e016830123a607ec41a8ba0807b3f642ac8fe08077151c01e803b066e487201dc03b024e163c2a3803d08b5049e01d81270a8e00f48b74127a386538c0248547007a00ec26690512732049c1e69621080605f4295926d133622f2036c06d02cd07660a1953102650166265805883a7074ca6141d780ce4c1a0eac375037a0dfca44834e83970e8c37b80c505264d2a0e1c6ff288e02e40578fae836f154c00341a9890e3eba0d1c5570b2506362ab84de82d7155c0b540138aee004a0b3c57b002505962b6801282bf10b4009415d8b66004a0adc5710025054e2b38012827315bc009413382b6004a08ac4dd0025042e2c280128213160400940d1a2820572061c1bb022901ae267806a817300444e7400d80da0032053c6e91045023e0e9808e81270044a4a4091800a07a2045c01114710226008965280f700148f24071800a183a000c051000101ae26684f2801b01ac006405d803e264a015c2ff12cd005eab3920510ad004633d805d0022)) (q (ReplayFast.packedGroup 6 0x3045fd95491805030600b80070a6252e43de876d0f6a1f84a29860d02fe038caa4923280a300dc0078335000e1bb400b8531036e0e3c84b86b10d6e23eca24859d05524394add914300a25ac48c58219041e062423a80c1078604445fe4143a34e060c003853118ba306409e8c368283469c0c187b50fc21ee43f88007002e14c40418141006e04fc7338eaf027a038a09fc7bd0e72001c298813e8283003c19a80070a6236046e2813d1b3d037e00b80070a620154055810929721ee43f88365001e0cd406f82f5165e020c5c040df802e001c298805501560424a5c87bd0eda1ce41848037001e06dc083801706ca001c37683350282050c59794d502fe046430685eb01be41220a1c00f066a005c003853121a604fc5c04109802e0d5c36d84c7021200dc0a0c01706ca001c2988b3921a62efa084c4c70992131400b91a7011e00dc071408f821601b48d38133011e0dcc9f381670026057c05a40558156005c003853102e6060c02a91a70212050427586db098e434c01b8b068283005c1ab824502e6001c29887b90f6a1fc43f08083162e2bbc09ed513134d04260558055234e060c007801706ae091400383350a622604347810b099248043dc87b30f7a1ed438887cf0eda1f84084941b023b2bc4a968b248213003c0b9801706ca0cd40038531071e199407b884b157602fc55940f7800e003c376801728a6526c9354055801e005c1ab824502e60d9419a80070dda14c40db810714960bd486991c101a201544588a5d0cca41e2055c183002e0d5c01b80ab0e9903b613f8244815703b400b80f704fe02aa07bc01706c60d5c0078335098e1e9c3d980f304fe321a079c017000e14c417a805e81db005c1b2836306ae003c19a8b4b16922d545a8951327c903161b2801680fb502c00b4061a02e3ffa007c01706ca01840db905b001e005c1ab8a41113a3e8c5ba81090489018601b800f20b62e3400b400f836e01840078071234e01f42c893912ce2005c1ab94e9048a042406240e39bda38140f58c12818b00dc05540af806e3822055c35706c6327203ec1b729e9018e1ab801680c301f40318037030601841cf83a3057224c40db947f2a020bb406281950322042ca248faf1f16289203ec063126201f40e5819480fb005c82d86ad0de206dc82d8037036251a437a86791e9e07ec0c7859d2ba1018e82d80370372060c03083a31262005c00381b10de224bc03e82e104460d5c122818b1ece02bc4aa81ef2736018c24e82171ccd01f600386f1081e53e401b81b1073e0e8c15c96ab103606ec0d981b900c224c417680b5294201f437b8187030a04747a78af102e62bec559407d806e01841d18017036e0a4c08e8357048a35dc6f581091bd901861cf83a3057224c40db80070b22469c0c194f90c1e4e4405581bb136e540417681d300fa1bdc06b806102d6118c0ad808a81570e7c1d182b9234e24c48a940638446005c0db8109023206b485a4017802e018c0db80ab1a5a131c49c80970306087401b8007002206c400794691a7633d45f480e3092e03b48ed899d0f822d8c3da914b015a03a41e080f309c61bf437695f3082a19943338d371a6a19344f4827f18f903ce00b8063036e02ac69684c7012e00dc0d88cf50306087407691db0f8e1c541b4837725523422076c0e3012e005c03180ab006e06c467a8119002234eca34800f0306087400385310b2a170437f90a721520e5435790a481c7018c0558be9030608740088d3b006e06c467a8017036e34b4263809707ca16542cb86ff133e1bec1b48d090d2a4aa43b887750f6a1c449d38b6302161ac463e8667130234d2057c65f082207da055c011015e08bc00b8183043a00dc0038531015606c4076849d29f6038c637966f293d038e0c1821d002e131c04b83e50b2a267c5a38063006e06c44cf817528d2003c04b8183036e0484085814d0d26038c33c86df0c5606640a380c70ea903b601b81b128d2018c00780ab002e08bc04b8183190a341408c80f304fe346439382551e3902ae055822f002e025c0c1821d00c600dc0d8800f28d203b46828d6d02321a3c07988bb024103ce04b8183043a06dc0838a272bee2dca076c037036202bc055822f002e025c0c1821d000e14c40db849d29f603b467f898101e6042c2ca872d16ba072490740ed802e060c10e80070a6208bc24e94fb00c6003c05784c70156025c0db86eb07ca16542cd85990dfe267c1b480f312a60714689810b029a0be4954957d00be1dc40a187b30fbe204c3bd906d229618cc96d83410bf217ec07b80ed039a082c15140f3933e06dc37f8037036251a4031800f012e19e499189810d1e24bcacc810b072a0a648b9810729e6051a057c0ab045e005c04b8183043a06dc01b80070a62350c00f96a31a9233dc24e811929f651a4057898102162d940e4956702821f8a057c063001e06dc49f8097030602bc027827f02ee06cc0838146815f06dc5f58d4918ee0b3c49f822f0306018c3938d0b04aa43248629571036502ae05581b7002e025c01b8007002206c40ff94691a9233dc3768beb0232199c79840ab845e17bc00b8097030608740038531098e07041e295eb28ea1ecc3b787bf01561bac8ed93950b2a0be404b801702321bfc4cf836917ca092418940ab8cbe287c0088d050cce2f8a00bc011036e) (q (ReplayFast.packedGroup 6 0x6dc003800f0dda00e44c081a30d1e0424083802f002e495c4fc8ea1022a0142027c02f036e060c3c5801706ca2edc2f980bc809b00bc0db808d036e00bc007804d15d20cd455a81730072005c027820d04222a2458089812cce042cb1d8afe809f06dc017804d15d2060c3c58017000e14c41ab8245009e1dac3f3813c809f003c00b81b7005e01345748357048a0cd455a817300720d8ca298a8901d203440478aff2c762c02026c039106200bc0db808c807300bc0db8039009a013c046404d806e00e401781b703061e2c0078335002e013402780ab06ca24745bc91b105ea066c02d85ef1771013e01781b70306183c8d394f4809b00bc0db804c807300dc01781b70106005c730800f00ee08541ab8deb066a365c33389d115d2396c1b28119174e0d8c65d800f066a001c3768c91133e4ef401c804f2176075451d408380ee020c0438037005e06dc00b81830f16085433380070a6209d43f6901d1d0902ae01781b72c1e005a043c083005e06dc01b8e80810700bc0db804d0a1600bc0db81830f16127403b800f066a005c003853106ae020c55a82450dd6544c2e287e10fc6021c3f687c322ca1592043c00f002e06dc0178215066a2ad433387e10fda4074ad7408380ee199c00b8215001e001c28586ed01063ddc0078335036e00bc08c8977021e001c376859d1fc6003c0c180070d521bb420294672be624840cf408380ee199c00b8215001e0cd400386ed010650440968f308107060c354800f066a001c3769143217655c40974077836e00bc00b803706ca2cdc61e835718225a1c0038531005e06dc0c1878b0c1e30bc24e81d9188e53ec090810b02b101563dc87f101050146003800f066a18c43328777010d00be0078335000e1bb400b81b700a2060c07d80f902e6015401780770d1e042409480ab02261cb452888b114ba1274332916d0816189c92c85eb017b1a5c47540ab805e01dc347805500a2005c07c80e9024202ac05f83c1017902fe007833515661a3c0848af10dd2005c17a84c9000e14c49ca85f315e502ae01780770d1e048426480550212005c02880f902e6060c07d80e9000e14c41c780ab05ea02f41e0926706ae1ee43d987b5048a1c443e7876f0fc2047433286e92c7624ec05f8b1a817b1a3c003800f0dda4c8c00b862f0c4e087c37085ff06ae09148b8883713da0e5c0ab40ab80aa003c00b805101f2060c3548335000e14c455d96bd006e2b04a7d8ab680ef015400b805101f2003c19a80bd01562acc55e83c500ed02f602a801700a203e40b981b7030603ec0038531071e044c528883927660f1433396910fc2205405f40ab802e014407c80ab0d5a01440c1801701f22c5c02a8aef005e03a404784c9017a2c82047c08f024102f624e80070a621084a898a18811f1bd40078133011e064c0cb86e3051a4f22055c02f00aa005c02880f902e6060c0038531042a199c1ab824501562bb4ac5808f098a561458d40ab802e014407c8173042a0d5c122866705ea00bc02a80e9000e14c4055885d006e2bac26388b715e20ddc648899f007258f466e81bd2cd602f203bc01700a203e40db8173042a0d5c1228667005e015400385310c2e1fcc3dd807709d102ae1e2958b093a04cc08594db142100be00b805101f2060c017806301d9015600b805101f20154055402f836e00bc00b40ab8306005c1ab82450c1e597a02ac051001e005c07c81b701f60cd48d391b10e5a066c26480552766495c00b817309920bd42f793670fd61c3401b86eb14a9015600b800f066a06dc8d3872d05ea05cc06892591162297433286e910f5014600b80070a620d5c1b280ab00aa014434780c101c6469c09084c9030648043dc87b30f7a1ed4402876d0fc204440848127134e165c0a080370129050600385310cca09d2093c7cf0d1e062c093952d1d9d049e007833501ee545c6e44111800e14c490087bd0eda1ecc264868f001e0cd40888d9d01a203dc73841118992005caab87b30f7a1db401b87bf0d1e1aa400783350212044407b80df1aed044604a95651b410426007833502a9038e347800f066a001c07180372836003c19a80171706025409f87a681c7003c0db8107000e1bb499186a9066a18c43328241010e2dd406fcc91241503064c080170182038c06f8109166a066c0688b432aae13245a092a50f6504263478017234e0484aab84c901a21ecc3de81091871038e34780070a62038c0c181210992480406887b30f7a317c084c76d01ed038e0f9800e81bf03043478017093a037c09080d116862d042f9817f006e2ce206fc68f001e001c37680172aae13243dc87b30f7a1ea43b6945301ee083431796670782110c63440c18d1e003c19a8017165e060c8d3812101a2300c5fe8c092aae28d4603405180aa02ac00b8357001e0cd40038531021252e406f8183234e05040288bbd234e005c003853129721ed43f08143006e1ef43b687b328a6030424e80f3186103060c18017246605fc2f78c6080a302ac06f8183234e005c1ab8055000e14c408494b902821ed43f08143006e1ee438887b306c61aa400786ed066a0e3c06086b10d6e014434a82c9080a519c09382c127fa196c071960318be062461c40e3801e0cd40038531180e288c5fe40c1806e005c003853100aa02ac08494b90f6a1f841ab800f066a) (ReplayFast.packedGroup 6 0x49c3412980023592093c001143904760009502823700049ea41198002543208bc00129f9044e0008e4e822300046c340578002015a042c001010904260008c2081fb000468d40fb80020bba07bc00103c903d60008ad881e7000457040ef80022b9a076c00115bd03ae0008d2a81c700045f340df80022b8a06cc001156103460008cf2818b00046c840c18002365205fc00105d502f60008c28815f00046c740ab800235d2047c001181902360008de280df00046f4406380023792023c01f27d23dc47d4824d1fc619ec3398063280619cc9b98297008255bca2481f4803f19e4aba808d003e011c0fc924d0d1e3f8ca30890101b60364037954326d9007e000801f1fc63dc41268fa9056e0bac8df93232cce4842046c679011a01347b8408d800219e400f808d05d6029a046c08f0cf2023405340a99f5e022a053cfe31f0e092c7d4408fa9d6041a046c28f011a1674654855309f2106a046c01f29d655d400095d7272e48ac78b907f2b7a097408580db01b23ebcaa1808a80ef000493e406f80de400c03b8414810f02a4035877681074f2c67f4081a99a01aa03ec3230df901de1fe80b3047d01be0fc93e90c3a20ac098896880c7000461582152d1a1d5a02dc001028a1e6202cc10b00a3469c0cc86f701020bc2027c00106ba2cca019c001006501367c382491fc500e67dc8fe30dda3f7a01bc00117a500be00088cf012d005e000845a801f00744c4400b80020cda003d5b5000300440db8001005e289c0058007006e4cb43d984c7002e0d940088001005e003c19a8a6101e62e1201bc037000200bc5e180168017060c000802f1796005a003c1b7000200bc03e4001830600048d384a1005e2d6a000c00b002e014407c804d007207ac0008007003e565a005c1b700020144003801704fe09ba003c01f0072003c00386ed036e549c171800b0b3a50440278059072e48b4925405985c61a2c003800f0dda549c5dd806f0fb10146000801f000e005c2988051278a0d5c22a824480a30004003800f0dda549c09d8bba809f003c19a92b680170b8c003800f0dda00e419a96b51a7100060268039005e005c0db800b16062c740008b23042a00dc58681c116510006005801700021d943b587bb009e09fc356404f801e0cd40178ac3036e2c0c00386ed002e2604347810b021207f42648b270782078c9354001802e003c19a802f00162b0c17a8885163a06dc581804d02da001c3768363152e2604347810b0212132459386e900021ecc0fe83c1006e27a40b08b290bd62a52000c6e9007208c4264868f002e0bd43e7876f01ee49ac053831901de03f42fa85f70356086c000873f029649a2005c04d036e00e4017800f066a005c02787b30f9e002c6d880f903d60d5c6e88d8504fe26046eb966d0215002e02787bd0eda1ecc0268039005e005c0db82f500a21e2c005831500b23b32028c017009e1ef43b683630f661efc01781b700a2016466989810216559401b8e8680b300e40178007001e1bb419a801701f2514c1ab820d16b6260434795192cce042c37081290992045c2b480f7030a0e541a68e2080a300e400b804f05ea0134017805101f20c5409f806280a300e400b804f0f7a1db41b187b30f7e00bc0db8e9f19a60854a29959f006e03a47439565011d013e02681b7007200bc0078335002e0164027807713f63a7c3c58215006e3a1c08c808d0106126424f805100b6042c4b58f1880b7046437580170072085417a95651102016ca6b87c10f8e107c2f887670e2a514c18c917701ea03ac11681a703a101460db804d00b2013c03b878b006e16741118051005e06dc043408d836e013402c802f009e01dc74f878b006e3a1c08c801700720854003800f066a519cab8840b080a04bc7928f19001e001c08c86ed1e62003c19a890b036e00bc74f89ff002e0bd401c80070dda198c3058ea300b6196c08589f12d39020e0db804d00b200bc02780771d3e1e2c01b8e870232005c01c8215000e02ac8f3894d011a020a055c039000e003c3768335216e49747fb957302361f6a046c1b7009a0164017804f00ee3a7c3c580371d0e046400b82f5001e0cd400386ed0b3a088ca08812d21ca182c02d8087811e567a041c00f066a44fc86c9411025901de00b805905ea00e401780f922960c54031c0371d710166017800f066a005c0db8db101f2452c01b8dbc809f01340278981021600dc0db802f00a21e2c759800b229501460178017036e555c75288bb1d0d013e13f8063005e005c0db8dff01f2452c057404d836e00bc00b80111cca2bd407c804f22960132027c017005e003c19a8da315ea06dc73280f9027e013601b8e6a807300bc0088302805f013c01c8183005e09fc34781090d52037a017c051009e00e4418804d005e06dc0c1878b002e018c6088deb1bfa0d8c24e8c9b13021a3c0858109006e0164b1d809480a3003c01781b7066a005cb05804f0072060c028868f04fd014601781b703061e2c003800f009e00e441883351b2e12742988121006e36bca7d8da4809f00bc0db800f066a005cb32801705ea013c00781b7009a00e401781830f16001c37680c5174e1a3437b819b006e4eac5d785eb00b5013e01781b7002e0144027958080a300bc0db800f066a599400b404f805e06dc48e843900721a3c084804f0306)))) (q (q (ReplayFast.packedGroup 6 0x1c02f8405030a0014008803f0646015ca2386ff00d601ec4698191018e130c038d1a7027d01ae003805f007e0c8c37f840500ae0c7c3ae806a80bf004415d8126807f001c0c286ed000a154c01286bb0e5e017c01f807d02a100fe00386ed004a15a40c2807b007e511c0318191126a00b408595bc80c7001400880c70086130c8d394dc807f001c192803e80bf1b7c37180e10246008c01fd24b0dad00e60038cc1007e015a016c0050059009601c802480af001c19182ab0df900b60ef86fe802f09b400b402b8cf24eaa003c6f3000e1bc42a6867303020e0c36b805f00ae1bc433986f30aa6018c0168f4f005655e2031c0070de219cc379854d03020e2c33c851c80bf015c00386f10ce61bcc2a6818107120e2c002811b12dd015e00386f10ce61bcc2a681810706004402f814100c6015c00386f10ce61bcc2a68181070619e42a9865f000a050c0ac806506aa27bc0c54063800e1bc433986f30a9a06041c186d680af1bc433986790de6154c2a680050022015c042806301e603d407680df12c203ba031c6f30a9a001c378867303020e0c03286f30de210447dc80050022018c10e806f893a03aa031c6f30aa602142a680070de219cc0c083830cf20044298835701f202340378a2300c5017e00386f10ce61bcc2a6818107160014208840f08c6528405486f10ce61bcc2a680070302103c1c483830716076c09f40318336119c01894a10115015637d8489011500b63788007005a0cba01bc16b032100b613e8006805700b40038c832b2a00aa01ac6ad02a1001e379854d000e4ef43794007a9f202042a586f30a9a154c02a8083000e015c0428035006e4f9402f8172806f1bcc29880d901a20d5c3d380ab0f6a1f8400880710182269c08840078a96020404180070de6004403b83030822103c01b8fb910c2127404340078de6154c047800702de05a2003c6f30aa6001a047c6f30a9a023c04a816f2bf5023e2a580550106023c3f484c727d63322047c54b01020154041835d012e33243f087b5015a452c1af83c101d231bc7a78fbd02523ee4430817b093a33d202ac54b00aa020e10e835d043a044c05e80af06ae2bec09a818a80ab1654379808100aa004403b830308223ee424e8083006e469c043c35d17d1020e01b91a70211015637985530a9a14c40418057010a00d402f80d9002224bc3d380f901820154062405f806a1bcc298805f02de037a02fc2f5098e1e9c02f87b2806b00d404340838fd2073c1ae892f2d561bfc37d817b1efe0da434a82d501061e2413d40818de6154ca7c854b020e3c0c040880f02de1cb2043d6ab1efd020608380f702e204bc82c407d86ba0532035c34d0289014e33593ee809f0aec07d4031806200b40c6815302ca119a026c0a1013a027c0eb829c808f49ec1af8084807f0c7c3284015803a0054377403d8c4632a2012c04f2b7e038a00fc025003e001401e854d1fbe011c1ae8085007e02f2023c54d1fbe00145f5821d007f14e40b9403d803e00947dc800b1e1a041c01cc07b029500ce1ae808e804b06bc7868033004a3caa019c03b003e3c3401980390ca61bec2a99217007900e678694eb27d2154c20c806b0cf619cc90d90ed01020902019c5531fbe00cc7ac813702e500ce7c38005021e154c7ef801d00763ee407b8033023605b4080811d1e8a002c989916301a60694185907d02fe07b41998fa9036a0a9411987450e921cec398814f137e3ebc7f0401f9e1a011c01c8005003d00f6248804c803f06bc0128f2b003e00fc7ac402580763ee447d80d5064200940dc869901623d14066803d0d0a3e2a01fc5531f0e00ec270803f24320c6c026c01d00760ff494b84d10a0100fe7ef81371f9e106428986730a7a02543e482310e56047a00fcf870aa6007401d801f1f72061c08d800b262605fc83e80a71f5219cc123958f1ee201ac6544039808e3c347c3801f1f721674005810728923dc40268249048e19ec01c8fa9031e059c05f91a72b7600141f08f59007e085410e8097039e14e4042403f9ee23f2401f816d0cf602fc13682bb02fa3bbc07d80b700e61c5c7dc8167031e0f8433986ed08260ff44ac91a700a63ee47f286fd0df621440d582b3064a172c7ec819d25f5011e786801f1f724fa47b88047007601f47d4824d1fc619ec339808701033ee410193731f52154c7ef81af00763c341938f2b0102029404f80b30472563c7e784130a2601240cb9163230a0a5a040c03b1e1a08fc6608031010101f602385531fbe007c7dc93e91ee20adc03e832726263cac0b08f59026e025c10a835d01e501f690c941c808f011c0d3867300ee3ee40d3831f047601f433995c1130613e420a407d80fa3ee20d5d1a712fa1bdca39812d004219f473a41a7856e55bc11f40018002237a0d1c00123bd01960008064833f00044ca4035800200d20cbc00105a1063e000937c8313000492341878002079a0c2c0010bbd05460008150830700040e34091800202420bfc00120fd05f600091be82ef00048d441758002575a0b3c0012455058600096ae82bf000478b415b8002523a0acc00124b5055e0008e5082ab0004a85414d80024cca0a5c001296105160008a0c828700049f641418002517a09fc001117904f6000844a827700048b7413380022e7a098c001174904be0008798825b) (ReplayFast.packedGroup 6 0x3c004800d00021bbc00c8aad0642005c1d980371eb2127400d80e301fa3bac8d3882880370d7c00d91a72825006eae7941907d200740c94019800e00240008aad08260c9419092cb0dfa261c37f4017800e24d40078325037203749a486fe802b003c0a240138a463cba007c00d00021bbc00882fb07060384a2386fd0dbe43aca0284508013002400094190b3a485ca2481072ade0034008860728060384a9a957925be003c8d3829708620a740b382bb024e006c04580b90826030c05d400f801a0004a0c9217001255bca24860701c204fa004c00d00021bbc002803b00121b8c26884f90292099400b86fb01ce486402a84128013000400e86f70076004c0028001242e070c1c4800900f603fc044816b01d200743779551003e00842808011002a06bc01e963f001e1a4c00d80190606009c1ab821d093a2fa2013c18b093a303a00dc005002205fc0be938080330034000829701361f7200ac001003a005428040138002007400480ff00760034036801320fa4c72009c00700020074a7586ef0a0200f40078009007601ec074800500220c7419283b3035e5544009801f25ba12dc81b801b00324efc012c49d00c9006e1ab81ef093a5a3c6f8401980de03f2007c009007601ec36b4009800e28c465e80050002007401d800d0dde003c081873d009201049a986df0dc605240708265263a005c96f86fb01ce104c97582970011003e5188cbd00021bbc00c882b001e186490c8606802f06a4078400d800e000437783230dfa192416280b88007032c06381908003153400386ed000a009400d80030aa610040008029001a3f041e780270ad20c8c02e8057005a599c15e81e9013a42fc00b4027800a004405f816702be599c054400d800e1bb4012801b0006000401480210aa610042058011004e0034a2484f92b76015c4a380bf0ad100a60038005002205fc91f8569064600b2006c0070dda009400d80030aa60004010802700f60044006802d02be24d42b495cf063e0ecc03883e8801b001c0088323071200342b4859102fa24a43924027800a03dc083802a8043001c19281bf00590006003801b000a154c2008003004a1bb40088027005205fc15d817d005e015c082810d0062041c010815102f20d740004031800e00a415d801102fa00140bf80bf0dda009400d80030aa6100401391a7021624a427e8198805f00440af800502fe02fc36f84f900460164015c0110042289c9d986672be600ba010c0211df100a600386ed004a006c0018553000a1004013840b002215a4191831f00ae511c37e86ff076613e4162813902a605740148157016a045c07b80cf00fe01141f44029800e0094001801b0dda15a400285530802015c27c8117002d009e00380051f820f7c01385690646017402b86ff2cce13e409c81532a8e005a013c005002202fc0bf818f0576013cb33868f2646045401c817701264b7c082804d026204f434b819e801b001c002801107060c8c1928569017e05fc028810500f200d2001c0070036000c27884fb00ea0324a0b80a300da0c740164003800e00a400d804b0dda102c20080530dbe0ec4001802b0d225044112818d0c0a066c94a80308007001c014801b0802014c00184f9076200fc376894d022a07a40068037004e1b5a01bc005002205fc15d817d0321009e003801b000a10040298029007e1bb41d8894d0006045425b803709f20094013923f005a0c8c397805b81f20562013c007003610040298029007e1bb41d8894d00061b7c7f8897109f2102c00895f3028e1e4c3578140801b00fc0a24003800e006c27c86ed000a0044034802700ce02640518003031e00340aa812b0f06018441f4053800e012c8de8057044a014c30e83cf0dca3d9418e80a5017100fe03d81dc806f00a400d83b1129a13e436f84c5012e102c1e08531006e13a43da87e1000e1bb429880050022056c0a080651fe212743198971281d00de9ad80848053006c002816306a64bdc91284f1031a048400b401b8aa6001400d801700f604fa00bc0f7020e005c0c188dd1df1006e00d8093070651dc1c093db0dfa00b409c80288037006c0a24021800a00440a8805b224204ca00dc00704da00fc0028553004a1bb4008830b02da469c20a801b006e15a40af82bb009e05f405b810d1ed601cc0bf802103321c6c38b81050dee0654074944924921dfc3c69473025a035c00f94cd02d618c403580771ec208dc8978423225901de1858a43046e3e040d082ad06760dba035c007007e007c0b68011004a1bb420a80370ad2013c05b82bb02fa04347b580730e2e1d4c38d9249000a05fc18584b70fb61be43ce806b148607c411b82af1f0901ae00386ed1eee1aac0a04021802200140bf82bb0dea042c0d180212ade4b7a01bc0070646194c37e4021800e0014008816702be0aec0be802d1f5e064418e87250df6039496a96ba8037001c01f86ed0aa6105400281190022006c0bf815f057605f40ba95bd00d6042c2ce9411006d006e003803f0dda154c20a91a700364a54a39802100c9006e00281190dea042c03591e72822063400d406b9792400cb5d403f800e154c01286ed000a00440c2840500be00fc083807b027e469cab8806b0ad209742ce80db130258fc341917280d7001c083807b0646015c37f802d01b6234c0a9957c807f)) (q (ReplayFast.packedGroup 3 0x5c009801c802f000c00a8009000a0554007800d00022ab400b803703220064174801a803b003c00dc3570065006600383250dfe0c8400c4003800e0024002801502aa0034000821d0006073c0718aad064a0c8400b86ff006e064417480198086006c09295a3296a0892001c00f0022000c0a04013800e0064004800d00022ab419280170dfe00dc775801b0a4a004c02984128037001c19286ff037e000437786990c36008a00cc00700120034000805f155a3bac19281bf002e511c37f819100c61b7c29180228007001c0048005002a00040088019155a0c9400b94470006130c8d3813a8033001c002821d002a) (q (ReplayFast.packedGroup 2 0x48fc4b79039000602440658005001e0004009821d001a004429c81588023001410e80111fbe00940a0400d802a000c00b8011000a05fc00680010dde469c00c89790cf2088a00cc013000a087400086ef002214e40234017801e052a009c00f00b6003c00480011e1e056400780050a721122001c0150006) (ReplayFast.packedGroup 0 0x70016000490b800f0dae005400780090002001400181890236)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34185 : (runProg 6 (evenMask 217) (s34185,get4 s34185 0) p34185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h64 h68 h76 h84 h90 h100 h117 h124 h127 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s34185 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,Z6901,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4591,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1846 100),(R Z5093 u84 84),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2542 121),Z5551,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z290,(R (R Z4034 u76 76) u117 117),Z7116,Z290⟩,⟨(R Z1099 u54 54),(R Z4769 u76 76),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1997 7),(R Z5203 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5755,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z484,Z4199,Z7330,Z484⟩,⟨(R u121 Z1279 121),(R (R Z4864 u76 76) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2183 u122 122),(R Z5322 u90 90),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z6737 u4 4) u68 68),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z682,Z4346,Z7718,Z682⟩,⟨Z1591,Z4960,Z1591,Z1591⟩,⟨(R u126 Z2380 126),Z5425,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3608,(R (R Z6809 u4 4) u68 68),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3835,Z6940,(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4651,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1879,(R Z5116 u84 84),Z1879,Z1879⟩,⟨Z2599,Z5578,Z2599,Z2599⟩⟩,⟨⟨(R u71 Z322 71),Z4071,Z7185,(R u71 Z322 71)⟩,⟨Z1129,(R (R Z4789 u76 76) u90 90),Z1129,Z1129⟩,⟨Z2050,Z5228,Z2050,Z2050⟩,⟨(R u127 Z2860 127),(R Z5779 u117 117),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z519,Z4243,Z7494,Z519⟩,⟨Z1370,(R (R Z4890 u76 76) u117 117),Z1370,Z1370⟩,⟨Z2226,(R Z5344 u90 90),Z2226,Z2226⟩,⟨Z3382,(R (R (R Z6754 u4 4) u28 28) u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z713 7),Z4400,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z4986,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u127 Z2430 127),Z5459,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3663,(R (R (R Z6829 u4 4) u28 28) u68 68),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3978 u76 76) u84 84),Z7038,(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R Z4711 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1937,(R Z5150 u84 84),Z1937,Z1937⟩,⟨Z2640,Z5622,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4127 u84 84) u90 90),Z7223,(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R (R Z4809 u76 76) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2076,Z5261,Z2076,Z2076⟩,⟨Z2911,Z5817,Z2911,Z2911⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R Z4278 u90 90),Z7552,(R (R Z571 u4 4) u28 28)⟩,⟨(R Z1473 u61 61),(R Z4916 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2268 u36 36) u60 60),(R Z5375 u90 90),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨Z3469,(R (R Z6772 u4 4) u68 68),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z749 71),Z4446,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z5024,Z1712,Z1712⟩,⟨Z2463,Z5482,Z2463,Z2463⟩,⟨Z3718,(R (R Z6849 u4 4) u68 68),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4010 u76 76),Z7082,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,(R Z4748 u76 76),Z1051,Z1051⟩,⟨Z1971,(R (R Z5174 u84 84) u117 117),Z1971,Z1971⟩,⟨Z2667,Z5711,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z428 65),(R Z4159 u84 84),Z7281,(R u65 Z428 65)⟩,⟨Z1222,(R Z4832 u76 76),Z1222,Z1222⟩,⟨Z2136,Z5289,Z2136,Z2136⟩,⟨(R u121 Z2962 121),(R (R Z6718 u4 4) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z644,(R (R Z4298 u90 90) u117 117),Z7614,Z644⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z4939 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5397 u90 90),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3546,(R (R Z6793 u4 4) u68 68),Z3546,Z3546⟩⟩,⟨⟨(R Z805 u76 76),(R Z4539 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1755,(R Z5070 u84 84),Z1755,Z1755⟩,⟨(R Z2501 u128 128),Z5514,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3759,(R (R Z6875 u4 4) u68 68),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3809,Z6918,(R u1 Z12 1)⟩,⟨(R u65 Z856 65),Z4600,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1852 100),(R (R Z5098 u84 84) u117 117),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2560,Z5556,Z2560,Z2560⟩⟩,⟨⟨Z294,(R Z4039 u76 76),(R Z7132 u28 28),Z294⟩,⟨Z1108,(R Z4774 u76 76),Z1108,Z1108⟩,⟨(R u71 Z2013 71),Z5209,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2812 126),Z5761,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4204,Z7347,(R (R Z490 u76 76) u90 90)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4871 u76 76),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2188 u122 122),(R Z5329 u90 90),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3321,(R (R Z6741 u4 4) u68 68),Z3321,Z3321⟩⟩,⟨⟨Z689,Z4370,Z7808,Z689⟩,⟨(R u127 Z1597 127),Z4968,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2388 126),Z5433,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3617,(R (R Z6814 u4 4) u68 68),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R Z6949 u28 28),(R u65 Z29 65)⟩,⟨Z917,(R Z4659 u117 117),Z917,Z917⟩,⟨Z1899,(R Z5120 u84 84),Z1899,Z1899⟩,⟨(R Z2608 u122 122),Z5608,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 Z327 71),Z4084,Z7195,(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R (R Z4793 u76 76) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,Z5236,Z2058,Z2058⟩,⟨Z2878,Z5790,Z2878,Z2878⟩⟩,⟨⟨(R Z540 u76 76),(R Z4256 u90 90),(R Z7502 u28 28),(R Z540 u76 76)⟩,⟨Z1379,(R (R Z4898 u76 76) u117 117),Z1379,Z1379⟩,⟨(R Z2238 u123 123),(R (R Z5348 u90 90) u117 117),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3388,(R (R Z6758 u4 4) u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),Z4411,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z5006,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2437 127),Z5466,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3675,(R (R Z6834 u4 4) u68 68),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3988 u76 76) u90 90),Z7051,(R u65 Z70 65)⟩,⟨Z974,(R (R Z4735 u76 76) u90 90),Z974,Z974⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5154 u84 84),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2646,(R Z5628 u117 117),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z368 71),(R Z4132 u84 84),Z7233,(R u71 Z368 71)⟩,⟨Z1182,(R Z4816 u76 76),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z5268,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2923,Z5838,Z2923,Z2923⟩⟩,⟨⟨Z609,(R Z4283 u90 90),Z7571,Z609⟩,⟨Z1490,Z4922,Z1490,Z1490⟩,⟨(R u100 Z2273 100),(R Z5379 u90 90),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3503,(R (R Z6779 u4 4) u68 68),Z3503,Z3503⟩⟩,⟨⟨Z771,Z4452,Z771,Z771⟩,⟨(R Z1734 u36 36),(R Z5038 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5490 u117 117),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3725,(R (R Z6858 u4 4) u68 68),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4015 u76 76),Z7088,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1074 u117 117),(R (R Z4754 u76 76) u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1975,(R (R Z5183 u84 84) u117 117),Z1975,Z1975⟩,⟨Z2693,Z5720,Z2693,Z2693⟩⟩,⟨⟨Z440,(R Z4166 u84 84),Z7293,Z440⟩,⟨(R Z1229 u84 84),(R Z4849 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5299 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),(R (R Z6723 u4 4) u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z650,(R Z4304 u90 90),Z7622,Z650⟩,⟨Z1553,(R Z4944 u90 90),Z1553,Z1553⟩,⟨Z2323,(R Z5403 u90 90),Z2323,Z2323⟩,⟨Z3568,(R (R Z6797 u4 4) u68 68),Z3568,Z3568⟩⟩,⟨⟨(R Z809 u76 76),Z4558,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1763,(R (R Z5077 u84 84) u90 90),Z1763,Z1763⟩,⟨(R Z2506 u128 128),Z5518,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3763,(R (R Z6879 u4 4) u68 68),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3825,Z6926,(R u1 Z17 1)⟩,⟨Z875,(R Z4608 u117 117),Z875,Z875⟩,⟨(R u100 Z1861 100),(R Z5105 u84 84),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5566,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z298,Z4056,Z7154,Z298⟩,⟨Z1115,(R Z4778 u76 76),Z1115,Z1115⟩,⟨(R u71 Z2021 71),Z5215,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2818 126),Z5765,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z496,Z4227,Z7403,Z496⟩,⟨Z1361,(R Z4878 u76 76),Z1361,Z1361⟩,⟨Z2196,(R Z5333 u90 90),Z2196,Z2196⟩,⟨Z3335,(R (R Z6746 u4 4) u68 68),Z3335,Z3335⟩⟩,⟨⟨(R Z699 u94 94),Z4383,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u30 Z1620 30),Z4972,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u126 Z2394 126),Z5437,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3635,(R (R Z6818 u4 4) u68 68),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R Z6972 u28 28),(R u65 Z33 65)⟩,⟨Z926,(R Z4680 u117 117),Z926,Z926⟩,⟨(R Z1920 u117 117),(R Z5139 u84 84),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2613,Z5612,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z331 71),Z4100,Z7203,(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R Z4800 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2067 100),Z5240,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z2899 u54 54) u64 64),Z5797,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z545,(R Z4262 u90 90),(R Z7512 u28 28),Z545⟩,⟨(R Z1392 u123 123),(R Z4907 u84 84),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2242,(R Z5365 u90 90),Z2242,Z2242⟩,⟨Z3427,(R (R Z6762 u4 4) u68 68),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z733 71),Z4431,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),Z5013,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2441 127),Z5470,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3696,(R (R Z6838 u4 4) u68 68),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3994 u76 76),Z7064,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z994 u4 4) u28 28),(R Z4740 u76 76),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1957,(R Z5160 u84 84),Z1957,Z1957⟩,⟨Z2655,(R Z5634 u117 117),Z2655,Z2655⟩⟩,⟨⟨Z387,(R Z4146 u84 84),(R Z7254 u28 28),Z387⟩,⟨Z1197,(R Z4820 u76 76),Z1197,Z1197⟩,⟨(R u121 Z2117 121),Z5272,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2929 u128 128),(R Z5847 u117 117),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z625,(R Z4288 u90 90),Z7584,Z625⟩,⟨(R (R Z1498 u94 94) u125 125),Z4928,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u124 Z2280 124),(R Z5385 u90 90),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3515,(R (R Z6784 u4 4) u68 68),Z3515,Z3515⟩⟩,⟨⟨Z779,Z4516,Z779,Z779⟩,⟨Z1743,(R Z5059 u84 84),Z1743,Z1743⟩,⟨Z2481,Z5496,Z2481,Z2481⟩,⟨Z3735,(R (R Z6865 u4 4) u68 68),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z267,(R Z4022 u76 76),Z7092,Z267⟩,⟨(R u30 Z1078 30),(R (R Z4759 u76 76) u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1984 7),(R Z5194 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u100 Z2698 100),Z5733,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z452,(R Z4172 u84 84),Z7303,Z452⟩,⟨(R Z1234 u84 84),(R Z4854 u76 76),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2164,(R Z5313 u90 90),Z2164,Z2164⟩,⟨(R (R u124 (R (R Z3119 u122 122) u123 123) 124) u128 128),(R (R Z6727 u4 4) u68 68),(R (R u124 (R (R Z3119 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3119 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨Z654,Z4328,(R Z7633 u28 28),Z654⟩,⟨Z1580,(R (R Z4948 u90 90) u117 117),Z1580,Z1580⟩,⟨Z2336,(R Z5409 u90 90),Z2336,Z2336⟩,⟨Z3574,(R (R Z6801 u4 4) u68 68),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z817 1),Z4566,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,(R (R Z5081 u84 84) u90 90),Z1791,Z1791⟩,⟨(R u57 Z2516 57),Z5536,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3780,Z6884,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,Z6931,(R u65 Z21 65)⟩,⟨Z884,Z4631,Z884,Z884⟩,⟨(R u100 (R Z1869 u68 68) 100),(R Z5109 u84 84),(R u100 (R Z1869 u68 68) 100),(R u100 (R Z1869 u68 68) 100)⟩,⟨Z2589,Z5572,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z318 71),Z4063,Z7167,(R u71 Z318 71)⟩,⟨(R Z1124 u94 94),(R (R Z4784 u76 76) u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2032,Z5224,Z2032,Z2032⟩,⟨Z2848,Z5771,Z2848,Z2848⟩⟩,⟨⟨Z503,Z4235,Z7428,Z503⟩,⟨(R Z1365 u28 28),(R Z4884 u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2212,(R Z5337 u90 90),Z2212,Z2212⟩,⟨Z3373,(R (R Z6750 u4 4) u68 68),Z3373,Z3373⟩⟩,⟨⟨(R Z704 u94 94),Z4391,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1640,Z4981,Z1640,Z1640⟩,⟨Z2406,Z5455,Z2406,Z2406⟩,⟨Z3645,(R (R Z6824 u4 4) u68 68),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3973 u76 76),(R Z6995 u28 28),(R u1 Z41 1)⟩,⟨Z954,(R Z4695 u117 117),Z954,Z954⟩,⟨Z1924,(R Z5143 u84 84),Z1924,Z1924⟩,⟨Z2632,Z5618,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z336 7),Z4111,Z7211,(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),(R Z4805 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2071,Z5244,Z2071,Z2071⟩,⟨Z2905,Z5804,Z2905,Z2905⟩⟩,⟨⟨Z559,(R Z4272 u90 90),Z7518,Z559⟩,⟨Z1447,(R Z4912 u84 84),Z1447,Z1447⟩,⟨Z2255,(R (R Z5369 u90 90) u117 117),Z2255,Z2255⟩,⟨Z3439,(R (R Z6766 u4 4) u68 68),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z742 71),Z4439,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R Z5017 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2449,Z5476,Z2449,Z2449⟩,⟨Z3712,(R (R (R Z6843 u4 4) u28 28) u68 68),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4006 u76 76),(R Z7072 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R Z4744 u76 76),Z1046,Z1046⟩,⟨Z1965,(R Z5166 u84 84),Z1965,Z1965⟩,⟨(R Z2663 u123 123),(R Z5647 u117 117),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4152 u84 84),Z7267,(R u65 Z421 65)⟩,⟨Z1206,(R Z4827 u76 76),Z1206,Z1206⟩,⟨(R u121 Z2125 121),Z5280,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2946 57),(R (R Z6714 u4 4) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z632,(R Z4292 u90 90),Z7608,Z632⟩,⟨(R u62 (R u30 Z1509 30) 62),Z4932,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2310,(R Z5391 u90 90),Z2310,Z2310⟩,⟨Z3524,(R (R Z6788 u4 4) u68 68),Z3524,Z3524⟩⟩,⟨⟨Z798,Z4531,Z798,Z798⟩,⟨(R u100 Z1751 100),(R Z5064 u84 84),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2487,Z5510,Z2487,Z2487⟩,⟨Z3741,(R (R Z6869 u4 4) u68 68),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z284,(R Z4027 u76 76),Z7105,Z284⟩,⟨(R u30 Z1084 30),(R (R Z4763 u76 76) u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1992 7),(R Z5199 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u124 (R u100 Z2706 100) 124),(R Z5743 u117 117),(R u124 (R u100 Z2706 100) 124),(R u124 (R u100 Z2706 100) 124)⟩⟩,⟨⟨Z456,(R Z4180 u84 84),Z7314,Z456⟩,⟨(R u57 Z1248 57),(R Z4860 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,(R Z5318 u90 90),Z2171,Z2171⟩,⟨(R u127 Z3257 127),(R (R Z6733 u4 4) u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z663,Z4334,Z7662,Z663⟩,⟨(R u127 Z1586 127),Z4956,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2345 u125 125),Z5421,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3579,(R (R Z6805 u4 4) u68 68),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z840 65),(R Z4576 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1797 100),(R (R Z5085 u84 84) u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 Z2524 57),Z5545,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3786,Z6895,Z3786,Z3786⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,Z6909,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z4594,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1847 100),(R Z5095 u84 84),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u121 Z2547 121),Z5552,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z291,(R (R Z4035 u76 76) u117 117),Z7124,Z291⟩,⟨Z1103,(R Z4770 u76 76),Z1103,Z1103⟩,⟨(R u71 Z2007 71),(R (R Z5204 u90 90) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5756,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4200,Z7332,(R (R Z487 u76 76) u90 90)⟩,⟨(R u121 Z1280 121),(R Z4865 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2185 u122 122),(R (R Z5323 u90 90) u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R (R Z6738 u4 4) u28 28) u68 68),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z683,Z4350,(R Z7742 u28 28),Z683⟩,⟨(R u127 Z1592 127),Z4961,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2382 126),(R Z5427 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3609,(R (R Z6811 u4 4) u68 68),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3837,Z6942,(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4654,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1893,(R Z5117 u84 84),Z1893,Z1893⟩,⟨Z2602,Z5598,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z324 71),Z4080,Z7188,(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R (R Z4790 u76 76) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2052 u36 36),Z5229,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u127 Z2868 127),Z5780,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z531,Z4244,Z7497,Z531⟩,⟨Z1372,(R Z4891 u76 76),Z1372,Z1372⟩,⟨Z2228,(R Z5345 u90 90),Z2228,Z2228⟩,⟨Z3384,(R (R Z6755 u4 4) u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z714 7),Z4403,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z4987 u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u127 Z2433 127),Z5461,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3665,(R (R Z6830 u4 4) u68 68),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3980 u76 76) u84 84),Z7039,(R u65 Z67 65)⟩,⟨(R Z968 u84 84),(R Z4712 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5151 u84 84),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2642,Z5625,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4128 u84 84) u90 90),Z7225,(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R Z4810 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2080,Z5262,Z2080,Z2080⟩,⟨Z2914,Z5823,Z2914,Z2914⟩⟩,⟨⟨Z599,(R Z4279 u90 90),Z7559,Z599⟩,⟨Z1484,(R (R Z4917 u84 84) u117 117),Z1484,Z1484⟩,⟨Z2269,(R Z5376 u90 90),Z2269,Z2269⟩,⟨Z3491,(R (R Z6773 u4 4) u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z751 71),Z4447,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1720,Z5026,Z1720,Z1720⟩,⟨Z2472,Z5485,Z2472,Z2472⟩,⟨Z3719,(R (R Z6852 u4 4) u68 68),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4011 u76 76),Z7083,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,(R (R Z4751 u76 76) u84 84),Z1054,Z1054⟩,⟨Z1972,(R Z5175 u84 84),Z1972,Z1972⟩,⟨Z2670,Z5712,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z430 65),(R Z4162 u84 84),Z7283,(R u65 Z430 65)⟩,⟨Z1223,(R Z4833 u76 76),Z1223,Z1223⟩,⟨Z2140,Z5292,Z2140,Z2140⟩,⟨(R u121 Z2963 121),(R (R Z6719 u4 4) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z646,(R (R Z4299 u90 90) u117 117),Z7617,Z646⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z4941 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5398 u90 90),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3547,(R (R Z6794 u4 4) u68 68),Z3547,Z3547⟩⟩,⟨⟨(R Z806 u76 76),Z4543,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1756,(R (R Z5073 u84 84) u90 90),Z1756,Z1756⟩,⟨(R Z2503 u128 128),Z5515,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3760,(R (R Z6876 u4 4) u68 68),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3821,Z6919,(R u1 Z13 1)⟩,⟨Z859,Z4602,Z859,Z859⟩,⟨(R u100 Z1855 100),(R Z5099 u84 84),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2563,Z5561,Z2563,Z2563⟩⟩,⟨⟨Z295,(R Z4049 u84 84),(R Z7135 u28 28),Z295⟩,⟨Z1109,(R Z4775 u76 76),Z1109,Z1109⟩,⟨(R u71 Z2016 71),Z5211,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2813 126),Z5762,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4211,Z7367,(R Z491 u90 90)⟩,⟨Z1341,(R (R Z4872 u76 76) u117 117),Z1341,Z1341⟩,⟨Z2189,(R Z5330 u90 90),Z2189,Z2189⟩,⟨Z3323,(R (R Z6742 u4 4) u68 68),Z3323,Z3323⟩⟩,⟨⟨Z691,Z4371,Z7810,Z691⟩,⟨(R u127 Z1598 127),Z4969,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2390 126),Z5434,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3619,(R (R Z6815 u4 4) u68 68),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,Z6957,(R u65 Z30 65)⟩,⟨Z921,Z4674,Z921,Z921⟩,⟨Z1902,(R Z5121 u84 84),Z1902,Z1902⟩,⟨(R Z2610 u122 122),Z5609,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z328 71),Z4087,Z7198,(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R (R Z4794 u76 76) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2061 100),Z5237,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2884,Z5791,Z2884,Z2884⟩⟩,⟨⟨(R Z541 u76 76),(R Z4258 u90 90),Z7503,(R Z541 u76 76)⟩,⟨(R Z1389 u123 123),(R Z4904 u84 84),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2239 u123 123),(R Z5349 u90 90),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3422,(R (R Z6759 u4 4) u68 68),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),Z4412,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1678 1),Z5007,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2438,Z5467,Z2438,Z2438⟩,⟨Z3677,(R (R Z6835 u4 4) u68 68),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3989 u76 76),Z7055,(R u65 Z71 65)⟩,⟨Z977,(R Z4736 u76 76),Z977,Z977⟩,⟨Z1951,(R Z5157 u84 84),Z1951,Z1951⟩,⟨Z2649,Z5629,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z369 71),(R Z4136 u84 84),Z7236,(R u71 Z369 71)⟩,⟨Z1187,(R Z4817 u76 76),Z1187,Z1187⟩,⟨(R u57 Z2095 57),Z5269,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2925 u128 128),(R Z5839 u117 117),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z615,(R Z4284 u90 90),Z7572,Z615⟩,⟨(R (R Z1495 u94 94) u125 125),Z4923,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u124 Z2274 124),(R Z5382 u90 90),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3505,(R (R Z6780 u4 4) u68 68),Z3505,Z3505⟩⟩,⟨⟨Z774,(R Z4455 u117 117),Z774,Z774⟩,⟨(R u100 Z1739 100),Z5039,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5491,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3726,(R (R Z6859 u4 4) u68 68),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4018 u76 76),Z7089,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1075 u117 117),(R (R Z4755 u76 76) u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1976,(R Z5184 u84 84),Z1976,Z1976⟩,⟨(R u124 Z2694 124),Z5722,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z443,(R Z4167 u84 84),Z7295,Z443⟩,⟨(R Z1230 u84 84),(R Z4850 u76 76),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5300,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),(R (R Z6724 u4 4) u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z651,Z4314,Z7623,Z651⟩,⟨Z1574,(R Z4945 u90 90),Z1574,Z1574⟩,⟨Z2325,(R (R Z5404 u90 90) u117 117),Z2325,Z2325⟩,⟨Z3569,(R (R Z6798 u4 4) u68 68),Z3569,Z3569⟩⟩,⟨⟨(R Z810 u76 76),Z4559,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1765,(R (R Z5078 u84 84) u90 90),Z1765,Z1765⟩,⟨Z2507,Z5532,Z2507,Z2507⟩,⟨Z3775,(R (R Z6880 u4 4) u68 68),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,Z6928,(R u1 Z18 1)⟩,⟨Z877,Z4610,Z877,Z877⟩,⟨(R u100 (R Z1866 u68 68) 100),(R Z5106 u84 84),(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z5567,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4058 u90 90),Z7158,(R u7 Z302 7)⟩,⟨Z1118,(R Z4779 u76 76),Z1118,Z1118⟩,⟨(R u71 Z2022 71),Z5216,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2821 u117 117),Z5768,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z497,Z4230,Z7405,Z497⟩,⟨(R Z1362 u28 28),(R (R Z4879 u76 76) u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2198,(R Z5334 u90 90),Z2198,Z2198⟩,⟨Z3337,(R (R Z6747 u4 4) u68 68),Z3337,Z3337⟩⟩,⟨⟨(R Z701 u94 94),Z4384,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),Z4974,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2396,(R Z5439 u117 117),Z2396,Z2396⟩,⟨Z3641,(R (R (R Z6819 u4 4) u28 28) u68 68),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,Z6976,(R u65 Z34 65)⟩,⟨Z938,Z4682,Z938,Z938⟩,⟨(R Z1921 u117 117),(R Z5140 u84 84),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2619,(R Z5613 u117 117),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z332 71),Z4103,Z7204,(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R Z4802 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2068 100),Z5241,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z5799,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z547,(R Z4263 u90 90),Z7513,Z547⟩,⟨(R Z1393 u123 123),(R Z4908 u84 84),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2243,(R Z5366 u90 90),Z2243,Z2243⟩,⟨Z3433,(R (R Z6763 u4 4) u68 68),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z736 71),Z4432,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),Z5014,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 Z2443 127),Z5473,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3707,(R (R (R Z6840 u4 4) u28 28) u68 68),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3995 u76 76),Z7066,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z4741 u76 76),Z1023,Z1023⟩,⟨Z1960,(R (R Z5161 u84 84) u117 117),Z1960,Z1960⟩,⟨Z2658,Z5635,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z398 1),(R Z4147 u84 84),(R Z7255 u28 28),(R u1 Z398 1)⟩,⟨Z1199,(R Z4821 u76 76),Z1199,Z1199⟩,⟨(R u121 Z2119 121),Z5274,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2930 u128 128),Z5854,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z628,(R Z4289 u90 90),(R Z7596 u28 28),Z628⟩,⟨(R Z1499 u125 125),Z4929,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u124 (R u100 Z2282 100) 124),(R (R Z5386 u90 90) u117 117),(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨Z3517,(R (R Z6785 u4 4) u68 68),Z3517,Z3517⟩⟩,⟨⟨Z787,Z4520,Z787,Z787⟩,⟨Z1746,(R Z5060 u84 84),Z1746,Z1746⟩,⟨Z2482,(R Z5499 u117 117),Z2482,Z2482⟩,⟨Z3737,(R (R Z6866 u4 4) u68 68),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z268,(R Z4023 u76 76),Z7093,Z268⟩,⟨Z1079,(R (R Z4760 u76 76) u84 84),Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R Z5195 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u124 (R u100 Z2700 100) 124),Z5738,(R u124 (R u100 Z2700 100) 124),(R u124 (R u100 Z2700 100) 124)⟩⟩,⟨⟨Z453,(R (R Z4174 u84 84) u117 117),Z7305,Z453⟩,⟨Z1235,(R (R Z4855 u76 76) u117 117),Z1235,Z1235⟩,⟨Z2166,(R Z5314 u90 90),Z2166,Z2166⟩,⟨(R (R u124 (R (R Z3120 u122 122) u123 123) 124) u128 128),(R (R Z6729 u4 4) u68 68),(R (R u124 (R (R Z3120 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3120 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u30 Z655 30),Z4330,Z7637,(R u30 Z655 30)⟩,⟨Z1581,(R Z4949 u90 90),Z1581,Z1581⟩,⟨Z2339,(R (R Z5412 u90 90) u117 117),Z2339,Z2339⟩,⟨Z3575,(R (R Z6802 u4 4) u68 68),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z823 1),Z4568,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1792 100),(R (R Z5082 u84 84) u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u57 Z2518 57),Z5537,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3782,Z6889,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,Z6932,(R u65 Z22 65)⟩,⟨Z887,(R Z4635 u117 117),Z887,Z887⟩,⟨(R u100 (R Z1870 u68 68) 100),(R Z5110 u84 84),(R u100 (R Z1870 u68 68) 100),(R u100 (R Z1870 u68 68) 100)⟩,⟨Z2590,(R Z5573 u117 117),Z2590,Z2590⟩⟩,⟨⟨(R u71 Z319 71),Z4067,Z7168,(R u71 Z319 71)⟩,⟨(R Z1126 u94 94),(R (R Z4785 u76 76) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2038,Z5225,Z2038,Z2038⟩,⟨(R Z2851 u63 63),Z5774,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z514,Z4236,Z7442,Z514⟩,⟨(R Z1366 u28 28),(R (R Z4885 u76 76) u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2213,(R Z5341 u90 90),Z2213,Z2213⟩,⟨Z3375,(R (R Z6751 u4 4) u68 68),Z3375,Z3375⟩⟩,⟨⟨Z705,Z4394,Z705,Z705⟩,⟨Z1649,Z4982,Z1649,Z1649⟩,⟨Z2408,Z5456,Z2408,Z2408⟩,⟨Z3647,(R (R Z6825 u4 4) u68 68),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3974 u76 76),(R Z6996 u28 28),(R u1 Z42 1)⟩,⟨Z958,Z4698,Z958,Z958⟩,⟨Z1925,(R Z5145 u84 84),Z1925,Z1925⟩,⟨Z2634,Z5619,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z337 7),(R Z4123 u84 84),Z7213,(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),(R Z4806 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2073 100),Z5258,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2907,(R Z5807 u117 117),Z2907,Z2907⟩⟩,⟨⟨(R (R Z567 u4 4) u28 28),(R Z4274 u90 90),Z7520,(R (R Z567 u4 4) u28 28)⟩,⟨(R u30 Z1449 30),(R Z4913 u84 84),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R (R Z2263 u36 36) u60 60),(R Z5370 u90 90),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨Z3443,(R (R Z6767 u4 4) u68 68),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z745 71),Z4440,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z5018,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,(R Z5477 u117 117),Z2454,Z2454⟩,⟨Z3713,(R (R (R Z6844 u4 4) u28 28) u68 68),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4007 u76 76),Z7075,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1047,(R Z4745 u76 76),Z1047,Z1047⟩,⟨Z1966,(R Z5169 u84 84),Z1966,Z1966⟩,⟨(R Z2664 u123 123),Z5708,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4154 u84 84),Z7268,(R u65 Z422 65)⟩,⟨Z1210,(R Z4829 u76 76),Z1210,Z1210⟩,⟨(R u121 Z2126 121),Z5282,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),(R (R Z6715 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z635,(R Z4294 u90 90),Z7610,Z635⟩,⟨(R u62 (R u30 Z1510 30) 62),Z4934,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2313,(R Z5392 u90 90),Z2313,Z2313⟩,⟨Z3525,(R (R Z6789 u4 4) u68 68),Z3525,Z3525⟩⟩,⟨⟨Z799,Z4532,Z799,Z799⟩,⟨(R u100 Z1752 100),(R Z5065 u84 84),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2489,Z5511,Z2489,Z2489⟩,⟨Z3753,(R (R Z6870 u4 4) u68 68),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z287,(R Z4028 u76 76),Z7106,Z287⟩,⟨(R u30 Z1087 30),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1993 7),(R Z5200 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u124 (R u100 Z2709 100) 124),Z5744,(R u124 (R u100 Z2709 100) 124),(R u124 (R u100 Z2709 100) 124)⟩⟩,⟨⟨Z459,(R Z4190 u90 90),Z7325,Z459⟩,⟨(R u121 Z1274 121),(R Z4861 u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2173,(R Z5319 u90 90),Z2173,Z2173⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R Z6734 u4 4) u68 68),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u30 Z664 30),Z4339,Z7672,(R u30 Z664 30)⟩,⟨(R u127 Z1588 127),Z4957,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2346 u125 125),Z5422,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3591,(R (R Z6806 u4 4) u68 68),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z843 65),Z4577,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1799 100),(R Z5088 u84 84),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 Z2525 57),Z5546,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3787,Z6896,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3806,Z6911,(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z4595,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1849 100),(R Z5096 u84 84),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2548 121),Z5553,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z292,(R Z4037 u76 76),(R Z7129 u28 28),Z292⟩,⟨Z1105,(R Z4771 u76 76),Z1105,Z1105⟩,⟨(R u71 Z2010 71),(R Z5205 u90 90),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5757 u117 117),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z488 u76 76),Z4202,Z7337,(R Z488 u76 76)⟩,⟨(R Z1282 u90 90),(R Z4868 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2186 u122 122),(R Z5324 u90 90),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3317,(R (R Z6739 u4 4) u68 68),Z3317,Z3317⟩⟩,⟨⟨Z685,Z4352,(R Z7743 u28 28),Z685⟩,⟨(R u127 Z1594 127),Z4963,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2384 126),Z5428,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3610,(R (R Z6812 u4 4) u68 68),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3839,Z6944,(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4655,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1894,(R Z5118 u84 84),Z1894,Z1894⟩,⟨Z2605,Z5599,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z325 71),Z4082,Z7191,(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R (R Z4791 u76 76) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u36 36),Z5230,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 Z2869 127),(R Z5783 u117 117),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z535,(R Z4254 u90 90),Z7499,Z535⟩,⟨Z1373,(R (R Z4894 u76 76) u117 117),Z1373,Z1373⟩,⟨Z2233,(R Z5346 u90 90),Z2233,Z2233⟩,⟨Z3385,(R (R Z6756 u4 4) u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),Z4404,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z4988,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2434,Z5464,Z2434,Z2434⟩,⟨Z3668,(R (R Z6832 u4 4) u68 68),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3982 u76 76),Z7040,(R u65 Z68 65)⟩,⟨Z969,(R (R Z4733 u76 76) u84 84),Z969,Z969⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5152 u84 84),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2643,Z5626,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z363 71),(R Z4130 u84 84),Z7227,(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),(R Z4813 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z5263,Z2083,Z2083⟩,⟨Z2916,Z5825,Z2916,Z2916⟩⟩,⟨⟨Z603,(R Z4280 u90 90),Z7567,Z603⟩,⟨Z1485,(R Z4918 u84 84),Z1485,Z1485⟩,⟨(R u100 Z2270 100),(R Z5377 u90 90),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3500,(R (R Z6774 u4 4) u68 68),Z3500,Z3500⟩⟩,⟨⟨Z758,Z4450,Z758,Z758⟩,⟨Z1729,Z5036,Z1729,Z1729⟩,⟨(R (R Z2475 u46 46) u64 64),Z5488,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3722,(R (R Z6854 u4 4) u68 68),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4012 u76 76),Z7084,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1072 u117 117),(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1973,(R Z5178 u84 84),Z1973,Z1973⟩,⟨Z2673,Z5714,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z431 65),(R Z4163 u84 84),Z7285,(R u65 Z431 65)⟩,⟨Z1224,(R (R Z4834 u76 76) u117 117),Z1224,Z1224⟩,⟨Z2145,Z5293,Z2145,Z2145⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z6720 u4 4) u68 68),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z647,(R (R Z4300 u90 90) u117 117),Z7618,Z647⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z4942 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2321 u61 61),(R (R Z5399 u90 90) u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3563,(R (R Z6795 u4 4) u68 68),Z3563,Z3563⟩⟩,⟨⟨(R Z807 u76 76),Z4554,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1757,(R (R Z5074 u84 84) u90 90),Z1757,Z1757⟩,⟨(R Z2504 u128 128),Z5516,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3761,(R (R Z6877 u4 4) u68 68),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,Z6920,(R u1 Z14 1)⟩,⟨Z864,Z4603,Z864,Z864⟩,⟨(R u100 Z1856 100),(R Z5102 u84 84),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2564,(R Z5562 u117 117),Z2564,Z2564⟩⟩,⟨⟨Z296,(R Z4051 u84 84),Z7146,Z296⟩,⟨Z1112,(R Z4776 u76 76),Z1112,Z1112⟩,⟨(R u71 Z2018 71),Z5212,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2815 126),Z5763,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4215,Z7398,(R (R Z492 u76 76) u90 90)⟩,⟨Z1352,(R Z4873 u76 76),Z1352,Z1352⟩,⟨Z2191,(R Z5331 u90 90),Z2191,Z2191⟩,⟨Z3325,(R (R Z6743 u4 4) u68 68),Z3325,Z3325⟩⟩,⟨⟨Z693,Z4372,Z7822,Z693⟩,⟨Z1600,Z4970,Z1600,Z1600⟩,⟨(R u126 Z2391 126),Z5435,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3620,(R (R Z6816 u4 4) u68 68),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,Z6959,(R u65 Z31 65)⟩,⟨Z922,Z4675,Z922,Z922⟩,⟨Z1908,(R Z5124 u84 84),Z1908,Z1908⟩,⟨(R Z2611 u122 122),Z5610,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z329 71),Z4091,Z7200,(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2062 100),Z5238,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2888,Z5793,Z2888,Z2888⟩⟩,⟨⟨(R Z543 u76 76),(R Z4259 u90 90),Z7504,(R Z543 u76 76)⟩,⟨(R Z1390 u123 123),(R (R Z4905 u84 84) u90 90),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2240 u123 123),(R Z5363 u90 90),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3424,(R (R Z6760 u4 4) u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),Z4427,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z5009,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2439 127),Z5468,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3689,(R (R Z6836 u4 4) u68 68),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z3990 u76 76),Z7056,(R Z87 u68 68)⟩,⟨Z983,(R Z4737 u76 76),Z983,Z983⟩,⟨Z1955,(R Z5158 u84 84),Z1955,Z1955⟩,⟨Z2651,Z5632,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z370 71),(R Z4138 u84 84),Z7246,(R u71 Z370 71)⟩,⟨Z1193,(R Z4818 u76 76),Z1193,Z1193⟩,⟨(R u121 Z2112 121),Z5270,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2926 u128 128),Z5840,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z620,(R Z4286 u90 90),Z7577,Z620⟩,⟨(R (R Z1496 u94 94) u125 125),Z4924,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u124 (R u100 Z2276 100) 124),(R Z5383 u90 90),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨Z3509,(R (R Z6782 u4 4) u68 68),Z3509,Z3509⟩⟩,⟨⟨Z776,Z4458,Z776,Z776⟩,⟨(R u100 Z1740 100),(R (R Z5057 u84 84) u90 90),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2479 u64 64),Z5494,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3729,(R (R Z6861 u4 4) u68 68),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4019 u76 76),Z7090,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R (R Z4757 u76 76) u84 84),Z1076,Z1076⟩,⟨Z1977,(R (R Z5187 u84 84) u117 117),Z1977,Z1977⟩,⟨(R u100 Z2695 100),Z5726,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z444,(R Z4168 u84 84),Z7300,Z444⟩,⟨(R Z1231 u84 84),(R Z4852 u76 76),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5304,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u124 Z3117 124),(R (R Z6725 u4 4) u68 68),(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨Z652,Z4316,Z7625,Z652⟩,⟨(R Z1577 u63 63),(R Z4946 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2332,(R Z5405 u90 90),Z2332,Z2332⟩,⟨Z3570,(R (R Z6799 u4 4) u68 68),Z3570,Z3570⟩⟩,⟨⟨Z811,Z4562,Z811,Z811⟩,⟨(R Z1787 u36 36),(R (R Z5079 u84 84) u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2509 57),Z5533,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3776,(R (R Z6881 u4 4) u68 68),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,Z6929,(R u65 Z19 65)⟩,⟨Z879,Z4623,Z879,Z879⟩,⟨(R u100 (R Z1867 u68 68) 100),(R Z5107 u84 84),(R u100 (R Z1867 u68 68) 100),(R u100 (R Z1867 u68 68) 100)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5568 u117 117),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4059 u90 90),Z7161,(R u7 Z309 7)⟩,⟨Z1121,(R (R Z4780 u76 76) u117 117),Z1121,Z1121⟩,⟨(R u71 Z2023 71),Z5219,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2825,Z5769,Z2825,Z2825⟩⟩,⟨⟨Z499,Z4231,Z7406,Z499⟩,⟨(R Z1363 u28 28),(R Z4880 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2207,(R Z5335 u90 90),Z2207,Z2207⟩,⟨Z3339,(R (R Z6748 u4 4) u68 68),Z3339,Z3339⟩⟩,⟨⟨(R Z702 u94 94),Z4386,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1637,(R Z4975 u117 117),Z1637,Z1637⟩,⟨Z2401,Z5440,Z2401,Z2401⟩,⟨Z3642,(R (R Z6822 u4 4) u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z3915,(R Z6982 u28 28),Z35⟩,⟨Z940,Z4683,Z940,Z940⟩,⟨(R Z1922 u117 117),(R Z5141 u84 84),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2620,Z5614,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z333 71),Z4104,(R Z7205 u28 28),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z4803 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2069 100),Z5242,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R Z2902 u54 54) u64 64),Z5802,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z550,(R Z4264 u90 90),Z7515,Z550⟩,⟨(R u124 Z1427 124),(R Z4910 u84 84),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2246,(R Z5367 u90 90),Z2246,Z2246⟩,⟨Z3434,(R (R Z6764 u4 4) u68 68),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z739 71),Z4434,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),Z5015,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2444 127),Z5474,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3708,(R (R (R Z6841 u4 4) u28 28) u68 68),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3996 u76 76),Z7069,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,(R Z4742 u76 76),Z1032,Z1032⟩,⟨Z1962,(R Z5162 u84 84),Z1962,Z1962⟩,⟨(R Z2660 u123 123),(R Z5639 u117 117),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4148 u84 84),Z7261,(R u65 Z415 65)⟩,⟨Z1200,(R (R Z4822 u76 76) u117 117),Z1200,Z1200⟩,⟨(R u121 Z2121 121),Z5277,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2941 57),(R Z5857 u117 117),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z629,(R Z4290 u90 90),Z7601,Z629⟩,⟨(R u62 (R u30 Z1504 30) 62),Z4930,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u124 (R u100 Z2285 100) 124),(R Z5387 u90 90),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨Z3519,(R (R Z6786 u4 4) u68 68),Z3519,Z3519⟩⟩,⟨⟨Z788,Z4523,Z788,Z788⟩,⟨(R u100 Z1749 100),(R Z5062 u84 84),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2484,Z5500,Z2484,Z2484⟩,⟨Z3738,(R (R Z6867 u4 4) u68 68),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z269,(R Z4024 u76 76),(R Z7097 u28 28),Z269⟩,⟨(R u30 Z1081 30),(R (R Z4761 u76 76) u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1987 7),(R Z5197 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u124 Z2703 124),(R Z5739 u117 117),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z454,(R (R Z4176 u84 84) u117 117),Z7308,Z454⟩,⟨(R u57 Z1239 57),(R Z4856 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2167,(R Z5316 u90 90),Z2167,Z2167⟩,⟨(R u126 Z3207 126),(R (R Z6731 u4 4) u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z657,Z4331,Z7638,Z657⟩,⟨Z1582,Z4952,Z1582,Z1582⟩,⟨(R Z2342 u125 125),Z5418,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3577,(R (R Z6803 u4 4) u68 68),Z3577,Z3577⟩⟩,⟨⟨(R u1 Z827 1),Z4570,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1793 100),(R (R Z5083 u84 84) u90 90),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u57 Z2521 57),Z5543,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3783,Z6893,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3831,Z6934,(R u65 Z23 65)⟩,⟨Z897,Z4639,Z897,Z897⟩,⟨Z1871,(R (R Z5111 u84 84) u117 117),Z1871,Z1871⟩,⟨Z2596,Z5574,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z320 71),Z4068,Z7172,(R u71 Z320 71)⟩,⟨(R Z1127 u94 94),(R (R Z4786 u76 76) u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2044,Z5226,Z2044,Z2044⟩,⟨(R u127 Z2856 127),(R Z5775 u117 117),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z515,(R Z4239 u117 117),Z7489,Z515⟩,⟨Z1368,(R Z4886 u76 76),Z1368,Z1368⟩,⟨Z2219,(R Z5342 u90 90),Z2219,Z2219⟩,⟨Z3378,(R (R Z6752 u4 4) u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z707 7),Z4395,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z4983,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2427 u63 63),Z5457,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3649,(R (R Z6826 u4 4) u68 68),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3975 u76 76),Z7023,(R u1 Z43 1)⟩,⟨(R Z964 u84 84),Z4699,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1928,(R Z5148 u84 84),Z1928,Z1928⟩,⟨Z2635,Z5620,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z338 7),(R Z4124 u84 84),Z7215,(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R Z4807 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2074 100),Z5259,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2908,Z5808,Z2908,Z2908⟩⟩,⟨⟨(R Z569 u28 28),(R Z4275 u90 90),Z7535,(R Z569 u28 28)⟩,⟨Z1458,(R Z4914 u84 84),Z1458,Z1458⟩,⟨(R (R Z2266 u36 36) u60 60),(R Z5373 u90 90),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z3445,(R (R Z6768 u4 4) u68 68),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z746 71),Z4442,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z5021,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2459,Z5478,Z2459,Z2459⟩,⟨Z3715,(R (R (R Z6845 u4 4) u28 28) u68 68),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z194,(R Z4008 u76 76),Z7078,Z194⟩,⟨Z1049,(R Z4746 u76 76),Z1049,Z1049⟩,⟨Z1968,(R Z5172 u84 84),Z1968,Z1968⟩,⟨(R Z2665 u123 123),Z5709,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4156 u84 84),Z7274,(R u65 Z424 65)⟩,⟨Z1212,(R Z4830 u76 76),Z1212,Z1212⟩,⟨(R u121 Z2128 121),Z5285,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6716 u4 4) u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z637,(R Z4295 u90 90),Z7612,Z637⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z4937 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5393 u90 90) u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3534,(R (R Z6790 u4 4) u68 68),Z3534,Z3534⟩⟩,⟨⟨Z800,Z4535,Z800,Z800⟩,⟨(R u100 Z1753 100),(R Z5066 u84 84),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2495,Z5512,Z2495,Z2495⟩,⟨Z3756,(R (R Z6871 u4 4) u68 68),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z288,(R Z4030 u76 76),Z7107,Z288⟩,⟨Z1088,(R (R Z4765 u76 76) u84 84),Z1088,Z1088⟩,⟨(R u7 Z1995 7),(R Z5201 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2735,Z5753,Z2735,Z2735⟩⟩,⟨⟨Z460,(R Z4191 u90 90),Z7326,Z460⟩,⟨(R u121 Z1276 121),(R Z4862 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,(R Z5320 u90 90),Z2177,Z2177⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R Z6735 u4 4) u68 68),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z679,Z4342,Z7673,Z679⟩,⟨(R u127 Z1589 127),Z4958,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2347 u125 125),Z5423,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3596,(R (R Z6807 u4 4) u68 68),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z845 65),Z4579,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,(R Z5091 u84 84),Z1817,Z1817⟩,⟨(R u121 Z2535 121),(R Z5547 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3789,Z6897,Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3808,Z6912,(R u1 Z11 1)⟩,⟨(R u65 Z854 65),Z4598,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1850 100),(R Z5097 u84 84),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2556 u117 117),Z5554,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z293,(R Z4038 u76 76),(R Z7130 u28 28),Z293⟩,⟨Z1106,(R Z4773 u76 76),Z1106,Z1106⟩,⟨(R u71 Z2012 71),Z5208,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2809 126),Z5758,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4203,Z7338,(R (R Z489 u76 76) u90 90)⟩,⟨(R u30 Z1305 30),(R Z4870 u76 76),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2187 u122 122),(R Z5327 u90 90),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3319,(R (R Z6740 u4 4) u68 68),Z3319,Z3319⟩⟩,⟨⟨Z687,Z4358,(R Z7754 u28 28),Z687⟩,⟨(R u127 Z1595 127),Z4966,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2386 126),Z5432,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3613,(R (R Z6813 u4 4) u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3840,Z6947,(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4656,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1895,(R Z5119 u84 84),Z1895,Z1895⟩,⟨(R Z2607 u122 122),Z5600,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 Z326 71),Z4083,(R Z7192 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R (R Z4792 u76 76) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2057 100),Z5232,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R Z2874 u117 117),Z5789,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z538,(R Z4255 u90 90),Z7501,Z538⟩,⟨Z1375,(R Z4895 u76 76),Z1375,Z1375⟩,⟨(R Z2236 u123 123),(R Z5347 u90 90),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3386,(R (R Z6757 u4 4) u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z719 7),(R Z4407 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z5002,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2435 127),Z5465,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3671,(R (R Z6833 u4 4) u68 68),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3986 u76 76) u90 90),Z7049,(R u65 Z69 65)⟩,⟨Z971,(R Z4734 u76 76),Z971,Z971⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5153 u84 84) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2645,Z5627,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z364 71),(R Z4131 u84 84),Z7232,(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),(R Z4815 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z5265,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2917,(R Z5832 u117 117),Z2917,Z2917⟩⟩,⟨⟨Z606,(R Z4282 u90 90),(R Z7568 u28 28),Z606⟩,⟨Z1487,(R Z4921 u90 90),Z1487,Z1487⟩,⟨(R u124 Z2271 124),(R (R Z5378 u90 90) u117 117),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3501,(R (R Z6775 u4 4) u68 68),Z3501,Z3501⟩⟩,⟨⟨Z770,Z4451,Z770,Z770⟩,⟨Z1732,Z5037,Z1732,Z1732⟩,⟨(R Z2476 u46 46),Z5489,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3724,(R (R Z6857 u4 4) u68 68),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4014 u76 76),Z7086,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1073 u117 117),(R (R Z4753 u76 76) u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1974,(R Z5180 u84 84),Z1974,Z1974⟩,⟨Z2679,Z5719,Z2679,Z2679⟩⟩,⟨⟨Z436,(R Z4164 u84 84),Z7289,Z436⟩,⟨Z1228,(R Z4835 u76 76),Z1228,Z1228⟩,⟨Z2151,(R Z5294 u117 117),Z2151,Z2151⟩,⟨(R u57 Z3032 57),(R (R (R Z6721 u4 4) u28 28) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z649,(R Z4303 u90 90),Z7619,Z649⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z4943 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2322,(R Z5400 u90 90),Z2322,Z2322⟩,⟨Z3564,(R (R (R Z6796 u4 4) u28 28) u68 68),Z3564,Z3564⟩⟩,⟨⟨Z808,Z4555,Z808,Z808⟩,⟨Z1758,(R (R Z5075 u84 84) u90 90),Z1758,Z1758⟩,⟨(R Z2505 u128 128),(R Z5517 u117 117),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3762,(R (R Z6878 u4 4) u68 68),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,Z6925,(R u1 Z16 1)⟩,⟨Z873,Z4604,Z873,Z873⟩,⟨(R u100 Z1858 100),(R Z5104 u84 84),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2576,Z5563,Z2576,Z2576⟩⟩,⟨⟨Z297,Z4055,Z7147,Z297⟩,⟨Z1114,(R Z4777 u76 76),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z5213,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2816 126),(R Z5764 u117 117),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z493,Z4223,Z7402,Z493⟩,⟨Z1358,(R Z4877 u76 76),Z1358,Z1358⟩,⟨Z2194,(R Z5332 u90 90),Z2194,Z2194⟩,⟨Z3326,(R (R Z6744 u4 4) u68 68),Z3326,Z3326⟩⟩,⟨⟨Z696,Z4382,Z696,Z696⟩,⟨Z1606,Z4971,Z1606,Z1606⟩,⟨(R u126 Z2393 126),Z5436,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3632,(R (R Z6817 u4 4) u68 68),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,Z6964,(R u65 Z32 65)⟩,⟨Z924,Z4676,Z924,Z924⟩,⟨Z1919,(R Z5138 u84 84),Z1919,Z1919⟩,⟨(R Z2612 u122 122),Z5611,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 Z330 71),Z4095,Z7202,(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R (R Z4796 u76 76) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2064,Z5239,Z2064,Z2064⟩,⟨Z2897,Z5796,Z2897,Z2897⟩⟩,⟨⟨(R Z544 u76 76),(R Z4260 u90 90),Z7506,(R Z544 u76 76)⟩,⟨(R Z1391 u123 123),(R Z4906 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2241 u123 123),(R Z5364 u90 90),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3425,(R (R Z6761 u4 4) u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),Z4430,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z5012,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2440,(R Z5469 u117 117),Z2440,Z2440⟩,⟨Z3691,(R (R Z6837 u4 4) u68 68),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z88,(R Z3991 u76 76),Z7061,Z88⟩,⟨(R Z992 u28 28),(R Z4738 u76 76),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1956,(R Z5159 u84 84),Z1956,Z1956⟩,⟨Z2652,Z5633,Z2652,Z2652⟩⟩,⟨⟨(R Z386 u68 68),(R Z4140 u84 84),(R Z7251 u28 28),(R Z386 u68 68)⟩,⟨Z1195,(R Z4819 u76 76),Z1195,Z1195⟩,⟨(R u121 Z2115 121),Z5271,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2928 u128 128),(R Z5843 u117 117),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z621,(R Z4287 u90 90),Z7581,Z621⟩,⟨(R (R Z1497 u94 94) u125 125),Z4927,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u100 Z2279 100),(R Z5384 u90 90),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3512,(R (R (R Z6783 u4 4) u28 28) u68 68),Z3512,Z3512⟩⟩,⟨⟨Z777,Z4459,Z777,Z777⟩,⟨(R u100 Z1741 100),(R Z5058 u84 84),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5495 u117 117),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3733,(R (R Z6864 u4 4) u68 68),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z247,(R Z4020 u76 76),Z7091,Z247⟩,⟨Z1077,(R (R Z4758 u76 76) u84 84),Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R Z5193 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u124 Z2697 124),Z5732,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z450,(R Z4170 u84 84),Z7301,Z450⟩,⟨(R Z1233 u84 84),(R Z4853 u76 76),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5307 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u124 (R (R Z3118 u122 122) u123 123) 124) u128 128),(R (R Z6726 u4 4) u68 68),(R (R u124 (R (R Z3118 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3118 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨Z653,Z4318,Z7627,Z653⟩,⟨(R Z1579 u63 63),(R Z4947 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2334,(R (R Z5408 u90 90) u117 117),Z2334,Z2334⟩,⟨Z3572,(R (R Z6800 u4 4) u68 68),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z814 1),Z4564,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1788 u36 36),(R (R Z5080 u84 84) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2512 57),Z5535,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3778,(R (R Z6883 u4 4) u68 68),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,Z6930,(R u65 Z20 65)⟩,⟨Z882,Z4627,Z882,Z882⟩,⟨(R u100 (R Z1868 u68 68) 100),(R Z5108 u84 84),(R u100 (R Z1868 u68 68) 100),(R u100 (R Z1868 u68 68) 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5569,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4060 u90 90),Z7165,(R u7 Z317 7)⟩,⟨(R Z1123 u94 94),(R Z4781 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,Z5222,Z2030,Z2030⟩,⟨Z2826,(R Z5770 u117 117),Z2826,Z2826⟩⟩,⟨⟨Z500,Z4232,Z7421,Z500⟩,⟨(R Z1364 u28 28),(R Z4883 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2210,(R (R Z5336 u90 90) u117 117),Z2210,Z2210⟩,⟨Z3372,(R (R Z6749 u4 4) u68 68),Z3372,Z3372⟩⟩,⟨⟨(R Z703 u94 94),Z4388,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1638,Z4976,Z1638,Z1638⟩,⟨Z2402,Z5454,Z2402,Z2402⟩,⟨Z3644,(R (R Z6823 u4 4) u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3955,(R Z6993 u28 28),(R u1 Z40 1)⟩,⟨Z943,Z4684,Z943,Z943⟩,⟨(R Z1923 u117 117),(R Z5142 u84 84),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2623,Z5617,Z2623,Z2623⟩⟩,⟨⟨Z334,(R Z4107 u117 117),Z7210,Z334⟩,⟨(R u71 Z1161 71),(R Z4804 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2070,(R Z5243 u117 117),Z2070,Z2070⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z5803 u117 117),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z553,(R Z4271 u90 90),Z7516,Z553⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z4911 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2249,(R Z5368 u90 90),Z2249,Z2249⟩,⟨Z3437,(R (R Z6765 u4 4) u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z740 71),Z4438,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),Z5016,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2446 127),Z5475,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3710,(R (R (R Z6842 u4 4) u28 28) u68 68),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3998 u76 76),Z7070,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R Z4743 u76 76),Z1044,Z1044⟩,⟨Z1963,(R Z5165 u84 84),Z1963,Z1963⟩,⟨(R Z2661 u123 123),Z5640,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4150 u84 84),Z7262,(R u65 Z418 65)⟩,⟨Z1203,(R Z4823 u76 76),Z1203,Z1203⟩,⟨(R u121 Z2123 121),Z5279,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2945 57),(R (R Z6713 u4 4) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z631,(R Z4291 u90 90),Z7607,Z631⟩,⟨(R u62 (R u30 Z1507 30) 62),Z4931,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2295,(R Z5390 u90 90),Z2295,Z2295⟩,⟨Z3522,(R (R Z6787 u4 4) u68 68),Z3522,Z3522⟩⟩,⟨⟨Z794,Z4530,Z794,Z794⟩,⟨(R u100 Z1750 100),(R Z5063 u84 84),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2485,(R Z5503 u117 117),Z2485,Z2485⟩,⟨Z3739,(R (R Z6868 u4 4) u68 68),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z270,(R Z4026 u76 76),Z7103,Z270⟩,⟨Z1082,(R (R Z4762 u76 76) u84 84),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z5198 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u100 Z2704 100),Z5740,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z455,(R Z4178 u84 84),Z7309,Z455⟩,⟨(R u57 Z1242 57),(R Z4859 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2169,(R Z5317 u90 90),Z2169,Z2169⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z6732 u4 4) u68 68),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u30 Z658 30),Z4332,Z7654,(R u30 Z658 30)⟩,⟨(R u127 Z1583 127),Z4955,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2344 u125 125),Z5420,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3578,(R (R Z6804 u4 4) u68 68),Z3578,Z3578⟩⟩,⟨⟨(R u1 Z828 1),Z4571,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1796 100),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 Z2522 57),Z5544,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3784,Z6894,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3833,Z6939,(R u65 Z24 65)⟩,⟨Z909,Z4650,Z909,Z909⟩,⟨Z1876,(R Z5112 u84 84),Z1876,Z1876⟩,⟨Z2598,(R Z5577 u117 117),Z2598,Z2598⟩⟩,⟨⟨(R u71 Z321 71),Z4070,Z7179,(R u71 Z321 71)⟩,⟨(R Z1128 u94 94),(R (R Z4788 u76 76) u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2045,Z5227,Z2045,Z2045⟩,⟨(R u127 Z2859 127),Z5776,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z518,Z4242,Z7490,Z518⟩,⟨Z1369,(R Z4889 u76 76),Z1369,Z1369⟩,⟨Z2222,(R Z5343 u90 90),Z2222,Z2222⟩,⟨Z3380,(R (R Z6753 u4 4) u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z710 7),Z4399,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z4985,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2428,Z5458,Z2428,Z2428⟩,⟨Z3661,(R (R Z6827 u4 4) u68 68),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3976 u76 76),Z7037,(R u1 Z45 1)⟩,⟨(R Z966 u84 84),Z4700,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,(R Z5149 u84 84),Z1931,Z1931⟩,⟨Z2637,(R Z5621 u117 117),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4126 u84 84) u90 90),(R Z7217 u28 28),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R Z4808 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2075 100),Z5260,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2910,(R Z5811 u117 117),Z2910,Z2910⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R Z4276 u90 90),Z7541,(R (R Z570 u4 4) u28 28)⟩,⟨Z1461,(R Z4915 u84 84),Z1461,Z1461⟩,⟨(R (R Z2267 u36 36) u60 60),(R Z5374 u90 90),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨Z3446,(R (R (R Z6769 u4 4) u28 28) u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z748 71),Z4443,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,Z5023,Z1706,Z1706⟩,⟨Z2461,Z5481,Z2461,Z2461⟩,⟨Z3716,(R (R (R Z6847 u4 4) u28 28) u68 68),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4009 u76 76),Z7080,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1050,(R (R Z4747 u76 76) u117 117),Z1050,Z1050⟩,⟨Z1969,(R Z5173 u84 84),Z1969,Z1969⟩,⟨Z2666,Z5710,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z427 65),(R Z4158 u84 84),Z7279,(R u65 Z427 65)⟩,⟨Z1217,(R Z4831 u76 76),Z1217,Z1217⟩,⟨Z2131,Z5286,Z2131,Z2131⟩,⟨(R u121 Z2961 121),(R (R Z6717 u4 4) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z641,(R Z4296 u90 90),Z7613,Z641⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z4938 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5394 u90 90),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3545,(R (R Z6791 u4 4) u68 68),Z3545,Z3545⟩⟩,⟨⟨Z804,Z4536,Z804,Z804⟩,⟨(R u100 Z1754 100),(R Z5067 u84 84),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2498,Z5513,Z2498,Z2498⟩,⟨Z3758,(R (R Z6874 u4 4) u68 68),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z289,(R Z4032 u76 76),Z7113,Z289⟩,⟨(R u30 Z1093 30),(R (R Z4768 u76 76) u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u7 Z1996 7),(R Z5202 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5754,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z473,(R Z4192 u90 90),Z7328,Z473⟩,⟨(R u121 Z1277 121),(R Z4863 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2180,(R Z5321 u90 90),Z2180,Z2180⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R Z6736 u4 4) u68 68),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z680,Z4343,Z7675,Z680⟩,⟨Z1590,Z4959,Z1590,Z1590⟩,⟨(R u126 Z2377 126),Z5424,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3606,(R (R (R Z6808 u4 4) u28 28) u68 68),Z3606,Z3606⟩⟩,⟨⟨(R u65 Z847 65),Z4580,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1845 100),(R Z5092 u84 84),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2541 121),Z5548,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3801,Z6899,Z3801,Z3801⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34185 ok34185)
