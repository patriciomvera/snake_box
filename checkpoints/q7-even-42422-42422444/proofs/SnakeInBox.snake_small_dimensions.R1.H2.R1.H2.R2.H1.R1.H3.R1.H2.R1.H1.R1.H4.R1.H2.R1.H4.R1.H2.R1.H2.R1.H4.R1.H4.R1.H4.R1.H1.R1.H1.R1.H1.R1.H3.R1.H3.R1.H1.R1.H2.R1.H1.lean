import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s33544 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 13556711498) (lf 57349)) (node (lf 12953329821) (lf 918828887084204072) (lf 12953329821) (lf 12953329821)) (node (lf 8412670172896167501956) (lf 9371900852629469298742) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 195719848296484) (lf 134702523662358) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 106507) (lf 1035922479140667399) (lf 106507) (lf 106507)) (node (lf 11745452195) (lf 954857684640104492) (lf 11745452195) (lf 11745452195)) (node (lf 121509793800333) (lf 1080983764853276730) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175186096) (lf 134703328395332) (lf 16175186096) (lf 16175186096))) (node (node (lf 1812127763) (lf 123151745237003) (lf 1812127763) (lf 1812127763)) (node (lf 3557187605) (lf 9371954890327439704108) (lf 3557187605) (lf 3557187605)) (node (lf 1761367) (lf 8412697192288196706376) (lf 1761367) (lf 1761367)) (node (lf 140204310388927) (lf 108861046964236) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120407060603027) (lf 819740897981153308) (lf 120407060603027) (lf 120407060603027)) (node (lf 1144019871287591070) (lf 1008922871206674484) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825498701855) (lf 8855464099248444571744) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522857) (lf 122056528871456) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 119852807651368) (lf 12013838499) (lf 12013838499)) (node (lf 8486430125394151096454) (lf 900825483422728250) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941351) (lf 1103475377931894816) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 112710479126669) (lf 116557561364532) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 9150404810258172526636) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 1144046255204073530) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 16443490398) (lf 2023603) (lf 2023603))) (node (node (lf 10182836931262867980292) (lf 1117004867103031372) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 100617327796375) (lf 1035927976698888244) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 9372062992111659581512) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3547567) (lf 12349243412) (lf 3547567) (lf 3547567))) (node (node (lf 88521223397525) (lf 1116978477548388380) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 1080983764853276724) (lf 1597507) (lf 1597507)) (node (lf 140202833862815) (lf 1103472077786349576) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391803) (lf 122056931524646) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 94569074278532) (lf 131948912001064) (lf 94569074278532) (lf 94569074278532)) (node (lf 12101460473106039095304) (lf 1026930672914726970) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15168258218) (lf 1103492970386636836) (lf 15168258218) (lf 15168258218))) (node (node (lf 1433745) (lf 136347495333895) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 8265006130714777223212) (lf 16040452267) (lf 16040452267)) (node (lf 101553901350691461298454544) (lf 8265096213702441074752) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798679) (lf 12349145096) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777044239291965446) (lf 774704900767809564) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638576050203) (lf 900825483422728244) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275482) (lf 8855446078252865290324) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244303) (lf 108861718052886) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 7896161312436369653788) (lf 6375612447) (lf 6375612447)) (node (lf 55530236715075) (lf 1144046255204073524) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332690018337) (lf 1103472078054785036) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244363) (lf 104465953390654) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122439) (lf 1026906483658555403) (lf 1122439) (lf 1122439)) (node (lf 819750800901554310) (lf 1026937269984591912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698520779) (lf 1008922871206674490) (lf 14698520779) (lf 14698520779)) (node (lf 140203907735727) (lf 134701986218032) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2214731785) (lf 1144014369970962486) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607919) (lf 8486457131592242069548) (lf 132504104607919) (lf 132504104607919)) (node (lf 8043744303020015894674) (lf 9371972915721065496640) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 25233924214) (lf 82472767504396) (lf 25233924214) (lf 25233924214))) (node (node (lf 12416376969) (lf 9150359765465805717532) (lf 12416376969) (lf 12416376969)) (node (lf 69823216705591) (lf 1026930672914726964) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853205) (lf 8486529212276024311894) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 8191210137324945391642) (lf 3277083) (lf 3277083))) (node (node (lf 14966841503) (lf 8412724189696705167388) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 7896071254737473241142) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024067) (lf 1103473178103300116) (lf 6913024067) (lf 6913024067)) (node (lf 3490135) (lf 12751405118) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548869) (lf 3359079) (lf 14898937944) (lf 548869)) (node (lf 123708011454621) (lf 1026915279751708712) (lf 123708011454621) (lf 123708011454621)) (node (lf 98530627489893313900199942) (lf 9150548930943806783542) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099004218327990436) (lf 134700241453078) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1155211) (lf 3892740103) (lf 1155211) (lf 1155211)) (node (lf 3020251173) (lf 1026915279751774252) (lf 3020251173) (lf 3020251173)) (node (lf 990904631520952460) (lf 1035951066443415610) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974931) (lf 1103512763743715396) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 126450682773515) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 9371981911925203976236) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 8412724213885960978504) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204243271870) (lf 6125012668180596998164) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 981871590655615114) (lf 8486322014807327686684) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4362592289) (lf 1117009263874179124) (lf 4362592289) (lf 4362592289)) (node (lf 69825364418639) (lf 9371981940512506298464) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309867) (lf 96768029491236) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 131948911951912) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 981890277923356730) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846502) (lf 1103490771094913056) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112711552835717) (lf 119852807651339) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 918828887084318764) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 8265042170506912530496) (lf 16040714439) (lf 16040714439)) (node (lf 1108019663920054450) (lf 81372987424776) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 117108525670547) (lf 1008922874092453972) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 105557411708980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 9150593979034708475980) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227913) (lf 9932832788) (lf 3227913) (lf 3227913))) (node (node (lf 121506572230797) (lf 8412580074508629049372) (lf 121506572230797) (lf 121506572230797)) (node (lf 13356277955) (lf 1035951066443415604) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612367) (lf 134702523547656) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227973) (lf 108863060230186) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 1026915284114751620) (lf 954868679756480552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 110514207752328) (lf 1144024264971190330) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129856897103) (lf 16443015204) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695883) (lf 139646432870411) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 9371810775139363586092) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 9150539929242110165056) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 891787498379329544) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 900805692213231644) (lf 14429642899) (lf 14429642899)) (node (lf 483373) (lf 981890277923356724) (lf 483373) (lf 483373)) (node (lf 121510733439179) (lf 9150611997831264501844) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178773) (lf 122055857782806) (lf 3178773) (lf 3178773))) (node (node (lf 4228112407) (lf 8486457122796149047324) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 918834384642457654) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457315872) (lf 134702523580428) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178833) (lf 13557497930) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 9328558120) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 1008926169741606952) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 1117009263874179130) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718415) (lf 134703329247300) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436088337) (lf 109960223064122) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607889) (lf 8265105209906579554348) (lf 132504104607889) (lf 132504104607889)) (node (lf 48933972254741) (lf 8043735289215570313288) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437688) (lf 693631314334793740) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12416458889) (lf 864776894657495068) (lf 12416458889) (lf 12416458889)) (node (lf 69823216672799) (lf 1144024264971190324) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305037) (lf 9150621006130030886998) (lf 15101305037) (lf 15101305037)) (node (lf 3277089) (lf 10335485978) (lf 3277089) (lf 3277089))) (node (node (lf 10625612834976808796176) (lf 8486529180390187106332) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 125908377215173) (lf 7896107283534492270646) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789635) (lf 1103486372243030036) (lf 15369789635) (lf 15369789635)) (node (lf 3391835) (lf 111063828348996) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548899) (lf 3162479) (lf 548899) (lf 548899)) (node (lf 123708011454609) (lf 1144008871808172072) (lf 123708011454609) (lf 123708011454609)) (node (lf 113812943986883) (lf 9150593966940080570422) (lf 113812943986883) (lf 113812943986883)) (node (lf 61029808136231) (lf 1103473178505953306) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 105557411659787) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 1144008871808237612) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 1035953265466703930) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 134703731048522) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 136347495383051) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 864791188308672564) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976631495) (lf 9371954905720602493000) (lf 122609976631495) (lf 122609976631495)) (node (lf 3187075) (lf 84672327663636) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236565) (lf 918820090991296540) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389089) (lf 1026938369496236084) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025195735) (lf 9371981942711529554020) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309873) (lf 122056797306916) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 963870381587218472) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852103) (lf 1080969471201902650) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870067985174806694) (lf 1103503965234642976) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 123154631229492) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 1026915279751823404) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 7822338327135587500096) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023543) (lf 747672310840082440) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 1117010364392734806) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184567) (lf 117653516009524) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769429) (lf 9150666036628746534988) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 84672461881366) (lf 3178765) (lf 3178765))) (node (node (lf 990879889489084564) (lf 7822320292945868685340) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13624729795) (lf 1035953265466703924) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918371161194702) (lf 134699301863432) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3227975) (lf 104465416306736) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 85765396856839) (lf 11074183301) (lf 11074183301)) (node (lf 56628540153895) (lf 918844280247222312) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 1008918473160097850) (lf 1663051) (lf 1663051)) (node (lf 13503584176538181550126) (lf 134701315194918) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695903) (lf 864791193073483830) (lf 1695903) (lf 1695903)) (node (lf 62125695672361) (lf 9371846803936382615596) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698586323) (lf 8412679173491640680512) (lf 14698586323) (lf 14698586323)) (node (lf 17114783959) (lf 9127460872) (lf 17114783959) (lf 17114783959))) (node (node (lf 118209782145171) (lf 774704901304713244) (lf 118209782145171) (lf 118209782145171)) (node (lf 532509) (lf 1080969471201902644) (lf 532509) (lf 532509)) (node (lf 122610245001371) (lf 9372062998708729348180) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 7010483408616565243930) (lf 3211543) (lf 3211543))) (node (node (lf 10805829783) (lf 8265105201110486532124) (lf 10805829783) (lf 10805829783)) (node (lf 55531042021381) (lf 1008906378532044854) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709958095008) (lf 134699570298892) (lf 123709958095008) (lf 123709958095008)) (node (lf 3375445) (lf 15973417070) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79791760605864921497911300) (lf 131950724382760) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 1080989262411497512) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 1026938369496236090) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372026984762097385646) (lf 16443179096) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11879456909) (lf 112159514787898) (lf 11879456909) (lf 11879456909)) (node (lf 1080969475564880016) (lf 9150548925446248644652) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1531272257522401300) (lf 8855392028460266979400) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1999068) (lf 720652912099065868) (lf 1999068) (lf 1999068))) (node (node (lf 101165137297544) (lf 963856087936040988) (lf 101165137297544) (lf 101165137297544)) (node (lf 140200686117047) (lf 1008918473160097844) (lf 140200686117047) (lf 140200686117047)) (node (lf 14832738461) (lf 8412724223781565628506) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 12349341728) (lf 3162407) (lf 3162407))) (node (node (lf 10625756967207516209168) (lf 8855473069064303984668) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 117111747289221) (lf 7896125297933001785398) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 134700107169812) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 122058944790596) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 109955995041832) (lf 2885984291) (lf 2885984291)) (node (lf 127008023060679) (lf 9150620988537844842550) (lf 127008023060679) (lf 127008023060679)) (node (lf 13208400242012120989734) (lf 134700509888538) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 81000834017446539126980612) (lf 112155286732811) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768634470564) (lf 7896026213243641315372) (lf 96768634470564) (lf 96768634470564)) (node (lf 6375989323) (lf 1080990361923141690) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 2007120) (lf 2007251) (lf 2007251))) (node (node (lf 46731190509587) (lf 954868683447631936) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015777091735) (lf 963870381587218484) (lf 105015777091735) (lf 105015777091735)) (node (lf 999917328870719638) (lf 8855473093253559795784) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3318163) (lf 87970862596116) (lf 3318163) (lf 3318163))) (node (node (lf 1946378261) (lf 1008892084880883740) (lf 1946378261) (lf 1946378261)) (node (lf 106115624272048) (lf 1144031961552699444) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025162959) (lf 1103463281693196296) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522869) (lf 12349390886) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630585349) (lf 3506553) (lf 4630585349) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 112155286781992) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120437257) (lf 954873077803057210) (lf 44535120437257) (lf 44535120437257)) (node (lf 15235375275) (lf 134702523777060) (lf 15235375275) (lf 15235375275))) (node (node (lf 647215) (lf 126450682724363) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 1144008871808286764) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192721) (lf 8412634137495366893632) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147447) (lf 792708306576998408) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832447049751) (lf 1035953267949748324) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341787) (lf 126450682773556) (lf 4228341787) (lf 4228341787)) (node (lf 1794139) (lf 9150548947436481200212) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 12349259798) (lf 3293453) (lf 3293453))) (node (node (lf 1302559) (lf 8486403079600620503068) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 1080990361923141684) (lf 15235375299) (lf 15235375299)) (node (lf 9371954918370892693662) (lf 1103463281961631756) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3408201) (lf 108863462883376) (lf 3408201) (lf 3408201)))) (node (node (node (lf 73735) (lf 85765799510027) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 1026932871938015272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 1117004865827602490) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194287) (lf 1103489672254357546) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140957193) (lf 1026920779927552054) (lf 1140957193) (lf 1140957193)) (node (lf 91880723694654925561987088) (lf 9371864818334892130348) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430134467) (lf 8412724209487914467392) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 7010429357724455305228) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659209) (lf 7822194192156302082076) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 954873077803057204) (lf 1564735) (lf 1564735)) (node (lf 999920078253801626) (lf 8412724221582542372950) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326231) (lf 93468823470106) (lf 3326231) (lf 3326231))) (node (node (lf 12819095707) (lf 9371909845535072895004) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853827) (lf 1116992771199549494) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859683) (lf 1103464382010146836) (lf 1859683) (lf 1859683)) (node (lf 3490133) (lf 108864402407486) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13490004101) (lf 94561892663303) (lf 13490004101) (lf 13490004101)) (node (lf 90067113590792198824411146) (lf 94561892728876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495237412451287052) (lf 1144031961552699450) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 202317723713584) (lf 134702925742142) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 792721505079361672) (lf 119852807700487) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3959873587) (lf 8412724198492798189612) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269653364884) (lf 8412679177889687191624) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1720444884563640382) (lf 792710505600253964) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 50031738724379) (lf 1035913683047710748) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200551833759) (lf 1117004865827602484) (lf 140200551833759) (lf 140200551833759)) (node (lf 53332690034767) (lf 9371972930014716657754) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 108862389141536) (lf 3309863) (lf 3309863))) (node (node (lf 12953329823) (lf 94561490010152) (lf 12953329823) (lf 12953329823)) (node (lf 7822338331541218279556) (lf 7896161326730020814902) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 55531981545509) (lf 1103466581167652886) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473761) (lf 13288276038) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90117) (lf 3424613) (lf 720976) (lf 90117)) (node (lf 15100813469) (lf 954857684640038952) (lf 15100813469) (lf 15100813469)) (node (lf 1630279) (lf 8265105215404137693238) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 1103489670912180246) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 221195) (lf 1144008871808172039) (lf 221195) (lf 221195)) (node (lf 783720904639398026) (lf 963864884029063212) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 120960038027460) (lf 1117012562409111610) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175186096) (lf 134703328460868) (lf 16175186096) (lf 16175186096))) (node (node (lf 10134659219) (lf 123154631229498) (lf 10134659219) (lf 10134659219)) (node (lf 3557072917) (lf 9150611975841031946284) (lf 3557072917) (lf 3557072917)) (node (lf 52232775721031) (lf 8486484168583169130568) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204310257855) (lf 9395961868) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 120407194820755) (lf 7896026204447548293148) (lf 120407194820755) (lf 120407194820755)) (node (lf 9371810785588483047582) (lf 1026937269984591924) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69825364451415) (lf 9150612004428334268512) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 747687704002871332) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3506545) (lf 1204363) (lf 1204363)) (node (lf 15235063971) (lf 123151745187880) (lf 15235063971) (lf 15235063971)) (node (lf 8486466154191170060422) (lf 918839882200645690) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 134702523744288) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112711552868493) (lf 117656804573236) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 9371765739143089799212) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 1144050653250650170) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 16443621486) (lf 1859795) (lf 1859795))) (node (node (lf 10182981046450943836164) (lf 963886877550231636) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642742935) (lf 1080963973643681844) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 9150539935839179931724) (lf 53332287348821) (lf 53332287348821)) (node (lf 3383707) (lf 104463537258516) (lf 3383707) (lf 3383707))) (node (node (lf 88521223397517) (lf 1144000075715264540) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 1117012562409111604) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099727) (lf 1103473177297993736) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309887) (lf 855785095679164458) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (node (lf 125355869642914) (lf 136347495383080) (lf 125355869642914) (lf 125355869642914)) (node (lf 110514274869385) (lf 1035937872303685690) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857051963562) (lf 134701180911652) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695889) (lf 136347495333899) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 8412580083304722071596) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461164236816) (lf 8412670166292385923136) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7986798647) (lf 7305793433487435923464) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546408279781031942) (lf 85765396955164) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11584834533905444192282) (lf 918839882200645684) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1558297154224209946) (lf 9150593983432754987092) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260687) (lf 111060741341206) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 8043735265026314502172) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021443) (lf 1144050653250650164) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332689952801) (lf 1103473177566429196) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391821) (lf 12752191550) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1237127) (lf 1144000075715018759) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 1117009263874179112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198019) (lf 1026937269984591930) (lf 13893198019) (lf 13893198019)) (node (lf 17114718439) (lf 134701986283568) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473609) (lf 105557411708939) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 8855392013067104190508) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 9372062987713613070400) (lf 1744981) (lf 1744981)) (node (lf 206716307161176) (lf 6125012663782550487052) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805747849) (lf 9371720694350722990108) (lf 10805747849) (lf 10805747849)) (node (lf 69823216705583) (lf 1035937872303685684) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832853197) (lf 8855464093750886432854) (lf 14832853197) (lf 14832853197)) (node (lf 3178785) (lf 107762474844186) (lf 3178785) (lf 3178785))) (node (node (lf 1318945) (lf 8486511165991677591580) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 8265006136212335362102) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913024035) (lf 1103475377126588436) (lf 6913024035) (lf 6913024035)) (node (lf 3178841) (lf 891820483728162884) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 155659) (lf 3424615) (lf 15972810840) (lf 155659)) (node (lf 12953329809) (lf 1035922479140667432) (lf 12953329809) (lf 12953329809)) (node (lf 98531217785703672605851654) (lf 9371909859828724056118) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134155788124324) (lf 16442900502) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1269899) (lf 3892740107) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 1035922479140732972) (lf 24741897609229) (lf 24741897609229)) (node (lf 120960037978252) (lf 1080987063388209210) (lf 120960037978252) (lf 120960037978252)) (node (lf 974899) (lf 134703462613062) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 131948912001031) (lf 10403111059) (lf 10403111059)) (node (lf 11437260579116744491030) (lf 9372026947921477763116) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511432038939215151174) (lf 8486511190180933402696) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204243140798) (lf 6272586620770541846548) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 981870491076804746) (lf 9150404801462079504412) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356162593) (lf 1144030862041055284) (lf 35738356162593) (lf 35738356162593)) (node (lf 105784551419033653416149022) (lf 9150666047623862812768) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178801) (lf 12349374500) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597587) (lf 3506547) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 136347495333928) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 1008911876090232890) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071983720075411622) (lf 1103492970118201376) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112711552966797) (lf 119856096297012) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 954857684640153644) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 8486403099391829803072) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 87970057289736) (lf 2040053) (lf 2040053))) (node (node (lf 10537312389) (lf 1144030862041055239) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 109955995090996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 8486529206778466173004) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260681) (lf 5903651740395191353366) (lf 3260681) (lf 3260681))) (node (node (lf 121506840682637) (lf 8855301932278463594524) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624713411) (lf 1080987063388209204) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612319) (lf 1103486371437723656) (lf 140202699612319) (lf 140202699612319)) (node (lf 3342661) (lf 11409162282) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 3473791) (lf 10000375941) (lf 10000375941)) (node (lf 125355869642884) (lf 963875879145439272) (lf 125355869642884) (lf 125355869642884)) (node (lf 110514207752328) (lf 954875276826345530) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826572574799) (lf 134702523793446) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1302663) (lf 100064618299446) (lf 1302663) (lf 1302663)) (node (lf 35737416622121) (lf 7822320301741961707564) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107619411) (lf 9371900858127027437632) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 891787498916200456) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282224791) (lf 1008892084880736284) (lf 12282224791) (lf 12282224791)) (node (lf 483357) (lf 1008911876090232884) (lf 483357) (lf 483357)) (node (lf 121510733373595) (lf 9371972926716181774420) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195157) (lf 130851950936086) (lf 3195157) (lf 3195157))) (node (node (lf 6375596055) (lf 9150539909450900865052) (lf 6375596055) (lf 6375596055)) (node (lf 46734143692805) (lf 954863182198292534) (lf 46734143692805) (lf 46734143692805)) (node (lf 1585320401054597152) (lf 1103489670241091596) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211601) (lf 1507408) (lf 3211601) (lf 3211601)))) (node (node (node (lf 40134926016521) (lf 3892641799) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663461) (lf 1026943867054456872) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 1144030862041055290) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 134703463465030) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436219409) (lf 109960491499578) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 8412679162496524402732) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531272257522516036) (lf 8265096218100487585864) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 136905708437688) (lf 84671790792716) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 828750302433935496) (lf 900805692213329948) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 96114251527134608588390430) (lf 954875276826345524) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101304989) (lf 9371981935014948159574) (lf 15101304989) (lf 15101304989)) (node (lf 3326241) (lf 90170691190816) (lf 3326241) (lf 3326241))) (node (node (lf 10625756950164884652048) (lf 8855464061865049227292) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111478853765) (lf 8265042165009354391606) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369789603) (lf 1103489670777962516) (lf 15369789603) (lf 15369789603)) (node (lf 3440987) (lf 107758045757508) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211631) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671624773776) (lf 100059182432296) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 118210990497987) (lf 9371954895824997842998) (lf 118210990497987) (lf 118210990497987)) (node (lf 13208400242012121219142) (lf 134702523695130) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 42334217805837) (lf 105562444922932) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292621) (lf 819749694074175532) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 1080989262411497530) (lf 6376005711) (lf 6376005711)) (node (lf 1666396739890462770) (lf 16443326538) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14161240211) (lf 136348770959418) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503480342) (lf 900819985864507444) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 118211661586583) (lf 8486529204579442917448) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 6272613642368306118676) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236557) (lf 954848888547131420) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691323553) (lf 1035945568885194804) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195727) (lf 9372026978707803340900) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391797) (lf 93469628776486) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 55528357437477) (lf 1026920777309929512) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453641) (lf 1116998268757737530) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040878283) (lf 16442982432) (lf 16040878283) (lf 16040878283))) (node (node (lf 253969) (lf 125351036878855) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 1035922479140782124) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192781) (lf 7896125303430559924288) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523817079) (lf 91268592222216) (lf 8523817079) (lf 8523817079))) (node (node (lf 954848892909928580) (lf 1144031962425442390) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622839) (lf 119852807700532) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865737) (lf 8265105231896812109908) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 90170020102166) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489084556) (lf 8043681221830785957916) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161600707) (lf 1080989262411497524) (lf 14161600707) (lf 14161600707)) (node (lf 8265145767599913156766) (lf 134699301928968) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260743) (lf 7305793455477668479024) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 85765396856843) (lf 13221666949) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 954873077803057192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 1026932871938015290) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194343) (lf 1103503965637296166) (lf 16175194343) (lf 16175194343))) (node (node (lf 1695919) (lf 954863182198259719) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 8265060173910305767468) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916739) (lf 9150548936441364922432) (lf 14295916739) (lf 14295916739)) (node (lf 17114783927) (lf 9127526408) (lf 17114783927) (lf 17114783927))) (node (node (lf 118209782210711) (lf 774704901707366428) (lf 118209782210711) (lf 118209782210711)) (node (lf 434221) (lf 1116998268757737524) (lf 434221) (lf 434221)) (node (lf 120410684874907) (lf 8265123247394833252438) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227927) (lf 720660608680460314) (lf 3227927) (lf 3227927))) (node (node (lf 12819112095) (lf 8412679153700431380508) (lf 12819112095) (lf 12819112095)) (node (lf 97926090784102505085681668) (lf 1026920777309962294) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709958095008) (lf 134699570364428) (lf 123709958095008) (lf 123709958095008)) (node (lf 3391829) (lf 107764890763326) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9740205152082650513412) (lf 136348770959400) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1333091880732508196) (lf 1117018059967332392) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535388872717) (lf 1035945568885194810) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 134705074077790) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 116553870163979) (lf 10805715081) (lf 10805715081)) (node (lf 1080969475564863632) (lf 9371909854331165917228) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 117112149942421) (lf 9150539933640156676168) (lf 117112149942421) (lf 117112149942421)) (node (lf 2089087) (lf 87970325725196) (lf 2089087) (lf 2089087))) (node (node (lf 101165808402568) (lf 981870486713958428) (lf 101165808402568) (lf 101165808402568)) (node (lf 140200686117039) (lf 1026932871938015284) (lf 140200686117039) (lf 140200686117039)) (node (lf 8265136760400524181660) (lf 8486511200076538052698) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211559) (lf 855771895499833376) (lf 3211559) (lf 3211559))) (node (node (lf 10805829789) (lf 9371981903129110954012) (lf 10805829789) (lf 10805829789)) (node (lf 125907840311429) (lf 8265060179407863906358) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859779) (lf 134700107235348) (lf 1859779) (lf 1859779)) (node (lf 3342687) (lf 111063962566726) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 112155286732840) (lf 2886000675) (lf 2886000675)) (node (lf 127008023044291) (lf 9371981917422762115126) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143526567) (lf 16442933274) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000834017453136398098442) (lf 112159514787892) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 96768634470540) (lf 8264961094718503436332) (lf 96768634470540) (lf 96768634470540)) (node (lf 6375989319) (lf 1117019159478976570) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 134706147213392) (lf 2007219) (lf 2007219))) (node (node (lf 46732801122323) (lf 1008911878976176192) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107859607) (lf 981884780365135924) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553951382) (lf 9150620998433449492552) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3449251) (lf 91269397528596) (lf 3449251) (lf 3449251))) (node (node (lf 18143888187405) (lf 1026906483658801180) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624272032) (lf 1008926169741606964) (lf 106115624272032) (lf 106115624272032)) (node (lf 140202833862871) (lf 1103464381204840456) (lf 140202833862871) (lf 140202833862871)) (node (lf 3359031) (lf 104464745218086) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3539321) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 116553870164008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166948361) (lf 963880277192015930) (lf 48933166948361) (lf 48933166948361)) (node (lf 15973761226) (lf 1103486373316771876) (lf 15973761226) (lf 15973761226))) (node (node (lf 81605370723245044590002182) (lf 126453166161972) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 7379562415175108132908) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 8486421113790339317824) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800679) (lf 792708307113869320) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632915856606773254) (lf 1080990363735162982) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959840795) (lf 131948912001076) (lf 3959840795) (lf 3959840795)) (node (lf 52232909840411) (lf 9371909876321398472788) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 8191210135125922136086) (lf 3326221) (lf 3326221))) (node (node (lf 2214846491) (lf 8855337961075482624028) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 1117019159478976564) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9371950412022486253726) (lf 1103464381473275916) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3457353) (lf 111062486171696) (lf 3457353) (lf 3457353)))) (node (node (node (lf 188423) (lf 85771235573788) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 1144026463994478632) (lf 100617059360931) (lf 100617059360931)) (node (lf 13893214411) (lf 1144026463994478650) (lf 13893214411) (lf 13893214411)) (node (lf 140203907735783) (lf 134701583630378) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2214731789) (lf 1035927979182309430) (lf 2214731789) (lf 2214731789)) (node (lf 91882494649641645491191824) (lf 7896161321232462676012) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430134419) (lf 8486511185782886891584) (lf 14430134419) (lf 14430134419)) (node (lf 9372063017957162926262) (lf 666609716570521612) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12416376981) (lf 8264916049926136627228) (lf 12416376981) (lf 12416376981)) (node (lf 35738356244535) (lf 963880277192015924) (lf 35738356244535) (lf 35738356244535)) (node (lf 990912328639266970) (lf 8855446079352376918102) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162395) (lf 855785094605422618) (lf 3162395) (lf 3162395))) (node (node (lf 14966579355) (lf 8265123215508996046876) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 1144014369366425654) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040483) (lf 1103466581033435156) (lf 6913040483) (lf 6913040483)) (node (lf 3539285) (lf 999903577189777470) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13490069641) (lf 94561892663307) (lf 13490069641) (lf 13490069641)) (node (lf 10994466657705893576714) (lf 864785690750517292) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1495239061920055308) (lf 1008926169741606970) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1657386792661942320) (lf 134702925807678) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1204243) (lf 119852807700491) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 8486511174787770613804) (lf 12282388643) (lf 12282388643)) (node (lf 1098995421161226388) (lf 9150548940839411433544) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1720444884563509310) (lf 96766418878476) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 85231410240267290920763402) (lf 1080949679992504348) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144030826654) (lf 1144026463994478644) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825498701915) (lf 9150666044325327929434) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375401) (lf 111061412429856) (lf 3375401) (lf 3375401))) (node (node (lf 15100813471) (lf 819749693805658152) (lf 15100813471) (lf 15100813471)) (node (lf 8412634141899923931268) (lf 8265096208204882935862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 195719848542276) (lf 1103469879702585366) (lf 195719848542276) (lf 195719848542276)) (node (lf 3490145) (lf 122059079008326) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 14898937936) (lf 155653)) (node (lf 106113677893777) (lf 963864884028997672) (lf 106113677893777) (lf 106113677893777)) (node (lf 56630687899719) (lf 8412679167994082541622) (lf 56630687899719) (lf 56630687899719)) (node (lf 134155788370116) (lf 1103490770423824406) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 352267) (lf 100059182432267) (lf 352267) (lf 352267)) (node (lf 1417261) (lf 981879282806980652) (lf 1417261) (lf 1417261)) (node (lf 112713499443340) (lf 1144034160575987770) (lf 112713499443340) (lf 112713499443340)) (node (lf 1974448) (lf 1103503967650562116) (lf 1974448) (lf 1974448))) (node (node (lf 10403094675) (lf 125351036928007) (lf 10403094675) (lf 10403094675)) (node (lf 1387137825643986964) (lf 9371972904725949218860) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232775720983) (lf 8855419050058031251528) (lf 52232775720983) (lf 52232775720983)) (node (lf 140203773386943) (lf 5682272796012252938260) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 711654513434574986) (lf 8264961085922410414108) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1144019320927797406) (lf 1035944469373550644) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825364451407) (lf 9371972933313251541088) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195179) (lf 91270471270436) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 3359091) (lf 1335435) (lf 1335435)) (node (lf 11476983971) (lf 125351036878888) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 954868679756480570) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805189808295) (lf 1103486373048336416) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95118293049477) (lf 117657073008692) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 864785690750566444) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 7527172407557188288576) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 630578719991365640) (lf 1859763) (lf 1859763))) (node (node (lf 10537312403) (lf 963886877818667092) (lf 10537312403) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 1116992771199516724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 9371900864724097204300) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178761) (lf 108861583835156) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682651) (lf 7379562406379015110684) (lf 121506840682651) (lf 121506840682651)) (node (lf 5033730115) (lf 1144034160575987764) (lf 5033730115) (lf 5033730115)) (node (lf 140202699612375) (lf 1103475376321282056) (lf 140202699612375) (lf 140202699612375)) (node (lf 3350935) (lf 101166478983210) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 139646432919592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490503876) (lf 1080973869248479290) (lf 13490503876) (lf 13490503876)) (node (lf 1957999) (lf 134701180977188) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 136348770959412) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 8486367059599694495788) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 8486457142587358347328) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 882780299661443080) (lf 7986667575) (lf 7986667575))) (node (node (lf 10671546515) (lf 85765799608348) (lf 10671546515) (lf 10671546515)) (node (lf 532539) (lf 954868679756480564) (lf 532539) (lf 532539)) (node (lf 1558295504352788506) (lf 9371954912317672259668) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293455) (lf 10066984982) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 8265096193911231774748) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 864791188308705334) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 1103475376589717516) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457357) (lf 13154844740) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1368199) (lf 1144000075715018763) (lf 1368199) (lf 1368199)) (node (lf 1035927981061849222) (lf 1008923970718318632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698537163) (lf 1035944469373550650) (lf 14698537163) (lf 14698537163)) (node (lf 16040911055) (lf 16443113520) (lf 16040911055) (lf 16040911055))) (node (node (lf 5435957257) (lf 105562444922938) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607917) (lf 9150539918246993887276) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972369429) (lf 9150503904843137646664) (lf 48933972369429) (lf 48933972369429)) (node (lf 25233924184) (lf 6272586616372495335436) (lf 25233924184) (lf 25233924184))) (node (node (lf 12416458901) (lf 819740897712701468) (lf 12416458901) (lf 12416458901)) (node (lf 69823216705567) (lf 1080973869248479284) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832853149) (lf 9150611998930776129622) (lf 14832853149) (lf 14832853149)) (node (lf 3211553) (lf 108861986488346) (lf 3211553) (lf 3211553))) (node (node (lf 53328528777233) (lf 9150593952646429409308) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840344261) (lf 8412580088802280210486) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504023779) (lf 1103478675661520916) (lf 15504023779) (lf 15504023779)) (node (lf 3342681) (lf 891820484265033796) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548875) (lf 3457383) (lf 548875) (lf 548875)) (node (lf 15100813457) (lf 1080958476085461032) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821735768226848774) (lf 8265123229802647207990) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 1103469879971020826) (lf 1892455) (lf 1892455))) (node (node (lf 1400971) (lf 9328607284) (lf 1400971) (lf 1400971)) (node (lf 3288703013) (lf 1080958476085526572) (lf 3288703013) (lf 3288703013)) (node (lf 1695823) (lf 1117015860944044090) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 134703462678598) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 131948912001035) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 9372062976718496792620) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 103367511432038939215151126) (lf 8855446071655795523656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203706269886) (lf 7010456383720266088468) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 981871590588432522) (lf 864776894657544220) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4362477601) (lf 981902372551442484) (lf 4362477601) (lf 4362477601)) (node (lf 105785658228184424395685918) (lf 9372063005305799114848) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211569) (lf 11006509092) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 139646432870440) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 1026926274868150330) (lf 48933166964805) (lf 48933166964805)) (node (lf 1108012517094375590) (lf 134700912476192) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 6346382602072256233604) (lf 123151745187847) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 981879282807029804) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192783) (lf 9150485886046581620800) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007269) (lf 738665111585325064) (lf 2007269) (lf 2007269))) (node (node (lf 14295474325) (lf 1008923973335646294) (lf 14295474325) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 112155286782004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882121) (lf 9371972922318135263308) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293449) (lf 7010456384819777716246) (lf 3293449) (lf 3293449))) (node (node (lf 121506572181645) (lf 9150449837458353291292) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161584323) (lf 1117015860944044084) (lf 14161584323) (lf 14161584323)) (node (lf 140202699579599) (lf 1103489669972656136) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162439) (lf 11409227818) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 3506559) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 1008911876090232872) (lf 1368103) (lf 1368103)) (node (lf 13490503816) (lf 963882476215304250) (lf 13490503816) (lf 13490503816)) (node (lf 69826572574767) (lf 1103489671985922086) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1695879) (lf 100059450884107) (lf 1695879) (lf 1695879)) (node (lf 62125695688745) (lf 8265042159511796252716) (lf 62125695688745) (lf 62125695688745)) (node (lf 5839151123) (lf 8043744292016778559552) (lf 5839151123) (lf 5839151123)) (node (lf 16712130743) (lf 108860778528776) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429708439) (lf 1026906483658653724) (lf 14429708439) (lf 14429708439)) (node (lf 532533) (lf 1026926274868150324) (lf 532533) (lf 532533)) (node (lf 122610245066955) (lf 9371981933915436531796) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227925) (lf 6125039693076896153626) (lf 3227925) (lf 3227925))) (node (node (lf 6375858207) (lf 9371900838335818137628) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 963870381587251254) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212065) (lf 1103490769752735756) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244369) (lf 1507416) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740061023700435124228) (lf 116557292929064) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 1117015860944044072) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 981902372551442490) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773452495) (lf 134703731900490) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9731940489) (lf 112155286781959) (lf 9731940489) (lf 9731940489)) (node (lf 1080969475564880044) (lf 8486466138791496826924) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1531272257522515988) (lf 8412670170690432434248) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712106168) (lf 6272613637970259607564) (lf 16712106168) (lf 16712106168))) (node (node (lf 87970997764232) (lf 918820090991247388) (lf 87970997764232) (lf 87970997764232)) (node (lf 106115691372719) (lf 963882476215304244) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832804045) (lf 9150666042126304673878) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 91270202834976) (lf 3195173) (lf 3195173))) (node (node (lf 10625756967207516225564) (lf 9150611967044938924060) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 125907571875973) (lf 9150485880549023481910) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892579) (lf 1103490770289606676) (lf 1892579) (lf 1892579)) (node (lf 3473755) (lf 13153992772) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 1335331) (lf 3892740136) (lf 1335331) (lf 1335331)) (node (lf 127007083520195) (lf 8855464076158700388406) (lf 127007083520195) (lf 127007083520195)) (node (lf 13208400242012121219110) (lf 1103489671180615706) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 80999653353768227677749252) (lf 109960223064116) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 7084369473998944649260) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 1117018059967332410) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 16442392656) (lf 2023669) (lf 2023669))) (node (node (lf 7748434236364146507923) (lf 139646432919559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 918834384642424884) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 8855464086054305038408) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 7010483405318030360596) (lf 3260675) (lf 3260675))) (node (node (lf 2214830107) (lf 963856087936090140) (lf 2214830107) (lf 2214830107)) (node (lf 106115288670369) (lf 1080981565829988404) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202833862875) (lf 9372063014101892137072) (lf 140202833862875) (lf 140202833862875)) (node (lf 3473717) (lf 792724799788285990) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 55528894308389) (lf 105557411708968) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166964745) (lf 1144019866924613690) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040878251) (lf 1103512761327796256) (lf 16040878251) (lf 16040878251))) (node (node (lf 385041) (lf 125351036878859) (lf 385041) (lf 385041)) (node (lf 11879702699) (lf 1080958476085575724) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395921) (lf 8043699256020504772672) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147495) (lf 7231916385199915925512) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 1026943867054456839) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 123151745237044) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769417) (lf 8412679184486756958292) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 93468555034646) (lf 3244301) (lf 3244301))) (node (node (lf 990878240020267148) (lf 8265042150715703230492) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235342531) (lf 1117018059967332404) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918371161194654) (lf 1103503963624030216) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3293511) (lf 882802289357127728) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 85771235524636) (lf 13221798021) (lf 13221798021)) (node (lf 88859811084653856798556166) (lf 1026930672914726952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175202411205714526218) (lf 1035940071326974010) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17114734831) (lf 16443031590) (lf 17114734831) (lf 17114734831))) (node (node (lf 7600842271574581133446) (lf 954863185889493046) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446953) (lf 8486421102795223040044) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916691) (lf 9371909865326282195008) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 122054918258696) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026205551422750854) (lf 7084324429206577840156) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 434205) (lf 1144019866924613684) (lf 434205) (lf 434205)) (node (lf 999920078253867210) (lf 8412697199984778100822) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3277079) (lf 87971265249306) (lf 3277079) (lf 3277079))) (node (node (lf 14966595743) (lf 8486466129995403804700) (lf 14966595743) (lf 14966595743)) (node (lf 97926681079912863791333380) (lf 1035927976698921014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101313184) (lf 1103503963892465676) (lf 15101313184) (lf 15101313184)) (node (lf 3424597) (lf 891817185730150462) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740205152083120300038) (lf 94561490010123) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1333088032240467976) (lf 1144039658134208552) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1495239061920104516) (lf 1080981565829988410) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856716849) (lf 2007224) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456905) (lf 116557561364538) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 8486484153190006341676) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 9371900862525073948744) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826438225983) (lf 90169349013516) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101165808386184) (lf 1008892084880834588) (lf 101165808386184) (lf 101165808386184)) (node (lf 140200686117023) (lf 1035940071326974004) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826911) (lf 9150593986731289870426) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 8191210140623480274976) (lf 3227943) (lf 3227943))) (node (node (lf 106113677910173) (lf 9372026939125384740892) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377182341) (lf 8412634131997808754742) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859747) (lf 1103503964429336596) (lf 1859747) (lf 1859747)) (node (lf 3408225) (lf 108857557385286) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 116553870114856) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 9150666024534118629430) (lf 127008023109831) (lf 127008023109831)) (node (lf 127008828350631) (lf 1103472079396962336) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95117487743109) (lf 116553870114823) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119165653132) (lf 8412535047308448284716) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449731143) (lf 1144040757645852730) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 134705073340504) (lf 2023651) (lf 2023651))) (node (node (lf 46732801187861) (lf 1116998270033264704) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 1008906378532012084) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108003719927611542) (lf 9371981927318366765128) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3482023) (lf 93468420816916) (lf 3482023) (lf 3482023))) (node (node (lf 2214830101) (lf 1035913683047759900) (lf 2214830101) (lf 2214830101)) (node (lf 106115624206496) (lf 1026940568519524404) (lf 106115624206496) (lf 106115624206496)) (node (lf 123710025162911) (lf 1103466580228128776) (lf 123710025162911) (lf 123710025162911)) (node (lf 3424567) (lf 11140726822) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 123151745237032) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852041) (lf 981894675969933370) (lf 48933703852041) (lf 48933703852041)) (node (lf 15973761194) (lf 1103489671851704356) (lf 15973761194) (lf 15973761194))) (node (node (lf 1187979) (lf 131948911951883) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 7527136367765052981292) (lf 11745452199) (lf 11745452199)) (node (lf 101553901283135817486237712) (lf 9371864829330008408128) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523800663) (lf 96766150443016) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777031044682629126) (lf 1117019160754192486) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959775259) (lf 136347495383092) (lf 3959775259) (lf 3959775259)) (node (lf 50033349713947) (lf 8412724220483030745172) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162383) (lf 104463671476246) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 9150485866255372320796) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 1144040757645852724) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1103466580496564236) (lf 1843297) (lf 1843297)) (node (lf 3162443) (lf 11811815472) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 963856091224653852) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 963886874261880872) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 963886874261880890) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192058063) (lf 16443064362) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3288473613) (lf 1080963975456096310) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 8265096202707324796972) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569923) (lf 9150593972437638709312) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 81373255860236) (lf 2039929) (lf 2039929))) (node (node (lf 10805764233) (lf 8412490002516081475612) (lf 10805764233) (lf 10805764233)) (node (lf 69823350956091) (lf 981894675969933364) (lf 69823350956091) (lf 69823350956091)) (node (lf 999919527894007962) (lf 9150593984532266614870) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195163) (lf 101165405241370) (lf 3195163) (lf 3195163))) (node (node (lf 12819095703) (lf 8486484144393913319452) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 7527136373262611120182) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806339) (lf 1103469879568367636) (lf 6778806339) (lf 6778806339)) (node (lf 3359063) (lf 12751339582) (lf 3359063) (lf 3359063)))) (node (node (node (lf 900799099506311300) (lf 94567328596012) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745468587) (lf 900814488306352172) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849541) (lf 1026940568519524410) (lf 121509793849541) (lf 121509793849541)) (node (lf 202317723467824) (lf 16443228222) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1543675923) (lf 119856096297018) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 8855446056262632734764) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 9371909869724328706120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884026638398) (lf 12349177868) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 85232590831888008332066826) (lf 1116978477548339228) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019871287656622) (lf 963886874261880884) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 69825498701911) (lf 9372063002007264231514) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424553) (lf 10738073632) (lf 3424553) (lf 3424553))) (node (node (lf 123708011454623) (lf 94561892663336) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670170696942895236) (lf 8412670160794827784246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 195719848542244) (lf 1103472078725873686) (lf 195719848542244) (lf 195719848542244)) (node (lf 3514795) (lf 130855172161606) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3506533) (lf 15972810832) (lf 286725)) (node (lf 123705863938193) (lf 1008900880973791272) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687948871) (lf 8486466144289054965814) (lf 56630687948871) (lf 56630687948871)) (node (lf 134155788370084) (lf 134700241387542) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 614411) (lf 100064886702132) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 1008900880973856812) (lf 26941055131661) (lf 26941055131661)) (node (lf 120960038027404) (lf 1026943867054456890) (lf 120960038027404) (lf 120960038027404)) (node (lf 974947) (lf 16443277380) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 125351036928011) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 8855473077860397006892) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 9150566955237920948296) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204243271902) (lf 82473304375316) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 8043492070650799079562) (lf 8412535038512355262492) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581121) (lf 1080980466318344244) (lf 1581121) (lf 1581121)) (node (lf 69825364451359) (lf 9150621011627589025888) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244331) (lf 792723700276658212) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 3391859) (lf 1597579) (lf 1597579)) (node (lf 12013854883) (lf 126450682724392) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489704943750) (lf 963875879145439290) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720846534) (lf 1103489671583268896) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 112710479093893) (lf 119852807651335) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 900814488306401324) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 7822320312737077985344) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 76974940848136) (lf 1728691) (lf 1728691))) (node (node (lf 14295408787) (lf 1008922873824018516) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 1144014369366392884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 9150566957436944203852) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211529) (lf 9932767252) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 7527136358968959959068) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 1026943867054456884) (lf 5033746499) (lf 5033746499)) (node (lf 122610245099679) (lf 1103478674856214536) (lf 122610245099679) (lf 122610245099679)) (node (lf 3547567) (lf 12349423658) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 11074084997) (lf 11074084997)) (node (lf 125355399856260) (lf 918839882200645672) (lf 125355399856260) (lf 125355399856260)) (node (lf 110514207752328) (lf 1117002666804314170) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826572574823) (lf 1103503965503078436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433739) (lf 139646432870407) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 9150449846254446313516) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 8855392024062220468288) (lf 5839167571) (lf 5839167571)) (node (lf 17114800375) (lf 107761266884616) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282159251) (lf 864776894657396764) (lf 12282159251) (lf 12282159251)) (node (lf 483381) (lf 963875879145439284) (lf 483381) (lf 483381)) (node (lf 122610379350219) (lf 8486529211176512684116) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326223) (lf 10067050518) (lf 3326223) (lf 3326223))) (node (node (lf 6375596059) (lf 8412670146501176623132) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 900819985864540214) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457315920) (lf 1103478675124649996) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490125) (lf 13289062470) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1630343) (lf 9060122664) (lf 1630343) (lf 1630343)) (node (lf 1035927981531652230) (lf 1117010363385823272) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698504387) (lf 1080980466318344250) (lf 14698504387) (lf 14698504387)) (node (lf 16040911023) (lf 134702926594110) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288604689) (lf 109955995090951) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 9371900847131911159852) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734814781461) (lf 7896161336625625464904) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712122612) (lf 7010456379322219577356) (lf 16712122612) (lf 16712122612))) (node (node (lf 12416360585) (lf 85765799706652) (lf 12416360585) (lf 12416360585)) (node (lf 69823216672815) (lf 1117002666804314164) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305045) (lf 9371972927815693402198) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 10335420442) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293661) (lf 9371954881531346681884) (lf 53330676293661) (lf 53330676293661)) (node (lf 112713432342661) (lf 9150449851752004452406) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876195) (lf 134702523645972) (lf 1876195) (lf 1876195)) (node (lf 3359067) (lf 108864805060676) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3539303) (lf 548883) (lf 548883)) (node (lf 15101075617) (lf 1116987273641295912) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821735768159698950) (lf 8412724203990356328502) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808365639) (lf 1103472078994309146) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1663115) (lf 105557411659783) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 1116987273641361452) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 1144037459110920250) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 16443293766) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 136347495383047) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 100059450884148) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511405016791359471638) (lf 9150593976835685220424) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162371) (lf 693635712381304852) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 900805692213379100) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 1008923970718318644) (lf 106115691389105) (lf 106115691389105)) (node (lf 105785658223678075989245982) (lf 8855473108646722584676) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244337) (lf 11006574628) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 100059450884136) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 1035933474257109050) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720617126) (lf 134700912541728) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7526974222789667537028) (lf 123151745187851) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 1008900880973905964) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 9371846814931498893376) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007253) (lf 90169080578056) (lf 2007253) (lf 2007253))) (node (node (lf 14295408773) (lf 1008923973604081750) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 116553870164020) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332425) (lf 9371981929517390020684) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326217) (lf 8191048005539336503318) (lf 3326217) (lf 3326217))) (node (node (lf 720662262378037388) (lf 9371810766343270563868) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 1144037459110920244) (lf 15235326147) (lf 15235326147)) (node (lf 140202699579551) (lf 1103490769484300296) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211591) (lf 12349472816) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 85770966990876) (lf 13221601413) (lf 13221601413)) (node (lf 56627600613411) (lf 1026926274868150312) (lf 56627600613411) (lf 56627600613411)) (node (lf 13490487432) (lf 981896874993221690) (lf 13490487432) (lf 13490487432)) (node (lf 69826438291535) (lf 134701315129382) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1433759) (lf 100064886734902) (lf 1433759) (lf 1433759)) (node (lf 62126769446959) (lf 9150485875051465343020) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150867) (lf 8265105220901695832128) (lf 14430150867) (lf 14430150867)) (node (lf 17114783975) (lf 74772696924168) (lf 17114783975) (lf 17114783975))) (node (node (lf 14429905047) (lf 1116978477548240924) (lf 14429905047) (lf 14429905047)) (node (lf 532525) (lf 1035933474257109044) (lf 532525) (lf 532525)) (node (lf 122610245066907) (lf 9150666041026793046100) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 6272613645666841002010) (lf 3162391) (lf 3162391))) (node (node (lf 10805829787) (lf 8043744272225569259548) (lf 10805829787) (lf 10805829787)) (node (lf 55530505150469) (lf 981884780365168694) (lf 55530505150469) (lf 55530505150469)) (node (lf 15101313244) (lf 1103492968776024076) (lf 15101313244) (lf 15101313244)) (node (lf 3342673) (lf 14899675230) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9740205138888510980100) (lf 125353654517800) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26940786663433) (lf 1144037459110920232) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921869) (lf 1008923970718318650) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773452463) (lf 16443179088) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10805715085) (lf 112155286781963) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026328720) (lf 8855401020266358947884) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531270608053633044) (lf 8486457146985404858440) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007261) (lf 7010483400919983849484) (lf 2007261) (lf 2007261))) (node (node (lf 101165808402580) (lf 954848888547082268) (lf 101165808402580) (lf 101165808402580)) (node (lf 106115691372703) (lf 981896874993221684) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832803997) (lf 9372062999808240975958) (lf 14832803997) (lf 14832803997)) (node (lf 3309861) (lf 96767761055776) (lf 3309861) (lf 3309861))) (node (node (lf 10625756967207516225552) (lf 9371972895929856196636) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377247941) (lf 7822338321638029361206) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 1103492969312894996) (lf 15504007363) (lf 15504007363)) (node (lf 3490139) (lf 13154058308) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 105557411659816) (lf 2617548835) (lf 2617548835)) (node (lf 118211393167559) (lf 9371972910223507357750) (lf 118211393167559) (lf 118211393167559)) (node (lf 13208400238163494748198) (lf 134700509823002) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 81000833945388945089052676) (lf 109960491499572) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 7527091331768779194412) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 1144039658134208570) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 134705073340496) (lf 2007267) (lf 2007267))) (node (node (lf 1220629) (lf 139646432919563) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 954863182198259764) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568553951430) (lf 9150611991234194735176) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3285391) (lf 720657310145576980) (lf 3285391) (lf 3285391))) (node (node (lf 15944730714125) (lf 981870486714007580) (lf 15944730714125) (lf 15944730714125)) (node (lf 869299194036617376) (lf 1117010363385823284) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025195679) (lf 1103458883646619656) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506485) (lf 96768163708966) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 109955995090984) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852101) (lf 918844280247222330) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040681643) (lf 1103473179177041956) (lf 16040681643) (lf 16040681643))) (node (node (lf 385055) (lf 125353654517812) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 1116987273641410604) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192777) (lf 8265060184905422045248) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147479) (lf 7305703361494888349704) (lf 8121147479) (lf 8121147479))) (node (node (lf 47832446984211) (lf 1144037459983581280) (lf 47832446984211) (lf 47832446984211)) (node (lf 136352328261814) (lf 125351036928052) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691792317210438565960) (lf 8855401042256591503444) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260685) (lf 96767089967126) (lf 3260685) (lf 3260685))) (node (node (lf 990879889489035404) (lf 8412616103305648078876) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161633475) (lf 1144039658134208564) (lf 14161633475) (lf 14161633475)) (node (lf 9371954918371161129118) (lf 16442785800) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3342663) (lf 891809488611885104) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7231862348606289805445) (lf 85765799510023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120682653817520134) (lf 954875276826345512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175256455500754599946) (lf 1080976068271767610) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194319) (lf 134702523826218) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 1008906381418037302) (lf 1187857) (lf 1187857)) (node (lf 62125695639569) (lf 8855355984270085161004) (lf 62125695639569) (lf 62125695639569)) (node (lf 14698602707) (lf 8412697187890150195264) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 6272559594774731063308) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805764245) (lf 7527046286976412385308) (lf 10805764245) (lf 10805764245)) (node (lf 368669) (lf 918844280247222324) (lf 368669) (lf 368669)) (node (lf 999920078253867162) (lf 9150566962934502342742) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293463) (lf 91269800181786) (lf 3293463) (lf 3293463))) (node (node (lf 10671579287) (lf 9150548916650155622428) (lf 10671579287) (lf 10671579287)) (node (lf 112713432342723) (lf 1080963973643714614) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101296800) (lf 16442818572) (lf 15101296800) (lf 15101296800)) (node (lf 3473749) (lf 8191246185913173721150) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9731907717) (lf 94567328546860) (lf 9731907717) (lf 9731907717)) (node (lf 1333091880732491784) (lf 819749693805723692) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1495239061920104460) (lf 1117010363385823290) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 202317723713616) (lf 134706147819630) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 11879587985) (lf 117653516009479) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 8855419034664868462636) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 8265105225299742343240) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1720444884563640414) (lf 91268860657676) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1269787) (lf 1026906483658752028) (lf 1269787) (lf 1269787)) (node (lf 140200551833775) (lf 1080976068271767604) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690034775) (lf 8486529214475047567450) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 104464342564896) (lf 3260711) (lf 3260711))) (node (node (lf 123705863954589) (lf 9372062967922403770396) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670172896167502018) (lf 9150503894947532996662) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 16442884116) (lf 1876069) (lf 1876069)) (node (lf 3440993) (lf 13288210502) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 117653515960360) (lf 11476967587) (lf 11476967587)) (node (lf 7896134315035445444742) (lf 9372062982216054931510) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805726941383) (lf 1103473178908606496) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293082253) (lf 116553870114827) (lf 95118293082253) (lf 95118293082253)) (node (lf 96768634421388) (lf 8855256905078282829868) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449862223) (lf 1117024657037197370) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 2007128) (lf 2023635) (lf 2023635))) (node (node (lf 46732801122309) (lf 1144024265844047944) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015642841255) (lf 1026920777309929524) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568553853078) (lf 9150666034429723279432) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3514795) (lf 96766955749396) (lf 3514795) (lf 3514795))) (node (node (lf 1946329101) (lf 1080949679992553500) (lf 1946329101) (lf 1946329101)) (node (lf 106115221553312) (lf 1035947767908483124) (lf 106115221553312) (lf 106115221553312)) (node (lf 140202833862863) (lf 1103469878763061256) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522871) (lf 11140792358) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 125351036928040) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101460473106039095364) (lf 1008916274136809530) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15973564586) (lf 1103490771363348516) (lf 15973564586) (lf 15973564586))) (node (node (lf 1302673) (lf 131950724382772) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 7822284272944942678060) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461298487312) (lf 7896161332227578953792) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523800631) (lf 891813890416492552) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777044238822162438) (lf 1144040758518464614) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638576115739) (lf 139646432919604) (lf 34638576115739) (lf 34638576115739)) (node (lf 1558297154224275530) (lf 8486511196778003169364) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211535) (lf 107762206408726) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 8412634117704157593628) (lf 4228128799) (lf 4228128799)) (node (lf 46734143692867) (lf 1117024657037197364) (lf 46734143692867) (lf 46734143692867)) (node (lf 53332690018385) (lf 1103469879031496716) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195211) (lf 11811881008) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 1008892084880637959) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 1008922871206674472) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980291) (lf 981901273039798330) (lf 13758980291) (lf 13758980291)) (node (lf 140203907735759) (lf 1103489672657010736) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5435957261) (lf 1116992772475125814) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 8412670155297269645356) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569875) (lf 9371954901322555981888) (lf 14698569875) (lf 14698569875)) (node (lf 206716307161176) (lf 5682272791614206427148) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12416458903) (lf 8855211860285916020764) (lf 12416458903) (lf 12416458903)) (node (lf 69823350956087) (lf 1008916274136809524) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305051) (lf 9371954913417183887446) (lf 15101305051) (lf 15101305051)) (node (lf 3244315) (lf 12349292570) (lf 3244315) (lf 3244315))) (node (node (lf 14966579351) (lf 9371927859933582409756) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 7822284278442500816950) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806307) (lf 1103472078591655956) (lf 6778806307) (lf 6778806307)) (node (lf 3424599) (lf 999903577189843006) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1138699) (lf 1026915279751708679) (lf 1138699) (lf 1138699)) (node (lf 11611234467) (lf 918828887084269612) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 1035947767908483130) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974510) (lf 1103490773510832196) (lf 1974510) (lf 1974510))) (node (node (lf 1812111379) (lf 123151745236999) (lf 1812111379) (lf 1812111379)) (node (lf 100067571941522) (lf 9150593961442522431532) (lf 100067571941522) (lf 100067571941522)) (node (lf 1098999269653250196) (lf 8265123239698251857992) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310388959) (lf 104463000387596) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120407194837147) (lf 1144000075715215388) (lf 120407194837147) (lf 120407194837147)) (node (lf 1144019871287656606) (lf 981901273039798324) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 69825498701903) (lf 8486529217773582450784) (lf 69825498701903) (lf 69825498701903)) (node (lf 3457321) (lf 10738139168) (lf 3457321) (lf 3457321))) (node (node (lf 10805813393) (lf 864785690750451752) (lf 10805813393) (lf 10805813393)) (node (lf 8412670172895966150788) (lf 9150539923744552026166) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603336999258325028) (lf 1103473178237517846) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375461) (lf 13556645962) (lf 3375461) (lf 3375461)))))))
set_option maxRecDepth 524288 in
private def p33544 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x108a212c0670849107e033841ea2b71b243735041876241028acc047205d404e0329012a2af1d9c0f447838f0609ea889d11300d9455604180ff032205ea897c5c5087a44ba3c6c5f3005d1e163c68784a2a7071488490f503d144260e2805d06124422213c067084d45462db85b909ae156a3d1c7f10f45453e1eb8482a29b1cc43adc83d0eb5452e07e813aa29300ac1ff5147846a40928a2c21d048d450e20c851ca2830184023807c8e87129c31840bb8e8602ea3b8c771013144fe100839ea27b0e2c0f4513b81aa03c407b81b6a2731eb439250a9855642a289bc7af0f7f20fc3df50c7811a0ad406a47b185ce03522c7c6f50b1d1d0605d90c702791cf605d873d0e8220f441687250f6201bc0048408a26b0c8c1c2513380ca0adc06a5131841e0e72897c07521aa07ba11cc239069a0b62896c0c305e144ae0198098a253123c02c83a70866102a3e4c7c909791d1e3a380baa24f1ca43e651258e7a02ea413c841104e1a4a891c05904da00dc03651218b861302853c0bb214e07ba3afc7530ebd42ee00980bb21761c4a3d4c82d0f51447e10f829a8f6f1e943db511d868e263a3b8c7710175446e02682952233087c120473f8e7e02ea816c0bb098240b439e5117857619fa88ac0f105d5444e86a81e8a2230874861510f868e324a886c05901b20254037910b8e521cd2884c101027509e61a08278a20f2da41a38c48a20b132c2bb8540a20715dc6c250a180ca4282880c2b9070143fe26484eaa1fb021413c50fb869a2caa87cc27321ef1dfc41b47a190821e8287ac7530ecd1e263e787a50e751ce63c487f10e7143ce078829705d5433604480f1052e4332878c2b704c11dfe410877ea1df1fa42a050ed841e175a38fc71f0fb1428615b90a0a1d741542e450e98406175a873c6b30dc1439642387e990821fa2826c5c920aa1b8a419c83510651d163a280ba8fa721043e947838f06413416c50e384120e72870c6bd0afa1bea86fc1d90709210e42288432111437625585b68e3303b438c50db843a09024a9c34712a5436641e8782a1af0d1c5484775905a1dd286ac7670e5320b439450d381a20e12399c83f0e6542ae34990ab0ffd433602680aca18b021402e821b219a09ec3dac7730ef320fc3c247718e7a20f439847198112010c05647118ee21de438887190e4a1ed486250d18e8202ea862d0c500e1433e41687b0a19b086c12a42db85b602ea865c09505b21ccc3c6c83f0f19432686380ba8e2f1c5c05d4753905a1d4a863c753105a1d0238bc7170e850b6e3a282db0f231c643c850c58012102a3a7c83d0e9d430e1618065062e09823b0c8150ec11d5611a8d588e2f1c5c3aa813aa15f42bc3b850c1838604ea85fc2c3065142f641e87708ebb20fc3ae47ad907a1eb285dc83f0e7d42e61c98380a16f039c0f490b58176429e85387628313022c0c450b3817e0baa3bbc755102a1dda858c74f215f20f439250ad83d204843b2874b907e1d2a855c8451049092e38c87788487090c00d824a831b022c0c650a98436094a0c6c10b03191e2e16c80bb0f16429e41e873ca14b02fc0608384a147019416190a1843a098240fc06505860874131471d8e3a207a84fc6b30e461be284ec01d005a090284dc0f505dd406e045818c86ff1acc80d437d86fe033c1be50998cb61c2284bc6d9065e053c17d8326a12b14d425b90588f3f1abc1f1856d09ed1c86390879ea127089c11486a8a0c715c4831509189da1f64371871f8e3e20e2847d07d0e471c8c421508d829e0ca2845c0a10915422635986faa10f20c43c9c8410f251c8e391882f0dc5421636084050a150cc636686ab06621ba2841cab1068e2a22840c6b30dc541fe821802ea0fb1afc37d479b908a1e6a83dc5c70fa621043fa5079825a06c283bc4cb0a8141d635784cf0ade04b427c5073899213b2838c5630de141be36586e6a0db0bdc128830c905320a434947d5906a1f52835c6c70e11091602882448fcf21143f3506981ee0baa373c6ab0dcd1c6e38d879d061d1f7642287dca0cf0e74832c2e905c20352831c205014206ca830c6972051417e15f8282a0bb158c2308482a0b71bdc33b8843108a206282cc6df20af171c82ac833106a1fda302c6ad0c09414e2929051898e13aa827c01900560fe228fc3b10a3d413641e878a9d9b10c47665045a06a411428e504b80ce108436a841e800300240028001092210c42838409027a41263d99047902a1d52822c1d5206a1b442db40cd8192033401750438442088c354504180ce128420f503f80ce1b9c36486cb084d40f633f8685057640ee25580d4a073042427050378d3a1a8c28d503583aa16ca375c6c90dd512fe24784bea06715a424546ed8d561bb2818c6ab0d8e1ba2817c06101ea01f2816c83d0f9116d615d86708a3f023c25084688a33147c34f85188b6316d406885b0a0571a64814c5710de1409e1128282a04b1b842fe9023906220064208800a0431a6480fc5690de14076353869f03ae0764193501b8dc21be44178d5b908a210a6a0c6a30d3e18b431382c504c134de69b8d410a4e356a69bc52b0a6234da80cc5350dc9405e35c86e2935726ac1a28351133d26ae4d5834b1861405626984d5005d404e11282bd04d140462bb900f899614fa806c529095e4032694c4b1096e34a2806c405087d) (ReplayFast.packedGroup 6 0x13b4922c7d5109132762b585d083431b2459c8355069a26746178335248a1b243658c730d8e327408b86b1040204b41cd8c6506b2131c27687d11ab6068437d52458d92491459c8c8906aa0d344ce8c2f249b08042b585d6a4971b343638b3906aa0d344ce8c2f2493080419a924787360e7c15c838503ba05ba0d0c6cb18e61b1c64e869f0aea160c2be8c7f1912157c2ab81a10ba549169238c9b0a6214ac6328c7320ea4912923c6cb18e6148c6329247025a4912923c69f09f215bc922cb3906aa2672921c5670de149062b384f6a47f135c2ab523d8d46181291dc4d109ed48e619a86e888030ec421043f787ee0074200523787560fe291ac57b0b9148ce2b084d109f148c63e988010bf61a34275522f879a11e2916c4c70fa613aa915c4d109f9486e2b186b30bce11842aa921b0c7548a60a792278db21482912c6d9064d488e1f49221899e13ea90fc57d0a56172290ec0f70b9e075481e521b8c8a15d437b52198d46181c3028055075a0fe290bc4cf09f148561f78608a4271b640a78326a423179c31d520f8ac611842aa520d8fea171a905c6d9029e146a904c3e90c09481e2f5802ea40b15ec2a1520387ca122a900c2bf070147fe2b191fd8d5a1bc28fdc13109f947e62f585e9005d47de29884eb077a122a8fac4d10aa91ec616f87b0a3e7198406a41f7840e07dc06a51f1825a13e28f7c2e5073947b634b863ca3d70b9434249098bce181a45cc8b9068e24223f6c7c50fd947a61728682a3cf021c04091e5896611da8f1d10523c31fac8efc8330dc547762648544a3b70afc86f51d9811203bc06a51d7803209028bbc57120c6035404481b29ec3158c2ad4f3b83d245dc04a4f2f80a2091a796cf2d03863cea796cf2f1e5a072c7b04f2f839207140e68f2e9e77071c0e28f3a9df3039406c80e31df1475620591d3a27201c28e8c03b00b6036c8e68825239f1d3c39851cd833602528e5c6ad048d47262f6863aa38f15ac0db51c5a27201ba8e1c043015d47062d184d70aa946fe0eb810b030946f63688708a37702548bb81eaa373135c2af85910aa9068608281cf034206128dbc3a90a2a45ca39cc2ab04361ce28dac0df007e11cc04c51b3830a06240898554a3631c9403851af806e01c23c6c5f50f1946b62b691ab8d5e1bc28d4c0890369469e13690a8a34b15bc37843b58b36173a1d9c3b507661aa28d1c30922121ddc12951a1a21a0fe28cfc65f0e0d467615c80f707260baa8cdc4c90a7d46662bb81eaa32f0aec3845123842e448c8cad0af04a5464e03181dd01a94646368859b0e15463e3348706a31b179c302518b8caa18fa8c4c76903d1461e15d82eaa30b0d040e2817aa3071d743b281e8a303078481d517f8ce245f62f686408f3f133c3cf517b8cae03528bcc1eb012e45de3998764a0770b1c81d51758bce19028b9c4a7083d45be073819b007645ba8b8c473012d45be1438738a2db00cc036516b8b8a07aa8b4d0470025459e1d483f8a1eb170428281eb21ea04f23e4c7fd0f914596274812286570a1419551638752109a865c775219545868218248a2bf1ca4038515d89520ea4210514b8da21c1a897c5db204944ae38282c70705449608081bb0e6a1cdc3a98769027607a4183838706f53b3604a8ecd0e6944861d483fc8e73025439c827a835706ac378510d875e0eb435450cb838e124c86850c5a162430281fc6d10b361c1a766c72900d921163fd85c69083132441fc3c509d50cae0c780ac864b0c94350832a907b0164897478385461e0a41ac08121951dc604087708e23017c3884279810a09e2416c4932241163e24f858e9057020488648298d5640fa412c1bd22952086040912a902f0aac8624815887a3b32038c05900e101b602c806c80e70164039406f80b201ba03ac05900e905ee041817a84a7017412940998102026213dc08504f505f6041817c8817017c20540958102025222ac08708a9102602f8408881f017c207440d80be103212bc05d04ad096602e825884ab017412a414380b6050a09ec05b027904fe02d813e8283016c0a0413b80b604ea229c08708a5025e04080968137020404d4811896611d222bc08708ad203641a8828901720d440547df906a1f7a3cec8350f391df641a877c900720d440147c390821f0a3a6c82d0e991ff641e91248e1f20f438747bd907a20423d3c83d0f791e663d387988f031e9c3c047fb8ffa1fea3f7c7fd0fdd1f863fe87e08fb31ff43ec47c78ffa1f1a404c82110191f1641087c48f7720843dd48059042201238ac8450e291fce42288088f4b1e943f947e58f4a1f923e7c7a50f9d1eae3d287aa8fe31fc440b476f8fe21dba3b4c8150ed11c4e41f87128edb20fc3b6469390561a4a38ac8250d25004e38a80128e271c4c009470f8e1e004a889c0e100b2444a854c05d21514306080805b218145560dd9154a1e30194878505f811a417a375c6ab0dd511a604784688163022405846078d5a181a130c06504c109a6032826884cb0194132426380ca098a133c06504cd0a0e0468282a04f023481344f98d5e13e2210c067084105560318154815f022405740ad811202b2305c6ad0c151826356860889ff1abc27f44fb8d5e13ea27bc6af09ed13f635784fc80fb018403e46e98d561ba20c3c08b030d061604581848317022c0c5442380ce)) (q (ReplayFast.packedGroup 6 0x31c0128261072a0e3c044808b0d5a1bc445081af1dae2152450c117123a1ae494e92a30aca228448d8fa291431b8c41887d3068e228483988aa9daf3b5c77383411dbd4aa6044808d05354a9e044808d05ca0a6a786c3351e9a233c952887d254e3c3442d52a79e1208bc9538117111a0bdc182879910763c4a953c089011a022c0d7839505354a961a49142a5470224045856f025a06d294ec08901164a728a1c35311193c4e35c86e09ddb1b548a147f18ace485a3a2c7f10e893b961b0837e9dbf02240458edf1dcd236e35c86b511b53b5e0468ee51dae064c0cb8f129daf3b94044808d1dae0644776529d8ad608240d94f2b811e022c2b08f2a9e9b4a744894f2b89a2156a784c089011a0a72782c0171dc700941204edf9dc60c247828f2b03363b7a771c08901163d34784819b1dc53d3e0448017011a00943788f0ba3960a72772c089011a022c7728f4f03363c2a950c29b018e02f4178529f853a462e00b8025048d3f061878f519eba1b8278ac08f011a462a773c08901163b6676c8ee69ddf083c47a4ed99db23c540cb8eee8e371c6c4244ee79dce3d427d2cf5d061d3e8e1a388b09ebb1c8441d4f5ba2b20e7a47ac59b0ba10dee1bd88f5123b0d2c42ac34710a923562bd85408fa300cc037910b10410dee47a8023018a055494f891d11aa247401180c502aa41d447a80c70112022c1bd820111ae06bc0d981170aca1f44443c347110d1f46047808d05f21ae41a388a1116222ac264853109da1f4438a85d90c81246e29883471141235646a891984020e6a46acf5d20ea023404588d711aa3e8c19e8f5a91af0224045856b040606ca46ac8d70a6224641ad88d491af246c1ad88d69ebb02340458f5d1f4a0d047e0529f8112022c0af815b035d247601180c502aa23d494f820102be4a641a2891ca53f008c06281550112022c0d7815b25324a761a388c491eb008c0628155253a056c47a9299122523d6786885b0046031494e8157022e055483a88f5119e022404586b9036615942b588fd120613242989090a53b3c3442d8089011606bc10088e591ca0d34446529b8caa1a0a94cc6cb0dd13c361aa888c9dcf3c340cd8ee69db306440c98ed89de3065c7785297857a08941315137856e115a52bc04f0161294e5308a57078e294a22bc21d04c5103e24b83a7081e44dc22b529580ba085c387529381ee0e541755291855e0734868458d8b7e1632947c1d903094a3635d86f8a51703dc944c1d301a94a1e07b928583aa0352212c4a908494a0e15a82912503087c141527f83a60ae41c9837aa4fb3bf401d8f209087210c417527b89921502811c60120461b82897ccf319de44bc6765279882600ba93bc67924eb1c7441b51c5a38a1022939d0e50a8149c63f2872ea3a712a43834313892210cc8e9840c86170c2c3458312a4df11bc04b526ba21602528b2c04122c9499e04682bf01a9498e1378ef6a4b30b0c130475f8222406a3a0c05b0e8105ee0e1817b0ebe04f292ac055005d43f636b86a88f0b0a8c16c878521f949260eb810b02a910062508400a19306f48648140a48f0adc17742f381e202c2176c2f301820bb2847c361211d183e2b880ab036d068636386cd0342183c1a5834724aa4964923924912e949661a3834b068a1a544b4924f1695495636386cd0342183c1a2834b068e49bc36586c90d2a1a7c92a8b4712d22c442be836121c2211c42687d30fd21fec378856f0ae215945a28b4324ce2d2292ac349068e0d2c19a925524d6254292ac335068a0d2c1a3926f249225e44b889650afa0d84870884b109a1c743fd9259073e0e640f181f9041649542e4838512de14a415f84fb09f225ac2b69262a4b30b24172925912f549be5aa924912fd491e19a820f248d49b615c8384a4d708041cd839f05720e1405f81d903ba06c40d7816b0ae2010c058460fa4b6183a934c4ab0b69498e14d83eb015d49663238678a4971a54378460f8d9a1b2c363869524c6183c1a8834d12ce2cc4587835f24962cd42be90e1108e21343e987e90ff61bc42b785710aca2cbc59692671665492e307834d06a243a44b3460f8d8e06849318b290c1e4964615460f86aa26343668bc505ee1b2c61386c924961ac434a857d0c1e1bdc423884d0fa61fa43fd92690de1183e3658c270afa1ac434e86950c8a18ec37884510ade15946128c29098e148c80887eb0fbe183c40652698ade15c42b28c25184630a4933c4c70a4613ac808846d0b8d496692c8b28a4cb49442be87d11ab61bda92cc35521d22632927c56b0de10686363925924b6498c08b86cd0d961a540d08b31161e2ca41af835112ce04b43788b2f0ad6493c59a41a18d8e496492d92630342045c36686cb0d621a541aa834d131a2f14613812d05ee309437884c70aca15ac6148c2b0aee494429187d11ab61f7438a86f70c1f183c2855263986a0d3459f5261967e0d4c55c525f86a62aba92ec4b320b5496692c925b866a1bb292cc34706960d1408b86cd0d961b1c588896916aa2d1c1b0812d168a493c5a590e98ad643a292bc5db0bf94946263852309d9493e263924e83431b3436586c70d9249440d052558a4615f487085c924a71fec4265251868e0d2c1a28117169e2ef45c9897916420cd4100812d06c20e6c1cf8b850572131c1c281e1193a2ea4927c52321c2) (q (ReplayFast.packedGroup 6 0x468e15791a2a2df0a8c8b7536981ee4da2287c6b70a1d40ee044903a824703fc0915323807a4c8a49dc56312754abe35792aea6d7080c64e517181be45c2945c2b9251505ee080817aa39b00ec8e64279855a09e2416c0e91059163e0e6858e905700cc4154227844e4daa9a6c1db26994ce60ed9338a65b00ec99653038ae24c0a89ac1dd2269491e07a9246a2570784895482580b62092410c0d91041153e0ed854ea58b010c9625027857a409a008c61100214df625582c101a94dee25985c6a6f30d341a388e2a6ef082464e5375843a09829b9c2350bf94dc61a4888aa6df0dc496a536d8466495a8e2c2b704cd1cf60148019048d000e39e8003001a47129b5c31504c94da61ca8212a6cf087413253658cfa49d437250db8d4e0ca2388c04721b500460088710a6c712ac0f087050b6d4b2e10d92ca9ea71b4426b85a50a2d3bc602881328a1f149c263850e9dd33ba47788f52a6c3159c27c535f81ee1752988c6d70bca189a987c0f505e120569878ed1102a3b4a987d311261d29461e683c914a13b360198ecc8a9f044c2a7503b80c203b481d51c381da470a4abc95712ba0f344ac535d84fe0a729adc0df092a1dc29acc6a9221a4d5e2f8802ea6ab2ed49a9c34719293b3606c8ecca6a3076418c810b02aa476c80d84d725a64d3e3688516a69b128c2a885b6a69717cc22f863aa6934d249a58951046a25729a5c231046625da9a4c941129a08dc4a153478c8e1be4424879d10160c343478614a68b0adc13152b7810604040e190ba925b1ad42ed92b70dc1249e49689270a56248a496c5310a4e24b2986d30d0dc14d0e2b881b6a68315b427e533f8d321a54290533d8d5a407a99dc7d30fea172a391c7230ded45e601d9178a67315440c35337837a039c3a0531b8482182279dc19b10db036c79d48679d0e1bc2427c86d109e04744335319a6324c6a774c19b03223ba299ac69f0d4e0cb2994c1cb0a1204f298dd31b26514cce1a882d8a663158c243532f8e660252996c19b01b6025a995c6d906594ca603080671d92205476541238076065c091514d808245328bcc19b22f14c9e35184fca64b49d433b5323851e0262990c8370dc9162e2c587a50eb14c7e10b82528c27191c309471f8e3e1b9298ec6b70dc54c6e033930ea6330184988931908623b42988c43526214c660308ed2a24709b489153179086439a98ac1bd03dd4c4e3318708a62310cc801530f9fee10f47fc530d8e2a20ba005c7b3219e411c868800b02794c2e2f286069d7b1a8c34e851c9d673af4759462fa17a0952315c62f0d3a18aa984c56d242d4c1e35986f6a60b118431d53038156122a980c7050cfd4bfe87586e4a5fb0e9c22951d58ac21bc2008c011000e475297dc46b07fd42162ed85fa91d3131c8424895912a0d1c47452f985ee4bda75dc26b04da3aea97bc5db24ae1b0c85552f58d8e1b9a979c6fb108b21144264ebd84d63af2978c5650de14bbe1368ed0a5db019c03292eb8bca18b296bcf57241918e631b86390c4d1c463888254a29b037c0e381970a7645c48a692d6a5d315940db52e7874610b420452e5842e0ac412a515f8ade13da3e0c4bb22be1f323d4c7a90f814b8e2548420a5c317b432152df9ede09bc7b652dd8cca17b43135135858644d296dc47f25b30eac23452d781fe065c0be52d58da61c222a7c54f20354b4e2d2901aa5a3424c1304143838604040a152cf81de068c05652cd87721aa2965c2ab04b14b260e48142a58f158c22c91c0a58b03b403e52c387ea014430452c1869a2cea95fc2110ba54af60d991c71dcf041480d48f58fe223d40ab8ee6a57707dc64e52b98146121a95bc831100217ea95ac65b25671b3c38352b18d6a1b7a957c4cf246f1b6435446cd8d9a1b9a8bec68f0609452636c851aa10f1b4c1b8870a8d171a2c40285fd0d0e1a3c370908706091a2e3ca8837060a1a2c3704f9383a6499a7abc52f079248c249dc461091124e62f2860491bf1f1c40348dd8c0e181402a923691b7179c13e863c91b315ec29f48cf81560a6a443c3db07da00ba439c019229121be047808d22f91ba637488cf11191ba6374886e90e30b2433c486f910e2232374c88d0dd20d1c45d46e984a2215443786e9018e2234437802504c203143638385011a022c7c98f5706823e6a437c0c7004a098443b92a710aa21bc46e8871228624ea437c877011e0224046887311b245d4320886f05360a7431f85d9059208bc3228679127a17f246cc8db10ee236437088311002023c044808d22ea190449c829d0bb208bc2fe48d9818e0094130887710aa450c46f808f011202348ba88d905360a74164822f0cf2495c49ec8031039237e047808d0c8a18fa439c0c7004a098442a893d11be21cc8a1c2511f31233e1a38868911b21dc044808d053a233c44682f7045e450c48986b90dc20d54418885b0f2621f4952c1170609450e42a92a50dd121f6044808b040206ba43bc877228621f2956cfa71dfa0a1c7d752ab8fba1432952c08f011a1a7432050998d9e42627d1c2330c013d3625886769e1b023c04585650ab121de1a488769dcf133c2cd86d10a353b7e107839e8d271a4c76bc7d909d524762b884869237194c340485586f60cd47a692a51e1a215443bc34710ed215644388551143022400b808d004a091c14e4855a552) (ReplayFast.packedGroup 6 0x1852a71c5e529c553be3228706a95305dca5454e18daa5382a76d44f29d70b1413054e988321132a73c5e50c1153961979212a9c71064a2754e1883218b2995c14f2655517600d802d07f143f635685e521f9235626488d4a71351749c454df9a8a14d467a54dd85a252daa6dc35315b94d1e35f9346a9af0bdc35c830c99ef33dc660538995020d3c5a24cfb99f62d9c5d6852f171133ee67d93890a6a2d6267dcb5f0a662e0267bc535194d339e67b8cfb19ce535a6aed0031efe170c8044cf7a9b633dc6ae54db9a66350c2968cea99ef149c2998cf6a9b3107c3154d5d9a1e14946ae54d79a7214a46794c1b8d661ae435a8c1aa9ab12cc25b8b56a9a714ac5ad520da20a15dc90654d189461294a3354cf8d721adc58c54cd95060d3c5a354cba9962e942bb8b98a99715f42bd8b8ca64b12c499254c996de15dc5b654c7942e0d3c4fc54c5856a03c41774fdb895640d27bac0c30b653dce7b98fdb0b8a3dd27b9c5c10b7e3dca8d4c08b2351530e157912297c31ae435b8be0a983034c06182eea97f12ac38454bd8aee483480854a78ade529aa5dc2050739522e096948a999b15f466654b98b064c1aa5bd27721cd52d63238676a96718b431484a9083d52c61f78604a95f410c12054ad86a60d3456054ab82ee1512a54c1e303614d663679358a94f04b427f54a586aa27a257ac35315e9528e1a98afaa86f15eca1b54a1846e08d4503549f8dae17c4354549d846e08d4507549b8b0615ec6ae5499895e171a55dc35315752b161a98ac4a92f160c6ac54958a5a3562a49c2331459524636a86a894d708c453554658ac2134498dc05500a213f282bd05721013b5e76b880692ab255498d49ff846e08d44ff531ba63651924aac34d06aa25524aec35512b9422e2b8908aa91f0d3455e548d969e0d3c545548b840206daa42d485169552261e69230a90f0d4c5865485869e2a1aa41cb49069e2a12a40d481069a0d4c564548195220d3c5aa547f8d2a1a5c313547d84622982a3dca8106ae25baa3cc235142151de00d90f0a4731b2491c54758afa1bdaa39c35712ed1fce3f9882ea8e3176c35a902496431ad459053e38a622ea2903c60b0c0e0fcc9035117a22e1a123f0c7fb0fc21f6435e84c70afa4f8aa37c6d7065151b626b9228a8d70d344bb54698daa106428b54678d8e1c1a4aac35312a951964a8834f12d1518e35a86e0a59b0edc96654618a4e14c46ac43b9805a00741dc531b86a24c6aa2fc35312b151761a68353157d25761a9895ca6370d5c53d43b987720eac98d545b809a02ba4c2c5311309516635b8cd4a77348c49dc545792da0d445a1545586aa271aa29c6450d01251e11a89469acb360c2918d64a8a30f34828544f8daa189aa26c445009211326aac4c9098e3552a25c52713a151261638682a88f227c1a388f2a887510ca22c355068e2162a21c8530696222aa20c6d10d5150fe1a389a0a87b1b54318543ba7060d5488e5439869625aa9f9c5830a7d26b64d693f2a86f15f46aa5385a86e4e128fdc56d07e247ea8efc6b323bd50de1a68347184130c61a38c30a86b07641c0520d8fd248329e9c34727a550ce10192bca86314c48fb86e4a85f0d1459c542d966a0d145a5542b868e31a2a14c34d068e30aaa13c347186550961a38c34a8470d34a10c347185132161a38c84a83f2ccc1a28b48a83b00a480d541b84020e7266bc34d19ad506625b8676a82f0bdc182541589b200baa09c14f0a3150461a68ce2a81f07cc06a51f78ae220c43e991f6a81b0d2c4b9540b8fb2201aa04c6cf0c614fe61dc93f8a3c31acc29891e127c9501e4bc8351169d50169f5883390662122a01c4db005d50061f28938a7ff0ef430253fd8c8e427a9fdc3bd12714fe61d58604a7ef1a4427653f5826a14624d6c355069a26b29f9c97d06a22d4a9f8c8310dc14fbe41886e4a7db0d544f553eb8d76191c37b53e986aa27ba9f3c3511691339e295853519cd4f9626488d8a7c713ac285842b0b8d4f8626d86a8a44f136c0a89226a7bf0f249eed23110614f6e2bd9316a7b3015412347c981d61f229ebc01d048d4f5620c8f52a7a70d3461953d1846a1a2a9e7c2e3053d4f369e58347069a30929e5cb2f068a2d1282ac5cb20aa1b929e4c345167d210e42186e2a78f15f42e453c58d6e2e629e1c6990de14f0611f8608906720cc873528d8c8e4a329dfc1cf01a94ef602a829ea7770d544cc50c980b643229dcc831210126f6297853113794ede29785311a2d4ed61e49022a7671acc81253b190621b7a9c3d397270d4ebe1a38c76a75b2cec1a5897aa7571b1c3854cfb8a5e14c42918cfaa753073c10953a79c663a842e18e98a7434e849d2c35527470d1c4cc53a1966a4e7e1a58974a73b4e649cdc34706aa264a9c6d38d0b7e1714718539992de0d2c5975397869a0d541a3898ca72b1acc35c8b26a7272cdc1a58976a70f4e3c9c353918a62148c5cb538f86a20d144b3538d9c5e170c74e538b866e39c29c4c52f0a622d9a9c3c96906962ca29c2cb41068a2caa9c1c96b06962caa3e0c0e50f814af62b592bca11f1afc84751bb81b646ea87ac1c121e920f6072883c906b037441a4783810a1e0a8bcc0db22f1184e35d8612a703135c90552d383b64b4a948c05d25214dfe07081eaa4cb1af4932458d89261632189c0e50625)))) (q (q (ReplayFast.packedGroup 6 0xd3450a4a35946a285a066c0cd11a2179c6908606a11b0d3464e4ecd988e35d61a38b669aa306dc0da81f32035349e23790029a434a0c3424c6d8aea20ca537cc6d14de537a67bd42b1711337636c908c8f031e046354cc999460d1c5e1491d81562472654c14f0649327664e8cad199214bc66e4c9d99ee14cc2988ca898db34846a8852f1b1929be29985311a2123862998c3a819b179c066860691970bfc886400380be000a41dc83b069a0d1459e483ba84e2d4a414c35f06ba2f623c0c34717151dee2b2817f0ab51b2627590ff098e31b21d6d42516a90e8608381090d5103361d683a106660eb4066802b0d9212a441446cb82261aa2364c8d104fa09fc13083ad0bce1b2406683a1024a234413e827f04c20eb40158295250608fc31b8645031e179c35682850ce212ac373869f0d421b2c7cd87810c0a1bc49b5857107f211340b08169022a05dc465877b068e20ec1a68c2924e6309a41dc37d14de31e463585231ab91deeac5883b0ef6284c50e8a2121ca288a465cfb91f760e9caa0483b86fa562c3bd82d52b011dee5a3927316911b26364862c875b033401588d1052a08fc31b827f04fa0234322818f0bce0a141d0833705fa051c09283ad0186034433284ab095248041319227065a1a7c3588f9b022a1dec03e86050f020fe464e95848f0315bc27c477b845e232c3c0877b08991e06ab18a2b1d9a4f14ab4477b80d205a42ea88e104ee1dec3c08d5b107655bc92e8d751a4d2386766834711c2559c16a942691c355bcab6882f05aa356c61a88e10ded3b36a08956b2ad10eb609282fd003e19c487e81131d990e864688295250618dc0c78285074212a41d648cb8ae2480a1d0c8d1052a4a0c31b827d031e0a1433883a10c3e0eb64658fc887430a142f388d104fa09fc31b9283052a033433883a101f600ac0c786ad075a0df41308efd1f5e52cc7e18f9901ba140426d86a9020e043493e8f39012a0c248e792c89d9b06bc0ffc1ff281d0e860c789391f923ebc1d0861f11973f1c1d3958687433bf40c783ad04c218b41d084431d9a3b021d6c2fd21fa044c0878109064e06bc0e98380874318b47cc844304de3b02066c8d1047e09fc04680cd074200bc03280cb25da480436486d7066e232a1d0c5e711a209f431b9283052a033430286ad075a562431092d1221a0c541d483a1031e0a14ac3558b945a2d5416a8bc0aa833ee47de8efb1f76125c06f9540ab130ea41d0818f050a18b436486d7066e561e7e48fc71f5e3bf47e5849701ba550623784552a82026aa19c5710911333680d81ae819b234414a823f0c6e09fc13e818f0bce0a1433880c301a212ac06684a90c0a0f6c1d683e100fa3e6ca198ccd24521b34ac2cce7102a560e769882b1e05333635682ff199a1aa27cdc5650aa9333611f80c300fa063c14281a1066e3f1c7608fcb1dfa10cc41548e1999a30aa468c5e70d5a19042528605075640a497884689197018c7e18f991e720c2446588d106ba2382537cc13191e337c6c48a6f06b63e6aac0cb3b14522ee4591835d1f3709447cd557f868e3232abec10d0a3955ee1a38c50aaf30d7494655098af654226c3ca6d04a2361aabbc6ad249d55d604f81b2aae707dc06a809f257955c626f8556a78b49dc37090e7278955aeab882d5143e2884ab58a2caae32d544198b490b062d1aab7c6e121ce1adc35a8d6aaadb0d1c6408c75194255ae2c18832aad32cec5e08b5106ba0dfaab3c347193d55961a38a42aac70d3451ac347146955861288b0eaabf2ddc2578b64a1cb0d7c872541196a62efc16a8a2aa4bb50445e1483390664c1a6bdc34d197d35d6a4d86f69a4f35d46ab8d271afa35ec2be86bd24b9557604f82e30535008600a802100c2019c1ff844aaab7129c22655598daa18a2aabc5cf0bae167c0fb55558752108a1c1c2b9070555361e6954caaa70d4c5bd55518aea4dda939c6bd0b06132c93986f6aa9f030c2dd554d8792339264ec56b193a068c243554b8a5634d29abc6d50d5217bc9ab4a0786a6281a990c7cf0ed5210e3598842a3bf4c842fe4849a1c2477c4244adb8a5614c456d52aba55620baa43d4871785478e29591e2aa9301548b04a11945a0d4c508554795ce55161a98b8aaa87106422250e58af62354872907caa831e9c3985321900a4c82a9fc65b0cfd54f657c8353174d54ee20c862aa95b0d4c5d74b4ba95a2d2aa9cc0a726855216a569484a30745540dd80e92305203617b86c5101954de0bb81b0a5af14bc96b5493960a0d4c5db5479a8f20d4ca495479a8f22a42a9ac52328a154ce2ed8826aa631a242a04ccd8af63332a97c93d0cf94b5e25b92d6aa5b094430a552b82b6057c0d843e387c6529aa94c5ad082e1462a93c4a30b65542e01684e09577542c55d8b40aa170d34a8555258766109aa91c51b0a3a129c2db5521896211d2a8fc2c525a1547602a8240aa37030c2dc51e38d6e478aa8cc0d3058254629b2c2d526c954668de85b30e1953f6a7e85c6aa2f1b3c384551589b25102a89c4d908260eeaa88c2d10cf1543e26c86a8aa1b0b449b2550b869e29f2a84c3c5095e14bca83d07b21fd541606d87332399540e3f587d521fd540619a9030a9ff15f49f554fd8ff6208aa7dc3bd21fd53e64438604a9ef0f1482954f58ff64deaa79d4b524ea4ac2a78c8371012) (ReplayFast.packedGroup 6 0xc8c92c4011893a0042b39c5072be959c606c8070aa633e2c7d7826b1f311bde2bd8d5b0fce54c437b566fabd21c2a78bc3c70bf53c3e7878e0d033636f2787c197032236fa76dcedb1e1e064c78b4f558336065c7aa566d94e628ac11b8a0eacd708c41198bb4a4eb49d433e4a9dacd62c7c1188a9cacd708d41198a76acd300dc037431d84ce098c18e9092accf0cbc42a511da23a25aab32c5672355598e33382810c79598625192d8875f0ebc1fd565f874e125c205565d806601bab2dc6b716b52fa635c86b717d1595600c9654acb30d1c55a565783b60612b2ac02b07f5232e016802b11951eae3d5873aaca7011c3028246a2d703a48b556518e7a055215ec225057a0982b27c0f5056e0bc2b26c4a10762109ab25c49f092a171ab1cc05b00ba0c428b4c3112c72016c8b4564988c23d82325c64b0afe1bdab23c2c504cd59162c985ceac87083c2cd85d4ac83053c0b9563f8aee1722b1ec48f097958ee12e8240909314ac42445ef8bde106c3165639861a0c440e4813cac6f1b4438385a52c6b128c23456338d4e1a8428d493d8cee24f42fd5631990e0d84607562f8bda18a2b16d01509ed58ae0fc836f072d58a62338554ac4f136c28e5625865e08041cb562381d6124c3c5562180aa566aafec5272bf9587e3088fc6ab9320043e98601060613ba38dc6bf0e3641f28c2c1cf03090cae8c2832b04f142e60e990b8aa4b00d407f819101c205f4ae4806e844f089c2139525005a0c74132561d83961414ac952e789364b9ab0dc497074e1022115c283045618eab0cc5e70c79585e32a863cac2b094430c47b98fa61ee2b02c1bf2c09584e0718070a36309b48d85611893a103407e81c90f66411c09e560f81c2000a493d1f1124d133607e84cd0a195836228863aac171a54978560982f24412b03c2f90619142e263850aac0b03840f490d500dd580e298904cac03019c030844cabff1c744385275a4ea1b8294ac6a50d3a0ca28d8c037252a46c2afed081245b48b44185327a64e1822afdc72900dd57e61f48938abef188c9645433815650ca8f8c56f23e140ee0f0903aa647037499151cd81b64732ab8c5652ae148ee2b0923a91eb159c47a471780b61c5a005c05b001557d60de959280db10e401c806e800f01b40038254abe7011c83f55f185c60b7406a45d38abe174aaf7c8010c0119be367866f0e1157b626581790a8143be0bc90eea3e70844af4465f8cbe47caaf5c2bb250d57a61ba837301a9579e108839c8ba716542e955e583ce1722af1c14f02e157862bd907ca79f027c9e755df8c7a409c31855dd8112023c24455db82a21474ac6851aabb3054419454df95fe537aaebc14f24161a9c912544f883a1974a2755d58d3e1a8408a55d38142121aae8c0ed0161573e2f483e10c094f262b293c8ab9b0d7459555cb8d4a1a7419355c98eba1c9aae3c6210d51571610491c6ab871324277549b83c20e029e4cf9b0ab647040ed80d49f6f1b5c3164d5789a2135480d4ce38ade47f260fc5eb047a181a468d49b1aae4f221dccc1f19c503367db83b91212179c46880cd2b834a0c34155bf8c6e19faadec4d9077556eeada8cfa8197022c80d80cb005d543e36c950eab7308fc4845503aa064f92adbc241043a3372adac3472add56ce1a28a7885173e2c77e828b1f4d56c61a38c5aab5f194c31e53e18daa4f8202bc12b00ad5076a0e8282ab37023cacd55ad86be0d7454955ab95fe48daad4c347184d569e05e80c705d556963159559208155c60c09570a46f135c91b54d9aab253628a8d1510ab1567e069959eab470ad415d863cab43179c9858653250618f27dbcfb723f94bb62f386072b3a4bb2859c0cf21653ede2b8856f1f6e2422acfc0c305d50ee635691a5077145c601f917087731ab4378820123d60ee27dbc5e711ba3eda913c1d920350ee62b88909077204ac120802d0bd60fe430243b98aca15c44849227035e475c80d81d9073a4a0c1dc51d78052475aacec0550c09566e1d5802eaadf55bc61f853318c155be298956ea8230d4ca0850d78692435aacccba3068e320aacbca5f04a234faacac26d2225564e07e813c8773179c31e86410cae0ee4234559185ca0a7aabfc349150d4f26abf8bac876f0edc23443ad875a0d349e44b67995a0d345b3554f817e553aac7c14f19ba48941618262ab1b129c210558b865a0cda939c6ad25e1489eac5804d24e6489c12085eb0c09307e651835b183d3ede2f392110c82087ca134fb588ce484275cceb91f6a10bc7db5273a4e6562e913860aab1305fc2ab4fa58d663e948404be78dae2bfc354482990522f9aac3cc8d0afa31daac2c349148556065a28347184955be29a8c38aadb2e04ab5c34718c155a61949563821e1aa2913d227009e1a1407880b12a8315c48fe54df8db24f82a13c6410cb20a0a565cacd0a622b2a976c5e70c8244643034aff85f64bb2567cacf15fe14bc572542595560d1c5405411868e2abaa07c337278b051c0b6536b89ae3e6a468c8d10c794bb617e802ea5930b141315227a44e49ce14b86848e471acc3914c338d1213aa5f3cc3306c22f9a92ec4af0b95355e2be8d56a44f013c05592269aa713ac87f84c71aa507ce0bf81f30361489e35686070bd246941fc52038db2136c17e86a8a1cb15bc80a802f025213e251aca35068a)) (q (ReplayFast.packedGroup 6 0x18c34a8699071e004428b894f0532252c8e991da929f1ab4b6c871a92974f3c93382988e3752845358af880230e3c1ac822f2492075c085837b00c604d434b869b0d561abc2ba851525a64d4414c8385226a030415082c7045a00440278a57005e0f5c38d8a6e8023389c7268e891b5a39fc070843504da00422ccd24902161bbc2e885990b22489a187c98513061f944078d39061e5afc08e894b13da08d4b59494b8d5616f429889ed046a253a187c6ab023a0c3c298943e861f0bdc08e811702da04d40ba89f70d7243547a8894b061e0d642cc49f785ee1aac09a86ef13ca17441da85990aea5bbc4fb50d5822e05b40a682f70d5605d419b838706f6047c08e8063026a1ab434b86950d3214cc35c8f51061e0c441ac824d04a20e742cc89bd13c626d41218419287a44ecaf84d39901e1bbc69c85310bae228a4c2c1170fca05d4197816d029e203c35589851c7714c41a68cd2930b045c3f28175065e05b40a789848eab1d5453249858dde175cb6948df88f6237c3004983901e047408b87e502da05d43778985249254ac4c145998d560cdc1ce814d02920dec03186ef0d5a17442cc85912be2536c80d952b269134fe14b8242937b368470e96051c75261635589850a620d1c5ec4985822e05d408e86ab066e05b40a48985070e047c37789bd0ba214547198db71d1e038421a806f21aa07c2699c26f002126f627284e90d5a1aac6078c112dc2304a4c2c6ef0d563bbc4c2967725a65b641a38bd0930b26144c5480f822e1f940b68175101e26f469986af068e2f2a699c6af029e57d24dec6af16fa053c58b480f822e1f940ba816d137a203c6998063026a1a5435586af0d320c1c19b837b1a7e2df45c4814d0a2e1ae42ba86e1105e356c3cd96eb2b2e2e2c8448361165d565e1ce86af0d5a2e0c50e86950b5a1c24af896e72b2d5bae35786ab17121ae41ac830f05f22cba69fcd3f0d561abca1555978d5a12acaf88243225f390c2e28e1c9a7f0bdc08b87e502da05d44de880f1a6604d429a86b90dc220bc3cd83110606093469f86ad0d561abc226912ea9b71ab4af88d438486392269fc6970d2a18b2699c063026a1a5c34a86ab0d5e1a644948d431a662e040a6814f0a2e0cdc5fd82f70d723d44188830f049a565c1ac943d073a12ac69f480f937a045c3f2816d00c604d40ba86ad0d561abc20196eb2dda05340a7833706f65b646a18d3d17022fec35c82f7101e10747a8830f06b20e7469fd5f129b5203e69f95970bb6185c18887218e42203ab77c3590e355bb635796d91a655bae08b87e502da05d437786ad0d5e077c28a96ed2dd649240aa952b0e7a270470e81911c1d5bae3578b7d2beb0cbc6bd49bd937a1abc5be834718b949c61ce8336937b045c3f2816d0dde17442de85150fca38cc6db8e8f006a038421a806f24e214da3f2c6ef0d2a1a643f284e91c6639d474381611c16175c74c95f5037a17143a9876722d6063c4da88a3088614724dac6ab0d5e33ec08e89bd13ca14cc4da47e59c665afc3f296eb2dc95bb635686af14ba34d411a8b7c8fcb38cc72496e9085239d40b08e0b2bea1d643f285372dd7171474c56e98d5a011c123821f04864b148ac829a8fc71eb43f156e784662a02b72c6ad0d5e34f452f823517015b8e19c8540adc31accae493f0ad830c0ca384207ad7e074410396c0adbf1a5434c85a702a6146a855d0ab0bf55b0637796c101a95b7674380552d855b6e10b8255854a09524dacceb023a26d2b6cd38d1c5a17042e28e96ad7311fc1ff49ed8d5a1aacb5c89ecadaf0724ac956d5971e5b4e1a68cceada311ac4394d398d5634e2b67c6ef03f616742e84d39972e1aac3578d39023a275ab66c5ad233d5b2e35586af19f61ab45678237276f35249db8d82ad8b14ccb6256c99a124edc67651178cfe445cb5b86950d3240f406a96c78952145ab62c5351a795b0e35686af2241074634a869903aa074428d56c18b32173ab5fc6ef0bad5af6b188d84ad771a5434c814d0a3607540b656b98d5a1abc4e3853113c15ade34a869900c6019c28e56b58cfe12a4226521d8dde1a1490e85d6ad67288c08e894aa27712ac28b4c9b8dde44ea5ddcbbb068e326ab58c0f50899248e37787a3841a175a1b5c75706121e8c1b548a38d5e27445c7811d1a652176357892310ba047445156af8dae0cb2b56c5ed0c7954b6361952cad57195433f4681ac8e471434056a99f323ce41848fc2ad4f17b4331863cad4b11448e456a38d5e4692318c2bd0c615a861d0802ead3f48c49d8569b8d5218c4849969aad3b198c313569b85860c7c1305699805a0982b4bc66326dd5a562b683ef09ed537ea6f802eabd712acaf5552faa5e1802b49c6d10b5e1c2a7aec3610d723e147ae90e6a7730f149dc56918956128c8e456078d9e198c3144f9789ae0eda7c2c2512c0d3ace7c28eb31d5d3e167c2826f04da3e227c2cf8504e23e5ab47c1c3038e3d22b46c21d1e5d5a2e26796898db2053c28e51d58d5e4752b43c57b260d58b635b857720b11ea62b7962c87ab0e9422a87a907a9574602195d0ad0b2ac453c823513f95a0e267920aad031fc42b395af80a613da3b6c5ed2b5d08e63b987750eda1e3c11c567f8ade13f2b3ec4cf09ed59ee32386bb20b559e632991c8acef1bbc0d84f59810a020c7ac5675843a) (q (ReplayFast.packedGroup 6 0x57c7458ddf1be200dc8934e8b806a00448938e8b0a0e381a893c0e5087a1304893806e821701a4356873d01f600a40b88147021609847098e6f1c7239ac7368e4b0106039421e83a72361197603486ab0d5e339c214865d0d5a1cf434d86992d9604540af96d39c72503c6f356cba752063c0d1882b1b723704a07d69d00211976356873d0d561974b4e940f1c715abe32e969d1bfa141c71f569d8d561abcb57969d0a4614ac5c4569dad5e1aacb4e96e4ad5f1ab435596af2dca149c6c1823514d95abe35686ab0d5e148c29587e48cbb1ab4008837b1bbe37c46ee85c50ea9051617380191b6e01f4172801f00460b7c33f96cb0cba03540a281b90c1a10a407d8e9909ca382c183813b0eb21edcb5786231d1e124420685071d3d5abe34a869b0d325abc19481d902ce0452b65c2e505be0b9c6db867f003e008c01486950d36098c2728147065a0ca4705918102ce3a846fb8e9f2d6f141400856b38d560cdc6d4569d8a4e2eb225ec789097938ae237819b1c55595e94b91370539139635584e49e1700b400e8f0aa39f473c0a055f59d3257d421b8e9eabeb10a4afa92c5114658be7439605809e5b0aafac67f08521bbc35686af1d0e0fdcafa84870c6e0a72afac6ef0d5a1abc1fb8055090e0eac1fe406d81ca59a40368e3cabbb194cb1755cd8e82002c0078408ab2f3e2c7cc826d1d81562e8e282bd0ed9536e0fd85d4a4c707ec2e84efb9df6498c75352dfa5be3aaa76cced912b552861ae835f17a13c6e2db90ef01a93aa678f8ea904de3c6aa1fc111030950f650b89ff149d501e1a88345131d4f069e08fed085e3b429e0c43308563b1a9a8c0f525c3012403e52d3921248569419174a35311f42a3966091270d141a38892925f133ca484929818e02f4044808d05e20a6a492c9250a4e14c44974925924a14ac49445cb8966172a774c4c70a4e13b276dcee91db545fe2b683ef2bb945461f4967ca27715d48434485811e02241f28484a26b4fec82850ef81920314047808b22a143561568716a11b4aa41204e89811e02349704e858d421a943134e7fa2fe18fa72cc08f011a190271dc19303d536b636785ed2d39157626b855c9af700b401582fe8c6317943184d43805613747b096570aa934fe100812d0c1d116622c85930aa934e6046808f22e934ce1fa93c094d70a7407880ae93ef17ac11e921493db16948a549bd8d5a34fa451cdb711463a624dad10b1041217642e8b88924f10cc21c89269307116c31d494b8a36129c28e4931811a022414d8876924f5b7474748a388663a3a42ec3cd16f110d615e955883a30094046801701123c2c43b401183a2004473a41d1886a1aac34c96b710ba249c498401193060c3c21a8011022e1a5434c88a3136a074428e8417129526d600888a3072a10d4357837b1af610d41bd801111460e543558e3b086a004445183952da90dee35586af06f62df24c2c4170a39253e07280e31cc1228e008816911460c3c3558db71c16399401a80fd01c6253a4c1c8a3086a004435786ab19f6260c4da83551361260e35786ab19f60804846494b8dde4da407b91a91295253e03787250e9e5b5c09f8e7d060e0e4419b494b8d2a1a6c355928b072a44ccac548a3802239d40b48db7087a3a62407c0fd027d1f966a4823514c510d621a80110406083c9cb4599894612ac31d44e5866e39d221ac30f0022080c10786950d3210d428d859b0b221a5434c851b0aea1aac3578599168a2d4c5aa896916921394873883121de2ca22ccc6ab135a1a5434c851b0aea1abc2cc84e90fc9166634a86990a3615d435785990fcb2e2c98b835d165d166634a86990a3615d428e86ad0a66166420c8351280e24b44bb459996d2573498b44358022080c1078b4706a225c2187c01102be39d2008d6bf0022203c08b87e502da1aac187814f06f74e445c7430f822e1f940b6837b0d5605d419b880f00220c3c45186af19f613a403186ef0d5a252c6db8599086a06dcb3b860f014a288c5c781d704e2105c20995f107fe397a4a5c7e50d560044357844d19f5228e35686ab114614c45da8a2b04662a3a451c6ad0e43288c5d38233150d0c3e008880f022e1f940b686ad0e420c3c6a147218dde1aac0a793910bae2e3a187c6ef0bae1f9435580110d5e33ec22686ab00221abc67d81170fca05d419b8387101e13a40b686ef1b6e00d42cc818f061e06da2ccc011022e1f940b6880f0d561abc67d8435163a2eb435c86ad174e100c1bd8175066e018c09a88a32d66053420b84192be22ea41ce82510bb60d6430b8721061510d635596d90a2a4e42187c6ad0d5e59dc30780a52492145420983ff129d004640784e9022e1f940b681750dde1ab435586af023a047c4c2833706f6260c1c3830f036e59dc92485990022252c307809f014a10d428a894f07520ffa4a7c6ad1c7a3a147138dad052e091c0e08e5f043a444c1378e4c886b018c35686950d32145c4a78e3d1c4e36b473f911b052e091c0708e59073a397c10e8435054646047268d331d11253e1c386ad0d5e0ffc1fb802d0852091c4de838f26a20a624a5c6ad1a8500460b696772492075c08586ef036e0dec3558175066e018c3568011073a252c38d85312d96113428a894e92971bbc34a86992be2406c2d185550942145a008c22f2492075c17b86ab066e) (ReplayFast.packedGroup 6 0x1d9c3a981c282af06fc03682e50d5639d419b8307006e16f4b4e96cb02810516183815b063637746f18de91bc203841569122816f01bc17286ab1cea0cdc1838015052601b403486ef022e05b418d80b70bae503a05bce2f1cb6394407082ab224501be17286ab1cea0cdc183801505260224036801f0dde1a5434d82e705be0a14339816502be01bc2de81fb040605140ab832d226612342e784a71d16382405b8e7b1d2a03f40728e5b02f7021486a41578d2a1abc18b90b91e16213c945859f233d05166f18dd9028a46146ed414584320c1c86087510eae1de4125827902ad01be73a86ab05ca057c0b28337060e0054149806d05ce0a140378df31bc63764b4e8219028a063c0d18ddb218205ec3ab83410496055e6f48317234e37820a2d369275206e40e98ddb028237a4039c7510ef209e2037ce750d560b940af8337060e0054149806d05ce0a14a078e5b1c12086407e80b702761d443bc806f26d24ea40e98e1904f239ea037c2931cb61a5c16f82850346386413c8e7b2c2e42e2010d5f500e500560368037045e007c17382e5053a57d400a80e500de1c943a780211b92055c6dc86ef1ba60044b4e85d704061aac19b830702be05146dd90c11b79055e3558337060e1bbc0ad81651ba636ec2eb8def1b7d008600a80e52bea01b4117829d050a1f44237815705ca0b9cafa82851056063c00a80e500da00dc03787270e6646d43e887250e9e08bc14e8059003e1bbc35586af066e0c1c010872f0266056c0b280530bae389c7418e031bdf5a740de81408e5f57d4142801501ca1f44237806d045e0a74adf8dee8043063c23580810336065c0108e2b1e1e4ce49478e311c4a124c0e686370ffa0acc71a4021811a1ab435781451c2a38641fb80112d3a008490e4145811a4a3c0e793a9028a061a0abd5bf1cd90056afa806d045e0a7400f86af05ce0b941428e3d002a449c09980531bae03643e8882b2cba1c940ab928f1c36064c719415781b2020402c8e791c5a1cbc0df81931c2e18dc99c8e9b1d2e0acc24f87fc802b05940ab9199002a449e0c7882b1ba100563578133002a014c89351998d2a1a6c19382bd1c0237247338e4b01b20c24a6151278dde074c93382131ba2173c06c87d109461cba71ecdf12bea01b4117829d003e0b9c17282851c793c2e1368e549d23141c0084e3d811a3744415818f0336065c7168e17251e073c0c393a91cde051637786950d361aac19b815f065a5914899406dabea01b40a28dd69b8b01541ff406d9d32051403682911e160a146e28e3d1c8311cc7434e3d81ca1f426e2c0e50d5a1abc02a8dc49c2703643e8472f9d2211c4740406d9c8605146e080332bea0364172806f0e5e1f3c142882b031e1f44235806d0d5a1abc173867308de11cc7208e3d0756384c1ff8e3f00a612446ef84c1032e16f49d48e0e9c27019c0a28dc100660a74046806d0ce619fc72295eb1c8e124c2df91269b97012c099494b809e1ab4357894a80db0b7c172806d01c2036470e90f31b7d01b6afa806c9b8b4bec3e8406d80da007c3578285028a384c6e28e271b9620ac0c7819b1de237aa6e2c6ad00aa091c10e82150d5e0a4478583ff08d6007c14291991de21f446e28dc31b720aac01a806f0e4a436413d5199850a063c4158dd6a18b12340ed810a9c271abc70e8e3d1b8220ac0c7819b1bbe373e029813292970eacb5c406d80da051614b8e4880db0a1417282df028a00e41de801f0dde1abc339848b00da37446e0843905223c2c037872f0f9e20b46ea91ed0956252c6e784690a7215446de81b3037654947788db8929711b4b1e406d803e0a14afa8039129601b4721494b80721abc037882b0e4e063c0cd87331de246d46f841458072387471690f3087236fc036c06d236904fe6ec91cd1b75042e35682e70f62431c044929e80db57ec39a401f8d5a1aac17286730e7a05140858103020a007c19b8165060e04fc7228dfd1c1e38748608759208e1f3c3958e4301c21ab4357843d0b8a01b4b6884c2827f042c00f8165028a431435786ad1c2621cc00c802b07fa1bbc08586ab05ca007c0b285d7085211ac19b83070206051407d8673129659a4b4e87250e5e1d3c3e7813f1bf6381c2e284c29c27051400f810b02ca43147098e86a18b03940708e2c9c270b94355801f066e0c1c08581650206051407d86ef129610ecb3487250e9e175cb4e813f1c15252e17286ab003e0cdc183810b020a040c0a28e192bea382486296688387382c8608e1a803f042c081814505ca0b9c356873d1c7200dc0e1801f00461ec44a5806902e5252e2468673024a084c73885bd224e39ba0e1c0d10216040c0828e130d5a1cf471c814500520b7c8d181e11ce6051400f802305be00a408581030d5a1cf471c81051c26468c9458e2301c238040e180fb0056252c392872b0e9e4664994813d032639ac2808dc9084e0a4c3b651998386411c3b08769027a46640be51a39c021a5434d83271cce0984725826d042e468ab65d0470e565aeeafa806ea71757dc33f51b1895219fa4a5d5f52cd1042e0858e9e816f0c1c05b80b30392448c73d83171ca11976355938a82170514034801f00461a5434c810b2d7605244a587b08217051417382df05ca19cc356873d003e008c37782850cba16f42eb85cf250e129c251848d0216))))) (q (q (q (ReplayFast.packedGroup 6 0x571a563c7010c6a1aa2560c7070d3a18ea55fc6d704ba18a2552c49505664342551c26f2c25002e0058408952b42c403a484f8eb21edc206482983b61c2a3e8c50908191f3614882ee884f12a4213415583ba05523e4c1c90e711de603283210d524434087901509c1102e191839a874f0e9c205477784b21ddc0a1475d8cea1f223abc06101ea03523aac1bf054e1ff239cc085055a4342129c253215e01d2397d10d24a91976061807c8987039403844c1a8ee01f225ed1a90de110be04f81b68773197c341437b86f63b142198fea86f710ac2178ece865727bc1a58c968633133c28d430f99b214c466142e780e60d241a78b28834f518c3f981a685bf305c670835b192d09e613c8be506c230b213cc35f06ba2f4a125c24b152a2a941b08ac8849756b4551835b1571086641483b883f7405c60b41c397c60d8461541a78bb6185a0abcb0d160214c4573414b89ae146a0a2c347155104fe55f8ac10a622b1a085caff244902de2b2958880e70d341a983471549019e2b88482803f00b4114860707fd005606f846f091e12f404a4001802a000400f8d9f016e05940af8d991b66366c00885070a0a36bc6da806700e502de00a8da9003f0b9405b865d05ca1aac05b83370002388c0ae8e01003e379c03080110a0e14147358e7300e7075403940b7803e018400086950d3602dc0b481611bba38bc6fd813f0022141c282832d1c5238c40f08072816f39c400f8de70002388c030801102ba000471186950d36380419385070a0a074c7358e7300e7129c085406f9c8a37f471f8e911bbd007e000816702c6388a000c015003e1aac35782e705ca19cc0008307066e5acc030806f008a056403e81331c0210a40c7865d037a39bc07485c522d61dac3e7882d034613042618e731cd6123424a848f08d6042c73b8e6d0a3e0ec432985a7084d01be17286ab00020c1c19b8de7050a01bc6e491cd0e6e1da40cd81e30dde1ab473780731c0219742eb830f2da645ac28081b92ca101ce8e687370ed2066c0de916b0cb901be17286ab00020c1c19b8de703c61bbc14b8e390bae503c32e4001800239d2021c6530cfd000600081e3002a007c37786ad0d2a1aac34c82e5066e0c6c18b80431b3636cc0b68dab2d1a3684037965704ba175c6d8938b2d3a171428e875506f501be35782850526372c6d281a7043201cc6ce404382ce000417286ab066e0c6c0a28dd9037a0c5c6f48df300ca078c00f86950d320b9c6f8806f0a02146c28e8141094e1d443a9810b0ef21d743b381db22d6376c0c981011b720a4c02180b71bc60854195414582ce1aac1728001066e0c5c18d806503c60a14339813f1c12055c73d81bd01fa20941498297258a1d443ac8e5b1c8a10a43bc87cf043209e470c8e9501d220b40bd90c51d3904fe0b382e50d560cdc18d80110a0201be37786ab0d5e175c673807900da5abc33f80638952018a036c6ad2289018eafb8623005a109a000c0150d2a1a6c35582e5050a00046d18e511c960cdc0b38161065a37846ff801123a214146e18e53207619fa000c00100da018c17280152d66052c085848d029e078c35586af050a19cc6d996bf19ce10a46d880e90b8a13046d487cb02b61ccc6cc91cd281e365c14b8da080db00040ac81611bce078c00082e52d7e058416f8e71050a503c71c90f30522372472b80db033600ec39c4001838601bc036801f05ca0a1433981fb0002051409f8dcd1c0a47446f6413f81d2068c3e687cb0ea61ccc09f822d837a141c0a040018d5e059c0228133031e37247008e6b1cde06f42e28001237507ee34a869b0cba055c0b38328838701bc03680150ce6366c6d78d97037a036c6d9850702821d643e78db1034712442e28431098101be00a8db70d361a5417286ab00da01bc19b832d02ce0a140ab81e30dde06dc35586af0bae05142e281a31b7637640cd8011138a149c4f241a383c61bbc2eb8df700ce1ab41738285281e47440088dc10a0a462c6ea81e12079055e6e98e0923a237ca0a2cdd11be24744703406f83c6005437786950d360b9c172828506525acc6e48e0123a2379c022807d1ce2175c2218e6f091639a42e2847317e501b60f186950d360b94037806d0d361a5c14b8293045a1a5435582e5066e0cb433f801500ce007c254810b03b236dc05bc06701121bbc02192c502ce110c01796770762120c8e1406f85260054172806f1b6e39747058e991d1e059c04282ab037a03a424880211bed01be34a869b00db0ca4272402181fa1c5a00ac02101c239d417286ab066e02dc18c8317060e0054149806d003e57d4b3487250e9e42f4037826d21523972037c6af1bfe20948608de11c22069c6e540219cea0b943558337016e0c5c0378307002a0a4c03680371c42387c13690a9217a1c9401040b7802a0a4c72e801500d21aac1728e7500de01b41498337016e05140b686af003e372c0d38307050a08640d180e102ad068e7128dfb00e638320abc0150d560b9473a806f00da0a4c19b80b7028a39f40368219002a01a435582e51cea01bc0b686af003e372c0d38337060e0a140ab8e091c3201ce03990c082af01b410c801500d201bc0b686af003e372c0d38037050a055c6fc82790f0e1ca4b5d4157837e005403486ab05ca39d4037816d0d5e007c6e581a7031e0cdc183815726fe) (ReplayFast.packedGroup 6 0xd1c63852fba5f64bf6598834b12e14bee1aa834713294bce1a38c5898171ae43598c0a9afb23446be52ef824e04bc0174e3b837638ea3f0c5250fc11f4624d87d0801703a400541a381d2068a6a1c6bd28e924be357892e88bb11746a151ed819e47b2973c49725f94b6e14994c4898303d426042e7850a0b9a22cc55f08b14afe2f69606a56f17c4b3152ab81b2597294fc2e505314a3e01996708bdf1b542f745038a064b9a944c32f2c554a162b492bea3eb15848fa52798da25b320ebc4cf2d0106360eb818ca4ef0184af9525585fa55a291ec05b256d47b61b9951883e715940f951b385f6527a2c5c58b2b25436e82084869b7f15446df507f80a241fa71dc0db1c753f961328263060e0a8438b40b1852e02c27f1c1f9072d3b262b485d69d871a7c86d437ba7820dec761843b086e3b22761cfe3087a3b0a1bdc37b1fc9469e1f28482a3470b0c1334fa18bb6149c7d05055879a14c4b4f40678a7e1144033438d871a41528cfd3dd0dc9466626391f6a30b1c74700517d8bb654d4a058deea2f715f497950798ade41e28b1c39d059242e28b0c36127f93e163618f84a2af0ba434251498cb64dba875d0eb263944ce2d4919ea24f15ec97951238ade59f27d0cfa120a1133609a8520832b44140ca963e8243131c35b85310dc6580c418882f10721f4c3ee87fb1dd2414428684cd0b8e01040de812101d21d348ab50f780f6027c07c50f3889e458c22650d989a247c286ac12f07d613ea186c68f0619433636284052c29431695586dea17349dc37050b1899241cc2a081172a6d42be8208482a077191c1bf501788321b5426785169feb14cc4204fa58bb654b27d0d40b0bf53e361bb92d49edb14cc9dc437b86f63fd2787d46522c13c2e0889184847309ac10b828f01ba00f411c4ecf8daa1472765c1c1037e210a4d7cccb023a26ba762d1b30ab13aae74d80d50b5659ba74dc5a9231d3a5e9e4846501aa3a462d380b69d17198c8e44e79821a0bfa73bc5e7019a39ce1f286049cdf190431d82c10ce139b6323893c9cd715b427b4e698bca5242661c32706520b0c6614a5394a61c2a55bc347156d396e0a7909d1bc62bfcadb4e5785f2209a729c5a51017135c90747ab903a202ca9647998f320c1223bc4b501ba11da1e9c03f07a61eac04b4e4b86664a6271fc52b263938f61ae90e09c6b090c88f824694830d1c5204e31868e28fa507d585141d38aeab38bbe9c533114713c34716c9389626386b72121388e0de81ea9c4306f48894e1f8d4a0bf417d94f88cbf57a4b49865e9c331b3c2cf866d8cda1c1a52cd1492452054493c4a5387360e64af58708831706140c581db0aa929465288a5314b10ece1d9841e94ab00a4016945d240e0ff2529ca5314a20f1452a4a5194a2294a3f1c65526dd0036148800c8a6f126c2e0850308121f8c29b4e178366012c0d84e1580a201340da4213817a03141094e1182125052706c105030d02be02580ae9c0f190414e84a525b536364688d8c8b2f165c05b4e05805a0a0c160934a9c0717d46d14e01896619da6ffc8010f2645f42fe4dfd9bfa3dac7c885c31f1937f66fe8dff04da3db42e18fa09bff3aac2e18ed49bfb4bbc7ce4dfb8caa1c226fcd6790eda147c31c4df18dc243dc13a46598cb245ea6f7c3cd0bf537b61f893409bd3133c90b968b09ee04bc093841b15fe4d62642cc851749378e028804702e1376e7e18fa706823d7a6ecc68909d9375620c92ea9ba7159c2eb4dcd86e246426e4c08f09464a126dfc1db2a4d36f634f86a7064d36a6964863c9b4b0b941cc437b86f610e4765493d8bb624f21d7d211075e18ea397c0650e5d2fae26796948f430fa491e84fa8eb71a7490443438c8a58620bec4670c7504e609c869f23e104e6ab68da502fa04e41a1869d27fe57f21a1cc87068e2e9a0bec6d51b7a31ba09cc6b127e22fac6d2818f0d621e843e98db52ada36a417c83611b7e149c26390811f4a210c84f8827105e04e409b85830bbe1e6c18682b1068e3ba4afe83d102421d2486c875b04f605f41a14dbf9b5236f636a8347171d36a636a8db52ada31bc3e98da9155e149c3e98bf30fd236942638c7b18a2160c87f853f077a1144a194da98daa31bc5f98da918a136d61a98daa97d71b5c5f58dae97e7149ca284beb8dae2fac6078da521ce20c43f487d30daa300cb518bfb0a4e51446da8bf29b730ef49814db58dae2fec6d48db529f630326dac6d70daa300c5fd84c71b5236e4a194871ad5a0a64322887097d75a8c6da86d717d61b546d290e710621f4c601869517f653dc8148bf29b7704943074db59b4a439c41887d30dae1b54601869d28022fcc6da920917f536e6606845127e536d6263852709d60ef41e68605181d36be54d834917a136a636a86cf0d3e5924907817f1b5136ae1a48b349b535a442dc4da58d9e2ebc3678347191d368e23086409b3b0b1c94440b181e2013405890292199366610e91370486547449c4ce18ce212943204cbf88b6472223fc47f14ad1f3606082608e5f087439747a78a5614c465f44c38752107a01cc0390872130a15ac2b50f991dbe15e90a1053911563d38454847709b410b8037098608ec3b7872c9987424c131400d808e4462005c491037a10c4283800b001a5732005c431037a141c0054b0d8c3a18943544ac98c36)) (q (ReplayFast.packedGroup 6 0x3c1c7708f43027600ec7988197002910362148f191de63dec09d803b1eaa0052116cf7f02ba3d1a006c0b5226e00340f1876d0213428415b930f065e05bcb3a839a82033d040b08fc6810b02d42218429043a021408082bd214209848519367058a04247bc81691f8d0426306805b0212124423f85bf0a0e103486786391e3a3c7c1168f228c735b5c7bb81691f8516fe7bf81691f9911fe24887590ea61edc23f85070819042679390031fba401c2839610820302d42218429008e01b410e8061060e042479390031fee141c40782470eb20f943db961b1ffe023cacd93b90201042610e804702124a5c964858bac32091a23fc05b1f7e3eb47f0822d81d61f22084c08508520184306825f0212124411687590f6e18e43e8840d0a0e3dfc80480f31b9108b6b4a861b060e02d4023806d043a01848608247045a203c283813b1ed108b609d8f1082135a5430d825f010a02d4221804700da08740308f791ff23c940798169048e0f6c1f281090c8205ee04784a508d24ee4032413b87b6022c443811317cd04261ed86d7026a023431b93b9110e2f9c7f983270226123c8c08f652d1e3fec282853b0b7e162a042c0b5088610a40de813b010a0c1c08492970c1a5a540bd88250eb21d4c3db8767045a3fe48b5818f03363c0414a8718845b183431b863882f73ca47928491045a141c42741098852110c09d808503c604d405a821d008e11fc22b8109048e05bc19795a1261d042621484430276021423f84570c1a0c1c07481bd03c604d405a804700c205bc88896a101fa20943ac87b7021218e47d48fd91fe6123c0bd46398922350223fc429088604ec042830701d206f405a804700c20a8416282c3056e334cb5081090c7203f48008ff91f5a3f8424b817a810b03a40de805b043a0af4850826121464d9c06082a1058a183466986391ff23eb47f0900b092202141c58675154a0b6c8678285050e350423f8f028c7303a40de805b0b8a002c7d48fd91ffa02141c58495216a4c5209dc1bd016a110c10e8f2720063fdc07e850702760af485082611f563ef415082c5010a039c3a0849d200d04ee21484431fee400c28380b51e4e59cc3ac87b72c363ffc023806102130874acd82fd00da091c1f281018c72595cb0c40b5816a02e60b38fca816b02d408280fb2d722f840de8a4b060e110c10e804702761d4c3b380b91ff23d942e2916b1c76063c78080ed015e0f9412340b981f606f4074810505fa011c10e849102124a5c7ac8fe4816b018410e962117c2292c18396b9088610a402396af0116031c22b860d016a3fdc7ff84971e9502d605a807f0116059c5f08a4b060e5ae422180e902023f1a05ac0c708ae18340628089011a022c5f08a4b060e5ae4221842901723d2c7fb80b5050a1c427a5cd410f66411c11690c11ed1350620683a70a0e400205ac0b51f523c047f98f65055a11bc0c98fd9224a026a080c1bd0922002c38b81011ed1334e6698fb88213042487e824697c305640b38f3894975ae40b1844308520874117824d00d2018415e90a104c2428c9b381591a820a841628167072e1bac7768a4b1e963d147a08f3d2c563cdc79a849501d219d402f81bf010a40b2525cfc717c2334c52585071f99334e7de800b1f7d2f867ee800b1fc1292e1c58a4b19a62f846f856b982c6059c7b856af910e091ab4ad6952d3d5a867918f291e4e3c9478f82a700155a7e0239144ad2b4c442218938ad03179ca618e6eace33bc46e786089bb31f4c6ec5457809a091a4d3d457069a269a6b6c34b068e25f26a7cd371b1635b42918d4e9b0336046b1857d1b2559a610d82ab04f5598e2fa827f0c792a5654a813c806b01c494780351db90196032802f04c6098426f90fcacaf129496492d909be2b2231cc2bd252e1b5c31c565189be045281bd0372ab14df6046937cac8b2ebc2c18b8ea92f525c6c2562b9e8e17147a254c5a98a40da566c5330a622b327bed62b1efa16fc6ae47cd8f9a01f2b1ec061008a5a82b15c5c11ab9254e1aa835312a5585e09281aeac2b3f44b0f8f98ac0f0afc163863cabf72e642938b8aabeb26841a489608ebb12543ae55f38e1257ac38555c7ab8e06baae6c1af036e159491355c7a5d20632a4fd49f183e221a3dcc52520a61ee421f55bf894a4b62adbc5db1e2d56b623091c8ab270ddc3375567899e559aac4c6d10752474c210556789ee5a2cab39682ab0b12cc33e4133829e05bc099802909b6041c776958eaad30f948c6556787525632a9bc4cf242e5a2c97783a909ed54b62989072aa4f03cc8a05525a5aa4b249955519877a08bc30454f9866e05baa24c4a508d10e061c082b92891527ea4f86048267053c0b79641008a04caa62d58d1d79530e33391c8a93f47e411f860aa923307ca7c547784be32a2a3ac51f076e1472085c0c715fe042aa0acb0f130204745e553ff967e268c08e8c6aa17f413c6e7410b8db242fc085516d81b245b29f8c46f27e14fce2679240a7e3123c3b841a78d6a069a9eec0db01314dfe9bf8b36a793191c7004cc38d4a330a9e0cc4b0a6231429dcc6a505fa53e29d4d2971d65269e1aa89a6a7172e9c4bb81e716994dfe1a28b4c85bf1a8428e427984f20b7a9b4d3ad068e0d544cf51d38b5a474a2adc35506962cc20c5c18b0ab54d661b090e0a6830d8483e53299722) (q (ReplayFast.packedGroup 6 0x14ee6808c411a2e344c29d856b069626da29dcd151a1212cc2988fff1ece4ac429d94f510713ac67588e3a9de731046238bc7187e1ae482a4eeb879a311c6218e851f424d3c61d4eb19d623b8661c8ed9868e2d62758c3f710ce3882744c3cd188e24b46214e85879a311c62186b520aa3e8461f859b18750cfe6228d1f1a320cfc35a85db2155219e1e688669c7730dc1a38b569c4331046ccc34716c135067f88fe90a763d8a669c3f5258613f249ec3cd1279302e679954d1a2d2f863d7813b2c5200ba586c6a90f1b1ebc3c64ae9879a329a56dc52b20b12b262b18461241e156481584df03092a961b889189537157c2ca85ce94cb169428d4a4b8cc64aca4edc3dd1cd5274699286de92bb00dc71042df8d4e0b7a3d7d6010f5d249641c87fb106e1c74490d37b1c0215d4a77489588da14fa427c52b2c5907960f2871683e309449a341ed8af642c2059c1f1016607b2412c55f0de120862b0922a901f4b7c0cd8efa8f9b42f43928aa28f9314ac87547b781560a7a3d7d31911291e2635c90b88ef3176ca784721a60a1a8c90743d587aa477238dc2711d611c4610295748dd72574a398a888d9b1a9435086a70c5a547c742465f88a2404232ec65d186e12cc622465d895e12dc62b46438ade13fa279c6af074213cc83f463996023d7454d46258bd60874303462186f25a4a30ec65f2bd246f230dcadb15d2149c56e440b8a622a02193d1811b9218ea080c46f10410056080801484971c6c390422593b627442c189e68203188c33f408581164efa00ad2c50496097c30d80f52c9e0bbc03e8017008a0052030d4cb2c8a2e6a00ac285044a018400a841f2be2053c0fc816e802b189431180150942129c20e8085081605ba042c33102ba0e4c1078201064e36f478584fb1e5a0404673805b0109186e00686230c3a4b1431e829f204d16fe77e819b1ee1021604290028497188c15e861d0c7908960b482250036430c12584c122b649c2134c3471555092e197824b258a05a40b38623001a09a414f867f2c9d09a631191c904d24d0c4aa45bb9f021714802426989423e5c820424b84d2092c15e8315161909a630e86230c7a4b1415e832f204e003414f80012c9d08960b3806100fa02f4061841f0a02089401484db0f9a2bfc5868df700223a7a112c07d017a0184017822504971874311863c8453092c7b98ed8802b110c1d480150b76404c210840122ba034c13482290c8516ee2218049001a018432e83a90212189431196c3083e133c2dd812721263a2401745bb82124c2498583fa82134c2c1fe40158092110c03e83a908860124b618061017a030c57f8421083e097430e83a6801b0184023821d00da003403e87cd017a03040618457002a187408483a915fe0e9c20f43339fde3fe42159002802b16fc0308047043a01b400687cd00fa02f40608457002a186c08486d70b7609041428333060e549c96281671e8e3dfc78191d11e5116fe7e68333801a011c03e80150182115c30d821d0f9a1b5c05e952700da018412381090b761424199813b045a2f9c18a82fd2b9e1bac0b78dcf249e339a199c061008e0874036800d0f9a01f405e80c108ae1b5c00a861b0186549c08485bb0a12091c12080bf0b7e4434354963d202a05bc1998ce70baa36b4aa745bf862a2bfc17e86eb02de573c778957319cd16ee190814f045a1de200ac21d008e00343e6807d0182005422b458b8a9a128c1db45098db2147475e86a7074d137635b8c0a8133123c23784bb0f120262042cf0320163f84794900101be0acc042447f8ace13fa206d01509f90e9ea8794de85470a8c28485051fa90a8e7eb85071fbd003610e800d008e46341234287a5de13ea116c6a90277137c09d417b9dda1364a01413b89ba00ba084c047048e1794b2941019e7e3d147708f311e0e3d248a68f42816b146426b85b6810b00ec9f840658a4e14c45324015843a4c44123400d810a00347a281611f950036023821d048e04241629375043a4b2430d860d0c42003400a8429088602d404281010922011c036806107b60f940bd808d2772221c901806502761de47838f431e6e3cc41d380eb0f5e1ccc1168ee1052a5742116c03b032e49ba0bdc3e907b6087408492c90c1a003400a8429088602d40428101092205ec0458089045a3c1c7a18f371e6a3cc477083a701d600ec1438197265e1eba116c04700460b149ba821d25921834036815d2cea05840a783211592138429c8fa705463dbc7dd8fb101d20ab411642a381d60a8c7e4822d811201fc045849100be0e9c3d790cf0f7e4344973846f1dfe0714775417b87b604241629375043a4b2430d800d002a110c0428101008e01b403093b9110e05ec0878be682f7221c1ed92c90c361834162849100be10a47a18f371e6a480c032813b010e0e9c07582a31e62433c86881b92d1e071425585bb0e0a3cf2084c047043a042200ac21d008e0054084c109057a162a084c21d008e5a5494b858a802b0eac0238061043a566c047806d058a4dd457f965707ca5a7a006c21d008e018489b90a1056e091cb4a83db07ca05ec0238085001a08b485080b5043a091c1f483e507b6366414291372d2a186c3668297056e110c0368061002a19cc9878109072a083c1c9815d1b7a3b847a18be71d9e11bc4928920802b10a4030840d02ba) (ReplayFast.packedGroup 6 0x4e1419d8c4118722f1c5958c490d7e0d5417b90e7131e20c441785f9187a1c54293956f187616449bb4715995648c461b83bd015624ea2fcc7e909921c54ae485f9077a0f346ff8c37022e26da793c57b00cd3c96ab78c491e47554498b49b78ae226da78fc6650cce035278ec66525ba12848e4494992920d5450c4f1b8b42498a3f3c52b0fcd3c6636885a50e153c565898347178d0cee19d943a9e231b4c1978a528f471e8c06a4f078cc64d2c20f8dac9e03065c4154eff8b5a035277dc3931d113bce07c8d08946f0d1c51b4eef90ee3422775c5a10e1519b636885ad0cd93b863858fdb0e110ceeb51833a99f3167c2d0837319f13b6646583fa9daf118474547af81e20bc22a7c56f23e204b410185d10a9e06c230ed2790c3911662b58458864f1ebc19344f38f5e13ca206c7af08193ac63d7937c810b1ebc04245098f5e1422116c7af045904ee3d7813a874f1ebc1d342878f5e0a1a0bdc7af02f53aae3d795369d2f1ebc83f4e898f5e57ca742c7af25dd396e3d7949e82171ebc0854e3b8f5e5242713c7af1cb5387e3d78e969c231ebc7554a538f5e294a6f4c7af1bd137ee3d78e1e9b931ebc6e44a558f5e29526cec7af1c2136663d792ba9aeb1ebc9ab4a598f5e29626a0c7af20cd19663d786588c3b1ebc30e4d1b8f5e588268cc7af1b390ee63d783b897cf1ebc5f34d178f5e47e268ac7af1e35081e3d7820699371ebc64d4d138f5e59ba3d4c7af0f5134363d7921c9a171ebcaf84d098f5e57a2683c7af23e534163d795ea83ff1ebc0ff4d038f5e566a680c7af2b5533fe3d790e495ff1ebc57f4cf98f5e55ca679c7af240d221e3d7888699e31ebc7c94cef8f5e431a676c7af250d33ae3d7926699d31ebc94547b18f5e1ec2656c7af23b107de3d781f6988f1ebc8bb4c458f5e4602621c7af20c9302e3d7903c81ab1ebc06a402f8f5e00ba5f4c7af202926962f995148fcf15dc8754505a80e26941aa8b4088b31ebcaab433b86761ffc22c433ba70a141419d87af0aca195478a86f10d2a44cc6fd95e905d21a0a282c7e72a021412475c7af01a24aea3f3c50508b20cec355834506964bc44d2450588b235d422c8e271816141422c833b188a4e1462185750b4a339c1a38ed916be1f9c1b8936f0c8a596c47547e797d21f9a621cc47210e0d1c76c87e70d722c4a3f3c6df0ffe1f9c4188db92461302e6058ed908b1302e1fb8c451886339468f8c0b1df6343a621cc450a0a11646218c47868e33ea621c3471885311654d833a98870cfc5ab45059b3211662828458954f1a346f7445988b2310c5958353154e26e41aa898e98870cec6208459270a311c61c8c37188a30e41e68c470b2a157c95a8c431f423bbc61d4c45987e55bc4b5c3cd20aa1a1c3448ed70bf511666238c41067631144b58cad08b22f1c1b8908726de15d42ca85a50c8a30fcab78c3b0d6e23ae82686df03c620dcaff839c88b3158c61c88eb0d722cac370835310622a9c40083550de2263c0558459187e50c43469373146d11663d786950d32165422c92852cdd32b64b58c47188a30e4620833b07ee30dc1e68cad210e165461f956f09663faa656ca9b1de532aea4493b0984308d497c4bed85ca4a6a4ddc4512cf126e68148001253526de0559433036a1144a5549b38bda577a4b5d0fb1841219e1779288900f16343f3c349068e29f22c6caa706a62caa19dc58d0d560cec81487e70fff0d1ca1c47e78d5640a43acc98f06aa2caa2c6cee1270a0cec3ac8d7506764e143ac834716ba0d2c1a383490676132444b8a7d12d602ac81486950b1a50c45af458d8f5e16323accc470f5e30f426488eb16560d4c1aa8aa7131e02ac81494310d2a30fc2c6c209257a02fc06885a12cdd162e055829c86775aac19d453d81d642ea19dc33b0a0b54049c2433b867a38ec29e8ed9067614f40c6817707ee1bcc2c583cd1e7e219c2c68d031a3614146f7868720aa342c2b5834b137116361e681770de6421440288370a0a518c6834505900e1f643ff87e7099243fc2a084ef0a0a072cb0e87590f4a16347f6458b9b3214f66208e8918710cee97a833a8a7700a4a85433b867a0cea19fd48927dd0cf66d6851f1d150cee71d833b067a3b6419d833d0d4613141fb8eb10a760f347b1853d195618ec682833f1a821c147e9453d8d3e0edc2c5918e8a7726dc680433d87ee310461c8c3d188e310c1e686b51f423a1482a8c3b1a8230fc1db8669207d0cee97a8eb10dde0cec36785ed0cc63a2c384851f2d350cee71d8eb10a7630e46768cef068a329c19d851f19de33c41a589b10ad633ac2598f671fee0cf419c8fab1fba18dc1b89007202618447ce433b99e633a42ed86b519e20d2c4d8856b19d612cc7ff8f670a7a0cec986453b87ee14ec28f8cf9079a3d8c4d989bb09920f3477581791dfe2fb46564cf99a0231044dbcd131a2a345c1a589b70ad6342425985312c5a4ac467c86d1124914ee1fb853b079a3d8c6558d051377311468f8d1902f21ad44dd90550ad63432655ccab136730f46838d030d6a41541a58cff0ad626ca655c3cd1ec613246a08e8502f232ac5f68eff937215ac6858efb89663fb25f6c5db210a2fb43ff4cab879a32b41a28caa995b42141a288051df632b441b92b097db0cec19c87151fa61ad4361837117d93bee64e856b1349)))) (q (q (ReplayFast.packedGroup 6 0x80c76449c186aa27044e48405136147ce8f98b7d0a562e02938c3bd0c15069e12881a680cf15dc0334643877a045c321526f86a251aa936c1310252345a933c251169d498e5c08cab16e1251e1aa894693ff27fca1e823314f5395e2648e569dff16bc77f4cf5867633d2930c09f01a9144636a851092d714c44b551d3ab12555252ac02514a9007e10e801e924f10a44934f279e563c9a55fc5f1157d428e0ec81889c3f1674a6d4e078da2474a22ec56308b937a62f490a284730a9411c4add8d5e37a2567ce070c791d76154875c959b135c70f4a55803629523aac0e70ea9007e00d801e95972b3c5658acd0a6a2b727cbcf970a6214ac4e0523fa21a48ae02983fea43b2e1c1a38c66a40f0d241a98b3a9ee746f42d68d0884d309a45408349165d09a61a98268958b3dcc562948c99a32e441a68cd0936f0ef44db5155a0e648d48aa88d49eef3ddc6188b509eef0d149604cd999b20d345d34c2d9eee30b41a38b4c85e73754a7594e282ab0a5c179410382e6040c0aa4a318d7228c253cca79240e2542601c4d728d12fee511853114392fe65fc8c0317f52fe6298852b17f1485e58e8531162d481e1a48966a3f30d54a2f51f38a62149c5c751d99286475e1a58a14a3a34fecafe518f86aa0d1c4cd518186aa261a8bbcbab0a622e1a620c6b70d7230120bac419183e1794a768dd4820705d4081817293533104a3589a89ecf50dc7b3515b974e14c45c1514da85e2d3a89bc347069a30ba899c347069a30b2601c52718051b3634d86cc94bb518452e4b218d722c82603c6b5180d4496ae3816ca23b0d4c1a48b36a1f735342988d88a1ef4f8c5c24941a1ee25041a98942a1ef0d541ab89f8a1d70d5c55c50d7a1ae498253bd0eb06920d1c53b50eb95260d4c58750e5829a3bb2600cc130a6230020eec1e103ba146285ad0b5166e0d2454450d1818202fc0618205070a3502039c07305ce56cc53d4a7986ae0d2c53c4dd58daa3752603c6b70d72301a7bdcf7b053103be077829aa18740b48614b2396460d1c5eb50c78bca52c2861ca8d06922cea4edc4cf0ada276c7429216953f2a7c1a48bd6a18343fc5d041838276060c7b0454f8dba153a85ac34706a62ac2858c399073607e46214cff87c233fa855c6b70d6a2e4a851c3df0c09424eb0c91750cd211a27ded2971f7942468eb909d04821384821507f9a16579a3d1c04d00a206da2e7c7a30b3e173a833c5e525d60ea4a5950658d4a17aca92504d86aa27c27c9c4db1f2519861bb866125a93c467f58938828f051c0928f10a07b04ec2aa4a8b95160d2459c502d86a6596280ac35315c53ffe37188310fa61e4c9fb83048e5f4cac901872e9ffb0d1c51d4ffb87d2182a520c0cf017e0bba514ca4114513ef67de826289ff0fa48c6406580ca13fa7f9c2010ae53faeae785e507ea3d2a7f4cbe91d0a4d827ead67d0ac23f5428d4da9a52e36a27f2c8871fbf345c3024fdd83c64ba27edc3e9294d195e32b92d89fb30d1c4bc4fd7910e11227eac1e12a453f4e5a3834516613ef615b82989f771ab42f392029f73098c96488da999f57ec66783470a4e31e27d8cc5d0a5631827d5c12527893ea6ad48b469a77110c00692ea999f35142958d3a8f4f1e9c667852719813e861d081709f2f512c4e24f938db2576a7c0c1e724b93deea2d829a89eb13d43784cf38c160f7c6794f798afa579218ec2b706393bae36983791dd53dde1a2834d166d3dce1a6948c9e4f48cc793923a9edf0f6467f47b18f621a127b3d4971ae13a4626b8e90845708ac31f4dd3841e374a4fecf67068e0d4c4fe455da6d646fc2ae4f67942a0d244fc4f65817e030c2db4f63817e546a027c04f036d3d6635784d10d513d562be8ada9e971abc5f48be69e930ef48284d3d8aaa1bbc3544a5f83fe03543d890f694bb552c69e44ff94ba14ac52f44f980e6531a1f8c56d07e213e427b83dd1d090fc62b684d317d23a141f884fe931f263c0f38c3e9e8b26542c189969e870a64a2b829a8c4f15f457545118d4614443134f41800242ca79fd5af09f13cf6359857b20b1144e35185131f6d35d62688d749e6f0d1c6434f3587b200ba75ec4190db2053c776832f28263af426b8dbd26c6189a78dd08709564dba68cc57d02412a961978aa4841b083468c450982a214222c8c59128d91e8e78d87a29e632edc796c347192d3c9e1ec8e849e4b164c9bb4f1584ba3eda788c1812ca13c3e1b88f109aeb1abc7874c4186a20d545a6436f86de03525e3c57d0a561c8a5b4c4192d152d9657f86a896c313646ba475989923c9a2fcc54f1d9916361078ec88a9f153c88e834b0eb2153eb51854f2b7617e49c28f1516c216341b0909f0c8a0d241a391e914f916362fc93850a9e3c545b09081105e356c19d8c41187230fc1008b6906b2210c42495e10aea30ec61e8565247e05fc8ed926d12d630dc467858c8a9f153c9c285f91e2a2d845b283611e452d96104833b16ca0d645b4d1ef0b192d96792955110852d8619d91069657159491f4b13815615c40d945f98bf250ea3ffc2bd2b4917e6b5185f88e2b1914aac45f99d9a0cec9c288070bf21ffc1a38b6916b22d845b28b130d660d845958cab22c2427c38a8b5716c61914ad68b5c96573c8c67d471589921acc655884321222d5c2bd8117015657145af45f9900e) (ReplayFast.packedGroup 6 0x262027c12b009d164e2c9846523e9555e1a38345168554867a695212aa31914b06554f9a72182c7dd8d10aa9b133c14346578bce190432b9618935f26bc5aa53198b4a4e0289fc32f227d49b6351926d2cfd369641990d699871a8c6614133865e083c0994d5f865e3692688c3f507c24c6267ecd110a5614d467e4d119abe3442a92c56f003204c46a8548b8ade522a9e2c3a12ce105ce107814f2a4a4f140b9452196c200bc353841b0a4132b60ea8cacaa9716948435537865e3b7aa99c6ad10495496107951f829e05ba6afc52d1abd546e1008feeaa2b1c8c1a4861aaa1f3e5c1a5872284b7096c7c1550b86e24dbc78d8eeb20fe28fa529c3710da6294aa7ed07516bd33fe6998cfea9eb414463a54f1896e3cf2a77d4731e3e598a72bc66d1cad31ee63d90ff18c153b61a387229d233a449e785651ade2b34685827d0531538e1a38aaca9bf1b3c49050c1a1822e1aa6dca7f06922cb2a69ca8506922ccaa63c3612bc136ae6d58a86a91b20dc38e88310f865232a55d1c31d6552861a38c4aa93f083c2ea547b86aa26061a3898094f30d1c4a2495392a629e28fcd1f928f5526e1ab8355150d525e255921096bf2d7c29a94d2a2db07e410590a89d8b118498285631cde12ac0688ec4936b26d48b6549189b652425afcb8f0a5a2d7aa48c6d12afa5102a46c8111c0251b6228946ca8e7027c0528f1f02f951b63229210960f3d74583546b8a6643fa875d46b21d6268aa35c3490696258a54bcf5d152d4b66329876d2cf20af428f862a85075864908828301a64b62567c27f159d431635b90c4a86317b4331955886670fdc199833aa15334e451f4f75817e3dd23dad0a90f6a59a2213d64d084e18fa7d2c51f06f611242a74a49991a31a42918c76946328c451d4a3f8cd619a406a4a3194620d245244a3b947628fc51e896b1471395e77f8d12949f1fd440d892082ab01340aa4a4d8bb6395a524ca091402280c9608a04948f293c5238a4d12d62922558ca9315663e94558466f86e619ba7e0c6b905f23f028f6cc8b18ae324c4b58c669acb1b3c3318d651d1535a636786631d16292c38484a306ea16ca6b2d4310de1352662e833f189928c635b8a30983335946a44a678aee0482531c4b3109d279626595328d8b1b1460486c118311b1636186c51ad10996312826493af01945368a670a46298a4e5c9e51396148c4eb4ef385a242e2763cef307393ae68f692809d6b3ae47638eb4a8c3135ca20545fa59a1222a2dd55b21e5348e84983ab22e9024e5728d230126272a535c27f14d5512eb1a8706a873489c80d81db0e1920a631e863f0be611a20ecc18903b220a205bc5ab016d50de23194358cd218ea881c4692cc2440a225c44b06f60ceaa19c6590c793ab61e283c9137d304e3c68c13005d155ea1a949b0aad05f6756808d0f1a05f401754318a8e1c1aa10cf2b284150be2558e6e9f6314fc80784c91a691c8e7d885270a6231ba1add64b0afe1c8a0e1c35b2942070aa13c57108c2574c56654218f1a3d62a03c5750c8a1c82a01c5ed0c7a409c31453ef8802457431d4e058a4a272a115c401045600b49f7435d86ba0d841af8c2286bb2f241ae8bdc982738146c6435b991e337c1ad8c12a7ef03040618670a7df17cc9f753b7801a4d1a7f3d6c92d8a4eda199c33327ee3fb42188fe6a7ef10dc2168ff688230ec42088e6e94d729ac14c4d298c823aec31d4ce59a5233929f8ce590cb23ab2115c42125c61004069822aa7df509c31d51c180561584233818aa20719a438650ef88ba158c877802e9af3440c6bc4d8d88be19026bec51f088935be23291c091a323446c68d7d0aee35ba9f1c4a30e0d4f8660d86e0a78b011481753bfa2ba20529dcc86f1d5146268c487368bf30fdc2fc53b1817e0e129bec81522ce10ea754c5ed16c1203e4078ea896c34f845b0802e9f67100497192109da34b647374ec7887210cc7d94d0f8bda24ba21dcd0f1d8e10ec21b8ed09d8f3b1c21e8feca6eb00ac1fe4fefab9a0e72687cfef200610e47694ce59a3e33942598d0e8fff194cb3c87ff0ed94dae32989b2a2df086c8b74e6b9cd645fc5f44f959f963f142398efc9f0f40246ae8f031f7e400c7cf8f7f0382124c04082a500ba3ada577ced315de3e7a7c1cce10c793aee16082829d5b18f431f808f0f1917e61bd85f88e371c6c75d8ead04de3e1a38dcf950e363e0a9b0c05307f9429e31184249d6f036c85341038726040a577c26f1f7d1e3e8288aee800f038c15282d90f1e1ca43ba80069d6b3ad42158eb6a6af1c0c1ce534fa0163efc33a9002a68f3b047e584331f8d34c62578d30a1a7034c8695327a9fa19f2992c1631eb51ee625887b88f571eac70047b9878a10143dc53199a2e2bfc957530d87ea04c441047f38fe61b82660ccb7079a330297cc127025e345a206c40d264d2f16588834717894bbe5e58bd117a625ac5e452e7962e2c744b58b14a5bf0d8494652a181124a8296ec15b14cb135c3688a64a5ab4b1414f52c990021f4c2fd92c38d1a13ba553caa72b9142de2598e010b964dec33e964b0552070485b52c18a4e32aa206c23f081926de83990ff022e26da574c3c715d14af65b5853116e14aee019886ca5632d0c1a38c22a53750845a4528ba51614cc2968b7ca5172d6c2938b58a50f30e42968c5c9393)) (q (ReplayFast.packedGroup 6 0x41e48c8910ea28f004c7d1903f2cca443ea6786e110621f4c9cc92fd17e622ca656d5170dd232b2841d07f01a941e61ba86630cd21ba4b238d091a163acc076829e9f47242479bd18f272532b6386859f0b42342c898494592a6004cac8894506e2421c78d8661195a47ba4a2c94514f31d848ec4a018696250a4a2ca0112a51d861aa8a78833f2a1c53f896b15010516105839c8027004c0a2819f128a1d84b518a3bab620d1c647896b18d525160a28013033e59943b0924f068e316c5228c6b046a0cfc29380110d151d86009819f07870d541a389a2828b004c0cf89091e59004e4a296a3028a4e0c83c894521ce20e43fd88370e3a20c43f487d30d66067c4848f371f465284abd853124620d1c1e183d1147647b447888ef11da08d48a394711bfe177c1008c55022e046c438801304fe1d848aa8c4f0aca4ba40f99473030206c27d1c90921ce20dc38e88310f861acc553929f068e487451d8e012b0a451c32282c90bb20a7c7d1863a9e6f05149c19079033e242479b9083068e314a841d0e7106e1c7441887c3221e3804ac286450c8e0b241a38c9121060a7a9d8c52b26f54e0e9268944a53f439c4188aa72ad5456e6d98e6304e2391283cc94522b605124a2d0e710721fec41b871d106220040cf838712124ec483c9383231e0d541a393a126d251144a28991046a18046ff83bd022e215c85b852b2442265283cc14505ca4ec40cf9079253e4754873882f1ab60d541a393a11eda265a8d2d1a526b941e683c819e954f200455353b1833e24246e99383a31e4a7e94f935d868e4b261aa8990a53f439c8f0c831234b20041aa8347273625149b983cd2b5d41e6484918e9d23194c8f4419f833e24245db8b7b1d2246945d7896b17162e96100907920ea05dc5cc91e323aa2e928d2d24d1d23067c266c97f06962cfa23cc361211e3f042ba84cc88db03049d8839c833f47840a2846d033e11e4b518b711136063c87388310fd20e1c5b58b2d1a322db47488b6f11aa15ec19c931688f305148f091a508da067cb51819f21ce20dc38e88310fa6280c94f8479059256145c0832f04020f345f992c9171e045ca8f4479a1ce20c440088370e3a280c9c187d30f860a6414f809108f211449ae864506fe0d64b12535da6ba472494b4479a3ca11e41e68b80a53f439c4188801106e1c7450193830fa61f0ca1286452cc6514c16490f12b0a4a7aa29c299053e0af4048935ca84b439c41b871d1c020dfc59a836116394e0e2ed94b51bde12cc5c0535d94064a7c4b591e52d4a2e1294fcb8117522fcc2f69559171d47860a2846d249a067a8d2c14508da067c8adc2e528360d64a29837e833f067c8f588b321ce20dc38e88310f864da49d084b31c025614a5a864505920a7c04891e508a2472488ecb3921af0d2c4bc4f6da8a65a1a501cbab12d62e1a38ad39912d64e820cfd665033e22cc87388310fa64e645f98f6d25fa04cc9c1419f9166439c41887d310024e641e68def17e624b496485d925fa280c048819f26ba0a7c4b2896712f243c438a8ee49407439c41887c308f2114431d8645106615d4a4f48b392da0d2c596446d828a22cc23686af234a280a841d1c91f47024422891e488db24245b988b721ce20c43e983871706280c0c78fa3174e456c68c8b9108da3a445ce446da3c23cf423690fe9f47280c9278c33865e39d2595c2e52a6d22ce4848b731866439c4178d5b12122c7c5d388b3140641d459b9359172122ce4848c33174e051445a88b321ce20e43fd88370e3a0e1c8ad8a03031e2cac85b8bb296572c7c873882f1ab60b9494f941b06b2476c98b95e121c215d45ce8b2b172130ce9268a0392124e4a500c2e5253e564415e94aa828b051486b4951879a30cc6554145828a2506b518952881f56dc2074145828a439c4189083121225041a98a0106a6439c4188801068e08d43008aab079a2aa24a0d0e710622004359895112823e8c50d8a0314393e8e8738831069220047d18b2f079a536a4a0d24d1281255e5ba83cd170925464a090e7106220043598a7f150249345014941a1ce20c4400894112a20d4c1aa895692a3439c418942514fe2a044a8911d12d6526aa12c8012b49447687388310fa6200453f8a8117e656a40998a82a1072424841890922393d363238f4c887f0d4c1a48b3e828b0514a128952881f14d4a4c84af078e15ec2be8475081e10faa12c56f20ea04b4a4582012ba206c4924816c828b55f4484814529265094aa2955312d652b2a12cb0115b225ac5734145921255f485a814506a6536c1a986b321ce20c41a4880114062cba82ac2d12b09051648490e71062200435994251406051453f4a03a0aa0f3412586009403200450089f914062a9e1e68aa6ab5f1a34ae455ab879a1802ad4c3cd1eda180411a8a7cab4b3e8c1ab91f9079a25b24abd34912ae1802990c5352931102e8d195968467102c12582330a622fec1a98a028817180492b90f721f6439c41883531bfe13a45704233849608cc11a840a95971b74565482da64220b2acdc5a70a310b0e13382c3073156267248e5504da36da966cd7b259955f69268952aaeb39d437855738116023c2ac528786c24c5a470c347250e149c470555ba4e64e1a8facf2b09a22f9a4aad07512a92b2e67d8353159540f6681903c80af029402b409981be) (q (ReplayFast.packedGroup 6 0x31b209bc5f7026d21462be89ce8e2b15f49bd455b938a270ca63899288ff40948ef86b918010f3e6c4896b1a990d6e4f1898913ba531c4ce433f879251aa09bc33f026e4d7219fc8b3026f04dc1a6938f026f4e1c09b835506b604dc4a2822f06960f3c19f86af167e11fc25ac66f1496198c6b28a791ad111fea388b38867f2514117833f242e1ae481183cd27310cfe19f9398879f251411783cf0dc220c44008601079a22da1e7c6b9161d0d6e3598137128a08bc1aa90e7069651c441888010c020ef41e688b70e2a0d6c59d8b3917c24e842598f550ab50d6e8ea92d9167104de9c38945045e0d6c09b83cf2cca51eca3886b90dc220c441b88391bfe57bc38e87fb022e0ef4410922108fe12d46b489f113c6275453189dc896b2fb4121447f93ce27cc4ec92d90a56218a1e7c9810d724784370435b826e25fc4b489650d722514117835b0d5e51c437089791062200430083bd15822f846b28d6886b72514117896f079a408a09bc945045e51c435990e7204a20c434788010f2618041de83cd026e0d1c18281172736208423f9221133a4b64873899910721fec9b489951e8a4ec209bc22f21ce20c44008601079a0f3c1de88390ff61acc81285df0bba1a34a38896510a621444bc896f158225d45f089710a5621242be9059218a0d6c1b48367096a04dc85d4be19a1e48841108f2e95830f34b32896e94ef30144248c0e94630cec65744ef879a13ba4fac6af09a246cc79349bd8bda2f9a4a2c013270d23ae4b9923b12dd0afe06782bf286522ee2d48465158121964f08355174d218e4fa886310ca42da0b9cbaf171625ac5bd4133826605cc76f4591a37210042c84889869631c2438cb8512ae467a409c14d2b351e26a088daa8e8b13448e046bd87de39aa0c1c019030517e60158f928b2b17cca1b437d8be63632114c37d0451118e2678fd488b302f483f4183818a060a21ad29d08b10ffeab98be08667034cb40431d8d7a45ea0cfc5751ef902c64de80b0822b0c741964013802610d45528013022a198c009819f06660ffc08a82e306ea1ba451f43ff802610d40cf92a9066604541ba93cf147d0456009833306ea067c08a83ff256621bcb488d0a87ff004c21a819f0666165408a927f071e0dd40c791a30dd23e2c7cc8f7107fe342a0d4c1a903650ffe2468fd105620a1437983ff0946129c31f8fcb2c3e0a4c07486511dfa204c01e932e87ff12347e882b100ba1bcc7e78ac10382147cb0f8fcb117219440748744822b16540098333086a04540cf41a9836e04149134115a55224249e796a3053e342405284630946129c31d86a30d4a1a5c2f9878d0de206ac1ff81a9035a0e7c08a81610895118e05296a32cc64aa43838ac10d3e1a8434a84630de206ac01783ff035206b41cf8fa502c204522cac013086a067c19983730aca4f3c3788f4f0d2a3842205c69f1f350cce0cf86dd0026242421a941b05ba0b8c16488712d460ccc32286630dd228fcb498c07081642e48f6834714062eca205c5a111d50cceb51941b05ba0b8c6568709237a1c3434a869d25e218ec31e851f1b7e59846e48293035e0e6c0b384490bf1067e4388909002610d4199864508161c149bb89fd2d4629dc86190b50d723bcc45d819e88171914a0d82c914ee1e2486143338026242421a88710b2a25144448a3106ea102c2d994c1094e0cf44fe8201073e468c75995d102ce522cae6833310e61112205c013086a21c42ca894511121c0c1b983750b5a29e420589fc94f317b474595592d3258d2205c2012346102c1c78eb32ba205840b381af28ea507431f4889802610d44388595128a28c452587070da22222205d1a30816426ca984889a34627f44848435216a08040c78889046a3e447c58f6b071e3acc7c495d102c2059c0738f332b9a3e3c07d90f4911310d41008871031e0e1c444948b1b5657446fe4a3190ee0dcc22c4945a8361c248de870d1482530434a924f0b6516564848013086a21c42ca90b513da063c1c390d911120d4c518861b046a0d1c8ef8d4915562aa434392c09113533c370883710721c743fd8a03033e0d2444588890e462cd485b8b2c8b2b4a742ca870d06e63c946cc48bb86a60d1ca088aa912d62aaa438d6ab002521a62f682bd0c7910d6009843510e21d844348f0e90e3004c21a936f10e222ec11a834728e20d54331899c917724240098945086a4dbc53c864506e237349d08fa31c7e518c80c833b25fa0cbc787814f117636f47764fa3906e46144594dcd917e3c3a53cc871002610d478d837112a63bac6e68a79046a0d1ca388355133a216c337908294f329e435b92fc94f34bf445992c1116f59949cc4871802610d4484918f116e3c3a21aca7920f251ec0098953128a443c7d19079046a1ae43709471204a20c441b85d90f264694af7871d068e505c1de835526d2045c4ce88210cc621c421a8d68a0f3004c4a98945221e4e4c83c966324b24ea4a67943116414ea63708831106e1f0c459871d27424da4ac282c905320a7c04891c323ca5a949d45393a7261ac49898b20a7271b8441b871d11664e849b48e012b0a1914164870905320a7c36791c32751280e5018b76828b342c0a253838a622482887ca791f46443c9c186e1106259948d253838d7251ea8aacb0f228f0d2c4b2510f80263e8c8a389532cca) (ReplayFast.packedGroup 6 0x8ce2e985f718361b8441888010466174c0d38c1b0dc220dc4048173070e17dc0f693050c8a41741de82bf06a60d1c5588aaf156a21e4549887b157212e45594403840204da185c461260a0e1478f8e6e83db04dc2b886e510621f4c3f4847f0dca20c43f487d3026e15c4185834903d90c2e59a830b167d0e162b8846102fe15620f6ca8715222a040f68a8486172cbc0f68b32857f24b454541a7826e05cc8308e5921a20afc104941b05c2069c6e48d050c75069e09b81730ba61b7483082bf0412506cac58e5921a217dc12185710de21a548158387031e0e6c21a81b903b6077cb2481b10b62045c0b3830b0a3a100c02181a706a6055c873834710625a146ff41a797f6485c0d390f6857f0e1409b817320c2396486882bf0ae2434c8c985d30de21a54815851b08f3545474f4385826e05cc8308e5921a2506c1c28173026e41842e98e5921a217dc12185710de219cc0c78435037211e456596d90852092c7238e1d1c8620b48b544798bee11e223fc353068e2ab45578ab903da2aaa23cc2431c5e391474e8e950b86092a21ad0611cb219644c18d40870b07d432c898318850c2e7228e511c5e36cc01b959484130784b038384836b196433f4173826e5a8c2fb8013045e153c0b98209036a0c2c1a393c10bee004c117854f02e608240da830b002608bc1a394710bee4bbc391868b0d7214040089023096a0f34632430b8dba33ec8f9947121ee4f5433684691d1506d610481730bee004c39e822f138a04dc3728831100206d46ff8347022e495c185820118aa11e425a86630a7250e4b3b430b82e627543728831002608bc0da880124ae0d1c41c87fb106e1c743e9820912a2278c63294df18c106d60b986e510622004009822f041217dc4e281370616495c15e827f052a21c412384b5149650c474580510dde36fc0da420982e604dc2fb89c504120b7421a430b8c02495cb53895682e7004c1178137061605cc23f8137204a41d426e447f8d0e1b844188dff0c8657ba0b9c30b02e6174c1a393c10616004c11789d50ba60d1c2fb873d138a04dc23f85d90d0e1b8441888371bfe2a9c38e81170402318490e95851c020b24322863d052a3fba23fd3b308fd174e92681368617004c1178137272a1b8441888010c020ef4a538013045e27549ca86e1106220043009025105e356c41b871d0fd21a342ec81730bee271409b924d11a6280c10092bd0bee0f345c088d91c022dfc32285652cc61e8c12341738bee004c39e822f138a04dc3728831100205cc6ff811723be18042ec83bd061615bc41084fd094b354414a86410c7a12941db430b8ba6004c11785f7138a1b94418817323be1a342ec94711bfe045c1a3882f1ab61fa439e81370616314451d88d908f1153e01693d688f321f41008c4f18aa15940f992e9085e53ba185c17313aa174c37288310fa60e1c09b818f12a211e490e88390ff620dc38e8e0126f60c2c4ee86f5125511e637288310fa6254494f8d4482e7004c11786e51062200409b8601077a529c4ea85d3002608bc8ef868f0d1a17642fb86e5106220043009471272a20bc3cd8d5b0fd20e1c09b818f02e64b9c501926312ae2364b1c89dd16d62dbc7ab8d190a9e2db436a84d7083211e459645d3826e3a7c927420984124a749bb90e30ba633e24f1c5f7068e47b2469c173174a2eba25cd0e7105e356c359864b280a191ca7993fd039a42e425c83670f150c2e417879b106252244ee805b00ba0c2c46949dd90721fec41b871d10621f0c8f390b693ab47ac4ea43cf879e34ba4eac5f7138b090c00949c3947e260a421d09f280e210a4b2c8692ab1209e0ed85188e43041c17f435b81520ff209bc137270d0cfe2ba8720830717b42b1855b08c211748e48da304fe00bc0c192b91e3d06561e184cc826f27544a98195026e1ae44e14137938a0d6c09b85f70dc220c43e9896506aa4e84a3d8347273614c417b8997067e41cc264833b2d82209c4ce85d913ca35a24b2c8311002278c1de8601046a1d821adc35b078506662b1846120e21a6434b85551ec24c140ed92b90cb106564a989dd138a04dc2fb93a113864e6429886b90dca467c4188839077a0f243f487fb13c60cec0cc8d6925fa25940ca89f386962cca0ccc19913e317b44f241998da2076429886e510621f4c4e186b913e20d2c599952d03323da24f8c96712e629344bc49e58cc65a9c20c82bd2811278e2b1846120e224ec7a786950d2e028c320827d1c2127761ad84cc93ab46b409b496592ce25944b9897912e20be44f24989868e267a2adc0a907ce24ea1adc13721ce20bc6ad88310fd227144c489d513c60d6c1aa834b16664e84b4393690c8e2ce42f688d909961324598879f27310d6e4f189d51312271409b90e7105e356c41887e90d6627c44ee96870af61bec9b489c30c8e0d841ad85ed11b2132c26489950f3e156a4f8c9c52741278e4ea8989138a1acc2fb854f13c60d541a58b33274215ec84a93ac93c717dc2a786b313ba278c2bd909526d1278e9d1897493bb25cc1a3899693ab254c95391e90c8a0dfc1ac91ef03f2082c32c48d9ad0e554446c4989931204da4e2c58d026d0cfe4cb833f1325270ea3d9154930325ec5d08b87175614c446ad52d130223524c4d0710d321a5c45b4981832248d24b4c4d1116f4c1490788638c8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf4a74bd10b2369189631294ea9bef37dc378477ba786234a042c20501090e162308332857f118415f838520c240ac31d86410ef63ac273cc461123939de26b8c6c8303060426f96488bf736e42fd47ff853e0a6405287fe9cd7029414f43f3a0ba179c6d1827f24360fcc09d48e98a4a23a2723d0a90ce12e965d2808f12392e961008ba49c13568c7bd4e079cee195c8c647d98bfe1f649614dfda77e10ea4c5c98b023a2ffa6e6d1870d0902667e5927d1f92026477e48458afa21146a147798d6a1de4a314dbf99ce3f326dec1931df925864b08a8e9b77081406a4d319a62181a6d4ce4914e759b4539966b293a2a3a539ca732cd62c0a33dc6dd1b5118c6b0c92110a3e18c21a1c4b3068619ea6d4d4fd19f536960f08cea9b3308bc0094d8d86c23e121b1d4050c8e19dc1bf8363296d30ee36b85e51bd2431c30283f3296658ec0844b5b96b60d1c61d4d8b9c323bacac980d49a9b023c9fc8d4d08d206d606180d1036935e60398d57847e08f401741158d3a1a9408a95ca93973e5c4e54d4daab61ab497891eb12a535261108e7895870a94135931e8473085c11c826b04a921c6438943d169a08c45614d459a7624e256fcadf28fa2e0a6a0c243002601ca468c8d100ca33e667c8f671acd34c6121821f2a3a46322a1c4510a850cce8ba833325010e161c28ac89a5f2f641a38b2495432a841a98b249a3f0a441214d05906220bc3f48d5b11b1096e94b825b1b51340e15e94d899f33d9c6bc41d383a607549d54cf3819e02fc1784ce581a644b2669c01926e932be07b82f0995b016402f8ebe8e8712ac3a14c6d8832053c7674c61a402440414d4c478dae24e498585e51a763eac71d4c018bd62b3c920410b87da0f6c0858886881b15bc096840c97c30fa49368604974b37a46dd8608970316cc38348518af62142304cc1f005e08fc679410b82a2278c08582628bd717ac11e8608959f1a8c6998be881df03bc7bd4acb8af641ec8394ac1ad16104c74249e38db2278a27bc5671fd22fa41f084f6956f42bc75a4133a49a04ca3d0d20925f21e82559c5e71f05062e2b1846103152ac636b89392616419c02a963a955b0ef48c64aab89a21abca3294ae952715f4545c5c724a64faa543d4fb23192a0610e8da894f313442b085e71eb21d146698afe94c718143038055074d0f7e1ef83f315fd293668184868267374c0994a3b81224ba2508d01d1aad2586572811d12c11db636b876d204e5772501d303123a0ef4228950293ff028c07c49e5899e46cc75549e385fa57624eacf1b0b66421a1b1c36306ca588a1eec3e7014e24ea1ddc5ed0836117c1ee83ba936715dc5d044b99e7e12e24d0cd6d167a0d544d0498393062a3c1a48b3c93070d4c55b41ed840207b218ec4b7063925762f994c492af2eb49c88b8892a333946c58d311a3d24ae90793051b4659247b181db1d61234e907846108fd06460c89104919f053c9b78371212e32a46de95f72d1121f62c195ec90f31acca2c48718bee27fa416cf1f0c791ffe13f83d68f6f4b1403e804909151ec6962848a8f531364017471b829e1064776941309ae36f49b185108d0f188493c87b08cdb0754a9146438f3e15b4ab344a58ade04b4a5390d923e20fac35184d517d2129456745d3814a54921dbd6ad0c8219941db45c387920f1c658437d8ada0df41ee845f052a12222a8c6a7074d12e67b787a8896b17b43ff44a98d461e340c0964888ff50bc31d447988be00ba208d1372299100e09b86dd00ca0cdc73a902887ff019403943d78aca55c41ff439788be0f5c2f995128467135c45b4209a0e62e320b9c571268606cc092922682b741d409b40e9882a1042032c17300ca04dc357902880cb04dc0b9815b00ca08042b89061205602ac30781b3020a0e5c91393050e0a483a032c13704020192050c4a709521c32032c15b026e05cc2b886f104120e7c2fb824301d221dc1ba83730ba6019411984031dde02849a1812525ba406a201c5ad258e381c0c6933e846704dc0b985d30ae211e43784065873e15c40c781b120c6311ca9581170466019477f8e07267d08ce1cf8167070e456c119420981d204dc0b98571041103a60ad813702e615c41c3818f073a100c04480a10de2492c385870909560aec17780d52a7e1a047198e551cfa077c0ed8e991c16386c0749152880704dc0b9815b0ae24d0c0d98125072f492c38581db20361544243415b826e08040ad41a78a9e3a5a0adc13702e6069c05585710366056c8ed8209119d019603293d123e5056e09b8173034e02ac14285d308d60e1c0c785f7072e10d40ad8f711dfa3f0c0df80db2312026a0adc0ab0ae206cc307815b08060b8c16e902b2496147428d81db094e3452201c8cf0f6e087c79743978156183c1428387031e3f340b38f7f1fc23c0c76981bf25750c2e1c78e74846738246d98e4512ba38ba104c38f2ae9069e2018173026e41840d341ed825654e20d3c87702e6069c2e98137046607b41cb82bf21a608241854233846621dc0b985d3026e2b2c21a84190daa26cc322847f029a14642ba8da488ff19943338f1f188e028415f901b024a4d0a21ad4ed23e50e5e119887702e617dc12181a70ba604dc0f68461260a368ca6186450cca0af415f82ef1e3e0c2c0f98575106628441cb81670e350afe23080a12661) (ReplayFast.packedGroup 6 0x26ac6468aaf2ade262c64486b50dbe20c43e98a3b12062cd41aa8999019a188493c866101aa2ddc98c8c7a96ef2abcab68c3f077a0f148458c50931728eca9f80cd13152d46aa093a0967708bc4848a3a955f4e846718a3a953b54fc0664a8d93f62cd251dcc87166a28ec4d58c8d136e4e84546811712f60804307925e951b0d346158aa5191e439c41889b31bfd28ee51d8a5793563232529c34d24b630aa51dcc87136e28ec59a89031e1e25ea51dcc87187e31441e38b35191e439c418880113661802519c97b0dba27ec6448bd11e2620c43e98353155e28cc61f85e5106e1c743e18903147634cc484823d17d24e948af8ba5077a54846284a3b987e55b4ab78355133208045d28c5109620f142788c7b08f6045c51d4a33abf205d449c956d18de1c8c7a44a1398a230fc2588fca93f732344bd8065190e32345e882510c1a3c4c4848837105e0994117877f0f363e6413994d7066e4e941648359283526de59a806512f526ce11a8a3c9357496c4c0498ba7762cd24c0cb3512f70d3461542c3a38a0b0a06cc647296d00d606c926b006925a6235894485073aec141493b8486251248dc5e52616226c8484919804a005c84648bf8d5a1fca45ed57712a5226eace860690873d7c6de8f70903f3bd477b826d1d4d204e35692428fe7493c9c3478d93162c9239cc6ad203e1a142f386ad25a619fc30288252b7d1b06ae096188c2b568448d450b8d5a39a211bca9d142627ec11b8a32846351e453a8b0504622eda0f3c24b03ce21c224eca731f1508466f08e51281e38da0fec21103fa19bc70c80d4880f15bc8a842bf8d82101c285411982321ab415f861522ee04640f286e510621f4c55690c0857f493c9b441e583ca15949b441e5a3fa04620c5c57507ad04667bb818b172a18545c383870e722eac08c818f057e26cc09041199766062c5ca8615170e149c98e88310fa61ce45d5925128a22ddc201830710721fec41787dd0d6e131c45e897b02320cbc3c68bc10afa2f1c42493c70a161434159849d039207923c6c6151766062c5ca8b870a4e4c7441887d328a22ddc20188bf14a50afe30a8b8703162e542938bb3263a20c43e99451057e2dda39cc18b172a18545c3852717664c7441887d328a216345bb418b9766062c5d58f7700ca04ce197813283171ce43c68bb30c2a2e1c4b58b7708062ee4a3188390ff620c43f487d316760d24546818b07ba2f020c5c615170e14c43f983bd2182135cb2488431cf2062c088835929c91e365d98bb928c620e43fd88310fd21f4c30a8b8712d62ddc2988b510f1a2f041a78a8d0fe60ef486084d711a61a5c83847f38c2a2e1c29885bd0fe641744c0478d96a218545c3896b16ee2ee4a3188310fd21f4c2988e5321820ef41a7881315191ce63c68615170e14c45d9896b0dca2ddc41887d30bda207c1de90c109ae3b5c39c481f8c2a2e1c2988bb30dca20c43f487d312d62ddc039881393561fce25e80ab12762e823c6c615170e14c45d9806512d61b945bb878d077a18545c396970bda2f043d9905d17411ece2648d048f1b18545c38531233e2eca39cc8b71781195e11e84f68c2b5a8c9b4418189a206044b491fb0f1916ee1f7918c89534464b0c40a783021184998891d284e029c3c68c130502368a1eec8a11e1d0716a6081c484670f742548232897b13244db44978d6a1fcc30a4335866a3e62242c2d305a2285a22bc5690ad62512194d22d1c7d07161778d09232d050e13386cf25a1042e0a7810b02861b646fd83288287023c7e480891dfa12147e5846f11360d1c478410b921205242808429043a042c306841905e60c1c656845701160234044808f1dfa3b047d38fc91f8e3d7c06c965f092e1ecc867904702863ce41918fc3038a1ce222bc6ad02161794484821d05e6052490184191fad042e484936708ae031c10e810b0c0a24249b3881f0d4a484a226c417089907765f392d08293242469c81dd0292011c68b8fe50c0a39cc10f8443097a455c9f888130cad067e0cf85bb1ab912f60ee84bd01ea1a1225ec1dd0292011c68b8e3b1b9a19fc0eec00d1baa011c690844303ba023477192a12cce1ba4b44814f1d85077669086030292221c10f81dd0c7908a67b9914a83bb34841ed814900f60f946ab8a57110e087c3018443001a37541148c4503ba0b1c28c8ce102b205747a989188453348403d83e507b605246ab8a570c06110c0068dd5045205a40b381610a3212f47a99693123333344a944bd89563b449748952845308a40a48d2107b6355c48c89528453348403d83e507b605246ab8a57110e087c3018443008e41bc35692ed2b7e204c680833708863d4c1768fcd097a14640ac815d2b8e17540c292ad045134860068dd51a42011c0068025011a3b8c95096532cce1a9466e86e89a43011c7ef81498d5a00346ea918d0c06348422194910292146425e847e8a13008c014850897ab0d1c5ea4ea99f3a401c3088ff69a43463430183e51a9a3484320474d88e245e2281c3b10942410482585032672052c0c34503880241040478029003204447544455ac3a412428143d388aa1cc2007d1710e6a1d3406f84e922ca003c1e949578a2a41023d6c0e722790b2e8f9895683df1d8c16581ee8e9f12ac06a44098f5a1d3c204800f02793aae23583f6834f462c0d343d388e6)) (q (ReplayFast.packedGroup 6 0x9c00b86ad0cfe196c971968b07f248643029229029e1c1408a40bd817a0ddc44988e4817b0ddc06480c7018a02f49b787a91c8e4a9c782890886ef0fb4305872f06e20fb41bb85eb00e50dde227872f06e20de41bb814f2a52035403d816d03fe4e1a227c72f06ee0fb40288d9d24163bfc03d844e94af410c560472f8e5e1794832472f8e5e011c0288a57065e578a52bc23f00e528f6aa093868e5f1cbc20984d92d111cbe356920315fe00bc10e932a87db1b4c35683db07da2bfc51e89090c061cba529c3ed07b62bfc35684190bca17c45b04a3d8d5a28f490183db06e235e44844a3d8c0624223d4c14929d108a64a386d11a2608a43358efe882f105cb1387a90a3928ee0fa839c8e9f07543a749a5843a515a402c501044a15f44d2422784ce034c11347d986aa265a3cbcdef0d1a13ba3cad561167107c61b081f0815b0a640564305846a0f3418287950f2e20143ec4a37868e31ca519c8152aaa10ea511c4d909b6355c735802e9433153c6e2844e94270a7c0238e3492bb2574b2a452981ea0e7a18ec529063926761aa8347133928466748e8893f731141ce47a7869a1e9a4efc4d509a6355c48449ab9c4214d44d549b7a74214ac97d49b3868e0d3461349aba92a38824d2c57713bd1d1629487449333179c31e8ab327ee38224c5c34b1fb125ee77c80eb01ba3a924bacde90a9d2576014802307e2334a057c0891b96276c057494781860324334822883230644b1f490385aa56123a2c4b7152504be09781270e8a2bfca104901915a3c1a3d6c1bf0f59142600c850891ff351498548e987d23002458c5ed12b9066695381988e471a743914107820e3bc22f8c5f11e291b1660386c4915f04645df48ad8cca32fa425c0811d6d1f760b393248f9b10a49be4463a7e6118a391c69719851beeab9903c8dbf1abc8fa40e98be603a2003c26f000d1b061a6894688b302fc22c468b865e3f32331ca37143118c601b87cd15851826360890887770d1c0d54363869a336a19acd8718210c860d5826b868e007a0d5d42d02722eac8f58788827350b40d58ba9247204e20d5c321174e09aca168bad03560192135c26b109650b419a8b1d2a022ebc96f801e866b0cc4a164321a85a0c845d6833106422eb4511942d0c1a2c741328334864309ac41b946284d750b43bf8609175a06ac58e8065174e04e45d4801f121208bc511825128c609cc41782c90f363e141ac941b274104e65d681ab163a3c4c4178d5b285a01945d386ad02722ebc36786631aca2d443184139803e50b40328ba70f122c7477293410c8a15d4b3193a12a8204e44848631047e0f5a0d5cbad0ce650b43c4801f03562ea4b4b8baf06422e9c135834b06c625d20d5d42d0c1a1ad41dd81ab174d182692d942c8bdf1c743e288051e2e0f1c2ec95208a8705e400f453d8fa61fa425e4521868a007a19ac2510669143e27f80cc88830f6c49c4321803e4e7c484823f047a2ebc873882f1ab61ab4458832107ae04ec2ba89bd260e19147da4321975e439c4178d5b10621fa400f88b117360c8498393170c8a0ce42a192108643242411f823d0dae1794356857500c23eec9dc85211aae0c842f741ab803e1b844178d5b17562ea40d58baf251a191c1ac90b905920d2cb12897483574dbc322908706e21ab400f86b52afe1f8c5d590b905924e841ce94bb03560754758829a87772ea400f939f28e21b7422083bd04d64c0c2fb824a86c736ac873882f1ab620c43f487d30dba22c42f683631736143c2e983bb171e52e4322934b2cc63d2a1ddc6af099e0eec4de450f8dba55b425e82cb1d7a33ea135c387175a22b44578b710a1e2eac29e8baf21ce20c43f487890d16007c142834b04d625d45d4907506c618245cd453d954a4e82287cb710a7a007c5d4834b088225d41e6850e8d172eb43458ba91b3251c2345cbad171e1adc370882f1ab62dc4960956d2d2e007c5d791d51736018426596e30df518263e9956d29120f34ae182cb022e0cbc100951e86c72eb4873883123aa55b49d08e7916e252241658e7719f509ae87388370e3a176ca38836301b2191c13584968a7b3a443c4450fad4655b2220c92d1759101635685e71a624bc470343198da20c621e5cd7b13490efe6e48e8a83971b9440393df04d104d66f486088217093c52b401f94ae007c645810b166a093c09a8c86803f01ac0e589ab191a093c643801f2bf255b200fc1cb135632341278c8712720ef4a9f8c8f0bca01aca00810b09c657f463782f3003e5382127c10b136d072e51e8c8902162cd452989fa8217295c59a897b2742042c2b7832f23e204b41008a110361042e59a956d02160cbc0e5811d133208047e6951f0e45072e1978f2082170cbc08b810b2ada31bc3918e248217045c59a810b1212321c4d9868a8217045c59a806b045e1a2c0858c8680d728ec0358c8b03962f4459a835513320d346159541065e284a0e5cb35060e26ac646806b191628ec09aca33147901ae51e89ab191a2abcab78c3f1316322435a86df105e1f7441b88090f761dfc41887d3167655b447f8901120631bc774840511d2414c28783bf079603f40e5806b026a09d42208277054a093c249853c826b2f4409a811700d205c4197898080d7101412890cd04ea09cc30b82a9093e01ac2f190ba920726ac4c58c89151a) (q (ReplayFast.packedGroup 6 0x477447d856507fe093c8f2853107e623ba1ffc347010e020c3f491dd11f60ddc9278a9b0d321a5c48b88b7154e23ba03fc83106f21fa403f8083010e5a8c44f91dd11520ffc92786991e4a165c685953687ff021c04187e9113e477445485650f860ddc04081ab23ca14c444c83f3a46202ac23083bd09110fb643d834710e90de61d483ed11160de41a4887486f301fc1bc8f0f11910de6418882f1ab61fa43e1837700fe020c043808106f206ac8f2920511320fcc454437991161ab4927837887db20c41d483470f860fac1aa885887d71ab4aa0924f11de479c00f43df868e245a1bbc37726f222441ecc34511150ea6483834711690e06471834711210dde92d837686f74bc41bcc34b10a50dde461834712210d76953808c86af04dcb5181c2864b135426884d3015e174c01741c383860c9420180650dba32741ab835d19622f7c6538ae90d7212bc49686e3198a20c441b87c30bde11d44dd8cc686bb100c032896b194a170c8cf4357864a019436e8c9d080633048cf956c864b0c941ae8357080601949588065039656021aed6a3026d0d5e032815b1f520c9609b81c308060ffc95184a483971adc96041c3868a0d3420181ab064a2cb20adc06506ae070c0ad834d279a25ac0d541c3826e41d41ab81cb00ca070c66f896b1995070e03293cd06ae01940e583cd125a25ac5f18cdb049e070c20c93171f8215d49fa435780ca072c20181650bee0d5c65e8cb7157a2f740708cb10a6242044178d5b18460d749a095e10aea32d46018cbb1eba291a1b7d66304650d5e2018263869a098a119c5650ffe1e8c1eb41cb880601944f881cb01c208cc0d58357069a33021abc92d06c508ce0e580e104660c96192834706ae25ac0328c2486af0d34192c06512d64f2a119c065080608cc18ccb4304c70d14596423380ca100c0ebc347069a308a0e5c065080605940e5806513e2075c201813702ca2b4c57d892d077a0f34891956c83af2b1409b8065125a25ac1de91232711072ea478a7e82cb0b9c0b28013050a17dc1214165a35a05940eb82852902075c0e5835706a606ac142834f299a34649c441d783960d5c142838703ae0d4c3c4834904d2346459841cb850a254c0e5828506a61e24134896b29b5072e14281d706a6439c3c48831069209a443b85310fd248c40e583bd04661d6459941d7887e05961738db506ae01941a981651c7e2a9419788cf12e1059636e806506a60594457936f0c8a20dc38e95112d2e075ca388a2683af01949b7864506a61b740b288af106e1c74146867882cb1f8c0324145865e233a063c36d06dd023e5d98b9117061ee45b9408d811a023c06380c91cfd049e83a93f30fe2075c04e8beb07c2049c69c8d5714d600ba086c0af048d0276011907502c900aeb519387235a4754057802904520b8c015809d04c500ae35780230796251c07091d5235a11a47458421005208a417186d100560a6c84991c306763b641bd402b828a00a48d691d5015e251c0708469005e0434908802a821b23d426786af26c62b1c0868318828b00a411489472d260512014c0170051098e00e93bd2a9900ae015895d2a99088e88f829e82cb26b40a8c137135104c68008d271e050386070879f247604c4057c02d015d04c607084cf21aa00a4aa680e108261112014c0251a7200a2070d07501c24e1a057c5f5015d03861f4925b07b2133c86a90750f3e46ac2b080b901c104be04681088173091c11180af84fe0422029d31b048d012e7f8900508723b52014c2471e11008e025802305fa0bec014808f005e0ec4b45402980521abc27a804b00460bec17e86a50c820234017863b00521b6426786af27e656f420d814f20ea5a0c097936300a602bc7dc844f064902be36c81a680a7008c3528641011a012c17d82fd005e544c72586d9005241d409796832b7a106c9f9863b00a6553c4a280b908fe3d94057959100fa37f45b340b98caa0cec4a880b91bf9014e0298641011a276a029c08f08f1012e0148053009604c42b6848a826300a4098815124b64e1a0a8c02900a204c4070402980525a8c2678ded02a201544a2906f134105460118029003a005c17d954c821318f4a2486408053008c17d82fd00523c24017922107525a2a070c945134100a601186a51cb2488401182fb05fa3444123402380464abc2f385f50db2133c357814f244241d4458802907d6091c7848b0c80471b6495780230be6179c2fa84cf0d5e069c7848e8480474abc2f385f51a1e1b640a881290046042407086d906e2118a084c129270d0386196968d1f7900a69c384db02a23bb4070836d0052098c19789e281c30bf4a7240238056008c0148e8501c2413c66981090032008c014811481c33eec0148019048e054436c96270886136c4c2851b004600a400c817b06f200ac7428377065e0594484887307be11ac484842902a20bf407d80290a024cac0f0838100e60a147998f6b1d5e0fb40de80e11c260ae43d7881f15290de61bc844f865e4e1a1f6c29f1e86028c675438183c24c041c043df84c64a5c06082b7015a0a7c03941098056006408485f886f308bc1bbc2fd02a200ac00c802900463a1436c96272b1e106408441158d5a0f7c30183a6817b02f431092790d0e1a146218072817b02f451e92a706e23c1430386a529c902f643b92a9017a) (ReplayFast.packedGroup 6 0x2a94aa080651739002e128800a802f2e8c00b84e311563c3c0328b9d07d23f6c4f988ea802f22ac5d18b7f002e3c3c58d401780fe2dbc1c388a71e2620dc41c871d0ff6005c5c68527012606ac4f990b68127493402dc9f312e5005e36880172c8606aa00bc8390ff620dc38e9382802b0d444b9400fa59a11a2005c2d121f23c4a004c0111bcd00169628efd001e02fc06180d701ea03cc7e58faf001601dc00b8159002a01fc7b88f39037a016c7e685c51dfa39d4002818f1086383428185391f92123c23780090eca1f2c39f9315059e12fa004c7bf0e66114c00493dc800b06f48dd8e23000a00fc3b38fc50ea6130c280813c802f003c03b800b01e63dc407a92c51e42005c2df816f1dfa3c848e687370ed23f2c7e685c522d607047e791b712ae3f1421b809880173f1c0078fcb092203cc7b880f51f5e035c96280771f9a171421886630126056479c8507001606f420481ee81273dc42e28faf1dfa3c8400b85bf239a1cdc39d87690f9e02cc16a81a2802f3ebc77e8015850a0a3c95691191f15003e03e92e1008a3f14790800f1f9e00547e38fcd074613a421684550a6e3ce40ae8f70802b003c7e7807d008a00c400c92e122824b1400b818f0029005e7e28f211f9a13a477e8e75002e057479c961d0ea21efc3a581231ebe073c0c385030a723f2423883a50932114a00bcfc51e423f342748efd1ee216fc0e085c122f246ec3a6846b12d20a147e4851f0dda20840494015801e01f402291410062007400b92c507a6108420f80151f9a3e2c77e860d1f3208e47d78fcf030a3dc40b781c10b8205348dd8cef051506160ff815d057640da007c07d008a3c849708fc522823e2c00e8019002e006c962818507b20f040078fc722e61454ac692992a9a3ce40b78fcd0c1a539c00a80fd03fe080c7cc9165054233ec7f382170e9208d4317400fa58a01f400c8045001e06167908efd031e16fc0cb81d5030a3d7a1e0c07f00fa011479092e11f8a45047c58031003a005c00d83d9001e3f1c20f85152b1a553479c8fcd29ce005402d80fd09d245944e38f9913621d2410b83c10e1d0f6625383d887a7063c97092c507a60f667e3800f9f964b847e2807d008a3c849628efd0856003c7e643d3891a3f1477e84a11f923f2c7ca83a507a645c2113c6d525d5057e1ba82e30052342451f863d0c7e1a749f141438da61b3c8d186d30da2021c1ec86cf0d2a1a7c8e281432c8e089c1ce80d30e1a057c107904487b31b1c161960b13410ea61a38a4886f30d544e542c38d2a1ac416183d907520de41bd43d9a496159436983b980ca3cda1d4c6c7115e1b4c0328347192649cc9b44381a05a22ba1bdc3770e190de6322916d22c50dde90885470de10d0e363898285871a5416191ef0de215944a942c38da6021c36786e9072a082c0fc83b882171b1c4d04087ad56042c04386cf0da60b0c7cc839b073247f454d80f70592078c36386d30d9e1ac42b185610aca0ddc1bc801317f20ad43718831106e1f4c38e936906f650541a381ab06862c521bdc32106862fc49288bee86f30cd46048bf7183a1e345ff84b324a2148c99d437785921594367837704a2267436785650da6435c3ca43778aca15842b18a9b0d8e28a44eb89a10dca20dc38e87610356561450d410b810e2a6c36786d305860e6c34a810b0de247542b186c71b7e5aa40ae8fcd1432565c4eb410b8da61b1c6978065163e0d1c5e940878736083c36986cf010e15d4386839b073203dc37481f9147d021e36786d305860e6c1cc86c7010e0de450786cf0da61b1c1618f9906f20e6c0f18399010e042c1bb825115410de61cd81e307321b3c36982c3010e042c3e4839b03c60e6436786d30586021c085837706f23e641288dae86f31b4c367839b03c60e64161808702161f240d5839b07321b3c36982c3010e078c08587c9140d0dde36386cf17760ddc3c487e7173d0dde36786c71776528c3f38af482170b0c0858aed06a62e4a085cf99021628141a98a1e8217094454c83531631021e07b86d30d9e0b741bb806506f2021c0858d60810f021c8b6870c86f31b4c1bb81e30d9e0de43e48c0d14d2450c6b9437983c60ddc3f3832086ef1b1c3678bbb0217042c7e780a12069042e7e786ff2c29021e6e494972069020e2bf864f106501fe04183d900fd020e1a6807e810308d4514407f86ee020403f86b9110a0d1c466407f86ee01fc370408186ee01fc873808101062322040c37700fe0e04b4b808081070ddc03f90e707bd0206a3188b880ff0e04418807f07fe104c04191d50752511c1bb80650fc61f0ca2192f10d321a5c0408087068e245c45b88ee810f0ddc46488b7113102060438081245d020e41883790d5e20c43f48083010e5a8c1f587e3075259941bd88fb122e481408543eb86ee01941f943798fd2020c0438379087e0d1c1f5443f8fd223cc1a3837888270ddc36e890d068e22ba1ffc3ff10610dee418834703561fa40418087119248141bd88a887ff510c3f48083010e5a8c9398379068e23cc1f5d1dd11f50de6041808706f101fe41887e90f860e041bb8083010e01fc03283a928860facb519273068e0de21f9c86106aa22d21f6c22f12110de644f91dd115101fe03f835326e101fe1c083ed288620c41bc807f2d460d1c1bb87e90f86020c043808111e6)))) (q (q (ReplayFast.packedGroup 6 0x452432281190cee07f40d585bb29a907f64098152833b0674a9f8118833b28f40a98909017a20dc38e82e7117e06ac0fe819d270d07f653f8a7b120627e20cec23d25463fac206415383fa054c0ce940103561b7467380bd10721fec18781e30b9215d48438a3c861f06740fe830f065e28f40ce430f947a0dc41cd41fd83fa0674a0081530dba339c34541fd82a61b740ce940119ce07f47e64249823206ac2e384b70a0907f60ce94010dba054c0d58ce70bca1b5c05e88390ff6181c44d8c3b12ea550411e94b307a60c6c006831502da43f40f182130276532c2e4419d833a54fc0fe4221965a28544818b2883fb04640a981ab033a1b5c0fe8b6d16d62cb41a58345024244ec5a141fd835647cc49280bc833b054c0d591f3017a20c43e981fd033a04646a69678833b20e43fd882f1ab620c43e9822121c24f1c2be937b07122dac68c819d24a108865b693fb2919054e45e933d02a602f44178d5b10621fa43e9953303fa08845b6820d16dd088605e88310fa6054ca9981fd105e356c3f4822116fa2e34124928b10822d6a124c8a525f6080c6234221841a47445bf420d8b0652e4a36900e83fb2e64afd91351715054e39c8119017a20dc38e81532a2e191433c82c9121255dc9c3839d123207f20a9c371117d02f60a986e10d6e02f409986b517265a5c7e94153826602f437086b702a65a5c4d94153817a1b8435a86b7146d04ce05e86e10d6e439c5cc86e521ce02f40998ccf0dc21adc1aa89d9249a054a099c6e121ce1adc05e893317320d4c579813306aa0d344ec8cd51a7e12920a9c34d10f104ce05e90e70dca599467e40bd817a04cc47a802321ce41d48754133817a008c3c48153026602f401186e521ce14d41068b69061d08360a980bd00461ea44034153826602f401184cf0d5e1b9437086b50d62439c49f8b091b12059429a8d911a3a242452b92228267051405e802312a902f637280bd026604f609e81ab027f14c49e6413d868e4f342988980817b088409f8153026602f48c8859b207e38640a794132416106426d9021076a115c2b5892924323bc46c5820d26be04f2110c1330dc21ad420840578a6a55b2027c04f00ad04fe099813e82f7294c49c415380e604ce19781330dca1b8435a90e70dba0514537871b21f502f60bd8153017a2cac110417bad561b8435a86b721ce010c6b5413d827a05b20a9d6ab027f439c1d640bd817a1f8c1ef80bd0dca439c09f82490046054c0bd83d882a70f7c124813f0dc21ad4873842902a60c8a1efc0bd0dc21ad435b90e70fc635ac748876c817b02f41ef86e10d6a54fc89b90aa87bf1b9405e86e10d6a1adc35890e719fa333c4998d6b13ea194c6fc8abf07e102f637280bd027e008c1ef853529090f7e05e8249027e1b8435a90e7064602f409f824900461ea455d43239a3a24fc3d04249827e008c37286e10d6a439c1248535061e054c58481651b210c3e710816515a109266c28165160105ee49b8535123d054e26786af202e106477685f10a12054c0bd80c91e5616da0bdc4cf21aa3cd4aa1413f8dca1b8435a90e70dba29bc87d814f08323bb42f8941309ae144486e80c5289a05ea05ec13f0492148405e86e50dc21ad487385310a6a33d4187834d21ed0c3e32d9099256a1064a9d851106463b3a124c0bd0dca1b8435884cf00460914187853504920cea187c521027f02f437286e10d62439c09f84cf004609145a58535146209263cf9075128904fe3109279017a198437286e10d6a1b7464e830f02ca04fc450953f14be262c61742218e72083c197858d2c8249344a2800d008e3374110824887b30cbc7138908848b1abc8219549048a13ea1e9c6ad278901fe827945d05fd008603f8020878301fc85b43a580fe1d521d1c07f0eb90d4603f9168860b01fc99b42db80fe1c5a167c07f25210a8603f90c8851701fc3a0425f80fe1c4a11cc07f0e8d02ee03f80ba83ff01fc39f41ef80fe1ff20eec07f05b5073e03f878a8013002473841138cba007a072c11300fe073c2f286ad0dae183418384150832188c7cc925500ba34e448484ff113623fc6ab8be722323f2c760891b25da3e9c072854d0aa60aac9658fcf21963d7a0e7c5e50dae18a49888abf04be10542f2862928021ab469c92111136077409d851e822724242f28fb7001a3b0412f85f1280210a435686d71a72463478e889b088237ec0ee8887045a044c1d0846902123d7c79092ed22360a147808efc834730dc5538c38830f5354aaf4185879a08d4182868f0d2217fca0584ee82df29047f1415d8402571a09ed2c51425048e66b8b9c80b7016c059809323d6005e00b94d281672e841a38c80813319543044093a846507a02dcc8500b6026400ac0b3002a024c1a68c2881670054059834711fa31f47878064816702cc00a8093003e0d54079c8f9070e265cb51954118be313c29889dd0dc902ce00a80b3068e23f463e950b00c902ceabb83470fb1026664292f51906024e1a3801480b7321400a801786a6538a00ad2f516ba2e8c51080171692016c5b78093035643a400a4093969212cc9b294830a6214ac5bf802b1719016e00b8ba327ce25cc02d80930dca38fc2988b8d0f3e2dfa049cba307c62dfca418831100202acaa091f7173a1a342fd405b802e4f9c4b989c92859005e5d1801700b6) (ReplayFast.packedGroup 6 0x6fc4254103871e040a061c07702d61a748fe800701860a6c30284811a45030e03b816b23d61a743678607000e051431d8295047a56e436891fd0c0a4fe468d847d08d2030c0d282090ae61d6c03e8a331c522d6c190852b269d08261009616834b01dc34e8007028a18ec9fc860523fa11f488191a9214606940cf8320840b01dc69c8f0e83533524ab1416b80ee05acaa0895282d705ac45e807682df179411391670c0905ae003807712123ae484e909282bb05740b541458e02037403b40b99dd23ffc1044077828a05bc032807706ea07d405c90b5162640a40ed86950e1502e60a2807703ea0dd4b498a3b017e081400389c523de06a400982b50a9e522c6e2854f1ad202e42138047089501de0b7806500ee42d20d9c1b31dce06da0b9c229147e270c5c040a19ae214f4ab64077828a080403b40878da20e54043407780ee051400388a1073a0e6c68580a1035e1a7c34a90290352004c07c854f02e647c46e241afa97e1c2a0b9d01b035e059c2254077828a08040a28173014a02ac4508077000e03e4057823283530a5c0094173828a001c0d4857102e606bc009854f00a202e2161cc53068e2dca119c595005d05ce0a28007035215c491380f98e7a004a03bc1451a16342404f80f9028a001c0b980771c6a004a102d24d028905be5528145877205141dc82050b1a1f8c1b8800713aa0cbc1ee816e840b08141dc4197a21a517a05bcd0b05c616846894007800e065c1ee80b6840b25148c58f0e816f001c03280b71e6d065e4a980b7816e16ac2d48007154a01940cb90b51142342a0cbc0b7000e2a9403282010aca16a41ce839f10aa342485a842f013e059c07c41079e9e492c51f8d090e1102de08380b7017e2b240038107032e02dc4e281c7840a02fc7868d0b013e088c11940b7832e3c346848d130e1a1a7c05b8a3e832f11942058e9a820f421c03280071e6d03be03290b4800f1ab4003954b13da29942d2855d121218cc6a4946080ff0d5459640078d5a4bc454d837d2a1e1ab497889531212179c1be86ad050a47f48388c1f1aca2a040038291052a09f403f837b01bb45b41ce407f8bce226c69c813b0d5a4bc41ba807f1ed2152ca1f8ac7242101fe7df8f0301ba3e7c152805d0bce226c69c813b231a242435692f1070e01fc1168ac70e0618ec45d900b20122374684849f038e01ec57781ce80ff3c0c34586a1020e01fc7088f29085201ec0cb9582800f1ab46b289090bce2a047cf907111361a2c978837d01de057c14283871f7e0a6c7bd91c301863b4c3e6826f000e252430690f281df0b0c7e6870b10aa16a42d58d0b01de0e721bec56123f90896402822510a227621a7d1eb270d0cf61aa80608647076c605430f861e2d6c624898f243d0c3e29a830f132231347bc8c5a861f14d49908f81132a15f44d142ed817a4f8216ad42903550b3e35e8ce681cb039450b4249964a094451541fd86aa268a0a9d1ff121208f4372883710721c743fd8bb916ea56142e5937b0592078c2ba8233223904ce51b8b9281b3191c37985db060e04cc24b940501b251c41bf88371586202438e87750c2652d424880eb059d03969338b10817706fc15387ad0ed202ea013c0e5004e054c47081fd2a8207f40a980e5004e1ab405e8839068e092461b88f1189631341a68c231e1e316c3f082ec8493009c05e8831068e07f40a980e50fa60d3416a8a9d04910b5605e88310fa60d1c16a86ad10721fec41b871d061e30e462e93cd13a2493c322806b26de4dec2be8c6a861f063c356832329ee239c1874323831e1ab447b830f87820bb6927806a85ab1a2435b8c5d107e2d6a124cc6718ea53dc71441fd82a6039401380bd10621f4c124834725924e74a1d83c503f909260a980e5004e02f441887d310720d1c1aa9397273a50ec97d885b267a3ba403587e11e1e4ffa0fed39d2876414c97d415382a6254c4848d39047a3c420a9c909045e009c05e88310f2615bc0fe823d2a8234e419285e50d5a1b5c7f581530d5107f60728ab082a71a9c17a92a509f903960a980e5033b0cbc03941538bca18141de8441121208f4adc95f902a6009c1a380e528021ab469c89bd02760cf41978c25184e57f461a4153869a009e0a995f902a624240fe830f004e067419182ed0ace0fbc3d88119049229ec53e89f905aa2ada191c5e51a6608f435e424982320a14242834f05da2adc5a0419d861e04640fe819d069e2d1c5a08b430a5a12c4a868a16833b0674187811903fa29fc53d8a8314fa14b4258936513f1067669c8153004e17944848d330cad009e5af81ab061e06740fe81530dae02f441c87fb0646009c1f084d322be092453c94ca86472d7c0d5830f023206740fe8153121202f441c87fb06fa5194a658a3d06450df62f280bd10721fec0a9819d061e04645af81ab0dbe532c8d68323835653542e3430f83fa06742f281530e7250b45af95cf11361b7ca6582e78b6240220fec1fd023247ac55841fd82a6374c0ce815312121b5c05e88390ff606ac5af81fd29aa0b9c55594cb0b8d0b9e0d581fd29aa2d7c05e88390ff6171c2f281531a6606ac0ce85752996158426896290dbd07f62f28153121245fc0fe8d3313ee0df47a541fd82a62d7c0d5819d12121b5c05e88390ff62aaca6585c7096e201a0cec153017a20dc38e819d26de)) (q (ReplayFast.packedGroup 6 0x1c7441887d30f863804ac286452c960aa4073838d2422223c5a3845103fe49448f284852a09021e033805f0d6200cc01580b70dc620c43e986d1010e242411784c71ffe139cb6a834d291a32ca05bc6d300be070c05b802b023202649bf40b780be1b4c0e1834d005644cc01580991861021e55684ea80cf1b4c02f802b00ee070c01986d10d62021c37188310fa61fa405b8d5509d60ef405c8cd100ce26a205cc6d300be070c0158122816f1ac4019805f0dc620c43e980770da246341de90ff20a22e341aa9541139d021e02f86d3005601dc01986d10d621b8c41887d31aa60ef48c681c319b101de34e869f260a1bfc907405f8d8e017c03b88af06861b1c36986cf177609243408f9917da0cda03bc6c70da61b3c5dd805f049228ac5c486d1172e06ac019869d00ee2a3c168808716f202dc3f5881d0cf21914982863b0cbe2e8a05bca2b05a22eec401877d26da09cc1f68bb4810f0b448be9055176a206c40e87d30efa414413983bd045e182a03bc6c700be28ac3678bbb03562e243688b970da62c9401986b1167a01dc5da808716f212cc0859273174615dc045d20d26f60ce43fb879d1f09021e363805f0d6200cc3678bbb03561b4c59286d1172e2e2403b808b176901de59e82f9098e176c8be869316f236e44d0405f84d6042c02f80b700ee021c01992730d8e4bcc36386cf17761b4437993af01721ee402d40b989661b1c34e8577297a4c9c9e98451059218ec380941a816f017c045d5410215021e363942a80ef01dc3638e2a80ef026402fc05f0d8e4d4a02fc07700be1b1c3678bbb1842021c263942a810f1b1c36893ae80ef1b1c3698d2e80bf1b1cab240338da21b1c01986d10d8e0b2c01587a680670ea41654029868e3192007c00f0416292c33783be801f003c019805f00520dc48d18007177634bc7cc82512aca0922014c007073201dc04380291df501de121849c80bf0e44007805f237a1c340b4945b14660cea02fc32f03f2082c42a8a3e80670cc401981d30dd2082c51f4033a0d60e44818400f8d5a00cc363916d26de4844a3394d106ee003a019c20f006602642f380071776254448486051502474c8b68ea88067082c00380332152074c0fa89a08067083c01992111a7247f446d96631b921c1c386869f1a1211942ca82010ae60fa41434033841e1ab401988bb1dde0dea019d6190d5a1bc475c8ffb1fe5001e015820f000e00cc2ea802a806701dc69c85e702d647f401584570b3e16842e68d0b1d8e0e7414a87050c79001e03b8d39005605acabb933d2386083c2ea859f0b42342c9ab80771a7200ac0b5950b0bce4cf43568007016202dc007829b24220b04019870b073a11643a740339a0e1c142ea402b80ee017c05c814900ee05ac02f92c523d6081405c802b011600cc35680070de6179c69c80c504520f2c8ac95270fba02fc6ab839d018606a426d832103b2589c28d86e51db63ecc2ba8705106220e48e487e90ff611449b485c7096e016c8cd89b0817302e4079807702d6242411e8033040a57e41f486e9159e0a1c2f4813081e7017c03b816b017216ec484800d047e5a8c8e1808b000e0e1c8ac807d2a4e3dd47c340b981720fb403b40b98206022c02f8069040a01dc0b591eb000e0e1c3728831106e20e43c987d30efe1c743fd8347003e02e4a0b8355024203fc0798c808243007c045803300ee05ac8f592fb18ea55044908c4c81ff1f9c8f19183109d02e65eb8bcd179628bc5e786b70fce478c42784cb0aee431405c82770376039c07f84ad059a0b6a081c16b23d6022c10294cf0dc620e43fd88370e3a20c43f487d30356046401980071242040c090896716622cbc599819101710486003816b035647ac08c803301160814a6786e3106e1c7441c87fb1242040c1c3939d06964bec5338972820701dc0038387031e55045b68b6b29920482045c033040a01dc0b585e71a72031411e808b020610d4098c6ad13be0fa4354872109f5040e36e8ce72d4626da045c0771a72017c0b586dd005608a403d95ba80bf05ac8f5805f01160b8c06282b502bd0376625834716d503164848076811701dc484816b00ee4aa402f8375006647f4003808b018a179c06e857313fe05ca06ec0770bce08140b5808b255200cc35680070b7602c40079175052a3b1a062c07702d65504045805f255200cc00385e70162342404f8ec68187585c3af86ca816319a42ca944b2869022e019805f02d64aa403b85e706e6082c8b683270e0d017e01980770e12037402f816b05c60b7401987090e160814b498eff1d62022c44688551bb5017e0b580330e1606bc10280770d5a001c77085b3018a077c0b6805f1196242435686030742355a02fc033000e3b8403b816b0e1606bc2d981df02da03142f5816b05c600cc102807723d61ab42f389092b720e8415a802f259a45d2019c0770d3a181403b816b23d61a7430380c305c60ad4003803307b60f94849403380ee05ac8f5869d0d9e181c06180b105c60ad411e95b902861b4410291fd050a001c8ac91d3033e3eb47818ff91f3e3b4c0a282ab00be040c01986ff2352021c7f0900b200604c47bf81bf26b5067e36e82cf1a45051603b816b23d61a7430380c322b202c417182b502861b4410283871f5a3c0c7fc8f9f20120aac02f849b0206021c7f0819f1efe) (q (ReplayFast.packedGroup 6 0x1cd4398873b0eea1ef43e7865109761acc9da823525c90396357802881a71abc069802980522e12069c3570d5e005473a86972b463e0c06980e521ee14c4197836281cb1bbc8cf83bd25b6122a069c357017a20c43e988010d5e00541e786b3018632ac008879681872dd41a38c548173009404086af002a0b2435686970d3236446a38d8f05da20dc38e80b91afe1eccac28d7711a634aa05cc1d101021ab45d886972b46081ca5240998a663a7a040c0810d2e1abc00a80252b463e0c0e880990c6e3a8c05c92971caa184474784010d5e005431b8ea30c223a3c15886ad0186034c12886ad01ca191c53840e58d5a29d2069cc170c8e3052061ce9908521bbc18392db1bae037c0638e49018636dc3ab84432dbe122c6be40c78d5a347a061c21704da46548d740b98942128c99f8e8f0c223954809831b1ce902663578015004a1a5c34a869908fe39bcb63863a81031a5c3578015004a568c34a869901023a8c33892692d8d02062ed86b50d2e1abc00a80252b463e0c0e8850105921bbc04c9463106220dc400871d017202043239085171634941de835309160a4c57340818d5e1aac457835315c60a440408e4881731abc812822f12d2081cab695852439026634b86450c761ad437786ad0d5e02642358cab079a00447438df7075648aa04cc6af002a026441882ec81331a5c322863b0d6a1abc00a95a31f060b24377880101320a1414982911bae392401e92971caa017415886111d1e1284040864724ea42149ad83bd0372122c3ab958914b502063558081115d026640086970c8a18ec35780152b461bbc3558099115e0d4c5858ad721ce0d543bd845b12be2bdc3d98afd03ee3b2204cc6af002a1ab4323823124ad009634b8e59004a026407a9116801305640b08008804b0004859814d004a034434a86992162078428d4025813203d4000814d017242cc3568243019e009437786950d361aac34c816725260e3c196851b0a3a084419181b10e3208ac221848b138a29cc19a912f1c8902e634a86990b3a146a05bce991b6e02e40334099804a000435686ab0d5e026405b838705c20ba40e8861d0486030c0338db72b12392401b8a730462019473a8a61144a4a4c2998e3306aa3b2c88940c58d5a2ec458f8a25176e363459b40c3816e1ab4000824303a20e1c01296b5188606e40fc8db71d32562474f883d1c6502fe35682430d5636a205cc8a322ba10e474340b78132009400086ad0d56090c19b96b31f3238e413684f88133000434d80252656467415c8cdd065e5afc37786990cfe482c9b187050aad00960008099056e1a5434c934501ea006c012807d04ce0bac0a79097130a031a04cc2b70002099c0ce869b2c824674909408f84fa568c14d406780ce496c9c24067a70a50ec033856b1d9a493c8fe8e2118660192033d385100e0264766808f0d6650ec1c391eb1c5202dc71085e72a8256e400986e1047a20e43fd80b9035619ec5ac80670f66171c0c58b5c81733b34a1d818f068e01ac473956f13ba30da05bc8070132023c8f58e2928763b3403280d9017a02dcada867a816f20c43f487d30132201ca1d80b7068e068c61c84bd1cf230f205bcecd0132201c04786b3287606ac5ac8b63195617b45ab87b31cf22d7204cc807287641d45ad8ecd011e1acc05b8897035619ec424857d013241641ac83390f92478c0f1938516ba47bc0c08186816f0d1c00f8099a87641d45ad8ecd011e1acc29588490afa41641ac87c903c64e148f78d3f0225023e9c28ecd000e441a033c1870355017eadc86ad002a1b4c484823d17d2573c5b24033a0be409c99a401580b6019c00a81c3000e30b4939808f002a017caa080af0066098495f80070dba0cdc7cc80672d56063c09e805d0dba026435c86e3106e1c7416a80b7115e08841a280e4816f1ae437188390ff620dc38e834d1eee0f0403b409981321b8c41b8b2300ee28d438e82d512062f1204cc6b517aa2c82047c067002a070c0038c2c8067001c335807301a6598c13e88db10524c0c9ec858a802b019c00a805f137202640038086802b001c0198a3d000e4f3401986dd000e023c457807300ce06ac29880bd1062001c055853d233200547298fd2802b2e747ab8014811f00cc0338007068e007c2988c2d00e636e48cf4033800e01dc019800700ce0b54298802b017a20e43fd88370e3a001c4908f7680af14cc02b4087985a021c1dd824e810f30b49e6896b00ef075c18c406780b6017c46b856b1536080c2e78ec901a619ac13e882880b7001c9c3402b8d2a00ac02d80070fe5017e003807280b700ac34a924f021500ce00393cc8057017c015805b2b020d34019805f00561b1c02d86b10dc620e43fd88310fd21b4cac0956d03861b445be8b83013222bc0338b6b00ee2dfc2bb90112bca4254228896f16b215c48d34067906e1c744818a1c80b71b4c02f81c3005600cc36786d10d621bcc03380b70ce61b8c41b88390e3a1fec04380b903562ec45c88b4d16e63804ac2937b0b96023c32282c905a615d42bb81e32716016c1b78a888173017c01586d30386021c66c805f0da6070c0438355016e1ac401986e300ce02e41a392ef105e1e6c17b9639069a277205cc02b069a32e2043c6b10066017c01580b70dc6019c368808703560c6441c87fb26f6172c0e084b3106e) (ReplayFast.packedGroup 6 0x4b148ac804e810301a40008067001202046db80f526a201f4743801d08463a3c2168e9e81030004004869728fe410431d40698012000404b90410dde01a404090da80d3000403480670d5a1abc1fb843a812f3a3c000806708663a62040d6050905018e72e82891c91013e03386ef0d5a1abc74c8db708563a1c1fb8cd314aa0124526400183a2000201eca5d1831000602796b1012e018c027842900121bbc34b86951866000406880991d420204876803d02e602c2000c0bf050a3a3c34b95a300121a54685809b0002183431690a1057a43c47248e5d042a02e41858e7d055a0d0413d8e1b0f0e076c92490cf1d421f4470540b98d5a1aac64a8b3d046a290a000c0bf00021aac5dd82670b6a39543088ea2813706e41c386950de634246d6870b1cfa099c0ed81df01bd018e04d80631866025e04b86972b4603540da82f080c7026c027869700c6343405c95a305e102e637790ec80c7002403183bd0889018e357801509ba1ab41ab8a5d0dc620c43e9806301721abc356835714ba005426e86e310621f4c0318329265102e6357801509ba1ab41ab8a5d0dc620bc6ad8d351a962ff49ac8c628137013cb5840638d5e1ab4ab690511ab1013e21486ad0d2e1abcad18063012e026c3ab80d501e202e400a80e500e603a4142804f01e637146eb8e991c82034a079c073050a10a423580d2809f0024357801501ee03c403989231ec6025c9c3829d04fe1bbc0d9804f07ad0396004804321e502e605c80638dde43b461980e5017e0b8c00486ef0d2a1aac73a838f1cfa03cc5928b3d06c22f0c0d78063020d03ce35780090d560d1c5248e9e81cb1ab400486af1cea0cbc1ab8a5d1d3d018e0dc83870d2a1bcc6848d130e1239f40ef81db00c6037e7058e1b1caa4424157836a81a736dc7098dd681731aac41d409ba362339204cc6970b31020634b86950d361a642328d3c807b1ab435588d0804b0e541c9922480130024619803c8013026c012869703a2002452094c10102491c3ab82bb2ab102063568009048602e401e80250a021aac35786991c9229cc11b89c500ca1acc8738adf105e02046ad8429083251a42c68575049641f498385312c06415c1b38369092a3a34b078db2810302640334009804a020406985010d32002477640d381021134040803d03a2009434c90e51a150206069803d05c60b740e8809b004a1ab435580671cea0e5406f8d0b029a5b3c74c895101ca106c0798db70102249c9d38e4914da06ac11a8d8281e71bbc3db40e580ce1a5c34a80e481bf019c01286970d2a03ca069c03d03a2009434b869501a6019c06f8d0b01e71074072c62d0982228a06fc0670d5e5b3c02b8e9e81a7009434c90e5007a034c00981d11a1622b401240d3807a019405c809b004a0b24356869721425564322837f01a62c7c1b08b3681a701943568347296e324a05cc03d03a202e401282dd05c6037c06980650d5a3cc206fc6951cad034e3558cc8817300f404d86ad0d56090c05c8a731c720e3c1ca94870d5a090c3558a731c3a290401e81d10dde1a5478c81c501e237040d981d92bea064c70740b98d5a1abc00a80652925026e01e82e903a20b8434b8025289e035434c90e5096902060338025083a1ab43578ced08764d840b6403d817200f404d800119ca24a404b80250d2e1a6415c87570f5e1dbcaac8081225651a205cc0250d2a4c4c355803d066e399c04d80010dde1ab434b86af2b4632bc10c82790bae070a04dc0970d560cdc35686af048638e45398871046e00541c1823106be399a01ec03d012f3d04679403d8d3600f415c82b7265500f618380250a021ab434c809b0002567c88a824320d20bacad3875701ae053cb5f8eed00ce02e46cb8da11b3e366c6d8803d0496079c0de84af239e025a05cc09b000241a434c8025029e3bb403380b91c5a10f471740b98d32009477680670d5a090c05c8e43087a3912063c46b265902e634c80251dda019c83496bf2b4e567c35686950d561abc53981e700ae4d2464d812b1d2a147421c91211d05026e6578307004a140417887af261e035c04d80b900ce38cc74c88a31cea188c18b831b1d4639f4705849505660a8205cc69918d9026e34c8c6d01031ab403982850d5e019c74c8dd71b6e10e44938e872b123aac4da4025813639d41ca8e33071e39f40df86ab01022eec0128697017e0a1416e80b901a25a4c2da8f831cde3a8c94b92db018e39546eb8e4900ba184401e80db1d1e0ec406986490c9e3652069c2b301a214043b8823908d61e9423485390b4e163c75040b98136020405f82dd050a39d41ca8e33071e39f40df802503a21bbc34b86951a1612340d78f831ade4a5c96d80c71caa375c0d98e4900ba0abc01e80db031207fc70d87330326025204dc02503a2140434a8ce509ca39d4183814f1c16026c5088e33037a0504823872b01720aec98787af016e36dc6eb8429255502e618385010d2a3a8c38487071f1a0c5c77f8e551d32035c15884950541026e01284e519e61a5c34d825b22024caa040c501004a02040e880b901a61a5cad186ab013622bc103904c8137009404086af002a0bb441b871d10621a5cad18f8301724b6c6eb850101a616f494b8e55059219e433e80e50136020405c8e7516720d145a7832f00c9026e06f849505620d4c1aa8aa70136))))) (q (q (q (ReplayFast.packedGroup 6 0x374c4d540bb8002407c02b403b870e3c0c7a38f291efe00ec0cd80db037a21b40f482850eca271439980c680934b149849221128a01249a88e34816f24248a0952722b202dc05cc00708d902de36e80b3866e0012058d2c5070e00140b0816702d23ca47bf8f471e0600ec0cd80db037a03f443683532159026e2f38e7300ce46349f7934681331194a4b409380021aa482182ff1a923e8201cc62510d100d6033816f22ce4eda00bc09324b600d400b929a806b0d141a68b32802f000401c80352052566400b80650bee00d4009810d009a01440238201065e057201cc0012b32005c2fb8035249e0594a718038812f4274040c5e71a620422038c10905060a04940401780e2005c0409599006a55040038c852aee439c41b871d012e0d1c627801f1c02523432383bd127231fa04bc8370e3a00d4aa08c8503562dbc259948d296a0ef449c8b9e810347ac05940759e7611ea038cc7d068e2e72037c53113b901b607381ce80d354d4922935880c7000480f404f8dae21bca0186450cce20cc2ba928510ce3c7a01cca8502ca2e7201bc6190c2e1bd41864035806a0d1ca064035932e0d54599402d860e0542008c13724dd00262f688ad2696340c31e4001801239d40b486ef02ce175c01680010d063a7c37786ab0d5e3a8c7328e991bee19d400885011a9d00c63e78238805b00b40048e7502ce05843778df71d3e382cb5b8ea0805b002473a802d0d5a090c02391cb02ce0004111816101da462c0b4800d00621a5434d8c45065a00e2016c035006200b400486ad0d561abc74f80370886392474384e90fca2e2201bc0351d3e004408b8e7500121bbc0b4816100de175cb4e40318012000401b92d5006100deb7480088063002496280091cea059c0b0803100ce00b437786ab0d5e06dc01b804f00c638746e08e45033638140084063805a1ab43558a72809f00046ef8de5051e3b7201bc06700121ab434a86ab0d5e1a645818ae512c20f246f98deb0a4a0124890851d15e100c673a8169001100b673a800902d21a5c72c802d006a045c01b80391cea0cbc004807b02c219142ba883309561abc00a86950d36311419682c501aa076cb3b89af009e00c43c0404f800239ec731838b1c5d00e6004807b1cea058400086ab29f224c44fd4037806a019c74f852d002100d673a80390dde37da016ce75006a00b435780090d2a1a640b081670a3637746fa8df30b8209ac8f9402d805a00243778117036e4b14214802d022e063c01a86af002a191400086ad006e018c7318e2f1d3a3a5407581c109264e34ab681eb0ec61dac3e784bb079a24d46c283a5213d00b673a8039005a00d435780150c8a000401b804f00c6398c7178e9d1d2a03ac249938d2ada06ac08e885f13ce02ec84f40638d5e13a4b6c956c809f00e435780090d2a1aac34c8df32db206ac0b0851b06f100de3578e9f2db255b401b80311bd500e60b38008806f1abcab680310356002435686950d561a642218517007a4f444eb402d806a1abc00a80090dde1ab434a869900ce015c74e8e95006e4e34741956d0356012466983fd2242373c01685171be61bec08e8224806f1abc02b86ad1d2a4e34ab683c910c900d637785d08013002400086848063149c00840098002399401a8031009e002401b8db71d3200044a7892700021ab41218f43042a183403a8725217a095472a40358012025c6db826f1ca900c600086ad00c6090c10f911b050a472c02a80311cc2369c6e380351cbd00c60188063043e472c02a86ad04860a1488d80091b6e09bc7278dc31c9a00d623984391c2500c6031911b043e472c02a805100621ab4121828500120004034897b1b6e1bbc24586ad0d5e00e47278dd11d020a94528842900e200d43968791266500e674380390e4e1ccc8da8dd680d300047308da71b8e397c74b803880c7000473280379b6e002472a804f0012562472480370c1a5b6c3b990bd0e661c94551842911463a6403480392c5d013e00480011b6e399474c8e55129e0a941378a290cea3a8c05b8429009e18dc74980631c9218c48d783070e5a13943c88387051a0b62031c6ad0486446c1428dd7251e442c080404f9d320004732826f054a253c72e80630436013c117806d01020c1c12940818d5628ac0008e6509ca0e1c1a3878480db397410d806300023994357801505da20bc40b87830f6a1e6ca388307069a0312027c0630002399435686ab1c920a6411d8a730c6201cc18380648013000435686ab049a013c94b8db71cca3a6403180091c920a641388a73141a282c50486750ef1002600086ad043a0022031c6ad050a090c031404f9b6e013c4518081012e1ab403982430c1a1abca3f86451d323a3c05f8e49092200540098271006e08c42358313178e1f02027c0970d5a188c6db8e991d46016433a8a2904e239d4724892700da2694888804f1d0e375c73e80991c1502066db80811d1d026623981c90745020604b860d00023a644518067089201b414f8e49129600dc0408e93227244a204bc0011cc901b602a806c810309c4b0940699c92000473286ad0d560a7c6eb807314e627142359322809f0004356821d06360af4004cf430485000600080090102025c8538069009d025e034800100121a5c34a8097296636dc00e902e812f0204034800100121094027ce8f1b6e) (ReplayFast.packedGroup 6 0x4fe2c68120824f16340258121802e46b405f8011080602f400a883110021d841e1939b274a4dcc2ec87b2823b4a2432c4101877a1b04af740fd8ad2117c8a740f58ab603f2008c0bf00224e1a068c27f1c05031e298853c802302fc20180ad00c606ac003835d017a20dc38e80110232133406c911d0bda031c0c195ad00ce1914a0c40c7802e1ecc8d6939c8023100c0568063035606648d680170022031c1ac8d5e802306ac00380bd10621fa43e985f717160324a968117065e0044a8f40c992fe2cfcb048b98818f02f44178d5b06fe42249ed8645028102d622b80b6815b01cc2fb89c5017e254a04ecda311b2005a03cc0bd1062200492b88370e3a1dfc183825704b20b340988678805b0d1c08c40258aaa005a00dc56f235a0c9405784b8801b1b74039800d013a021a006c0731c3e1b74093814f00361b64012801508ae15ac494873d0a9e3bc40b6800d01ea470c6309334804b175c00dc13f0022083c9c34011815a006c063802d0022053c36c813f03c6009410581f9023a04841c9807928de3b0c94a8f0b2c663bb4a9185751b921d0c0338f6119e23dec068407983f2006c06380110d16097418f814f0db2015c05a80670192107420b8079088e05c41f381008243053ca7295d705be3f3425380b4823b0db4a3b40ad802204fc227401b8036009609f938680370474008814f027e0cbc105812100360bec66e8025252e4514056829e82430044197811d029e04fc0908de3065e25140548fbd053e0e4c654412180220cbc09082fd2b1d04860fc8011024200b40a786d9027e00bc26c8247128a43bca91412191420476063802d002204fc09085752702005c37580bd10621f4c0b281430af6258c5488ae7023a54b20a1c1652936256a090c0c7002202f441c87fb027e078c37581650286526c09091f8828725644ad81218a621722068c05725fe06ac1aa886502ca256a063c02d0022053c36c813f00465a0c26781d52a463cac0908d750c862512016c0110db204fc00380150046133c47a8245042625142b68add0c85004609f8011041e0542008c13f0022034407091ad12750046068813f026e078c00a8011005a031c0a18b83163e2edc35c96030aea15ec00b84d728d22ec400a8bb7144a05167ae8b36828704fc09b9181027e04dc008802d018e03440f19455002a4fa4359960306aa15d42bd894d002e135ca3489e91eba266a016c137005a2f920a0c33f002d04fe100813f01a2080c0ad8c2c827f080483a8143027e050205ac01500ae019c77684190169050e10183208283080483a801503c64bfc2ba814f0db2052c00b857b075904f61e2806682431584090413185520ac4139412d86d2038c0ee40018002065a091c0010795048600089e482270004531410d8002069a085c0011379041e0008824820700046b24101800248fa07fc00125e103f6000822c81f300041d340f780020eca07ac00124ed03ce000920281e300048d040ef800248da076c0011a0103ae00091b281d30004a2040df80021aa206dc01f181e4d046c240b98a8252a42e4409380021a8c2a8407d9bb23ffa023c0db0126011c8ac96a32a4e01f405c80df270d02e636e80b9066d037ea938f5a80e3179c038409381a216ec04940b780021bc2049c0d101b6037c301806701264fbc40a409380ce034406d80df016e024c0038d3907c200e407580e9102903ae1f0860309e652cc26792330a1635240b6866d0a35024e06880db01be0f8430186dd00ce20549f780e91e3a130c2678337012503a6825861f0942484205bc00101a2036c06f83e10c0603a436e8dd31a7203ac27b84d10b26410c19b904b016d03ae69c8109043e13da074c0d107ea037a073c33d04490396299871f28d5036e48480d08137034436e80e501b647ac25a8337000a026a06dc4b501a2039406d80670e72015c0748645002a306c8c683bd0e7247fc3718017106220bc3e98d5b01cd03a62f3889b09522422073c01521fe55b4b43954681cb034406d80151212037c02a83f9213a03341a740dfa31a034206dc94101a247ac6719386816f034403380b7268d034e2f38ec5150e005a068c03b018b00041ab924f026d00ee01d8c2c817742040fd40758322150a022cd67211e31c201dc0ef008a019403380bb0076031403a853510c901d6003806527d20194142838706aa420441c87fb10621f0c3c98945045e261c4f089bf282e12bc990925d022e3cf42c080172466271c756811f00e9031601d800700ca01149f4806701a2011405d803b018a034c8ea801681a714d4840882f1ab60194a7896870c8a47a49f640d1817600ec063c06510c90316032886500ae001c03293e9210220e43fd882f1ab60d544c3804b002e48d4af094f103c60d648f789ea80970004838403b817602fc0098065000e00ec100854f00ce15bc83a812d291648cc3d185b119f24b141fd804a807702fc1fb8067007610ea05fc001205102ee000924f077101160038065176e019c87388310fa601141dc404980020b947b68048808b000437896a325e215c40228b8280934bc400b4045802e3fd45b9403b808a0124962800502c205a401d4049809201160b3804502c614a403e404980ce4b1400281690092522c8e3805680934b140248945138a03e48c5804722b2153c111802e8093019c03280bb0092)) (q (ReplayFast.packedGroup 6 0x19c002804700ae1b74038802100ce011c00280570bda226c00480b10f99002601080090c8a0014033804700ae1b9441b871d0c2a55049d0941926d10016010930b007217b400280a9808e55dc10780a9231a0ef400a801100ce4cf405b88dd217e157c1ce921122ea005c1ac90a50c8a446c07292e106fe203c4e640a9a67a237490a40058042019c36e8337012a0014760843d1f95025636e807080431b7404a802100e30cdc7e6402180e2025401085ed12721104a00930b00720044083810905222bbc221820f0c5617541ce866500f63692038d30b2802110449c8021020e01c204ac0212bf200549858095015257ec05680b50a4e2c641a283611f523c8c97d40b5962e0d849e68f23273902b65978527166102a601095f9261602541a380a90a4e0d54abb899481530d54abb8992804357e49858095086a02a4afc80150c2a4c2c04a84dd12720ef437188310fa602b401086452c320a449a740218c2a4c2cafc809512720ef400a84dd0dc620c43e98021015b04641a394f518cd0086afc80152616025426e86e3106e1c7469c85ed015238ec07d89390072004433b867905920b5c1668fcd269e3e7c57786650cce34ec221807b02ce05a40b08ff901aa57547948f7f1e8e12440dc81db21be0c140108309054502a6afc80150c2a4c2c04a84dd12720ef42f6889b280210a401c801122320904b0c92b70c8a02b437188370efe02d4779822f00223f347cf8fad2cd21e1c39480a90592055417782771e06035cb2e40a995de57440b38169015102d600a84dd0dc620c43e98119202a0d4c3c740ad9a6e3bcc30d40a99f7e3e7c7818fad1efe45bc794409585e608746ea408d952e2b62042cc9907823152016c02d192501e6006888913a501de0068f3680eb00345db800d1e5901b600690b480cb001c029c00d18590126298908110721fec41887e90fa62352008c00d00a638c402987612a8200446718053009214c47fe404999c60054008805300ca28a4372882f1ab60d1c0248a4480cb005400880530dca20dc41c871d0ff60d1c4358a39148a0d4c70095850b964dec2bf85810c9a0d34036405380ca014c67191d880cb00345124053801a28948eb8015002216f45fd8a2d1286420441c87fb00a6242450d8065145212cc9bd89fd1e7a15d411e823f07ae005a032c015145a00442de8bfb210220bc6ad91d71286012651a804913f9014e8eb9541128500fe4058016802300440d58a1521d22802008c3470ec243a400f400d807e4e1c00380c5017a20c401f87e9001a00442688017099e1a8c2629665274234141e180c88053134426986a3025e0c92008c0c5005200444a2803fad460032014c029017a20c4400800d045e18041de915f270d00a60568011001a004c01480bd106220041178601077a20bc6ad800724ae490402980650bfa1a343f480230bee00fc9d08561002e039c97d8895109d019691d80ae80a708bc01185f70ade59fc02981172cc603ac1908dff0c8a04cc6a18bbc805301dc056802900ca0034003801106ba0c9403a80eb002608bca3880c280eb003401480ad002201dc003835d064a15bc2fb803f80a6004a014c1370022251411780bd106220e43fd87e9001a02b4011802923aa005c01f8b2d1322316c6268dff0b06599483b801f0a5601d201fc017026e02f441887e9001a02b40118011068e2dec5b6887d12d900a60148011000e4ac2014c01104c5003606280110bee02f441888010fa602a4014803f00f202143cb8bf32b560c0c0068b30810b01e403bc01100ed01feb06900e80f300fc01480bd10620044042807921d201fc4c84079805202a4008803f017a20c44008015010a315c62d80d918aa0234117860107a217f42ee85df0d1a17b447687d30bee007c9e087b309da005c596935d0236159412f832f04021dcc3d18079228a3e62046c01100250216400896b2b56007c11780b4807f00a405e88311002004401f896b2b5608bc4a290e9064100fe056803f070e02a400a808d005202f400885f70dba02541a3834b12da22bc87480d906422dd468c85ed16da1ecc00b80130a9e15940768d6f014a38543d1808f0109025600a8011068e2dea018c031097500fe0548029002217dc01f81cb068a00347d4403f8022555a014c02900220372014c029273a063c05480bd105e356c41b871d10621f0c00a80ad050a4874874956d09663804ac28645055204045c5889d165e1acc32591c908a2479423a8477007e025439881ef06ca160498b4101817a20dc38e80a9243a02b49ce93cd21d255b4700958505520b2432284b3070e00a40c7801510721fec3dd88310f862004142834718d61acc20791c908a2479423a8477012200fc04a829f106a1cd411793730eea177c03c882b1be100a601480a9002a487406c8780815302a49e68101017a20c4400811d045e02a400895ab21d2269a08ec011128a43a4080c011015217dc04340a98022004c05480ad05ca44fc9ce40a9845e02b400880bd106257bc1e688011d22495c06140a3890e0d6c2414011817e46b400a8403015a004404480a90146040423080d1027611747b0920f021646fc23f9387065e1c8a080c13f017e4e1a051c0ad0022028c04480bf080604740809386823b0b949c34101823a1a0a008c1270096100c05e8831002202fc09081012065) (q (ReplayFast.packedGroup 6 0x518c19b883723d61c740f2810700634f2409c4029800200440068bb1028a2c7a010c001002200348d68015004200a45d88b1f028a2eda014d1ad002a00042f3956901363b12010c01700424cf400b80210bce46b400a8001035600a44bc897f12de1ecca314029835600044a98017004209948d6801500221b740148b27177a2e2c12894630a623e6441883370fa647ac0694029802e0124013c00100222c5c5978f5d170900860068977235a00545c18063176e01240d54013a8d613ac00b84c512550026700801e8007161401b85870005001e12890f928c5001664993c918a500060068005216a001c002800d000200ec2148009235a018c0098021192e305c6c28d4b1e2620c43f480270052005c063927b02f227ba014c86f014e060a013c7e90fa614c4235800d0aea202c00b8579018e43fca9689ef008205e41ea4021800a0004006803b0026009c322800900c6001c873882f1ab60084b5e88332d0e15d46018016804f17b44b24021a1ce20bc6ad86b3000a0034000803b0026106436a80510bda1be431686452cc60982009c005001a001c000803b001246b403186dd007a02ec010882f1ab6036c41887e90026005c7d88451239224743228833192e359cb0489ee802721bc0094021800a0034003800100760024031886f19f2004e73c81828013001400380091d22004c0838021004e00347988107005215f41904029801a4ca2013c00d000a0004620802700524c5c37088390ff600c4019836117ea4ec46024033801a314c9d88c708063324c1b08c1480530004002800d2c624c5a013c00d1b2634b46b38d8509662b6a010c013000a0034000803b0bda1b5426b84190d9a037a009c005001a000401d85ed015e0084a708017000a001c00680011882004c64b8d670dc2132c1a589ef21d201c42958d848027003400280011882005c2f6801300f2160c3708833106219143f4807e8027005c0138005001a001c8748cf900264a1c6384013a1d2005c013800d000a000462080070bda132c009801f1a0a1b82009c86f001a00ec1b0801b0025009e0068005000231042f68bd3180a1b84265834b1a0a261c8748c0e804317b415e82610cce18f2009c00d002e1b740098cf9007a011405d84cb00e1004e0068a77182d000600680050052000400280bf00ed0006002800d216a0014006808700020bf417d86a7017a1b5c00285ed001a0c840038f37031e00241c38013021a091c02a804d2cfe00841a38c53120a324c0378c62804320e43fd800d17062edc5b98bb30a621ecc2e58fdd002d00260028052800f00140324001800a00046a08043000e46b400a8001001217b436b80df017a20bc6ad88370e3a0014008800d004203f40188645006a009c98340318bda18f4ad6853b09c2043c01940278aea001c01085690b7a00148d68015001a10a40008009017a20dc38e8011006a009c6b18583002e118482e93310ab20f9c96785d4804f0dfc0e6846b017a20dc38e800d29ba21fc57586790cee162416b82a70061008600291ad002a00340008009017a20bc6ad88370e3a17b40088021260a191401a93071b0253743138af8804346b400a8001001217b436b80df098a02f441887e9000a003400b853b19f214fc2288d28800f17b400080090dae001400680391356009c7ac802100e6001c1734027801200e400285ed115a00040138015001a26ac12186d701ee037c26280bd105e356c41887e9280617c47c78ebb013a08c201cc8ad00121b5c07b800126d6000405e88370e3a1b5c0028011001a01cc0039403009e191401acb052a22364a000c00d000a0004014d0e91e6d00060028001005200d41908009000a003401c857d265100e600a800500e900d60008005017a17b436b80df098a00240148015001a297403884df0072154c2a48035010f194c8f48c2c806b0c8400688390ff620bc6ad85c903c600d498386452cc605f470b8f36807320e43fd882f1ab6003401c407190721fec4178d5b10621fa4006801719f214fc2288039acf2472432293071b0a00d6696937b1b2500a62f686d701be00340148f368003002400291ad00010086002800d120233e2000c5ed0dae037c26280bd10721fec41887e9001a005452e80770ae202ac0008021002e33e4050903901710086000886f0bda034423080f50145002600480210bda03bc00b892f002a03cc36b80df098a02f441887d3000a003401c80350ae202ac6a88117064254b46828d4a806b00544178d5b10621fa4006803480a317b472c80c1019e09f44164039801217b436b902101bd00862f68005125e003407786d701be1314010802721d21baa013c00d2a7900862f68017002a02f4002800d1a0a524a004c009004217b40778017125e005436b80df098a02f44178d5b10621fa4002800d10de02bc07c8027006b0cac46c8320804f17b41db80f3014a009c009928300a2546a013c005010d0086874800500ed00266a080058bda34e400280270dae05ec0108009125e486406f4009800a009c0048d390d4e00d457f841b2d1100d6adc88bc80434cf4004cd39000a009c0bd8067017a20c43f48fbb0a020c1c2f6860d1212463444d8d1100ae00246f48135022a042c07692ed2232085412e84c50a26005c2288f471f5a3e7c2a282ab0eed002636b803501e20c540b740058042) (ReplayFast.packedGroup 6 0x4c00082ed10721fec00280090006242411e95b90a5612cc9bd884f0059001e00280032a82004c0c78011000e02f441b871d002a0074190853100420d1c0068c5b122a00a2010c009000a001c05e883100065504484822f003a0c84298801510721fec4178d5b106e1c743bf87d30f8608f4adc8285002600040088023004200c44638b7b1c0256149bd85cb0c8a592c09882d70aea070490883d703de114400b873123ca4734a9640318012001400380bd0006242400e8321002a08f42f395b90f665014016c18b002d008e01989031c022d3c3238b54803b43a40014015800a000cabb8007017a20c43e98009000a179c0018d3900261b741908531002a22bc06686051bf6396c1de90ff028e005a00ac009000a001c05e88310006242419085310fa608f42f38d3900260d1c0068ca1019a18146fd8e5b077a044c0a386c8801b001c05e8831001200140018909045e0c84298807d022e08f42f395b91a72004c3d9801703e60f5c2ba8099106616e43228fb501d9001e0028003001200341c3957723d600540048005023200040098c1b121208bc142801105da3d4441b877f068e3264650890b003e2f5c041825129ae001c13a82a702590056002800d000655dc1c380010026306caa08909045e063c00886e1003a37c402c8023002a06ac29889dd162a2dec8b08b2c802b0034000801318360044370800500065504484822f003a37c402c8023106e1dfc13982cd01c620bc3cd8d5b0e3a20c43c99577070e063c1a3801f002a14c4a6b82f7282e0c444ee811b0392316c04194ff0515008e41c87fb106e1c74004800523d6000cabb83872a82063c0008021068e007c2988084803b00040098c1b00221b8441b871d000a00340019577070e55040c7805d003a030c010834700de007a010c009000a47ac001957709c6179c0098001177a43dc0d587b302a6005a00ec251002a0d1c5938031162900565ed801f27922f22006c0030dba0cdc87483210a623f32002c00900a647ac002800d0059001600190e90026000417688370e3a19cc00680151e62007401083471922001400f402183564f245d8401d801a0b0a00ac0bf0005002e2fa966304fe023c6704009801a42d40018013080a55dc000800905da20c43f48909070a005c2b8833308a2005460d8011001647740bb8e1522325864322801d1de600841a3878927ca2a42010c01f27ca2ae200ec6dd0006004c2028380801700248d682688013000436e80030026242400a8009008e101c84e86db15560202004c01d0006004c202957700020bb441b871d121208bc00a800b15c62b9c0048ae08017000400883491796319c0058c64803b000c009957700020bb441b871d002a306c008801d0692007c01090551de631543238c5a8043000c0098405240d00760018013080a00540008011003a2a7c5858b071569007600180732aee1b74009800105da0e1c0c7801d15b22c04441815713b90076001801300e655dc00082ed106e1c741c3818f00122bec56a888100dd0026323801d00122aa200ec015002600440468e010c7100560098003002a10140364015801a42d400180bf1212025c009800112120ccc00a846500064464b0c8ab3058e16d4b128072802b000c00e80ff0101004e00196a30029000e01c80770bce34e44a98037008e017c01d8003002600e401b8047017a0d1c41c87fb106e1c744a9802300ce01dc01089a313223d344c4873923d601ac187898c8077000c000899c806f000c00080370076267201bc03900ce01dc2f380010026251454086dd013600dc46e80a9242202cc6fe403b8072019c00980770006254c000803d006e00ec8c68591077a005c072939c807b02f41a388390ff620dc3dd801500ce1ce48f5806b231a4b240fe83bd006a40341878fa88073254c1a78953000201dc69c803911d200540098945000626641488195272e26749b4903b06b244c201dc001002a000c1a38195133a0d549b481071e8a501201cc07709fe00de00980030002004400a939d05da20dc38e8347003e0d5429888571322267c014c90313b9004e03b85e71ce601dc99e80770b76005403389530002015c17688310fa6004c8f580d32739004e03380770b76015c8c6890912a6307cadc8d39012a045403380770b76005400082ed10621f4c02b85e7231a4fbc1de8003002627047fc402186aa000e0068f370006254c00086dd1a7256e49c391eb115e242411e80371f76024c0148021116602f44178d5b106e1c7488e93eb1e9a15d452c8066806f016c0ca8037270e254c001805b23d600e408381ab00021b7445780bd10721fec4178d5b25f615f4a7f852b26f62dd201cc0bd105e356c41887e9002e065410692fa806f1b744a9938723d622bc00185e700b602f441887e9000252c47628063002e01840d580c90f6650145c240359212463460f95b91a723eec0118093022a396c68d91672452218c1d7403396ea2dec5969579168500a669c81348007000c010c05b0329000e0008021128a4d9c1178b2112a6004436e80290066005c01a8795165a2ce45878f9928c6001c19b8831106e20bc8f587e90efe202438e8d5b0f3622bc1068275280a0b5c1668f4d000500d60008035002100ce0008011006600d686b8f5d228d00ce4a98001004225149b380110dba1e545968b391f32)))) (q (q (ReplayFast.packedGroup 6 0x13487483470022009c009801f0002063c1c3822f009e550401180170036014c0398063027a13c43eb87d30e3a1fd41e0401b8c8e1aec82d8e010aea15ec40d8033005e1f0c012845124e2204200bc01f0966008a007ca03002d002e00b803f257200ea004c5750af600fa002c0090082003c280804d004216f455280b7001600cc029801b0042003c2bb800d0a0200c42de80092d5600d4035802927220014045802c801f00340248009006e00241a38021009a00c401585bd2d5600d401e806b0052011c02e914b210e1c2c322837506e6003c4a382291496048caae93cf1a16019c029863504fe24f402c8d57144603a4088961680bb16bc01e804d0b5a342c018802900be13240238009001e08a41ce93cf06e21c141178123005a58dc90882f92392016497b8052806f0d1c01b4031ad460104004402180de006e1a38009809201b403a8023009a003c03080b700ba018405b8013154a0024021801b0452048c0d6812502564f3c1718d571c690026b558021031e007c030802b070e0044527879300121fdc40e83c08037007c00a801300c601dc0214009954a0074b558021003e12cc0308015099200c43ea8079001213bc02c85e7003501e609e806321fd006eae19519282d00260048aa5002a00c40098117023e006c03bc229013e01ec892401b8fbe1e7400e96ab003e005426480310042002c01c80430d8a014c2bb880d241a0afc00d93270a1a17842f182a705ae48f203ac0b70066011a038c02f0a1501ae0d5806b115d01962bd950715160ef4032406983ea36ea033c08924c101160318a02807700ec0228d1480cb24e4029404f80b208d4003804e80c714bc033405d8a7215ca02ac5392035005e23080168097119c00b40458b46005a01dc5a7002d00ce2b28016805f135c00b401b8d8641b2006c05d00a9002e0818d68800f001c02e88ae800f001c02c800b006a00340328066801b001c02c800d005e005c02390e9035615ec0058035096659ec0298031003611448e486450066206470040338af6356c37b83390df9006e01a81ab0966005c00d9075005201148cd87ed1021006e0d58017007a00dca5e801b0595002e01780170ce6001c02c800d008e01342b880ab00c606ac2bd91ad00524b5c501806705960e5c0f682010c1e2c4c0d98125031a076c06585190832002a017c02f009600d2017c00700b2003401e846b006600c4023804d0aca43a40d5803b0c8a5ab4b31827d2392119c2328071159a035401b81f502fe385c0d8813b005e042c016812900d200a2038c46521d21594388934d038d00ee87481ab09660034003805900ca019c86c8029007600dc26b8419001a51a4b448575005a1afc82d403b8a462112019c035000e0164006805300ca019c02390e9035612ccb3d8e6d0afa01140708036800f00cc01a800d0062001c02e8047009a0d2c1a288af21d206ac259803b00a61aec323807100ea01dc2ba905a80ef135c905802d03e2001203ac1ab006e0b2c5494071807a41d401b874517c2019a01dc8af21d206ac01885e5007600a42689075261a00dc8af807107c20d8436f802c807722bc01a90e9035612cc01e84e300761f0c3e9807500e6019c67d83c508f613c4048811704024ba203ac4e3006e0b2c89a403b89c606ac01e87f5007601cc01b82cb0e2901ce0bd81748077206c3fa84e3035600ec67d83c080e30c747ed8066800f017400b800d115e001c037c1ab00db43a40234033a67a00cc457800d0356001c8ff8016806747ac0198345006101ae2598034800f001c035802d0bce14e401e9541006a02bc036806f005101ae2f385bd0a7200f435f80072a8200c401a80af06c212cc893806b059601be1928cff22bd01ae35f80072a8200d4259803106c2449c2de806b20ea33ea035c0e1005200c42de853909c6001caa08035015e12cca848067000a01b401686bf06c207c4035912680db542403384e30bce15ec2de803d00da4f9422892110c8a01bc42687fb26f60b2c6fd811280df00f49f58d4300a605ec01b406d8b7a00f43f787e9109a1fd49f5937b00a605ec165406b859605d40294065878e17dc3398429115e019c258846b1fda0fdc030d6a3008d017e2d2801680bb01348f58048800f001c1a5803080b70d1c0044001800233da02cc00126a9015e000958680ab0004715405380022eea027c00114e50136000883a809300044c1404780022682022c00110b9010e0008a48808300046b6403d8002231201dc001118100e60008c76806f00045cb403580022de2019c00116a500c60008b3c805b0004592402980022e22013c0011945008e0008c588043000464f401d80022f6200ac00118d1004e000891280230004487400d80022f0a004c0011485001e000897c800b00045154003aae2005a000c003002600240028007001a00445c58b2f004e02f44178d5b000243a48f5942d006a2d1471e8b7c800300140068013000e00445c58027017a20dc38e8001170a000caa08b6b170e191ca028e010aea4f349bb81aa801b0034008d6a3000500360028003068e0044006801300020bb441b871d000e000c0029541068e312c63280152792319a00ac009000e47ac9e6400d800e00140018013001a0d1c635850f1941003600380050006550400983470f02316c83a8c79001a0046abb801e801b) (ReplayFast.packedGroup 3 0x2403980530c8e094470087ab103a17842f1879d06a100260268201031e00341c38063027a019401981b7012211ec3e287c70ff2208c1e04003809a0cbca8f400180b6003402490e9068e000400f80270006010c02b803924a249943e986450c8e1fd402985c72392003c00b40038092003402690e9068e009c009801f000200840018059030a37fc011884700124fac02988ad00a201a4589860f020a002c022805508320534413400b8ae2002a001c01321d2007c00695410046005c01480530c8e1aec00d905b0aea15ec0018033005e355c0258024805301cc031813d159613c403887db05ea1e62010c049001a)) (q (ReplayFast.packedGroup 2 0x8c00b937b15261fd402987d320a251441de893900b1000e02d8001022e0034026804921d20d1c00a82010c1e008c00b800300b2013c1e6952f11be0b240488fef053e006471a4003801a0d1c024804d21d2000408b80150402183c00b8023023e046c00880270026007c02d83010006007435f8501001a) (q (ReplayFast.packedGroup 1 0x1b9c000c061009200040038005016e15c40234001808e000405f800480030d1c0018001022e013402490e9001a007c0138015008600e402b82010c1e) (ReplayFast.packedGroup 0 0xc0d080008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33544 : (runProg 6 (evenMask 217) (s33544,get4 s33544 0) p33544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h90 h93 h104 h108 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33544 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,(R (R (R Z7838 u52 52) u108 108) u116 116),(R u1 Z3 1)⟩,⟨(R u76 Z796 76),(R Z5062 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1764,Z5472,Z1764,Z1764⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6194 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4233,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1062 117),(R Z5198 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1968,(R Z5563 u93 93),Z1968,Z1968⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z6610 u104 104),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4395 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1294 30),Z5297,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2189,Z5681,Z2189,Z2189⟩,⟨Z3255,(R (R Z7020 u52 52) u116 116),Z3255,Z3255⟩⟩,⟨⟨Z632,(R Z4952 u93 93),Z632,Z632⟩,⟨(R Z1603 u93 93),(R Z5375 u90 90),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2411,Z5840,Z2411,Z2411⟩,⟨Z3515,(R (R Z7486 u52 52) u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R (R Z5080 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1814,(R Z5509 u93 93),Z1814,Z1814⟩,⟨Z2657,Z6302,Z2657,Z2657⟩⟩,⟨⟨Z288,(R Z4276 u90 90),Z288,Z288⟩,⟨Z1129,Z5220,Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R Z5585 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),(R (R Z6702 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4548,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1381,(R Z5322 u90 90),Z1381,Z1381⟩,⟨Z2241,Z5707,Z2241,Z2241⟩,⟨Z3339,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z679,(R Z4977 u93 93),Z679,Z679⟩,⟨Z1659,(R Z5394 u90 90),Z1659,Z1659⟩,⟨Z2437,Z5974,Z2437,Z2437⟩,⟨Z3591,(R (R Z7630 u52 52) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5112 u84 84) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1843 u52 52),(R Z5526 u93 93),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6378,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4305 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z5240,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2055,Z5610,Z2055,Z2055⟩,⟨(R u57 Z3032 57),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4904 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1461,(R Z5340 u90 90),Z1461,Z1461⟩,⟨(R (R Z2318 u46 46) u61 61),Z5771,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3385,(R (R Z7276 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),Z5012,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1715,(R Z5416 u90 90),Z1715,Z1715⟩,⟨Z2461,Z6046,Z2461,Z2461⟩,⟨Z3665,(R (R Z7737 u28 28) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4099,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z964 u84 84),(R Z5151 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1905 117),(R Z5544 u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2860,(R Z6514 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z339 7),Z4366,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1217,Z5272,Z1217,Z1217⟩,⟨Z2131,Z5642,Z2131,Z2131⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6915 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),Z4935,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1566,(R Z5357 u90 90),Z1566,Z1566⟩,⟨(R u126 Z2380 126),Z5802,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3446,Z7367,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z751 71),Z5036,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z5434,Z1746,Z1746⟩,⟨(R u57 Z2521 57),Z6118,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3722,(R (R (R Z7792 u52 52) u108 108) u116 116),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3784,(R (R (R Z7849 u52 52) u108 108) u116 116),(R u1 Z7 1)⟩,⟨Z800,(R Z5067 u84 84),Z800,Z800⟩,⟨Z1787,Z5479,Z1787,Z1787⟩,⟨(R Z2611 u118 118),(R Z6218 u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4257 u90 90) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u30 Z1081 30),(R Z5202 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z1975 u118 118),(R Z5567 u93 93),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2940 57),Z6626,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4403 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z5306,Z1358,Z1358⟩,⟨Z2207,Z5687,Z2207,Z2207⟩,⟨(R (R Z3259 u125 125) u128 128),Z7055,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z649 u93 93),Z4961,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u30 Z1609 30),(R Z5380 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2418,Z5846,Z2418,Z2418⟩,⟨Z3524,(R (R Z7520 u52 52) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),(R (R Z5085 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,(R Z5513 u93 93),Z1818,Z1818⟩,⟨(R Z2661 u116 116),Z6322,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z292,(R Z4283 u90 90),Z292,Z292⟩,⟨(R u7 Z1139 7),(R Z5224 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z5591,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z6746 u52 52) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z473,Z4564,Z473,Z473⟩,⟨Z1391,(R (R Z5327 u90 90) u93 93),Z1391,Z1391⟩,⟨Z2247,Z5736,Z2247,Z2247⟩,⟨Z3353,(R (R (R Z7168 u52 52) u108 108) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z687,Z4985,Z687,Z687⟩,⟨(R u65 Z1689 65),(R Z5398 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2441,(R Z5990 u28 28),Z2441,Z2441⟩,⟨Z3635,(R (R Z7671 u52 52) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z915 u90 90),(R Z5117 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5531 u93 93),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2831,(R (R Z6394 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z326 71),(R Z4311 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,Z5246,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z5615,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z6864 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4909 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5344 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2326,Z5777,Z2326,Z2326⟩,⟨Z3412,(R (R Z7290 u52 52) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z722 7),Z5016,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R Z5420 u93 93),Z1726,Z1726⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6062 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3689,(R (R (R Z7757 u28 28) u52 52) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4128 u84 84) u90 90),Z141,Z141⟩,⟨Z969,(R Z5165 u84 84),Z969,Z969⟩,⟨Z1919,(R Z5549 u93 93),Z1919,Z1919⟩,⟨(R u117 Z2865 117),(R Z6538 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4374 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1228,Z5278,Z1228,Z1228⟩,⟨Z2151,Z5664,Z2151,Z2151⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6928 u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4939 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1572,(R Z5362 u90 90),Z1572,Z1572⟩,⟨(R u126 Z2388 126),Z5809,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3472,(R (R (R Z7393 u52 52) u108 108) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R Z779 u12 12),Z5042,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1752,Z5445,Z1752,Z1752⟩,⟨(R u121 Z2541 121),Z6134,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3735,(R (R Z7806 u52 52) u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3818,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z804,(R Z5072 u84 84),Z804,Z804⟩,⟨Z1792,Z5492,Z1792,Z1792⟩,⟨Z2632,Z6242,Z2632,Z2632⟩⟩,⟨⟨Z247,(R Z4263 u90 90),Z247,Z247⟩,⟨Z1103,(R Z5207 u90 90),Z1103,Z1103⟩,⟨(R u7 Z1984 7),(R Z5572 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),(R Z6654 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4415 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R Z5314 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2226,Z5692,Z2226,Z2226⟩,⟨Z3318,(R (R Z7066 u52 52) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z653,(R Z4968 u93 93),Z653,Z653⟩,⟨Z1638,(R Z5384 u90 90),Z1638,Z1638⟩,⟨Z2428,Z5856,Z2428,Z2428⟩,⟨Z3550,(R (R Z7564 u52 52) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨Z875,(R Z5093 u84 84),Z875,Z875⟩,⟨Z1823,(R Z5518 u93 93),Z1823,Z1823⟩,⟨Z2665,Z6338,Z2665,Z2665⟩⟩,⟨⟨Z296,(R Z4288 u90 90),Z296,Z296⟩,⟨(R u7 Z1148 7),(R Z5229 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,Z5598,Z2042,Z2042⟩,⟨Z3018,(R Z6814 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z484,Z4614,Z484,Z484⟩,⟨Z1427,(R (R Z5331 u90 90) u93 93),Z1427,Z1427⟩,⟨Z2254,Z5750,Z2254,Z2254⟩,⟨Z3372,(R (R Z7186 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z701 u94 94),Z4992,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1698 65),(R Z5403 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2448,(R Z6010 u104 104),Z2448,Z2448⟩,⟨Z3645,(R (R Z7703 u52 52) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4057 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,(R Z5127 u84 84),Z926,Z926⟩,⟨Z1871,(R Z5535 u93 93),Z1871,Z1871⟩,⟨(R Z2851 u53 53),(R Z6434 u108 108),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z331 71),Z4318,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1195,Z5257,Z1195,Z1195⟩,⟨(R u121 Z2115 121),Z5619,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3056 121),(R (R (R Z6876 u52 52) u104 104) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z535,(R Z4921 u90 90),Z535,Z535⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5349 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2336,Z5788,Z2336,Z2336⟩,⟨Z3424,Z7298,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z736 71),Z5022,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1732,(R Z5424 u93 93),Z1732,Z1732⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6082 u104 104),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3707,(R (R (R Z7768 u28 28) u52 52) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z164,(R Z4180 u84 84),Z164,Z164⟩,⟨Z982,(R Z5180 u84 84),Z982,Z982⟩,⟨Z1931,(R Z5553 u93 93),Z1931,Z1931⟩,⟨Z2876,(R (R Z6554 u28 28) u108 108),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z363 71),(R Z4380 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1233 u84 84),Z5283,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5669,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R Z6942 u108 108),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4943 u90 90),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1586,(R Z5366 u90 90),Z1586,Z1586⟩,⟨(R u126 Z2394 126),Z5817,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3498,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R Z784 u12 12),Z5048,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1756,Z5455,Z1756,Z1756⟩,⟨(R u121 Z2548 121),(R Z6150 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,(R (R Z7815 u52 52) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R (R Z5076 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1799,Z5501,Z1799,Z1799⟩,⟨(R Z2638 u52 52),(R Z6278 u108 108),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z270,(R Z4271 u90 90),Z270,Z270⟩,⟨(R (R Z1124 u94 94) u118 118),Z5213,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),(R Z5578 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),(R (R (R Z6682 u52 52) u104 104) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z447,Z4432,Z447,Z447⟩,⟨Z1373,(R Z5318 u90 90),Z1373,Z1373⟩,⟨(R Z2237 u108 108),Z5699,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3326,(R (R Z7080 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u30 Z658 30),(R Z4972 u93 93),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5389 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2432,Z5958,Z2432,Z2432⟩,⟨Z3570,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z885,(R (R Z5104 u84 84) u93 93),Z885,Z885⟩,⟨Z1831,(R Z5522 u93 93),Z1831,Z1831⟩,⟨(R u117 Z2764 117),(R Z6362 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4295 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R Z5234 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2050,Z5602,Z2050,Z2050⟩,⟨(R u57 Z3022 57),(R Z6834 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z512,Z4676,Z512,Z512⟩,⟨(R u30 Z1450 30),(R (R Z5335 u90 90) u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2295,Z5759,Z2295,Z2295⟩,⟨Z3378,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z705,Z4997,Z705,Z705⟩,⟨(R u65 Z1704 65),(R Z5409 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2452,Z6030,Z2452,Z2452⟩,⟨Z3653,(R (R Z7716 u52 52) u116 116),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4067 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R Z5142 u84 84),Z943,Z943⟩,⟨Z1899,(R Z5540 u93 93),Z1899,Z1899⟩,⟨(R u117 Z2855 117),Z6462,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4348,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1203,Z5267,Z1203,Z1203⟩,⟨(R u121 Z2123 121),Z5632,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),Z6892,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4927,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1553,(R Z5353 u90 90),Z1553,Z1553⟩,⟨(R Z2345 u125 125),Z5796,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3430,(R (R Z7341 u52 52) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z745 71),Z5028,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1740,(R Z5429 u93 93),Z1740,Z1740⟩,⟨Z2507,Z6102,Z2507,Z2507⟩,⟨Z3713,(R (R Z7780 u52 52) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4197 u93 93),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1044,(R (R Z5194 u90 90) u93 93),Z1044,Z1044⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5558 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6582 u104 104),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4389 u93 93),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u57 Z1248 57),Z5292,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2185 u108 108),Z5674,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6987 u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z609,(R Z4947 u90 90),Z609,Z609⟩,⟨Z1598,(R Z5371 u90 90),Z1598,Z1598⟩,⟨Z2403,Z5827,Z2403,Z2403⟩,⟨Z3505,(R (R Z7472 u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5057 u84 84) u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1760,Z5464,Z1760,Z1760⟩,⟨Z2570,Z6170,Z2570,Z2570⟩,⟨Z3761,(R (R (R Z7828 u52 52) u108 108) u116 116),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,(R (R (R (R Z7844 u52 52) u104 104) u108 108) u116 116),(R u1 Z4 1)⟩,⟨(R u76 Z797 76),(R Z5063 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1765,Z5474,Z1765,Z1765⟩,⟨Z2596,Z6202,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4249,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5199 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5564 u93 93),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z6614 u108 108),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4396 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1305 30),Z5301,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2194,Z5682,Z2194,Z2194⟩,⟨Z3256,(R (R (R Z7032 u52 52) u108 108) u116 116),Z3256,Z3256⟩⟩,⟨⟨Z638,Z4957,Z638,Z638⟩,⟨Z1604,(R Z5376 u90 90),Z1604,Z1604⟩,⟨Z2413,Z5841,Z2413,Z2413⟩,⟨Z3517,(R Z7497 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3831,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R (R Z5081 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1815,(R Z5510 u93 93),Z1815,Z1815⟩,⟨Z2658,(R Z6310 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z289,(R Z4278 u90 90),Z289,Z289⟩,⟨(R u7 Z1132 7),Z5221,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),(R Z5586 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),(R (R Z6710 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4554,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1384,(R Z5324 u90 90),Z1384,Z1384⟩,⟨Z2243,Z5715,Z2243,Z2243⟩,⟨Z3341,(R (R Z7143 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z680,(R Z4978 u93 93),Z680,Z680⟩,⟨(R u1 Z1663 1),(R Z5395 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2438,Z5978,Z2438,Z2438⟩,⟨Z3611,(R Z7643 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5113 u84 84) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1848,(R Z5527 u93 93),Z1848,Z1848⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6382 u104 104),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4307 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z5241,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2056,Z5611,Z2056,Z2056⟩,⟨(R u57 Z3033 57),Z6856,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z519,(R (R Z4905 u84 84) u90 90),Z519,Z519⟩,⟨(R Z1473 u61 61),(R Z5341 u90 90),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5772,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3386,(R (R Z7281 u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),Z5013,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1720,(R Z5417 u90 90),Z1720,Z1720⟩,⟨Z2463,Z6050,Z2463,Z2463⟩,⟨Z3672,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4117,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),(R Z5155 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1909 117),(R Z5545 u93 93),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2862 117),(R Z6518 u108 108),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4371 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,Z5274,Z1222,Z1222⟩,⟨Z2136,Z5652,Z2136,Z2136⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6919,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z583 76),Z4936,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1568,(R Z5358 u90 90),Z1568,Z1568⟩,⟨(R u126 Z2382 126),Z5804,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3469,(R (R Z7375 u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨Z758,Z5037,Z758,Z758⟩,⟨Z1749,Z5436,Z1749,Z1749⟩,⟨(R u57 Z2522 57),Z6122,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3725,(R Z7798 u104 104),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3787,(R (R (R Z7851 u52 52) u108 108) u116 116),(R u1 Z12 1)⟩,⟨(R u76 Z801 76),(R Z5068 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1788,Z5480,Z1788,Z1788⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z6226 u52 52) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4259 u90 90) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R Z5203 u90 90),Z1082,Z1082⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5569 u93 93),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z2941 57),(R Z6634 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4409 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1362 u28 28),Z5311,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2210,Z5688,Z2210,Z2210⟩,⟨(R (R Z3260 u125 125) u128 128),Z7056,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z650 u93 93),Z4964,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1614,(R Z5381 u90 90),Z1614,Z1614⟩,⟨Z2423,Z5850,Z2423,Z2423⟩,⟨Z3545,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R (R Z5086 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,(R Z5514 u93 93),Z1819,Z1819⟩,⟨(R Z2662 u116 116),Z6326,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z293,(R Z4284 u90 90),Z293,Z293⟩,⟨(R u7 Z1141 7),(R Z5225 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z5593,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6791 u52 52) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4585,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1392,(R (R Z5328 u90 90) u93 93),Z1392,Z1392⟩,⟨Z2248,Z5738,Z2248,Z2248⟩,⟨Z3355,Z7173,Z3355,Z3355⟩⟩,⟨⟨Z693,Z4988,Z693,Z693⟩,⟨(R u65 Z1692 65),(R Z5400 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2443,Z5994,Z2443,Z2443⟩,⟨Z3641,(R (R (R Z7680 u52 52) u104 104) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3884,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5118 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5532 u93 93),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2833,(R Z6410 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z327 71),(R Z4314 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1187,Z5248,Z1187,Z1187⟩,⟨(R u57 Z2095 57),Z5616,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),(R Z6865 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4914 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5345 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2330,Z5778,Z2330,Z2330⟩,⟨Z3413,(R (R Z7292 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z723 7),Z5019,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1727,(R Z5421 u93 93),Z1727,Z1727⟩,⟨(R (R Z2480 u46 46) u64 64),Z6070,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3690,(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4133 u84 84) u93 93),Z160,Z160⟩,⟨Z971,(R Z5172 u84 84),Z971,Z971⟩,⟨Z1924,(R Z5550 u93 93),Z1924,Z1924⟩,⟨(R u117 Z2866 117),(R Z6542 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4376 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),Z5279,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5665,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z6930 u52 52) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4940 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1578,(R Z5363 u90 90),Z1578,Z1578⟩,⟨(R u126 Z2390 126),Z5810,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3475,(R (R Z7409 u52 52) u116 116),Z3475,Z3475⟩⟩,⟨⟨(R Z780 u12 12),Z5044,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1753,Z5447,Z1753,Z1753⟩,⟨(R u121 Z2542 121),Z6138,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3737,(R (R Z7808 u104 104) u108 108),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3820,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z808,(R (R Z5073 u84 84) u90 90),Z808,Z808⟩,⟨Z1793,Z5493,Z1793,Z1793⟩,⟨(R Z2634 u52 52),(R Z6254 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z267,(R Z4264 u90 90),Z267,Z267⟩,⟨Z1105,(R Z5208 u93 93),Z1105,Z1105⟩,⟨(R u7 Z1986 7),(R Z5574 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6666 u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4416 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1366 u28 28),(R Z5315 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2230,Z5693,Z2230,Z2230⟩,⟨Z3319,Z7070,Z3319,Z3319⟩⟩,⟨⟨Z654,(R Z4969 u93 93),Z654,Z654⟩,⟨Z1640,(R Z5385 u90 90),Z1640,Z1640⟩,⟨Z2429,Z5861,Z2429,Z2429⟩,⟨Z3564,(R (R Z7576 u52 52) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z877,(R Z5096 u84 84),Z877,Z877⟩,⟨Z1825,(R Z5519 u93 93),Z1825,Z1825⟩,⟨(R u117 Z2757 117),(R (R Z6342 u52 52) u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4289 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R Z5230 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2044,Z5599,Z2044,Z2044⟩,⟨(R u57 Z3019 57),(R (R Z6816 u52 52) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4620,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u76 Z1430 76),(R (R Z5332 u90 90) u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2256,Z5754,Z2256,Z2256⟩,⟨Z3373,(R (R Z7213 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R Z702 u94 94),Z4994,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1700 65),(R Z5405 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2449,(R Z6014 u108 108),Z2449,Z2449⟩,⟨Z3647,Z7705,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4059 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z938,(R Z5128 u84 84),Z938,Z938⟩,⟨Z1893,(R Z5536 u93 93),Z1893,Z1893⟩,⟨(R u117 Z2852 117),Z6438,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4329,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,Z5261,Z1197,Z1197⟩,⟨(R u121 Z2117 121),Z5623,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3057 121),(R (R (R Z6879 u52 52) u108 108) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z538,(R Z4923 u93 93),Z538,Z538⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5350 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2339,Z5789,Z2339,Z2339⟩,⟨Z3425,(R Z7303 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z739 71),Z5023,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1734,(R Z5425 u93 93),Z1734,Z1734⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6086 u108 108),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3708,(R (R Z7774 u52 52) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4184 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5181 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1937,(R Z5554 u93 93),Z1937,Z1937⟩,⟨Z2878,(R Z6558 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z365 71),(R Z4383 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1234 u84 84),Z5284,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2171,Z5670,Z2171,Z2171⟩,⟨Z3211,(R (R Z6944 u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z4944 u90 90),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨Z1588,(R Z5367 u90 90),Z1588,Z1588⟩,⟨Z2396,Z5818,Z2396,Z2396⟩,⟨Z3500,(R Z7456 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z785 76),Z5050,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1757,Z5457,Z1757,Z1757⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6154 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3757,(R (R Z7821 u52 52) u116 116),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R (R Z5077 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1805,Z5502,Z1805,Z1805⟩,⟨Z2652,(R (R Z6286 u52 52) u116 116),Z2652,Z2652⟩⟩,⟨⟨Z271,(R Z4272 u90 90),Z271,Z271⟩,⟨(R (R Z1126 u94 94) u118 118),Z5215,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1995 7),(R Z5579 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),(R Z6686 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z450,Z4444,Z450,Z450⟩,⟨Z1375,(R Z5319 u90 90),Z1375,Z1375⟩,⟨(R Z2238 u108 108),Z5700,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3333,(R (R Z7105 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z663,(R Z4973 u93 93),Z663,Z663⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5390 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2433,Z5962,Z2433,Z2433⟩,⟨Z3572,(R (R Z7603 u52 52) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z887,(R (R Z5105 u84 84) u93 93),Z887,Z887⟩,⟨Z1833,(R Z5523 u93 93),Z1833,Z1833⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6366,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4296 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z5235,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,Z5603,Z2052,Z2052⟩,⟨(R u57 Z3029 57),(R Z6835 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4700,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u30 Z1453 30),(R (R Z5337 u90 90) u93 93),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2310,Z5760,Z2310,Z2310⟩,⟨Z3380,Z7262,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z707 7),Z4999,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,(R Z5410 u90 90),Z1706,Z1706⟩,⟨Z2453,Z6034,Z2453,Z2453⟩,⟨Z3656,(R (R Z7721 u52 52) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4068 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z954,(R Z5147 u84 84),Z954,Z954⟩,⟨(R u117 Z1900 117),(R Z5541 u93 93),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2856,(R Z6478 u108 108),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z336 7),Z4352,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1206,Z5268,Z1206,Z1206⟩,⟨(R u121 Z2125 121),Z5633,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3069,(R Z6897 u108 108),Z3069,Z3069⟩⟩,⟨⟨(R u76 Z575 76),Z4930,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1554,(R Z5354 u90 90),Z1554,Z1554⟩,⟨(R Z2346 u125 125),Z5799,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3441,(R Z7353 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z746 71),Z5029,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,(R Z5430 u93 93),Z1741,Z1741⟩,⟨(R u57 Z2509 57),Z6106,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3715,(R Z7788 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4199 u93 93),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1046 u53 53),(R Z5195 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5559 u93 93),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6586 u108 108),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z387,(R Z4391 u93 93),Z387,Z387⟩,⟨(R u121 Z1276 121),Z5293,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2186 u108 108),Z5678,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z6990 u52 52) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z620,(R Z4949 u90 90),Z620,Z620⟩,⟨(R Z1600 u93 93),(R Z5372 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2404,Z5835,Z2404,Z2404⟩,⟨Z3508,(R (R Z7477 u52 52) u116 116),Z3508,Z3508⟩⟩,⟨⟨(R u76 Z791 76),(R Z5058 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1761,Z5466,Z1761,Z1761⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6174,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3762,(R (R Z7830 u52 52) u116 116),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R (R (R Z7846 u52 52) u104 104) u116 116),(R u1 Z5 1)⟩,⟨Z798,(R Z5064 u84 84),Z798,Z798⟩,⟨Z1773,Z5475,Z1773,Z1773⟩,⟨(R (R Z2607 u116 116) u118 118),Z6206,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4255 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,(R Z5200 u90 90),Z1076,Z1076⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5565 u93 93),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z6618,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4397 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5302,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2196,Z5684,Z2196,Z2196⟩,⟨Z3257,Z7037,Z3257,Z3257⟩⟩,⟨⟨(R Z646 u93 93),Z4959,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1605 u93 93),(R Z5377 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2415,Z5842,Z2415,Z2415⟩,⟨Z3519,(R (R Z7499 u52 52) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3833,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R (R Z5082 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,(R Z5511 u93 93),Z1816,Z1816⟩,⟨Z2659,Z6314,Z2659,Z2659⟩⟩,⟨⟨Z290,(R Z4280 u90 90),Z290,Z290⟩,⟨(R u7 Z1135 7),(R Z5222 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z5587,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),(R Z6726 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4556,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1388,(R Z5325 u90 90),Z1388,Z1388⟩,⟨Z2244,Z5716,Z2244,Z2244⟩,⟨Z3351,(R (R Z7156 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z682,Z4979,Z682,Z682⟩,⟨(R u1 Z1666 1),(R Z5396 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2439,Z5982,Z2439,Z2439⟩,⟨Z3613,(R (R Z7648 u28 28) u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z913 u84 84),(R (R Z5114 u84 84) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5529 u93 93),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2825,(R Z6386 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),(R Z4308 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z5242,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z5612,Z2083,Z2083⟩,⟨(R u57 Z3034 57),(R Z6859 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4907 u84 84) u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5342 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5773,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3388,(R (R (R Z7285 u52 52) u104 104) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),Z5014,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,(R Z5418 u93 93),Z1723,Z1723⟩,⟨Z2472,Z6054,Z2472,Z2472⟩,⟨Z3675,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4119,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z967 u84 84),(R Z5158 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1911 117),(R Z5546 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2863 117),(R (R Z6526 u52 52) u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4372 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1223,Z5275,Z1223,Z1223⟩,⟨Z2140,Z5661,Z2140,Z2140⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6920,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),(R Z4937 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1569,(R Z5360 u90 90),Z1569,Z1569⟩,⟨(R u126 Z2384 126),Z5805,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3470,(R (R Z7381 u52 52) u116 116),Z3470,Z3470⟩⟩,⟨⟨Z773,Z5040,Z773,Z773⟩,⟨Z1750,Z5437,Z1750,Z1750⟩,⟨(R u121 Z2535 121),Z6126,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3732,(R Z7799 u108 108),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z802 76),(R Z5070 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1790,Z5481,Z1790,Z1790⟩,⟨Z2613,Z6234,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4260 u90 90) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 Z1087 30),(R Z5205 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1977,(R Z5570 u93 93),Z1977,Z1977⟩,⟨(R u57 Z2945 57),(R Z6638 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4411 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),Z5312,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2212,Z5690,Z2212,Z2212⟩,⟨(R (R Z3261 u125 125) u128 128),Z7059,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4966 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u30 Z1620 30),(R Z5382 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2426,Z5852,Z2426,Z2426⟩,⟨Z3546,(R (R (R Z7559 u52 52) u104 104) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,(R (R Z5087 u84 84) u90 90),Z859,Z859⟩,⟨Z1820,(R Z5515 u93 93),Z1820,Z1820⟩,⟨(R Z2663 u116 116),(R Z6330 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z294,(R Z4285 u90 90),Z294,Z294⟩,⟨(R u7 Z1143 7),(R Z5227 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2038,Z5596,Z2038,Z2038⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6802 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4594,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1393,(R (R Z5329 u90 90) u93 93),Z1393,Z1393⟩,⟨Z2250,Z5742,Z2250,Z2250⟩,⟨Z3357,Z7179,Z3357,Z3357⟩⟩,⟨⟨Z696,Z4989,Z696,Z696⟩,⟨(R u65 Z1694 65),(R Z5401 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2444,Z5998,Z2444,Z2444⟩,⟨Z3642,(R (R (R Z7683 u52 52) u108 108) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3885,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,(R Z5120 u84 84),Z917,Z917⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z5533 u93 93),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2834,Z6418,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z329 71),(R Z4315 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1189,Z5251,Z1189,Z1189⟩,⟨(R u57 Z2099 57),Z5617,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3048 121),(R (R Z6867 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4915 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5346 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2332,Z5782,Z2332,Z2332⟩,⟨Z3415,Z7294,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z725 7),Z5020,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R Z5422 u93 93),Z1729,Z1729⟩,⟨Z2484,Z6074,Z2484,Z2484⟩,⟨Z3691,(R (R (R (R Z7764 u28 28) u52 52) u108 108) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4150 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z973,(R Z5176 u84 84),Z973,Z973⟩,⟨Z1925,(R Z5551 u93 93),Z1925,Z1925⟩,⟨Z2868,(R Z6546 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z361 71),(R Z4377 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1230 u84 84),Z5280,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5666,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z6934,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z4941 u90 90),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1584,(R Z5364 u90 90),Z1584,Z1584⟩,⟨(R u126 Z2391 126),Z5814,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3489,(R (R Z7421 u52 52) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z781 u12 12),Z5045,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1754,Z5452,Z1754,Z1754⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6142,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3738,(R (R (R Z7810 u52 52) u104 104) u116 116),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,(R (R (R Z5074 u84 84) u90 90) u93 93),Z811,Z811⟩,⟨Z1794,Z5496,Z1794,Z1794⟩,⟨(R Z2635 u52 52),Z6262,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z268,(R Z4266 u90 90),Z268,Z268⟩,⟨Z1108,Z5209,Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R Z5575 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2949 121),(R (R Z6674 u104 104) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z436,(R Z4417 u93 93),Z436,Z436⟩,⟨Z1369,(R Z5316 u90 90),Z1369,Z1369⟩,⟨Z2233,Z5695,Z2233,Z2233⟩,⟨Z3323,Z7073,Z3323,Z3323⟩⟩,⟨⟨(R u30 Z655 30),(R Z4970 u93 93),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1649,(R Z5387 u90 90),Z1649,Z1649⟩,⟨Z2430,Z5872,Z2430,Z2430⟩,⟨Z3568,(R Z7584 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z879,(R (R Z5102 u84 84) u93 93),Z879,Z879⟩,⟨Z1827,(R Z5520 u93 93),Z1827,Z1827⟩,⟨(R u117 Z2758 117),Z6346,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4291 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),(R Z5232 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2045,Z5600,Z2045,Z2045⟩,⟨(R u57 Z3020 57),Z6831,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z493,Z4649,Z493,Z493⟩,⟨(R u76 Z1439 76),(R (R Z5333 u90 90) u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2259,Z5755,Z2259,Z2259⟩,⟨Z3375,(R (R Z7236 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z703 u94 94),Z4995,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1701 65),(R Z5406 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2450,Z6018,Z2450,Z2450⟩,⟨Z3649,(R Z7707 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4060 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z940,(R Z5132 u84 84),Z940,Z940⟩,⟨(R Z1894 u53 53),(R Z5537 u93 93),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2853 117),(R (R Z6442 u52 52) u116 116),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u71 Z333 71),Z4332,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1200,Z5263,Z1200,Z1200⟩,⟨(R u121 Z2119 121),Z5624,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),(R (R Z6881 u52 52) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z545,Z4924,Z545,Z545⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5351 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2342 u125 125),Z5790,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3427,(R (R Z7305 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z740 71),Z5024,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1735,(R Z5426 u93 93),Z1735,Z1735⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z6090,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3710,(R Z7778 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4191 u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5182 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5556 u93 93),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2888,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z366 71),(R Z4384 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,Z5287,Z1235,Z1235⟩,⟨Z2180,Z5671,Z2180,Z2180⟩,⟨Z3231,(R (R Z6957 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z4945 u90 90),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨Z1589,(R Z5368 u90 90),Z1589,Z1589⟩,⟨Z2401,Z5821,Z2401,Z2401⟩,⟨Z3501,Z7458,Z3501,Z3501⟩⟩,⟨⟨Z787,Z5055,Z787,Z787⟩,⟨Z1758,Z5458,Z1758,Z1758⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6158,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3759,(R (R Z7823 u104 104) u108 108),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R (R Z5078 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1808,Z5506,Z1808,Z1808⟩,⟨Z2655,Z6294,Z2655,Z2655⟩⟩,⟨⟨Z285,(R Z4273 u90 90),Z285,Z285⟩,⟨(R (R Z1127 u94 94) u118 118),Z5216,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),(R Z5580 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R Z6690 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z459,Z4464,Z459,Z459⟩,⟨Z1376,(R Z5320 u90 90),Z1376,Z1376⟩,⟨(R Z2239 u108 108),Z5701,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3335,(R (R Z7116 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u30 Z664 30),(R Z4974 u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5391 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2434,Z5966,Z2434,Z2434⟩,⟨Z3575,(R (R (R Z7625 u52 52) u104 104) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,(R (R Z5108 u84 84) u93 93),Z897,Z897⟩,⟨Z1836,(R Z5524 u93 93),Z1836,Z1836⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6370,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4303 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z5236,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2053,Z5607,Z2053,Z2053⟩,⟨(R u57 Z3030 57),(R (R Z6837 u52 52) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4704,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u30 Z1455 30),(R (R Z5338 u90 90) u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2313,Z5768,Z2313,Z2313⟩,⟨Z3382,(R (R Z7263 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),Z5000,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R Z5411 u90 90),Z1712,Z1712⟩,⟨Z2454,Z6038,Z2454,Z2454⟩,⟨Z3661,(R (R (R Z7725 u52 52) u104 104) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4086,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,(R Z5148 u84 84),Z958,Z958⟩,⟨Z1902,(R Z5542 u93 93),Z1902,Z1902⟩,⟨Z2857,(R (R Z6486 u52 52) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z337 7),Z4360,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,Z5270,Z1210,Z1210⟩,⟨(R u121 Z2126 121),Z5636,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,(R (R Z6899 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z577 76),Z4931,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1557,(R Z5355 u90 90),Z1557,Z1557⟩,⟨(R Z2347 u125 125),Z5800,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3443,(R (R Z7358 u28 28) u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z748 71),Z5031,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,Z5432,Z1743,Z1743⟩,⟨(R u57 Z2515 57),Z6110,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3716,(R (R (R Z7789 u52 52) u104 104) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4200 u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u117 Z1053 117),(R Z5196 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1955,(R Z5560 u93 93),Z1955,Z1955⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6594 u52 52) u116 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4392 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),Z5295,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,Z5679,Z2187,Z2187⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R Z6999 u28 28) u52 52) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z621,(R Z4950 u90 90),Z621,Z621⟩,⟨(R Z1601 u93 93),(R Z5373 u90 90),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2407,Z5837,Z2407,Z2407⟩,⟨Z3510,(R (R (R Z7481 u52 52) u104 104) u116 116),Z3510,Z3510⟩⟩,⟨⟨Z794,(R (R Z5059 u84 84) u93 93),Z794,Z794⟩,⟨Z1762,Z5467,Z1762,Z1762⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6178,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3763,(R (R Z7832 u52 52) u116 116),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3782,(R (R (R Z7848 u52 52) u104 104) u116 116),(R u1 Z6 1)⟩,⟨Z799,(R Z5066 u84 84),Z799,Z799⟩,⟨Z1782,Z5476,Z1782,Z1782⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6214 u104 104),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4256 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R Z5201 u90 90),Z1079,Z1079⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5566 u93 93),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z2939 57),(R (R Z6622 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4399 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5304,Z1341,Z1341⟩,⟨Z2198,Z5685,Z2198,Z2198⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7051 u52 52) u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z647,Z4960,Z647,Z647⟩,⟨Z1606,(R Z5379 u90 90),Z1606,Z1606⟩,⟨Z2417,Z5845,Z2417,Z2417⟩,⟨Z3521,(R Z7518 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3835,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R (R Z5083 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1817,(R Z5512 u93 93),Z1817,Z1817⟩,⟨(R Z2660 u116 116),Z6318,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z291,(R Z4281 u90 90),Z291,Z291⟩,⟨(R u7 Z1137 7),(R Z5223 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z5588,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),(R (R Z6729 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4562,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1390,(R Z5326 u90 90),Z1390,Z1390⟩,⟨Z2245,Z5730,Z2245,Z2245⟩,⟨Z3352,(R (R (R Z7165 u52 52) u104 104) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z683,Z4980,Z683,Z683⟩,⟨(R u1 Z1672 1),(R Z5397 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2440,Z5986,Z2440,Z2440⟩,⟨Z3620,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5116 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5530 u93 93),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2830,Z6390,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z325 71),(R Z4309 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z5245,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z5614,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3045 121),(R (R Z6861 u52 52) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4908 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5343 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2323,Z5774,Z2323,Z2323⟩,⟨Z3390,(R (R (R Z7288 u52 52) u108 108) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z720 7),Z5015,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,(R Z5419 u93 93),Z1724,Z1724⟩,⟨(R (R Z2475 u46 46) u64 64),Z6058,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3677,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4126 u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z968 u84 84),(R Z5163 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1914 117),(R Z5548 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2864 117),(R Z6534 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4373 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1224,Z5276,Z1224,Z1224⟩,⟨Z2145,Z5663,Z2145,Z2145⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6923,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4938 u90 90) u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1571,(R Z5361 u90 90),Z1571,Z1571⟩,⟨(R u126 Z2386 126),Z5806,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3471,(R (R (R Z7390 u52 52) u104 104) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z774,Z5041,Z774,Z774⟩,⟨Z1751,Z5441,Z1751,Z1751⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6130 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3733,(R (R Z7801 u52 52) u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3792,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z803 76),(R Z5071 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1791,Z5488,Z1791,Z1791⟩,⟨Z2625,Z6238,Z2625,Z2625⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4261 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R Z5206 u90 90),Z1088,Z1088⟩,⟨(R u7 Z1981 7),(R Z5571 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),(R (R Z6646 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4413 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),(R (R Z5313 u90 90) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2213,Z5691,Z2213,Z2213⟩,⟨Z3317,(R Z7064 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z652,(R Z4967 u93 93),Z652,Z652⟩,⟨Z1637,(R Z5383 u90 90),Z1637,Z1637⟩,⟨Z2427,Z5854,Z2427,Z2427⟩,⟨Z3547,(R (R (R Z7562 u52 52) u108 108) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,(R (R Z5088 u84 84) u93 93),Z864,Z864⟩,⟨Z1822,(R Z5516 u93 93),Z1822,Z1822⟩,⟨(R Z2664 u116 116),(R Z6334 u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z295,(R Z4287 u90 90),Z295,Z295⟩,⟨(R u7 Z1146 7),(R Z5228 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,Z5597,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6804 u52 52) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4596,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1426 76),(R (R Z5330 u90 90) u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2253,Z5746,Z2253,Z2253⟩,⟨Z3359,Z7185,Z3359,Z3359⟩⟩,⟨⟨(R Z699 u94 94),Z4990,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1695 65),(R Z5402 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2446,Z6002,Z2446,Z2446⟩,⟨Z3644,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4050 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z921,(R Z5121 u84 84),Z921,Z921⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z5534 u93 93),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2842,(R Z6430 u104 104),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z330 71),(R Z4316 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1191,Z5256,Z1191,Z1191⟩,⟨(R u121 Z2112 121),Z5618,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3055 121),(R (R Z6874 u104 104) u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4919 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5347 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2334,Z5786,Z2334,Z2334⟩,⟨Z3422,Z7295,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z733 71),Z5021,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1731,(R Z5423 u93 93),Z1731,Z1731⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z6078,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3696,(R (R (R Z7766 u28 28) u52 52) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4168 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z976,(R Z5177 u84 84),Z976,Z976⟩,⟨Z1928,(R Z5552 u93 93),Z1928,Z1928⟩,⟨Z2869,(R (R Z6550 u28 28) u104 104),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z362 71),(R Z4379 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1231 u84 84),Z5282,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5667,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6937,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4942 u90 90),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1585,(R Z5365 u90 90),Z1585,Z1585⟩,⟨(R u126 Z2393 126),Z5816,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3495,(R (R Z7442 u52 52) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R Z783 u12 12),Z5046,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1755,Z5454,Z1755,Z1755⟩,⟨(R u121 Z2547 121),Z6146,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3739,(R (R (R Z7813 u52 52) u108 108) u116 116),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R (R Z5075 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1796,Z5498,Z1796,Z1796⟩,⟨(R Z2637 u52 52),(R Z6274 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z269,(R Z4268 u90 90),Z269,Z269⟩,⟨Z1114,Z5211,Z1114,Z1114⟩,⟨(R u7 Z1990 7),(R Z5576 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),(R Z6678 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z440,(R Z4419 u93 93),Z440,Z440⟩,⟨Z1372,(R Z5317 u90 90),Z1372,Z1372⟩,⟨(R Z2236 u108 108),Z5696,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3324,(R Z7078 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z657,(R Z4971 u93 93),Z657,Z657⟩,⟨(R Z1653 u94 94),(R Z5388 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2431,Z5954,Z2431,Z2431⟩,⟨Z3569,(R (R Z7586 u52 52) u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z882,(R (R Z5103 u84 84) u93 93),Z882,Z882⟩,⟨Z1829,(R Z5521 u93 93),Z1829,Z1829⟩,⟨(R u117 Z2761 117),Z6350,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4292 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R Z5233 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2047,Z5601,Z2047,Z2047⟩,⟨(R u57 Z3021 57),Z6832,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z509,Z4672,Z509,Z509⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5334 u90 90) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2264 u12 12),Z5758,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3376,(R (R Z7246 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z704 u94 94),Z4996,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1703 65),(R Z5407 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2451,(R (R Z6022 u52 52) u116 116),Z2451,Z2451⟩,⟨Z3651,(R Z7713 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z87,(R Z4065 u93 93),Z87,Z87⟩,⟨Z941,(R Z5138 u84 84),Z941,Z941⟩,⟨(R Z1897 u53 53),(R Z5539 u93 93),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2854 117),(R Z6454 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z334,Z4344,Z334,Z334⟩,⟨Z1201,Z5265,Z1201,Z1201⟩,⟨(R u121 Z2121 121),Z5626,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3059 121),Z6889,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4926,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5352 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R Z2344 u125 125),Z5794,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3428,(R (R Z7330 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z742 71),Z5027,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1739,(R Z5428 u93 93),Z1739,Z1739⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R Z6094 u52 52) u116 116),(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,⟨Z3712,Z7779,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4192 u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5193 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5557 u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6566 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4385 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),Z5289,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u108 108),Z5673,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6969 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4946 u90 90),Z599,Z599⟩,⟨Z1597,(R Z5370 u90 90),Z1597,Z1597⟩,⟨Z2402,Z5823,Z2402,Z2402⟩,⟨Z3503,(R (R Z7459 u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z788,Z5056,Z788,Z788⟩,⟨Z1759,Z5462,Z1759,Z1759⟩,⟨Z2560,(R (R Z6162 u52 52) u116 116),Z2560,Z2560⟩,⟨Z3760,(R (R (R Z7825 u52 52) u104 104) u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R (R Z5079 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1813,Z5508,Z1813,Z1813⟩,⟨Z2656,Z6298,Z2656,Z2656⟩⟩,⟨⟨Z287,(R Z4275 u90 90),Z287,Z287⟩,⟨(R (R Z1128 u94 94) u118 118),Z5219,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1997 7),(R Z5584 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R (R (R Z6694 u52 52) u108 108) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z460,Z4512,Z460,Z460⟩,⟨Z1378,(R Z5321 u90 90),Z1378,Z1378⟩,⟨(R Z2240 u108 108),Z5705,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3337,(R (R Z7126 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u30 Z669 30),(R Z4976 u93 93),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5392 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2435,Z5970,Z2435,Z2435⟩,⟨Z3579,(R (R (R Z7628 u52 52) u108 108) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,(R (R Z5109 u84 84) u93 93),Z909,Z909⟩,⟨(R Z1839 u52 52),(R Z5525 u93 93),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6374,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4304 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),Z5237,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2054,Z5608,Z2054,Z2054⟩,⟨(R u57 Z3031 57),(R Z6841 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z517 u12 12),Z4708,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1459,(R (R Z5339 u90 90) u93 93),Z1459,Z1459⟩,⟨(R (R Z2316 u46 46) u61 61),Z5769,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3384,(R (R Z7270 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),Z5006,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1714,(R Z5415 u90 90),Z1714,Z1714⟩,⟨Z2459,Z6042,Z2459,Z2459⟩,⟨Z3663,(R (R (R Z7728 u52 52) u108 108) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4093,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z961,(R Z5150 u84 84),Z961,Z961⟩,⟨(R u117 Z1903 117),(R Z5543 u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2859,Z6502,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z338 7),Z4364,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1212,Z5271,Z1212,Z1212⟩,⟨(R u121 Z2128 121),Z5637,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6901,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),Z4934,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1560,(R Z5356 u90 90),Z1560,Z1560⟩,⟨(R u126 Z2377 126),Z5801,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3445,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z749 71),Z5035,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,Z5433,Z1744,Z1744⟩,⟨(R u57 Z2516 57),Z6114,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3719,(R Z7791 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z194,Z4229,Z194,Z194⟩,⟨(R u117 Z1056 117),(R Z5197 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,(R Z5561 u93 93),Z1957,Z1957⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),Z6602,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4393 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5296,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2188 u108 108),Z5680,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3254,(R (R Z7007 u52 52) u116 116),Z3254,Z3254⟩⟩,⟨⟨Z629,(R Z4951 u90 90),Z629,Z629⟩,⟨(R Z1602 u93 93),(R Z5374 u90 90),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2409,Z5838,Z2409,Z2409⟩,⟨Z3512,(R (R (R Z7484 u52 52) u108 108) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u76 Z795 76),(R Z5060 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1763,Z5471,Z1763,Z1763⟩,⟨(R (R Z2585 u54 54) u58 58),Z6182,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3775,(R (R (R Z7835 u52 52) u104 104) u116 116),Z3775,Z3775⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33544 ok33544)
