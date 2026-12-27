import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s19655 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7822284280641524072506) (lf 90117) (lf 90117)) (node (lf 94905178124558541550665754) (lf 972886377069330464) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15504023779) (lf 3424585)) (node (node (lf 1220755) (lf 1035944469373550664) (lf 1220755) (lf 1220755)) (node (lf 954875284410613892) (lf 8560289153779092930622) (lf 954875284410613892) (lf 954875284410613892)) (lf 66527500509225) (lf 327691)) (node (node (lf 4228128799) (lf 9150612004428334268512) (lf 4228128799) (lf 4228128799)) (lf 14430150867) (lf 135255098540210) (lf 9150539909450900865052)) (node (node (lf 11068532865974057410572) (lf 127550328537096) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 15101272277) (lf 3260681) (lf 102266124582956))) (node (node (node (lf 1597603) (lf 131953878499386) (lf 1597603) (lf 1597603)) (node (lf 1564735) (lf 8560145025396877279270) (lf 1564735) (lf 1564735)) (lf 15369789637) (lf 3359067)) (node (node (lf 10256777031044682629126) (lf 1117018059967332424) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 126458200121538) (lf 130857723052202) (lf 14362001419)) (node (node (lf 1466531) (lf 8254652428) (lf 1466531) (lf 1466531)) (lf 117112149942421) (lf 16577650871) (lf 1116994970222805032)) (node (node (lf 62126769446957) (lf 855768595756695564) (lf 62126769446957) (lf 62126769446957)) (lf 999920078253867162) (lf 3293463) (lf 11543314476))) (node (node (node (lf 9740205152082650513412) (lf 8043735284817523802176) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 17181450424) (lf 1044942872669356080) (lf 17181450424) (lf 17181450424)) (lf 131407277777063) (lf 3408231)) (node (node (lf 14497022100) (lf 123158993305676) (lf 14497022100) (lf 14497022100)) (lf 13758980291) (lf 15906676941) (lf 8486276978811053899804)) (node (node (lf 56628540153895) (lf 8254783520) (lf 56628540153895) (lf 56628540153895)) (lf 122610110881943) (lf 1007707) (lf 954875276826345512)) (node (node (lf 12349489300) (lf 972888576092618764) (lf 12349489300) (lf 12349489300)) (lf 14832853205) (lf 3309863) (lf 126455380754476))) (node (node (node (lf 1812111379) (lf 126456722931776) (lf 1812111379) (lf 1812111379)) (node (lf 46734143692867) (lf 1044942878038360132) (lf 46734143692867) (lf 46734143692867)) (lf 57731273498665) (lf 3506553)) (node (node (lf 18143888236565) (lf 9150611997831264501844) (lf 18143888236565) (lf 18143888236565)) (lf 15906480325) (lf 1153054011731837160) (lf 8265006121918684200988)) (node (node (lf 1333122667527872520) (lf 972885279906660420) (lf 1333122667527872520) (lf 1333122667527872520)) (lf 48934106603593) (lf 17248952545) (lf 15033172008)) (node (node (lf 9076653869361651925158) (lf 8560145016600784257046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15034212566) (lf 3391803) (lf 1080963973643829302)))) (node (node (node (node (lf 155659) (lf 1026922976333332538) (lf 155659) (lf 155659)) (node (lf 105015911211163) (lf 828755801064947750) (lf 105015911211163) (lf 105015911211163)) (lf 1892579) (lf 3391821)) (node (node (lf 14295408787) (lf 1117010363385823304) (lf 14295408787) (lf 14295408787)) (lf 1026937276964839556) (lf 136905372803301) (lf 1008900880973791243)) (node (node (lf 4228112407) (lf 136354475212896) (lf 4228112407) (lf 4228112407)) (lf 14698602707) (lf 2023543) (lf 125354795368476)) (node (node (lf 3288719399) (lf 111063023042568) (lf 3288719399) (lf 3288719399)) (lf 1794139) (lf 3195149) (lf 8265006130714777223212))) (node (node (node (lf 4630585349) (lf 1008911876090298432) (lf 4630585349) (lf 4630585349)) (node (lf 12886466746) (lf 101166478655530) (lf 12886466746) (lf 12886466746)) (lf 1892455) (lf 3277151)) (node (node (lf 14429905047) (lf 15435874376) (lf 14429905047) (lf 14429905047)) (lf 57730333745223) (lf 7584194637) (lf 15301640203)) (node (node (lf 15235080355) (lf 8254783500) (lf 15235080355) (lf 15235080355)) (lf 972894631594852500) (lf 1693419988264583272) (lf 1026926274868150312)) (node (node (lf 1499315) (lf 909818389160312844) (lf 1499315) (lf 1499315)) (lf 1810525) (lf 3375389) (lf 9150503889449974857772))) (node (node (node (lf 614411) (lf 9150539929242110165056) (lf 614411) (lf 614411)) (node (lf 5033746499) (lf 1044953867785797680) (lf 5033746499) (lf 5033746499)) (lf 135805726941383) (lf 3309935)) (node (node (lf 85232590831888008332066826) (lf 125358016593996) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 1679437) (lf 1648379043718479918) (lf 6863008536317934354460)) (node (node (lf 127005875298467) (lf 101166210834470) (lf 127005875298467) (lf 127005875298467)) (lf 122609976631495) (lf 1007677) (lf 963886874261880872)) (node (node (lf 11437512784544503578646) (lf 1071978764487606284) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101305037) (lf 3522857) (lf 7084387493895012302902))) (node (node (node (lf 10403094675) (lf 954875276826345544) (lf 10403094675) (lf 10403094675)) (node (lf 55531042054213) (lf 1044943977549987910) (lf 55531042054213) (lf 55531042054213)) (lf 66527500755017) (lf 3375485)) (node (node (lf 18143888187405) (lf 136353669906516) (lf 18143888187405) (lf 18143888187405)) (lf 7449731147) (lf 1007715) (lf 105563585773596)) (node (node (lf 10994520702000933650442) (lf 101165136265224) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 66526426882121) (lf 3162371) (lf 15301640232)) (node (node (lf 12953526455) (lf 891813891624452122) (lf 12953526455) (lf 12953526455)) (lf 1585320401457348696) (lf 3375425) (lf 112162400469046)))) (node (node (node (node (lf 548883) (lf 7822338323837052616762) (lf 548883) (lf 548883)) (node (lf 104466155389082) (lf 882806693175001126) (lf 104466155389082) (lf 104466155389082)) (lf 1859747) (lf 3375445)) (node (node (lf 1220741) (lf 1117012562409111624) (lf 1220741) (lf 1220741)) (lf 56630687899719) (lf 136355549880550) (lf 12214255627)) (node (node (lf 1297089471455674396) (lf 131956697071716) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 14698569875) (lf 7986798679) (lf 954857684640038952)) (node (node (lf 4228243495) (lf 130854232637448) (lf 4228243495) (lf 4228243495)) (lf 104576584816600607743361050) (lf 3244303) (lf 105564659515436))) (node (node (node (lf 13221666949) (lf 12885491776) (lf 13221666949) (lf 13221666949)) (node (lf 35738356162593) (lf 111063023042608) (lf 35738356162593) (lf 35738356162593)) (lf 61029808136231) (lf 3490145)) (node (node (lf 14563860629) (lf 8265096220299510841420) (lf 14563860629) (lf 14563860629)) (lf 57729259970569) (lf 7315497005) (lf 774704900767809564)) (node (node (lf 15369347235) (lf 111058526748684) (lf 15369347235) (lf 15369347235)) (lf 52232775721031) (lf 136905775456473) (lf 112155286896680)) (node (node (lf 12550856883) (lf 12348424204) (lf 12550856883) (lf 12550856883)) (lf 6241869853) (lf 3522845) (lf 9150539918246993887276))) (node (node (node (lf 9887797121270128132100) (lf 8265123235300205346880) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 15235326147) (lf 972881985465417790) (lf 15235326147) (lf 15235326147)) (lf 8781695141208057757862) (lf 3482023)) (node (node (lf 120409073885339) (lf 136353133035596) (lf 120409073885339) (lf 120409073885339)) (lf 59928551661581) (lf 1657386792662171752) (lf 837755297430192156)) (node (node (lf 15436529831) (lf 12349038640) (lf 15436529831) (lf 15436529831)) (lf 122609976533143) (lf 14020074998952721350716) (lf 1117009263874179112)) (node (node (lf 135802505339063) (lf 8560262109091584475156) (lf 135802505339063) (lf 135802505339063)) (lf 14832738461) (lf 3440941) (lf 7822284278442500816950))) (node (node (node (lf 12013723795) (lf 1035940071326974024) (lf 12013723795) (lf 12013723795)) (node (lf 117111747289283) (lf 1044957171689521246) (lf 117111747289283) (lf 117111747289283)) (lf 62129454227529) (lf 3473789)) (node (node (lf 121506572230805) (lf 126458199326806) (lf 121506572230805) (lf 121506572230805)) (lf 16175079629) (lf 679987) (lf 1026906483658915868)) (node (node (lf 102266125508770) (lf 12348293128) (lf 102266125508770) (lf 102266125508770)) (lf 66526963769417) (lf 3449251) (lf 1117024657037197352)) (node (node (lf 16711622839) (lf 1044926379994693664) (lf 16711622839) (lf 16711622839)) (lf 15101321433) (lf 3506497) (lf 119858981978166)))) (node (node (node (node (lf 1335429) (lf 119859250413626) (lf 1335429) (lf 1335429)) (node (lf 4094124061) (lf 999900283486847014) (lf 4094124061) (lf 4094124061)) (lf 13134604255219359170628) (lf 3490133)) (node (node (lf 117108525670533) (lf 1117015860944044104) (lf 117108525670533) (lf 117108525670533)) (lf 127008023044291) (lf 16040681643) (lf 589831)) (node (node (lf 3422871587) (lf 136355548954736) (lf 3422871587) (lf 3422871587)) (lf 102762974726248130400632900) (lf 16712130775) (lf 963870381587218472)) (node (node (lf 35737416622121) (lf 1044953867785797640) (lf 35737416622121) (lf 35737416622121)) (lf 122610245066907) (lf 3195157) (lf 1026915279751938092))) (node (node (node (lf 319495) (lf 8855355995265201438784) (lf 319495) (lf 319495)) (node (lf 1441187618913386528) (lf 972881979022753840) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 128108608643271) (lf 3457381)) (node (node (lf 14496743572) (lf 9150539935839179931724) (lf 14496743572) (lf 14496743572)) (lf 99739700883462732043010058) (lf 1941677) (lf 10469310492)) (node (node (lf 15369347205) (lf 81372115238932) (lf 15369347205) (lf 15369347205)) (lf 103367511405016791359471638) (lf 1153058410315186360) (lf 126450682888232)) (node (node (lf 12550824083) (lf 909831583300042764) (lf 12550824083) (lf 12550824083)) (lf 6241820749) (lf 3162407) (lf 123156845821996))) (node (node (node (lf 647199) (lf 9150593972437638709312) (lf 647199) (lf 647199)) (node (lf 14161633475) (lf 891820490707484740) (lf 14161633475) (lf 14161633475)) (lf 1908841) (lf 3408249)) (node (node (lf 119859250954395) (lf 119860995244116) (lf 119859250954395) (lf 119859250954395)) (lf 13758980293) (lf 16175194345) (lf 864776895194464284)) (node (node (lf 57727112241161) (lf 118755510911024) (lf 57727112241161) (lf 57727112241161)) (lf 9076770979996205891734) (lf 17181802716) (lf 14362001448)) (node (node (lf 135802505322663) (lf 882806692101259286) (lf 135802505322663) (lf 135802505322663)) (lf 105784551419033653416149022) (lf 3359031) (lf 954863182198407222))) (node (node (node (lf 1220629) (lf 963886874261880904) (lf 1220629) (lf 1220629)) (node (lf 117111747289221) (lf 8191246185913173721150) (lf 117111747289221) (lf 117111747289221)) (lf 57731139051561) (lf 774704900767711243)) (node (node (lf 120956816408724) (lf 125358956118106) (lf 120956816408724) (lf 120956816408724)) (lf 16107962572) (lf 2023603) (lf 7822338307344378200092)) (node (node (lf 11068316686594672508940) (lf 101166210138120) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 136904298930391) (lf 3383707) (lf 100067101294636)) (node (node (lf 16711688377) (lf 122058139484192) (lf 16711688377) (lf 16711688377)) (lf 1153045214564942040) (lf 3227975) (lf 131953610063926))))) (node (node (node (node (node (lf 155653) (lf 8855301948771138011194) (lf 155653) (lf 155653)) (node (lf 94905178115550791936065562) (lf 1044943972181000224) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1876195) (lf 3162443)) (node (node (lf 14295408787) (lf 1117009263874179144) (lf 14295408787) (lf 14295408787)) (lf 1026932878448541828) (lf 132506789404901) (lf 918828887084204043)) (node (node (lf 6375612447) (lf 125359358771296) (lf 6375612447) (lf 6375612447)) (lf 14698586323) (lf 991349) (lf 116558702215196)) (node (node (lf 15906218155) (lf 104465953177608) (lf 15906218155) (lf 15906218155)) (lf 16711885013) (lf 3293449) (lf 864785691287486508))) (node (node (node (lf 106663500726404) (lf 136351925076026) (lf 106663500726404) (lf 106663500726404)) (node (lf 35738356244535) (lf 7969885243834116915238) (lf 35738356244535) (lf 35738356244535)) (lf 15906709733) (lf 3391835)) (node (node (lf 10256777044239291965446) (lf 15301640264) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 48933166964805) (lf 129757540335786) (lf 14630469643)) (node (node (lf 1859747) (lf 91267719806988) (lf 1859747) (lf 1859747)) (lf 119311307415701) (lf 1117028512710705334) (lf 12482723880)) (node (node (lf 62126769446953) (lf 909811792090447884) (lf 62126769446953) (lf 62126769446953)) (lf 999920078253801626) (lf 3162395) (lf 7822338316140471222316))) (node (node (node (lf 106507) (lf 8265096213702441074752) (lf 106507) (lf 106507)) (node (lf 1597507) (lf 972886377069330480) (lf 1597507) (lf 1597507)) (lf 135805324288199) (lf 3457383)) (node (node (lf 1269787) (lf 8486529206778466173004) (lf 1269787) (lf 1269787)) (lf 14698520779) (lf 15906676909) (lf 8855211860285916020764)) (node (node (lf 88858040197222780681601030) (lf 107760394469408) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 135804250415303) (lf 1007675) (lf 1026932871938015272)) (node (node (lf 1499191) (lf 999910174259494924) (lf 1499191) (lf 1499191)) (lf 14832853197) (lf 3408169) (lf 9150666019036560490540))) (node (node (node (lf 1812127763) (lf 9150666030031676768320) (lf 1812127763) (lf 1812127763)) (node (lf 55531042021443) (lf 909835988728627270) (lf 55531042021443) (lf 55531042021443)) (lf 66528037642343) (lf 3539321)) (node (node (lf 18143888236557) (lf 125358553464916) (lf 18143888236557) (lf 18143888236557)) (lf 1062970472097464516) (lf 1007735) (lf 8486367050803601473564)) (node (node (lf 1400875) (lf 999906877670932548) (lf 1400875) (lf 1400875)) (lf 66526426882133) (lf 17248952513) (lf 1035953265466703912)) (node (node (lf 9076653869361651925142) (lf 8560262110191096102934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14967062742) (lf 3440955) (lf 1116992771199664182)))) (node (node (node (node (lf 286731) (lf 1080966172667084858) (lf 286731) (lf 286731)) (node (lf 102816351084699) (lf 101166210220070) (lf 102816351084699) (lf 102816351084699)) (lf 15504007363) (lf 3457357)) (node (node (lf 10537312389) (lf 14362001480) (lf 10537312389) (lf 10537312389)) (lf 1630279) (lf 1117024664621465828) (lf 1080958476085461003)) (node (node (lf 6375596055) (lf 9150621013826612281444) (lf 6375596055) (lf 6375596055)) (lf 14430134467) (lf 8121147495) (lf 126454307012636)) (node (node (lf 4228259887) (lf 118759604551688) (lf 4228259887) (lf 4228259887)) (lf 52232909840411) (lf 3244301) (lf 8486367059599694495788))) (node (node (node (lf 1409392645) (lf 1026926274868215872) (lf 1409392645) (lf 1409392645)) (node (lf 12886466742) (lf 104465953177648) (lf 12886466742) (lf 12886466742)) (lf 61029942616135) (lf 3318163)) (node (node (lf 118209782145171) (lf 1117024657037197384) (lf 118209782145171) (lf 118209782145171)) (lf 48933166964745) (lf 7584194605) (lf 15435874315)) (node (node (lf 12013887651) (lf 104461859536908) (lf 12013887651) (lf 12013887651)) (lf 990909030104334484) (lf 1693419988264583256) (lf 1035933474257109032)) (node (node (lf 1532083) (lf 999890383049900044) (lf 1532083) (lf 1532083)) (lf 6510321755) (lf 3391773) (lf 112161729380396))) (node (node (node (lf 42334217805837) (lf 116561118134336) (lf 42334217805837) (lf 42334217805837)) (node (lf 13356277955) (lf 1044957166320730160) (lf 13356277955) (lf 13356277955)) (lf 131407143297191) (lf 3408241)) (node (node (lf 85232590957989897410068490) (lf 126457528238156) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 42336231399437) (lf 16175194343) (lf 7084369465202851627036)) (node (node (lf 12215181474) (lf 882796794684669990) (lf 12215181474) (lf 12215181474)) (lf 122609976631447) (lf 893021) (lf 1026937269984591912)) (node (node (lf 11437512780695877238806) (lf 828753600833699860) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15101304989) (lf 3162411) (lf 837769591081353270))) (node (node (node (lf 12013707411) (lf 981896874993221704) (lf 12013707411) (lf 12013707411)) (node (lf 46734143692805) (lf 1071965575314260038) (lf 46734143692805) (lf 46734143692805)) (lf 66527500754985) (lf 3391869)) (node (node (lf 51129505521677) (lf 119861129461846) (lf 51129505521677) (lf 51129505521677)) (lf 6375989319) (lf 1007699) (lf 954848888547246108)) (node (node (lf 11611234467) (lf 101165404733448) (lf 11611234467) (lf 11611234467)) (lf 53332287332425) (lf 3187075) (lf 1080990361923141672)) (node (node (lf 1515703) (lf 999900282681540634) (lf 1515703) (lf 1515703)) (lf 12986944728738600517664) (lf 3408193) (lf 116560447045686)))) (node (node (node (node (lf 548899) (lf 112162668904506) (lf 548899) (lf 548899)) (node (lf 102816283967642) (lf 891813892429758502) (lf 102816283967642) (lf 102816283967642)) (lf 1876069) (lf 3391829)) (node (node (lf 14295408773) (lf 14630469704) (lf 14295408773) (lf 14295408773)) (lf 98530627489893313900199942) (lf 136355549880548) (lf 12482723851)) (node (node (lf 1297089473536073758) (lf 136354743648356) (lf 1297089473536073758) (lf 1297089473536073758)) (lf 8043744303020015894674) (lf 7986798647) (lf 1116987273641295912)) (node (node (lf 7449600047) (lf 891817184522125320) (lf 7449600047) (lf 7449600047)) (lf 122610379350171) (lf 3260687) (lf 918828887084433452))) (node (node (node (lf 1613957) (lf 7822338327135587500096) (lf 1613957) (lf 1613957)) (node (lf 35738221944865) (lf 118759604551728) (lf 35738221944865) (lf 35738221944865)) (lf 108203214782563847118798886) (lf 3514795)) (node (node (lf 14564139159) (lf 8412670172889455689804) (lf 14564139159) (lf 14564139159)) (lf 57730333745161) (lf 1974509) (lf 819740897712603164)) (node (node (lf 1876131) (lf 111058929401868) (lf 1876131) (lf 1876131)) (lf 48934106488855) (lf 141303956185305) (lf 116553870278696)) (node (node (lf 12282388643) (lf 104465953177612) (lf 12282388643) (lf 12282388643)) (lf 6510321749) (lf 3178785) (lf 116559775957036))) (node (node (node (lf 253963) (lf 119859653066816) (lf 253963) (lf 253963)) (node (lf 13624729795) (lf 999903583229689918) (lf 13624729795) (lf 13624729795)) (lf 9076843046387410583718) (lf 3359091)) (node (node (lf 120409073868947) (lf 8265105231896812109908) (lf 120409073868947) (lf 120409073868947)) (lf 12249124504285601153092) (lf 13577312605488510992432) (lf 7822257242551085383708)) (node (node (lf 126456052375714) (lf 104461456883760) (lf 126456052375714) (lf 126456052375714)) (lf 135804653068439) (lf 2105581) (lf 14227767336)) (node (node (lf 105015642841239) (lf 828753600967917590) (lf 105015642841239) (lf 105015642841239)) (lf 1826911) (lf 3457325) (lf 8486367065097252634678))) (node (node (node (lf 14161207443) (lf 1080976068271767624) (lf 14161207443) (lf 14161207443)) (node (lf 125907840311491) (lf 1071984267011932264) (lf 125907840311491) (lf 125907840311491)) (lf 62129454227497) (lf 3506557)) (node (node (lf 10537353364) (lf 131955757547606) (lf 10537353364) (lf 10537353364)) (lf 1843405) (lf 111830139851395718072385586) (lf 1080949679992668188)) (node (node (lf 1417261) (lf 107756703186952) (lf 1417261) (lf 1417261)) (lf 123709622509781) (lf 3482023) (lf 16107044904)) (node (node (lf 1581241) (lf 127550328537120) (lf 1581241) (lf 1581241)) (lf 17248821471) (lf 3522881) (lf 123157516910646)))) (node (node (node (node (lf 1597573) (lf 123157785346106) (lf 1597573) (lf 1597573)) (node (lf 4362575917) (lf 1044936279760633894) (lf 4362575917) (lf 4362575917)) (lf 13134604257418382426180) (lf 3359063)) (node (node (lf 14295474325) (lf 15033172040) (lf 14295474325) (lf 14295474325)) (lf 14362927298) (lf 15235375275) (lf 589835)) (node (node (lf 6644097059) (lf 127551604064264) (lf 6644097059) (lf 6644097059)) (lf 102762974726248130400632852) (lf 16712130743) (lf 1008906378532012072)) (node (node (lf 62126769446959) (lf 909809593067159564) (lf 62126769446959) (lf 62126769446959)) (lf 122610245001371) (lf 3162391) (lf 1035922479140896812))) (node (node (node (lf 581639) (lf 9150503900445091135552) (lf 581639) (lf 581639)) (node (lf 141300197744825) (lf 1044939574134423600) (lf 141300197744825) (lf 141300197744825)) (lf 128108608643239) (lf 3506533)) (node (node (lf 118759605059732) (lf 116561923440716) (lf 118759605059732) (lf 118759605059732)) (lf 12175202411205714526218) (lf 16175177957) (lf 774704902646890524)) (node (node (lf 1876101) (lf 82471626866710) (lf 1876101) (lf 1876101)) (lf 119311441748167) (lf 1153058410315055288) (lf 131948912115752)) (node (node (lf 1515699) (lf 1044939574134423564) (lf 1515699) (lf 1515699)) (lf 6241820701) (lf 3211559) (lf 8855464070661142249516))) (node (node (node (lf 9961593105864873558022) (lf 123158187999296) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 15235375299) (lf 909834889216999492) (lf 15235375299) (lf 15235375299)) (lf 62129454243941) (lf 3424633)) (node (node (lf 981886983818403986) (lf 8412724220483030745172) (lf 981886983818403986) (lf 981886983818403986)) (lf 14832738507) (lf 17248952559) (lf 7527136358968959959068)) (node (node (lf 57727649128457) (lf 127551604064304) (lf 57727649128457) (lf 57727649128457)) (lf 9076798001593970114710) (lf 17249018097) (lf 1008926169741606952)) (node (node (lf 135802505322647) (lf 891813891356016662) (lf 135802505322647) (lf 135802505322647)) (lf 123710025195735) (lf 3424567) (lf 963870381587365942))) (node (node (node (lf 46731190509587) (lf 981901273039798344) (lf 46731190509587) (lf 46731190509587)) (node (lf 125907840311429) (lf 8560181067388035842110) (lf 125907840311429) (lf 125907840311429)) (lf 66528037642313) (lf 1026906483658555403)) (node (node (lf 14765236372) (lf 126458467762266) (lf 14765236372) (lf 14765236372)) (lf 5839167571) (lf 1859795) (lf 8265060165114212745244)) (node (node (lf 11068532865974057410602) (lf 1044926379994693640) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 15101272279) (lf 3178761) (lf 7527109346167288709164)) (node (node (lf 1531963) (lf 1044939574134423584) (lf 1531963) (lf 1531963)) (lf 1859683) (lf 3260743) (lf 136351656640566))))) (node (node (node (node (node (lf 286725) (lf 9150449853951027707962) (lf 286725) (lf 286725)) (node (lf 105015911276715) (lf 1044953867785797664) (lf 105015911276715) (lf 105015911276715)) (lf 15369789635) (lf 3244363)) (node (node (lf 10537312403) (lf 14227767368) (lf 10537312403) (lf 10537312403)) (lf 1026937276495052932) (lf 136904835916005) (lf 954857684640038923)) (node (node (lf 2080595991) (lf 126458870415456) (lf 2080595991) (lf 2080595991)) (lf 14295916739) (lf 958565) (lf 119857237147676)) (node (node (lf 15839109290) (lf 107764488110088) (lf 15839109290) (lf 15839109290)) (lf 16711950553) (lf 3326217) (lf 7527136367765052981292))) (node (node (node (lf 872488965) (lf 954868679756546112) (lf 872488965) (lf 872488965)) (node (lf 106115691405495) (lf 8560181054193896308774) (lf 106115691405495) (lf 106115691405495)) (lf 15638241477) (lf 3440987)) (node (node (lf 84023517546408279781031942) (lf 1080990361923141704) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 57729259987013) (lf 130857051963562) (lf 1026943867054456843)) (node (node (lf 11476983971) (lf 93466743095308) (lf 11476983971) (lf 11476983971)) (lf 990910679573217476) (lf 2039929) (lf 918839882200645672)) (node (node (lf 11216124826914795126824) (lf 111055640723468) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 990912328639266970) (lf 3195163) (lf 8412634126500250615852))) (node (node (node (lf 221195) (lf 8486457142587358347328) (lf 221195) (lf 221195)) (node (lf 4765294659) (lf 1044943972181000240) (lf 4765294659) (lf 4765294659)) (lf 131407143526599) (lf 3211631)) (node (node (lf 50031738724379) (lf 8855464088253328293964) (lf 50031738724379) (lf 50031738724379)) (lf 14698504387) (lf 15906480301) (lf 9150359765465805717532)) (node (node (lf 88859811084653856798556166) (lf 91267719888934) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 119311441649815) (lf 1007725) (lf 1117004865827602472)) (node (node (lf 34638307581975) (lf 1071967769371164684) (lf 34638307581975) (lf 34638307581975)) (lf 14832853149) (lf 3424553) (lf 131952938975276))) (node (node (node (lf 5570224147) (lf 131954281152576) (lf 5570224147) (lf 5570224147)) (node (lf 46734412161093) (lf 972886383511928902) (lf 46734412161093) (lf 46734412161093)) (lf 62129454243913) (lf 3187075)) (node (node (lf 51129505521691) (lf 9150666041026793046100) (lf 51129505521691) (lf 51129505521691)) (lf 5302214727) (lf 974947) (lf 8855301932278463594524)) (node (node (lf 10994466657705893576714) (lf 1044943973456347206) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 53332287348809) (lf 17248821441) (lf 1080989262411497512)) (node (node (lf 9076626847213796245654) (lf 828753601236353050) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1843297) (lf 3522875) (lf 12214403126)))) (node (node (node (node (lf 548875) (lf 1116994970222919738) (lf 548875) (lf 548875)) (node (lf 104466155454634) (lf 1044926379994775590) (lf 104466155454634) (lf 104466155454634)) (lf 15504007331) (lf 3490125)) (node (node (lf 1286293) (lf 1026940568519524424) (lf 1286293) (lf 1286293)) (lf 56629748359235) (lf 131957033582820) (lf 11543085067)) (node (node (lf 53330676293661) (lf 126459138850916) (lf 53330676293661) (lf 53330676293661)) (lf 14430134419) (lf 8121147479) (lf 131951865233436)) (node (node (lf 7449485359) (lf 122058139484168) (lf 7449485359) (lf 7449485359)) (lf 104576584825608357357961290) (lf 3162383) (lf 8855301941074556616748))) (node (node (node (lf 4630618117) (lf 1035933474257174592) (lf 4630618117) (lf 4630618117)) (node (lf 12819316918) (lf 107764488110128) (lf 12819316918) (lf 12819316918)) (lf 61029942616103) (lf 3408225)) (node (node (lf 117659959222418) (lf 16107044936) (lf 117659959222418) (lf 117659959222418)) (lf 57729259986953) (lf 7315693645) (lf 16107044875)) (node (node (lf 15235113123) (lf 107760394469388) (lf 15235113123) (lf 15235113123)) (lf 990910679573102740) (lf 1693419988130267224) (lf 1116998268757737512)) (node (node (lf 1466531) (lf 909820588183601164) (lf 1466531) (lf 1466531)) (lf 6241869909) (lf 3440925) (lf 8412670155297269645356))) (node (node (node (lf 9887652997285959254020) (lf 8043744292016778559552) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 13624713411) (lf 882809992917844030) (lf 13624713411) (lf 13624713411)) (lf 135805189808295) (lf 3441009)) (node (node (lf 102814874558611) (lf 9150666036628746534988) (lf 102814874558611) (lf 102814874558611)) (lf 51132458688525) (lf 16108085478) (lf 819740898920677404)) (node (node (lf 15436406946) (lf 882798993707925546) (lf 15436406946) (lf 15436406946)) (lf 118211661586583) (lf 892989) (lf 1035944469373550632)) (node (node (lf 93696104730988573316399126) (lf 8560036929110215540756) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 14832804045) (lf 3195179) (lf 102266795671606))) (node (node (node (lf 14161191059) (lf 1008918473160097864) (lf 14161191059) (lf 14161191059)) (node (lf 55531042086981) (lf 999917876880851032) (lf 55531042086981) (lf 55531042086981)) (lf 57731273269289) (lf 3416479)) (node (node (lf 85837127663781805736280076) (lf 9150593984532266614870) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 7449731143) (lf 811091) (lf 963856087936204828)) (node (node (lf 12550774955) (lf 91262015504392) (lf 12550774955) (lf 12550774955)) (lf 66526963769429) (lf 3260675) (lf 1117019159478976552)) (node (node (lf 16711622839) (lf 91262686642208) (lf 16711622839) (lf 16711622839)) (lf 1585320401323098144) (lf 3440961) (lf 9150548930943806783542)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116560715481146) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362575931) (lf 909828290939273254) (lf 4362575931) (lf 4362575931)) (lf 107598678076773038304280644) (lf 3424597)) (node (node (lf 1745045) (lf 1026943867054456904) (lf 1745045) (lf 1745045)) (lf 98531217785703672605851654) (lf 15906463915) (lf 12885426187)) (node (node (lf 1335331) (lf 131956831289446) (lf 1335331) (lf 1335331)) (lf 1744981) (lf 7986667575) (lf 11543085096)) (node (node (lf 26941189365801) (lf 972881979022753800) (lf 26941189365801) (lf 26941189365801)) (lf 121510733373595) (lf 3326223) (lf 954857684640268332))) (node (node (node (lf 73735) (lf 8265060184905422045248) (lf 73735) (lf 73735)) (node (lf 1441187619047702576) (lf 122058139484208) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 108203214755541699262988326) (lf 3391845)) (node (node (lf 14564139157) (lf 8486457149184428113996) (lf 14564139157) (lf 14564139157)) (lf 12101532535098123534404) (lf 1941733) (lf 981870486713860124)) (node (node (lf 1417349) (lf 118755510910988) (lf 1417349) (lf 1417349)) (lf 52232641372183) (lf 136904835801273) (lf 123151745351720)) (node (node (lf 12282388627) (lf 108863999754252) (lf 12282388627) (lf 12282388627)) (lf 6510321741) (lf 3244321) (lf 117659287601196))) (node (node (node (lf 385035) (lf 8486511185782886891584) (lf 385035) (lf 385035)) (node (lf 14161600707) (lf 1044939579503476798) (lf 14161600707) (lf 14161600707)) (lf 9076870068535266164902) (lf 3252619)) (node (node (lf 102265051635858) (lf 9150548947436481200212) (lf 102265051635858) (lf 102265051635858)) (lf 100344827939107644646129676) (lf 1657386792527921200) (lf 9150422815860589019164)) (node (node (lf 26940786663433) (lf 104461859536944) (lf 26940786663433) (lf 26940786663433)) (lf 9076798002144061571270) (lf 2105565) (lf 1008923970718318632)) (node (node (lf 100617327796375) (lf 8560036930209727168534) (lf 100617327796375) (lf 100617327796375)) (lf 53332690034775) (lf 3522861) (lf 105565330604086))) (node (node (node (lf 12013756563) (lf 1117004865827602504) (lf 12013756563) (lf 12013756563)) (node (lf 125908377182403) (lf 8560172060188781084734) (lf 125908377182403) (lf 125908377182403)) (lf 66527500738633) (lf 3539325)) (node (node (lf 120956816408724) (lf 136353804124246) (lf 120956816408724) (lf 120956816408724)) (lf 1974477) (lf 2023651) (lf 1116978477548503068)) (node (node (lf 26941055131661) (lf 108856349032456) (lf 26941055131661) (lf 26941055131661)) (lf 136903762043093) (lf 3514795) (lf 16643981352)) (node (node (lf 16711688377) (lf 107764488110112) (lf 16711688377) (lf 16711688377)) (lf 15101305049) (lf 3547567) (lf 125356540198966)))) (node (node (node (node (lf 1335443) (lf 125356808634426) (lf 1335443) (lf 1335443)) (node (lf 4362575901) (lf 1071957877524906022) (lf 4362575901) (lf 4362575901)) (lf 13134604257418583777348) (lf 3408215)) (node (node (lf 1237015) (lf 1035953265466703944) (lf 1237015) (lf 1237015)) (lf 15436669122) (lf 130857723248842) (lf 13690830859)) (node (node (lf 1368227) (lf 82471626653708) (lf 1368227) (lf 1368227)) (lf 102762974726246480931749908) (lf 16577781975) (lf 1116992771199516712)) (node (node (lf 35737416605737) (lf 765696601867108364) (lf 35737416605737) (lf 35737416605737)) (lf 120410684874907) (lf 3227927) (lf 1080958476085690412))) (node (node (node (lf 1188972292462395396) (lf 112163071557696) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12953567416) (lf 891820483057057840) (lf 12953567416) (lf 12953567416)) (lf 135805726957799) (lf 3539301)) (node (node (lf 118759605059732) (lf 119860458373196) (lf 118759605059732) (lf 118759605059732)) (lf 12175256455500754599946) (lf 16175177933) (lf 7527046286976412385308)) (node (node (lf 125355869618308) (lf 882787998591647766) (lf 125355869618308) (lf 125355869618308)) (lf 122610110881991) (lf 1121531562716496056) (lf 136347495497768)) (node (node (lf 1466517) (lf 909835981346619404) (lf 1466517) (lf 1466517)) (lf 6241755165) (lf 3227943) (lf 9150611975841031946284))) (node (node (node (lf 1204243) (lf 8486529200181396406336) (lf 1204243) (lf 1204243)) (node (lf 8338874188302428700867) (lf 972885284000301124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 66527500755045) (lf 3449251)) (node (node (lf 119859250946194) (lf 9150593983432754987092) (lf 119859250946194) (lf 119859250946194)) (lf 15906480331) (lf 16175177961) (lf 7822284264148849655836)) (node (node (lf 1333122667527872550) (lf 891820486613844036) (lf 1333122667527872550) (lf 1333122667527872550)) (lf 1777753) (lf 17249018081) (lf 14630469672)) (node (node (lf 135801968320663) (lf 999900282413105174) (lf 135801968320663) (lf 135801968320663)) (lf 123160269373654) (lf 3522871) (lf 981884780365283382))) (node (node (node (lf 1243008891726479364) (lf 1008922871206674504) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 125908377182341) (lf 7969903271426765963326) (lf 125908377182341) (lf 125908377182341)) (lf 66528037642281) (lf 10469212171)) (node (node (lf 2214846491) (lf 131956025983066) (lf 2214846491) (lf 2214846491)) (lf 6107603027) (lf 1859763) (lf 112160655638556)) (node (node (lf 90673421238059478307651596) (lf 12348424200) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 16711885015) (lf 3211529) (lf 8855274919476792344620)) (node (node (lf 34638710399003) (lf 891820483057057824) (lf 34638710399003) (lf 34638710399003)) (lf 6913040483) (lf 3293511) (lf 864793387868880954))))) (node (node (node (node (node (lf 548869) (lf 105565599039546) (lf 548869) (lf 548869)) (node (lf 105015911276699) (lf 1044957166320730144) (lf 105015911276699) (lf 105015911276699)) (lf 15369789603) (lf 3342667)) (node (node (lf 117108525670547) (lf 1008923970718318664) (lf 117108525670547) (lf 117108525670547)) (lf 8412670172895966150788) (lf 136905372803303) (lf 981879282806915083)) (node (node (lf 4228112411) (lf 131956428636256) (lf 4228112411) (lf 4228112411)) (lf 14295916691) (lf 958549) (lf 123155772080156)) (node (node (lf 3288719403) (lf 108863999754248) (lf 3288719403) (lf 3288719403)) (lf 1117015867454570708) (lf 3178765) (lf 7822284272944942678060))) (node (node (node (lf 1409359877) (lf 963875879145504832) (lf 1409359877) (lf 1409359877)) (node (lf 105565935583414) (lf 8560262118987189125158) (lf 105565935583414) (lf 105565935583414)) (lf 1062977070778040516) (lf 3539291)) (node (node (lf 14429642899) (lf 1117019159478976584) (lf 14429642899) (lf 14429642899)) (lf 40136939708425) (lf 7584194661) (lf 15033171979)) (node (node (lf 12013854883) (lf 7852130316) (lf 12013854883) (lf 12013854883)) (lf 990910679573217428) (lf 13872496543863466164312) (lf 954868679756480552)) (node (node (lf 3959873587) (lf 101166210138124) (lf 3959873587) (lf 3959873587)) (lf 999919527894007962) (lf 3244315) (lf 8855355984270085161004))) (node (node (node (lf 352267) (lf 8855392024062220468288) (lf 352267) (lf 352267)) (node (lf 5033730115) (lf 1044946171204288560) (lf 5033730115) (lf 5033730115)) (lf 127008828350631) (lf 3285391)) (node (node (lf 85231410240267290920763402) (lf 9150611993433217990732) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 119860459299010) (lf 1957999) (lf 94568469331996)) (node (node (lf 88859811120685952352403462) (lf 101166210785318) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 135804250415255) (lf 1007709) (lf 13690830888)) (node (node (lf 11437512784544503578662) (lf 1044953867785797644) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15101305045) (lf 3457321) (lf 136350985551916))) (node (node (node (lf 10134659219) (lf 136352327729216) (lf 10134659219) (lf 10134659219)) (node (lf 55530505183301) (lf 999907981276201030) (lf 55530505183301) (lf 55530505183301)) (lf 62129454243881) (lf 3219847)) (node (node (lf 15944730714125) (lf 131955623329876) (lf 15944730714125) (lf 15944730714125)) (lf 6375989323) (lf 974931) (lf 9150449837458353291292)) (node (node (lf 10994520702001000833034) (lf 111055640559624) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 66526963769431) (lf 1157561459784024256) (lf 1117018059967332392)) (node (node (lf 9076653869361651826838) (lf 882806692369694746) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 53332690018337) (lf 3350935) (lf 7822338321638029361206)))) (node (node (node (node (lf 286739) (lf 12482838586) (lf 286739) (lf 286739)) (node (lf 104466155454618) (lf 855785095410728998) (lf 104466155454618) (lf 104466155454618)) (lf 1859779) (lf 3539277)) (node (node (lf 14295474325) (lf 1080983764853276744) (lf 14295474325) (lf 14295474325)) (lf 56630151028807) (lf 136355080093924) (lf 100060390408199)) (node (node (lf 1297071879269629980) (lf 9150666049822886068324) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 14698569923) (lf 8121147447) (lf 136349911810076)) (node (node (lf 3154468903) (lf 127555697704968) (lf 3154468903) (lf 3154468903)) (lf 104576584825608357357961242) (lf 3211535) (lf 9150449846254446313516))) (node (node (node (lf 1220741) (lf 1116998268757803072) (lf 1220741) (lf 1220741)) (node (lf 1581121) (lf 108863999754288) (lf 1581121) (lf 1581121)) (lf 57731273252903) (lf 3440993)) (node (node (lf 12416376981) (lf 16643981384) (lf 12416376981) (lf 12416376981)) (lf 48933166948361) (lf 7315693613) (lf 16643981323)) (node (node (lf 1417379) (lf 108859906113548) (lf 1417379) (lf 1417379)) (lf 1761367) (lf 141303956299993) (lf 12885426216)) (node (node (lf 1466515) (lf 999892582073188364) (lf 1466515) (lf 1466515)) (lf 6241869901) (lf 3490077) (lf 8855392013067104190508))) (node (node (node (lf 9887797112474035109892) (lf 117660629778496) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 14161584323) (lf 891817192172601406) (lf 14161584323) (lf 14161584323)) (lf 9076870068535266394278) (lf 3457393)) (node (node (lf 120407060603027) (lf 131955086458956) (lf 120407060603027) (lf 120407060603027)) (lf 59928551710733) (lf 1974385) (lf 100066027552796)) (node (node (lf 126456052375714) (lf 12348989488) (lf 126456052375714) (lf 126456052375714)) (lf 135804653068487) (lf 761917) (lf 1080980466318344232)) (node (node (lf 101717107957927) (lf 8560145015501272629268) (lf 101717107957927) (lf 101717107957927)) (lf 14832803997) (lf 3391789) (lf 864791188845625398))) (node (node (node (lf 10403111059) (lf 1026932871938015304) (lf 10403111059) (lf 10403111059)) (node (lf 55531042021381) (lf 1044953873154637912) (lf 55531042021381) (lf 55531042021381)) (lf 66528037642341) (lf 3441021)) (node (node (lf 85837127663780156267462668) (lf 125358687682646) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 7449862223) (lf 811059) (lf 981870486714122268)) (node (node (lf 12550758563) (lf 3221487624) (lf 12550758563) (lf 12550758563)) (lf 66526426865737) (lf 3318163) (lf 15435874344)) (node (node (lf 136902151184567) (lf 101166210138144) (lf 136902151184567) (lf 136902151184567)) (lf 15101321437) (lf 3473729) (lf 117659958689846)))) (node (node (node (node (lf 1204357) (lf 117660227125306) (lf 1204357) (lf 1204357)) (node (lf 4094124077) (lf 972878685722574886) (lf 4094124077) (lf 4094124077)) (lf 13134604257418583777378) (lf 3473749)) (node (node (lf 10537312389) (lf 1035951066443415624) (lf 10537312389) (lf 10537312389)) (lf 98531217821735768159698950) (lf 16040878251) (lf 112155286896651)) (node (node (lf 2886000675) (lf 136354877866086) (lf 2886000675) (lf 2886000675)) (lf 48933972254741) (lf 16712130791) (lf 864791188308672552)) (node (node (lf 35737416622125) (lf 1044939574134423560) (lf 35737416622125) (lf 35737416622125)) (lf 122610245066955) (lf 3178773) (lf 1008900880974020652))) (node (node (node (lf 188423) (lf 8486421113790339317824) (lf 188423) (lf 188423)) (node (lf 1441187619047702560) (lf 127555697705008) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 131407277777123) (lf 3424613)) (node (node (lf 12349259924) (lf 8855392030659290234956) (lf 12349259924) (lf 12349259924)) (lf 1663051) (lf 1941709) (lf 1008892084880736284)) (node (node (lf 1876141) (lf 130850138996748) (lf 1876141) (lf 1876141)) (lf 103367511432038939215151174) (lf 1153058410315186392) (lf 125351037042728)) (node (node (lf 12550824099) (lf 118759604551692) (lf 12550824099) (lf 12550824099)) (lf 6510321693) (lf 3277089) (lf 119858310889516))) (node (node (node (lf 647179) (lf 8855446067257749012544) (lf 647179) (lf 647179)) (node (lf 15235342531) (lf 1071961177267748926) (lf 15235342531) (lf 15235342531)) (lf 9076870067985174806694) (lf 3375481)) (node (node (lf 119857237680274) (lf 117661971955796) (lf 119857237680274) (lf 119857237680274)) (lf 12249124504285601103884) (lf 141303419363561) (lf 102265050841116)) (node (node (lf 57727649128487) (lf 118755108257840) (lf 57727649128487) (lf 57727649128487)) (lf 9076798002144061571222) (lf 1941725) (lf 1117010363385823272)) (node (node (lf 105015642742935) (lf 101165136478230) (lf 105015642742935) (lf 105015642742935)) (lf 53332690001951) (lf 3244337) (lf 918834384642572342))) (node (node (node (lf 14161240211) (lf 13690830920) (lf 14161240211) (lf 14161240211)) (node (lf 125908377247941) (lf 7969885257028256448574) (lf 125908377247941) (lf 125908377247941)) (lf 66527500738601) (lf 3383707)) (node (node (lf 14765236378) (lf 123159932829786) (lf 14765236378) (lf 14765236378)) (lf 1974497) (lf 2023635) (lf 10469572636)) (node (node (lf 33538393350157) (lf 127550328406024) (lf 33538393350157) (lf 33538393350157)) (lf 14564384981) (lf 3547567) (lf 819749695013699628)) (node (node (lf 2039993) (lf 108863999754272) (lf 2039993) (lf 2039993)) (lf 17248821465) (lf 3162439) (lf 126456051843126)))) (node (node (node (node (lf 1597587) (lf 126456320278586) (lf 1597587) (lf 1597587)) (node (lf 4094009373) (lf 7969849215037097885734) (lf 4094009373) (lf 4094009373)) (lf 15638241507) (lf 3424599)) (node (node (lf 10256632915856606773254) (lf 1080989262411497544) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 15436792007) (lf 130857723248810) (lf 14227767307)) (node (node (lf 1400995) (lf 84670649942028) (lf 1400995) (lf 1400995)) (lf 102762974726248130400518164) (lf 16577781943) (lf 12214255656)) (node (node (lf 62125695672361) (lf 101165404733452) (lf 62125695672361) (lf 62125695672361)) (lf 999920078253867210) (lf 3277079) (lf 1116987273641525292))) (node (node (node (lf 1188989884648439812) (lf 7896161332227578953792) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 140750441922744) (lf 972885277557686320) (lf 140750441922744) (lf 140750441922744)) (lf 131407277777095) (lf 3359079)) (node (node (lf 14497022102) (lf 9150593979034708475980) (lf 14497022102) (lf 14497022102)) (lf 120410282221763) (lf 16175177901) (lf 7822194192156302082076)) (node (node (lf 1368103) (lf 882790197614903322) (lf 1368103) (lf 1368103)) (lf 135804653084887) (lf 1153058409375531192) (lf 589864)) (node (node (lf 1515669) (lf 999907975236206604) (lf 1515669) (lf 1515669)) (lf 15101305051) (lf 3260711) (lf 125355869110316))) (node (node (node (lf 1543675923) (lf 125357211287616) (lf 1543675923) (lf 1543675923)) (node (lf 1613893) (lf 999906881764573252) (lf 1613893) (lf 1613893)) (lf 57731273498697) (lf 3473785)) (node (node (lf 1286173) (lf 123159530176596) (lf 1286173) (lf 1286173)) (lf 14832738501) (lf 17248952553) (lf 8043645193033766928412)) (node (node (lf 1333122667058085896) (lf 909834885123358788) (lf 1333122667058085896) (lf 1333122667058085896)) (lf 53332287348821) (lf 17249018049) (lf 1035951066443415592)) (node (node (lf 7010591510958326464662) (lf 1044936278686892054) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15034212570) (lf 3359035) (lf 1026920777310076982))) (node (node (node (lf 10182981046450943836164) (lf 1026937269984591944) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1026937276964839618) (lf 8560262132181328658494) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 62129453998121) (lf 116553870016523)) (node (node (lf 2214846487) (lf 136354072559706) (lf 2214846487) (lf 2214846487)) (lf 6107619411) (lf 1728691) (lf 8265096193911231774748)) (node (node (lf 11068532865973856059404) (lf 108856349163528) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 136904298930389) (lf 3227913) (lf 9150422824656682041388)) (node (node (lf 94905178124558541550665770) (lf 1044942872669356064) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6913024035) (lf 3342663) (lf 7527136375461634375738))))))
set_option maxRecDepth 524288 in
private def p19655 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d2e125835105352cb625a8b2c81b3035406c8077073d2cce2088b32888b111422485008b3f095c12a8500813f167c04f4b4984a20a025a3c03f0b16013a5a2c4b709452d0e25984269683100c2134b3f879a156259ec22b0362084a59dc4bd154d2ce603380ac966f09441424b2f87721542596c40309452c4625984a29567107c2804a85804a00f2372c0a10b3e051a00acac10029137626f84dd0ab11b0e2dc86688cef092c140467580420a0a2dfcab90279169e30185be819302842d380c88c5718ac2644673894e18ca338c4b70ab1165e55d841a80fb165c03e466d84960a12335c5510be608da128c251049e14020f3c66f0c620fa20efc1df09f2079a2b5c03b0ad519960488ab28cbb03fc596414381fe050a328c043165d05960c78164808300d4020403d806a00f201fc035007d106628284188837141420d405180860142064c0450191032e02280ca852b00ec14a404d8086013215dc04905750a4e01d8292852f00ec14b41478072051a0a2c0390289029601b80a4814300dc05040a3806e028a04fc037013d0ae602482b8809f010c027431f8a0e0c7a18ec50706390c6e283831a82d3011c0b442bd80920af2294c5030a5107fe2a181fe872315041c842038a86080a100c543040114b6281852c8633141c18c4167808e059a324c6e50d85191e10d8a84883b141420e44158a0a105220bc505082d187e32e861e8c03197430045db8cba176a31bc65d0c6d18ce336866a8c1319b430445cf8cda173a2d5c66d0b55180e3328b108ad319942b445f58cca180a2f9c5f50be517962fa85e48bab17d42ea45c98bea17222d8c5f50b6118c631986308c3318cc30c460d8c6618322d7c6330b5d190e32886428c17194430546398ca218e2279c67709e518fe33b863e8c5718ac32446298c8e18a22dbc6470b6d154633a85508cdf19cc2a8466b8cd61542334c6690aa1194e33885508adb19bc2a844f38ca613ca00ac56d002915a62b480148b6b00d42da40c781fa031a1c7c541071d2b9e1e78ae6825314640944ad38a2e2b4a59ac253053516d62da803c818f011403080e1018d2cce20780228ba719442e94b318a3214da58ac3df07c2195618483a48c0f12e40c245e78bce181a2d1c6650b45164e08e813c80b7164c02d45f98bee15ea2c8c5f50be608e22c6c05b162a0282003c05b0b1a164433286550af617e401f800705252cbe01280508b2b165402d4b2d806a028258cc19f03421cba588c58d00b5175e04d832a8b8315fc2eb414382aa06240a1458383d6078a0a1c0350b0618ac2e08143001e00145884583806a160c2d08b188b4f16742d345ff8bce17fa2c7c58f00b52cae59282388b6b16d4087458b8afe162a1c7c3ab05fe0f541c74b2982ba2c9e2e3865e8b8b086c0ce82388ae315c42e245e18cda1782592c65b0bd92c8e2948b218aa21964336866a8b8f19442e345758aea186258dcacf07d5188e33686228bd3068c11a45df8bbe19dc2f4465b8cba196a589c0790381184e33686128ccf02340e04579846a15e42ef45fd88ba2a8a2ccc5990cce15f22e5c6650b9516f632a85bc8b6b16d42bfc6550afd173601b805b162a02922dcc6770bbd1626333858882cb011c01c8117163605942dd856f8cce17322b5c5b90b8215ac2b7857b0bfa2c4a58fc59100b52c4e5898040963b19542fc4b1b822e051258cc03d0006027a58bcb1500b5167632a859c962b167432a85909627001c14a459b8cca166a585c03d00b62c2c2bd45a58cce16922fbc6650bed16fe2d981108b3f167c32385be9623027c01e8b0f8b3619942bd4b0d80de0372585c6650b192c2608e814a8c9f07b429c45dd823a05322b9c5730c9d15de2bb85dc82530dd429d4127824e04a428045758aea19822f4c5e9046d2c1e05481e4960b142c234852695ab2b542ef4b0383520702580c51b15ff07b429d4ad38ab62b4a57ec0a906b12bee55c80228af315e42f44ae786020dd45734af9811a2bd257bc30115d1176633b85d895eb06ac579c1f703812bc610e8aef821a08da576c08f01e92bae180837715d30f3c573c08f064d15c62b885ec95cb0c241bb83c1012a0c9a570c1f315c12b8e0d58ae1812a0702295c5030a552b7e1e1855895bb14641be855f03ea14ea30ac65d0c29188631086770b512b6e017813c95b3184456bc6770c412b5633b865695a7121c29b4ad1866e184430dc6770c352b3e32d865d0c5d2b36283836105f60c62090c1211597047c1094ac984a60b1a563c55d0a7d2b162ae856109252b0e14e851d05352b06323859e957f0a7421cc4390886140255ec505083a2aee2a886370cba19ba55cc1210246140255bc24f04a206f42804ab5898a1562559c081156304bc01143ef87e60fbc2ac4aad849a2ab2557c24b05392ab616c82c69557154411a866b0cda17aa554c13b0266008a553c3d10ab10e361c685510c4219dc3344aa5824a05c2551c5030a52105c550c6590c6b19b431a4a9f82f62a762a885d30ca219c254dc3c90ab12a662ae81f1152f0e1429d4a9580ee035a549c4fb09ee052c2294a918a06143c2954a8f908e086c3d746e5843a087c3c646c38dca086c3614a8d860a0c1c0114a8b8956068426a4a898a86069c111821503fd2a1e0928152950b0684255817a950705040ae45278a06149a15ac2910569) (ReplayFast.packedGroup 6 0xd5265dc6190c7532e603780d6996f11bc65ac6330cb214b262ec48518b921e61b3837110f132ce01181b919630c342804ad985fa2d8c56c8318995f2e7c32c4cad828a02fa566c26915992bbe2f58aee995704345928a909953129c2a84c7386d60db445048898cb2149a1afc36b06da0d7c44449f388ba31ca4f6c9ed13e5310e0218c42982f11ac60b412d86ee04b264ac50d1929309e1e18c2696bb00ac5ae4ca5878a3292631c02b18c52f762b1824088b7116c5ee4b89896a2e22605c55d1815329e0468c2a994b03441d14ca381a20e8427f821299430cf45af4c9f8cb614a264ec1b103c128fe23084af1785001e0038001001a28fa0a7c11d029d326e2538414993313545e7852c992f13fc0f24b0f80be009c32e8b0f007d16d601385b4986f06ac107414596720302002c0050289045e08b8c368da71b4c10a82190db932561b182fb0671324e1e38326992314442868916991711c46454c8f8a42147c1504463991e118c23e8738991f1cf423388a6991b322c450847d0e6d322e23f847b0ecd322613682690e6131064548267119500f6012803c80ef01dc6204c87823e04f2642c3030741320e2068022990310fc14e4599884a00cc09e8493030614cc630855905be0be201ec599007931fe03b839d01b931f62ad81f70a7131ee25b840f0582127263cc3cb18ef15842794c75895a1052639c50b07fa30cc2944c71895a2a8a637c3cd065531b61d682fd063131a632c83ad05fa31a2635c39b01ad16361f883e087ef03fc2c643f587ea0fdc55a4c698c260c62633c23907da18c42f8410b82160cd40504c658342086c11c4c6381d2013a630c3f707ea156262fc1c502853176200842698b7197c2964c598aea14b262bc4ff09f20d6a151c2a3130e0abc52c42a385560a8c4c24bf98a1a14aa001c1550312180c2c6857b000600f2096c521025913ce25f855882370eb45fc411982360464279445587fa1052228c45509ea114262ac3cd1719314e16d84dc98a30aac5344b9786020f345cb4c4f85861272051c1c50322028a626c39b07bd175e1e785d68bf30f042ac401387660faa002c013000a17e2609c4af083907be28d81ef1825312e261855894870bec18c45c1834608e2122c245148506962e081a498930f145cc496f85be15624b6c96d02ae25ba4f6c15902b627b2623c3c50ab115ae2008452828b15ac0a249f393e605544f84c45849a0b1a621c18d163d31061cc80dc987f049c0a54c3d8616096e12d850098770934018802298730e6c5644c37831e051a064c10500c603840644c35964a14b2619c6590c6a1052310c62101d930c62858526985f12c41694c2d8a421402615c1eb160530a61348b9e984f0b0c1714c258c1a18ea5d4c42700662ea2611c4c503093086257821b033a060260fc381174530764bc8a11054e284a60dc63d0b92057260cc6370c99305e0a08a1a982b145c609c55f0a7130461fd8aa293af275c50581c5145519c62b28670981f145c29c4c0d89fe0702605c37917e1302630c8318980f12ec2ac4c0589961382601c55703090dce1e38373171930065b3856c97ff0f841d14bfd8a062c845fdc47d0a512fe617e831a97ef0c0c1d24437886e14025fac6530c7210520e4c50f039214ac2bbc5770cc51b0e06286c304012fce2ba831a97e3146429d4b7f96fe15b25f7c66f06312fb628185270cb22fae31a863309d2105a5f4c6630a512f9e092814c8e971d2c3a082670e6504b60548301064a2abc1ac412b825604b42804be580920b9c3014be382b6286a5f0c20901a92f7e08f817097bb129c5e14bdb88de1074550caa10a512f660198b3697af140c5eaca9104362c825e9c21b03422aaa5e8c4d3179f15cc32f4a3f947e0a4a15cc38b057116662c5804c862f12dc24f407f855e0c5c01f859900fd2f3603a80dc8b1b00dc2c64bcb8066008a5e4c40b178f147c2804b1780de02b2051c0ff162e028a5e2c20902e12b1e1e880fa90030e1456346d38da608744004bc387fa105a5e0c55f0ab12efe1e38558977b146c2448bbb8ab614e25dcc30907412ede03480d4976b13e45794bb38b5618b25d8c37f17452ebe2598558975b094c14e42898ab6156213fc27f00360a225d5c6530ae613525d4c24d050119be30c866e974f15742ac4ba587560faa5d1c3c106060c9a5d0c2c316992e7e3098635082a13b418c4b9d877209b416a4b9b86060caa5ccc0d101f12e5e13b832a972b02a4290835a972714840f14b9186020ca25c7c4fb084e00cc1278280971b0c041934b8b82da084a5c4c40309392e1e2b2823e970b0f0c161839e97030f145c04b8384be0c925c0c0d107412dfe30a831a96fb158c2ac4407880e10140114b6b876e2daa5bdc303073d2d8e1d68b62964b2c9411b4b798cb62a425bbc1a102f9183e30785d502fd2dd60b6849e96e71544271852a96e32c842934b6f82da2db60d5820c96d70114021821d16d304340764625871e18945b3c65b0a552d962b2855896c70bf41c84b6187860e925afc24b053517e614a85f900812d76074804c96b700a40ad82b100812d66204849c96af0b2c016805096ab0f2c07d4a4380520a9c14a8a3f8bf200fa51eca3f14860abc51e4a3f854e0aac51f4b5380de03525a8c4c505c52d3e1cc8a948b6b08c408085b4969b0c241df83db073d)) (q (ReplayFast.packedGroup 6 0xfb2228c4511ab22cd2602c48108d21dba5eac0cf1ab923761848c2c91332ea45c440f3826603cc1e883cf0976100c6c38ba909b205c424f47338356199a079cca70aaa0ea41e5889907a20f3c1e28d9f011a03cc06180cd0e65226625d848318091cce0d584030976053c1158aa911322e3c27084271a12097c28488d5007633046bf862f0a56196430988dd07da2f543998c6d112612043ae4bd58a562f541188233144235bc38a48998356100c22c84d917120adc12c85010a12235401d88990a5a196430486231b4a368c2588c2f043633fc6ce4d95842a1e026bfc7c711a223a46bf88fe97ab140c29586590cbe184c2e38d951b4e150463687b317aa22ea6d3c75d150623ea6d2c8bb16c622f26d1c7b316c61eda6cfc5630976367c2ac4da1835607026cfcd29078a349c04681af01ba03ca6cec89311b2099445e4d9b849a008a6ccc05f0141365e0a0873e9b2b1fc463687ea9b2709641634d91879e026c19583051b070c1c5544d319a62360a44cc8af11d2234444c88fe9ae3086c6b84d319ada34c2443c21b110d363e4c58a3302aa285a6c6c31300da07026c5c14d10f116d60aa85b49b13208c11187fa996b140c65a4d87880612ec6c2c4a3023e35aa6c1c1a918592c1e1628b8880772c1c01d4bd589622f5246ec8f711be23746364d8189962e22660c65b0c2a14ac6604d7f843612c466a4d7d842e086c4034d7995522e546bc4d7b8a3e28ec2804d79810a07026bbc4b1030135d6454846b0e7d35ce38f872304461cba6b8c19d02f135be32c86630c2617cc11a819d0ea631b43ae4d6d8a4232c26b5c171094531a60428022972b06b40d78022947706cc0da8022944328ec4cb81551441000e01c800294a70ed41f649f987660ed445d49dd93ba286451a898d14a6317c4fc4a4b931e28dc0aa8a1a940f292c5408231140d23566b58c6911a92c1e418883d04ca212a43cc521160d21665ca8386909321e4417884906d6216243cc87906de0db44144d6b915e23a41b5890898d30dbc1b6889a8077219c43088311096214c6348b04800f00ec0034d698fd62054544884a9acf08541014cc1998231b44744d6587962e9a6b1c06b00da14026b0c3cf01f5055e0ab8a0b02b225f26afc3d116a1357618883a082b7143428588f082af055c0ad897899c30f2c5b24cd999b233826adc82506d220fa16ec2dd0ab1356628e844e9aaf143c3fc4d5581a20e926a9c24b0541354623a847708de1cea426c2fd05f621326a6c26d1a99353e2b083cb0ab1353613488749a9714742808c838816320a6a4ccfd0045351e068820e9a8b09c41954d4380660a0c6a0c021027921b643684168c4b034468b456986ce189203ec56900f934fe2e785ea9a7b0c2c2058cec98b70c2c5e44b3b8ac62cea2c3c5f50b0d21b631c8c5a8c5309a443b43d984da09a4436405b80b618a41ec4d3987a234e2664c55b0a3607b46644d3b805e164a269c1a308e6134a69cc4bd051118f62ea863c8bdf068454585ef0469306660c84d49a6f026c07d4bf780420c4a347c3cf01a22fda0e6c039039a1a3a69ac59f054134b603c835d063517be2b985ee8c4b1434312417b833a154455585d5044234b40bd4d33833a2a0a698c30b155134be1108d2d82c62db2695c1a30f0534a60d58d2783e6199a692c19f09a5348e1858500993311f40cf8c989a43030c61b4d1f844230da68ec1ed1605346e12f8c6c9a3307c429e4d178456083a68ac1a309a5344e0d084d29a2304742294d0f818603d2686c3190c16185a5e3c26518d92b6600c802105012266132889891db139c5f7474d88022f1a399c74d08d211ac39948dd9182099444d474d910212043a648d591be0dc444248d3833e05ea43cc8791085221e0ce823490f30dc4412435f910e0d7c43c88d491330eb456c488791a6221c44c48d391a623741b4887c910f0d8c1b78886913322641b088ec91ab23541b288829a17143c28587f69803140c60041b9841e06de0db81b900452dce3318b729a13083424b85009a0f121429e4d058536114a681c0c30721174e32385d30bde08d266ac54119a9340631985eb047133fe2a08b7099fb147c206850099f733ec1d583b5117933ee46083af11ed1ad61d586b48dc31b7c1d586e096e3140c5b84cf989fa083267bc25f065533d61e08303064a2e8c1268cf380620a0a678c04b16d133be25d84010906109a676c51d0a0133ae67588c1077a1c1a675c3b5076e1bf2674c3c10606339e0198ce5805e0caa671c19d1555338646c83af1175337e0d8851b0a01337625786329813302431d4cdb86d609a418c4cd9875a0ee445e4cd78c6e17b266ac2fd17dd334e1368b9e99a314642804cc381ae330c10846538772194a31fc63f0cad17f61fe850b0bf9333e28f81e496630df45984bef8a0e2fba666c52101520d5a664c4870a71309616a8c250835328e2858cc891630f14651425b84b2096a37fc04b05a91bee0d88225041d1be637d88b10df20ed437f48b1876e0ef445846fb87720ecc1dd86fa8cd704343354c3188ba30c2595c10d1655332e18880d30741332622e8528998f12b44f9466f8cde0c7a662c2050a01330e06b8b3c99831fc454888fe95772aec20b4763890211a43b14087810e008a567c3eb159e149a65bc4a7196d32fe185802296572cac2954cbd8a3a) (ReplayFast.packedGroup 6 0x13ec0d24e5783e239561be8bf09ca722bc44d8367111518a65998b10863b0c7413686289ca311c423788ae9c9f158c5d74c8999122ffa6f6ce3f099932261e283cb07bd1e2618182c31bda0caa220c44102a11d2e10f821d0f1119be283866e8e8732243a1874b1912099439b4e4d80622cda644cc890e9537062a18dc080ff088c418406180c201fa15cc2e70571392e01780f89c9315b42748414997f01b465f4e47835235265e48d489c8b01a406b4e438e7e11dc4514e4186220c3c5544e3f8ac22eba627c4b7189d38f601081709c77007400b813c9c73150c10c8c0097f712f42b08a9a965311f45fd81a3165138de2658db49c6b09b463a4e3389d22a8a718c8f70a1623ec28787f10a1a23ac284837b81520dec43c81491c620c2c14c83589c6307ac717802f017938be0118081185521e60d481eb10f138b60d484011a611bbe1dd86ee83c713dc27f81e29c570cf41f04de78602379a714c3771719389e26381ca9c4b124c2284e2386c6388617d826d07720c6270fc4750839387625c816d094508ee0e8823b045509c65ea82711c37008c208816f1c330b0c5a24e178aaa154c1714e158aaa03ea5f2c4b716b11b9608e843c8b9b0e4c06b45bd884a09fa093c127029916ee22085dc8adf092c640444d82062f920b4c5bb0ade05a2223c44505390426223844d0a0101ce0ea850104a201cc5468312801f042401b81c50dca2c7c2e685bd001e051a372c00900161b926fec4991bfa0f8a709c1010316180a708c59f053510f61288bca886f10f421b4bb7864e2ba45db4e0d895e12b43d5481f90c2207c11187f69c0f1fd442f82231039371e1a1833b0a011e063c8877904461e02633c7c70f720db43d9428780660a1a525c21d076e319a4f6c4cb1b8d0046008829282af055c52545378966156c1f78e071c1a14da4b6c9ed12da25da3e9c2310fa5383e2808205094538361be83e080eb01d406a48158fd62054111884a902f205c3f78223109d382e258817e9c130bfc19b4e078a320f82368c831043a08543684e058a86203a075c0eb18411e4e25687928c9f146c32746bb8436087435d4e03803200841424ad595222b545444bbf8ac22efa62ac377012a3152700c3bf0ab137fe2628aa697a712ac5e942d780960b5a680c3b70432150c0868d009777146c5dd4dfd87c20efc1d24dfb81c604426fcc323050937de26084269beb12fc1444b61803e0c3c06a8b6090a31c141db88f68dc31b841db83b110a131ce6d0802f1be5194610f83b70c6518f625781810c7a106a2c5c58b0ca12f6e2538bda964b143c592490191c231cc48048db86de236a44ac89518e621fa46dc37111b537ce0b6816f02792ef60f68bbc93bf286c4ef81c514a934261058b4f1a1137c61118def8a8608545554ded976e2d826f5cb9f111119d600c86749bd3086c11a4de7879a09dc1924d6d9ada008a60ccc19083937961618ca49bc70c246c94dad828236b26f0c30303492bf6180852115f900ae074802b009a12c46314ddf87020cb2568ca4305f62b42635c4b902da084410684fd00ea31ac2514c2d881230b26eec3cf0655376e2658b589bb3293c2178a0e8a27144c0a08d549baf099c63a4dd58a0e0eec3194bcf979e13526e9c479121d0286012804c80c7018c050412b825605c206cc20901b105661c480d6800b05642178004852b092417282949ba3009401f4dcf8956129c3cc47db8a1e14343ed4dcd80e602b26e4c0171b9108060d38200933b011c022899c9b93007c141414b942607145274125824a052a6dbc253054107a60d481e9005e07020e5c4b51b6d00560e58dc9006e00520d2c2c316c101060d28040974b0f545d245758aea2fe26c5cb95004602040e04bbb83da2eea658c1eb035232c46c54dcb88de129c5f6c50517da13942718aba9b93071c0e58109014135e627f84f906ad2f0625b8bc09ad7109c6b582d91af1371e204844e9b8b088409f81e09b870b141cf4dc1843218ca5b4c1a7076e08645b482230b5216e41004dbf8066366a6c5c1eb1b1536f6218842d14d136ee172824905252d1e15782cb168d36e60378c6a80ff009c03f4db78806127a642c3c1190936d62048b749b67034427f820e9b63295c2188a4e9b5f0adc24e43e9876a0fa2032c06500be0c6a6d6c1a7038d2f3e5e785289b570eec5b84da992f210c44c34bf397e6149a6aac1a70446071a5bac4b916e930b62598c2c984f0f146aa4bd5896e309a5dcc3bf17712a661e28bd48147146c54c40398072028a6d3c565048133762828cdc97d714145f54aed81862bb26d2c3af0ad9368e31a841c9b3f068c5554c938702324a592cb250a510fae08683b707d5367605581e49adb28ec6b64d89880a09d42134d7f91ea22bc1b088e899ab0eb466a4d798976100c5d48d869adf147c22940f3826e03ca6aec303060e03726adcd8910cd34de01180cd0371348e185825c99ff14846914cc1827635e2658c11d10f12f260d48bc8904f356c1b1836f104d2ee61ed8bb889b70a4447a40f381e6136a617c5410a862062079c0f31a6d30b6265849e93f3147465844dd93f2237c1dc88c089b7100c25d84db09ba109c6c382d91751136e07984bb0ab2100c042813b09ba109c0998d9b09b62e2226ec0f309b92ffe04680fa810b033404280f88cab19545ff43ed8766))) (q (q (ReplayFast.packedGroup 6 0xdd471143e9915a0fa42a08893077e15044498e411c0a15044498ccb073e12961628aa887d3228c1798885116221dc27184e9115e39445508e34840f081c10481a483f307e42a088931c0a0be41e182c3040e082432a4207896e0b0c70c84a10812133206ccb851bca13ec06c41f987d215044498e05077e07e4181837f17620c940188b071866093434783a5040e082412884a50a2e1332583c4b5174d07e62a08893160e0f6c1f488ad16ce0d74051822b014607e465649619146221443b827f04da25825b3c8850a82224c1ed888b077e15742748ba715be12d443b88a31c42185c31c8e3508e61cfa583c54111260efc1f4855d160e0dfc1fc4b0787d222c64428e050a82224c2ae88b10dee0efc5d38adf096a12e443b88a304fe1e841368ae5809624b21f4c54111260fa41ae8ae51d5e2352572cae507d222bc2a0889307b6222c1b188850a822bc6485889295cb0fa42a0889315e223545728e5295e30fa41ae8541112638141df8ccb15e222141818b7b170a0b145548cf495e3150444983bf07d20d74457836311160c2466683f90aca08aa317c5470a8a152457885f316e50fa658388ad1d6a0f4c702889b115e150444984e316ce229c31788a307d2100c43b83c3058638641048b149d6b38142a088931d6a2c1c45788ad114e228c20180d905f13ad61e280969b97229c4574b9981363122583ce050a82224c1df88af115a229c45184b516ca2e640e58b0702de39cc1154b99835608ac2668e410e99229e2a385491b95025e0688b991702025c45340d987860b0c70c80d9074534ce2358d329c370e6c61b4dc382de32963968dc3004522c66528c47092a22c2619c283034a034c70d4c318a8a13a4618845d18653ace59985009d6309b44124e2782c6389a56fc4b715bd3abe04a8ba2871b15041c64c69812e31a25f9c4e309d62fca5bfc2fb16fd2e1e0f98b869d5b12f45be4eab8c6e16b2754c46108a93a9e1df8e3e97370f045cd4ea587120b1a751c09b191537ae25c85589b4b15046d24acb895a37aa2bac3630aea0eec5654df3842a37ea6e9c1ab1a8d303604d8c0d1bb937066f98b6c96272c4c08d4c1f87623702565c3631485242e04a8c1e914f13fc565872c8edb00c407c476782da2e2c10881b1045504ae280820b0255117e22f8767121611e4453476788da1184450445f8e7a1d9c22f876c987f13f427c84ff187e114a570c49308a506b60f98da715c213fc04a81ad065636b62aa81f3048106b60f98095035a2b8427f81af0066008c6788bdd05f106b60d68ae0991b0ff423c8e9095ff146c57f4c8b879e0cb23b8cd63064204122bbc2231b5a15dc62c4313877e0f1c18947658ee23544646889f09021d923b8cc8b1156374c3b84c8b99163234239873c9bc7378c59a4ea1968237ca0eac1d501523a5c03949a3808601244d14d93872e364a74fce971c893a763b987c51adb06744324cff833a068c3e148e18a0a141c47045158a1a1452358c1a303421ac216eccff1ad90b6e16d82dc8b07147c2c1432981060ca22c1c1a90b053a6e17f88409d3309647394e978a021cb6188872c97930f2c07a472d861e008a12cc25917911c4e3b8871303421cb274ac3bf0aba3a4e1ed83f89d2318e420c4e8f8a86208a591c4b9082205ac24f460782da181a461c5031645081e103807490e321c445a8269118535866b086d69b7b0f544454a7394e636f450d44a5881e0b142524e8d844e06dc68b4e8b8a020704036843c963f011c0c38b1e9d133a2446384b10f793a2625784ad0f513a1e25486689d0b117c1fe8dd697cb0b0c5f24e298a0a129c6e045df8446177c6fd4afd860238a41bb8afd0106092c1924c598a1611ac2944b6188ea31645b04d619ac21ba2335c3b70cd53a0e48c87750346219a6fdc2230401376e38183b711bd358611186ce9a8b126c280407180e202b23f7c0d50749145628787ee812714543fd40838106024c0114d1381fa37ea66dc4ab1a25334e2568cd296c30ecc66d42bf857e2d825f1c15517c533f62628ade99e30f346a24afd86ee2bf25bdc3c116f52d0625a8b40933b12cc6ed4599808626720e6c11f0b3100de01b81cc8bdf086c2f74b738a062dca64cc21b19e130962568c2495f7023c6b04763895632620d9c1b319f9173623a8762820b00bc57d4063820a018a050c175014103c603480f10b99325e27b8c969cef13d427e8d349cc70ff422e83631ced37ae1da826d06da37aa65dc0951c5132be657852c949704345254375997638d2094c3751cc604a257fc38315fd3a0623c851505220ff40a0843497f319a42dc820096372c6c5fc4e7f8a2e2c242b54e779cee290a73eca3f19ae171273dc4a909a12dfe2838b7e9cf3028c0564dcd878e0dfc0518dcd16720c9a574c38115d12f465e8852899a70ee46694bc786de2f1a361c1a70d85367e10e8d9e9cef32ec20a4a2588da050451245bf860633a42df48d38956234a73ac8fd018a1c32739c1eb1b162a760488b028303087c02583bd153a0602738c5050a0e21fa737c4cd093937e60188df899db10046764127824e0792736c55b1ca939ae0928e6984562db2733c5330ab13996062820086372c4c18d4e6386022e3419280310506092c05783589a6306a46984e61896e2a9a72fc2210401397604680c09cb7068c38a4e599c32) (ReplayFast.packedGroup 6 0x32e00e8bf6812f12a4256889e80271504702889302fa025c17a801306060f0419280cb01a6039c16281b7004605bc106817d012e38142a0889301960bd400983c1080612cc181832501ce0b140db80d10dee2df4418822104562efc14488dd1136394c31788ae81cf034c1e084b306060c945968b8902de008c2fc84d71b11032e702817d012e150444982f500260f041818325074a0b140db82130a82224c702817d012e0bd400983c106060e94162840309660c940db850115862df43b387a110ee133c2a1816f0932039c69b80230dee0174025891f126e24ac49782ed0326132408386450b4a032a009c0970a82224c72085411126004c1e286f710ee025c201817d1c0a06e41c98395165a360470e816f041608243d0812b009624ac1088cdf0a3205443f28b1703f108462a08893077e025c20188d5126a0e1c6e38859068e1f940a981f9923a071449141b98a82224c00983bf110a025c201817d096638142a384e303722ea422c84890e7e22bc46a8bf30a4e01e43318c371b4204dc2f9822103e61e844438830837315044498013078a1bdc1df8877012e100c0be84b31c0a2cb45c48e1d074e1e840258c371c1e37f428c833f11aa24d2009c0970a82224c7208e05012e21dc2a088930372034c2528e050a82224c06886f7018605f404b84b316fa20c444284030a8e0e7c70e83d30f420a2471f889b11aa043464c8bb3002506e6702817d012e12cc5be88310806150444984e3074a2ea422c84890e7e22bc29486630be61d9c3d08d1f110d025e0be82f51c0a06e40fc8b6d012e15044498211058a38140dc80d302de33a401142119c0a150444981b901a207e404b8b7b18d61e840be899d11520f4c37b80c310ee0f042598b7d10620c0c451854709c613a45df8289113622bc0868c9908ba16b4567863706ba2e0c63a41f99c0a150444980d10dee05f404b83c109662df441888a30a9208841048bbf051230b444d88af1152043422e8b250fca04b47298c348373381461b85411126025c1e08e0502fa12cc5be8b3d01cf32141e08303074a12cc5be82050936039c46e822a81cf38fc1f0409782fa0bd444288a302fa12cc2a088930a8e151443b827f04da025c0fc80e70612222c0dc839d133a22a47318289115d07e643b826d0a82224c70283c50dee06e41ca865503af05b467c8e1c837330dc70240e7910a21dc1368e0501ce22c470285411ba6224a073ce0502fa12cc5be88310a82224c5c086f701ce226c086894281cf38fc0be4097910a228c43b826d04fe05f42a088931c0a039c27f81d717161e8404b83c515ca1bda04bce050a82224c0be81d7061213ec2598097072e267424e8ded07c1025e442887704da025c0dc86f683af13ec1ce8209162106e64b1854111260c2444584ff10ee38142a384eb0a8a0e8c5c582b71bc61e844ae804b0662343416a40979c0a150404b889281cf2214451887704da09fc0be85411126151c27584e903721bdc0eb81f9077e0e4c108893f0a6e116471a863b0c320c74073892c83f305f42598e3f051208420ebc1b904fe2214451887704da15044498e0503f20efc44d81d7058a0e541088249003209c427e849b042509c60be8e0519be09c46168517198909c63f288a902a6365c4a542498dee21dc70281b717161952108c885114621dc136817d1c0a22bc46a896118620e1c4548409185a147466241d792c605f42a088930d361a64702899d074e257c069820905ce18a44a6801b053a257412482bd0c0a179c58e8dbb065e0cd41eb893d0b2a02b40eb818f129507e60be84b30a82224c70283a1041238fc1448c2d115e235461888a8837305f4259854111260f145be8ca7045505f67028541112607e40be8303078209c4192821106660b141cd81b886670c0c1e08403064a0ccc5968b89074a05bc68480d300461334224827504b90cce068868f058a06e2192c27d19c909c62a0889302fa0c0c7028325034a034c138827917a90c9617c88770a82224c0be83c1060607e4702821107b6222c5508c6b0dee1e84025837506fe2ec46e68cf5064a0e9433a803101a624d448e80230666092c497437590ee38142a0889303f2084455086f718d61e8402588a31a4222b47288541112605f41e083030a8e151427485491b960d745d1832500f2097c0778eab082908462a0889302fa0f040fc8e0519962db46748dc282fb15044498e050422100c0be82c3168a05bc5ea827b04e61cb401180d3034905f60be82f8842338142a0889302fa0be445688851136228c1ba83e903f20b0c2e88c6b0f421bdc1e182108ba336cc61343e9915e235445343758a82224c16183c31c0a2e146f284fb06121bdc70e888b0f420dd4108cbc1106204340d0894082fb0bcc10884b50a82224c1df817d174e22ba0bec2110a82224c720854111260fa41ed888b110a0d8c43b8211096a0efc7028b65106207e45508c6b0dee1e840258e1b115a068420184b50a82224c70285450a922cb473783a502c6082c3a6817d0fca2de42e84aa1877e034407b42118a82224c1f483db11160efc44288ad1146084425b8ba706eb22bc1b188a68423228c2a0889307d20f6c445888503f222b4702887704fe09b41ba855d154203446238d470422125427f8c26954321dc70288b198d61bdc32acae50f410dd627488af1ca2)) (q (ReplayFast.packedGroup 6 0xd346b7426387560cfa0e3cd51038d0606258818083fb01e461541c98e5a391a0e3c91108fa1da20dcc6651855069610e8dd483270c2c6a54119858a3872083c1190dee228c45684a70fca143c27381070026064c46183a9076e0ef444d867110ed064e08381ad110a046437b821f0f4222b427384a50cb218d403287e50a1e228c083819303e636843328bdb081609b470e82c110ed064e45688a308b622a208cc0650356349c083c1070fca004c45188ad0dee139c41884a7043a05f41db83bb0762226c5788884820f1f942878065114622b427384a50cb204641e78831115a004c04d810717b6097c1838c8b0f42086c66e838119f6159c73041198a1e221441881ab023218944494119894e004c1d688c30436181c3d0410781a206ac68b4065915e00de01b806500ef07cc5ee406580ca00dc03f80770fca1b442818013101e228c37b88310232041c44d8e530cd6043418084ad0bbe21dc06180c5034a224a08cc6f70a1e004c1788877095a0ef407c88c280ef1f94287807700ca1b4401b880f1146221437b883111aa0d8c44581191bf6178c32d85db094a328c6aa8459115204fc28e89ec8233030c0628bb9112501de03286d100fe00dc3f28077020f1bdc4188cab113501de3f2850f101e228c44286f7077638e425682f110ed019603281ad00ed03e623b873e80ef00dc03280770fca143c009880f1146221446a889b076614ac32c80f90f42158c39f8477042237fc43b40f9842e337203bc065006e0f2c727406580fe00dc3f28077101e20c403280f915d6394a07cc215079e2a4432c85e115da080203bc7e500fe00dc2878013101e228c4428831042a01dc46a889b15220ecc32c8c010bc212b4100887701860f4407b4077879638fa032c56100ed00de4578765006e06b43f280f9101e019403f8119020e1964252411980fe089c01b86f106fe025424983f4820f178410088ad0dee20c471480e5164903e657d80368177159c553407d824a1142032c037101e08540d68830806f22bc3b280f900ca00dc083835d101e221446a8363077e01f405d888a820f004c45187e5115a221437b850f094e36aa07cc037078a2ffa03ec7e5110a20c446a8363094a222c32c8bb90bc20e4a032c07d00c902ee2b28e9280fb01f440687651142220c05d808d158e124c13f8d4d14c102ee10a81f3105d01f63b28037101e085403e883111aa025e0f98da680fb153c2a688a30fca22b444282890a1e21dc2938659173e097c5ea4037915e1d9403e8037020e025c40781f91ce2004c45187e5115a224c46a86f7094e031433485b91cbe2e1a04bc7e50a1e39c404b88a280fb00dc032c80f04321bda01bc765115e00dc083807d03e6019204bc013115a22144498527094e0eb4590407d80fa143c2938097110a39c400988ad0326224a04bc6590c46184c009887f111a0eb417e811b18da32d404b807904be03e418e407d9ce2004c3f087df05aa32da032c35d1cb900de4578107094a1964451803700ca188c2a7854d101e085c0fe888511261e845b18b9f19a60adc12f8d5f10ed00de083803700cb0d7446a81f3011a02ea01bc4a5114619640dc880f1126221473884a50cb2195c28785d9034e071c0e48037042e184c2a7854d01be004c5cf8cd300ca0bf408d825f04de098c08c807906561a5c03e432b8cb2188c3d080f987a203e20dcc6230c26153c2a687d90f961f741ca8b9f042e0bf408d83d104be1ddc03c80f8820f1d941a3807f0da213a40fc86d100fe39c400984a50cb2025c2f08633020e129c0dc880b111e399437941f983f2132437541b98fc21f2c366832b1c51041e03f8e7110fe227c41588090fbe06e40d3810689d339c40098883114222ac3f1880d11221bd40fc84a70d850d1e1a3808d16aa23521a3c07f044e1d942498347065e29fc52a80b3016a27ec4f08997161e273a273c8a31ca222b205dc3cb01ea2c3405d44a58a52143c3f242d58fb20eb43ee40978cb619647388013012e18cc16a887b1b4a21a21cac7d90fc20a243eb434780fe089c2498765094a0e541a388af14aa1b4403f8227104e145429486630be608dc0df83f5939e03a44dd439589261d9425286d100fe089c73886f714fe13241c38395012e0fd418e44a580fe089c2528a7f06be135e0468b54894b0234252431d863a373c44f4347868e1baa264c3bb076221ea1cac0130c6619641ca88ae80ff127403f87ce894b2d541c3407f893a01fc3fe449d901e088c3f243e98b3e2afa1ebc3cf175d0cfe1b3833e87a707ac1ce43a388d622721d0c62107210e7604a8b0286571b341d887dc860f0cac1838305026a2ac2199c1c1026a04bc27f8cf11b15025e04b833310dd0e5e04d8da0872b1f6c2934393818637ea1bfc8a110562c943ef4077879e2ba4047838107f201dc07a43759c76035a1a3c6f506c61bb219fc3d516350cce25684a710e50c9635d86d9043e1e0a18ec4af094e1e7216ac3ad077221aa15ec4af0f250a26237854f04da082c27284e71812326a138cbef09ce3002124c08d158d08461dc826d159613942738c0918e9082e669888883ff0adc4ce40f99abe03e415b8d0283f30eb437741b98026223441587990fbe0eb41118bd2836f2c046968d1c83270eb465b417d8a1e230a083c2150cb217840ff81631845039e23b845d0e71) (q (ReplayFast.packedGroup 6 0x7cc0468e15048101de04b80d915ba089403b812f01b207a465881a918b638ba03bc0d9044a32c411280d903d201dc1168ead047a0b7c677423d8b2621e2116c225035207a40f980d90abe06a40f480d90b2604f42498ccf04de06ca112c22500ee07cc1168bad155e385c120422d83e60c7406c8225053207cc01781bd0abe08f411686650a3a04f471d8ab90242178c54a422583e62f741124793884a123a112c1f3044a00bc18e422583e6089418ecda10f2508963e7849100ee089404086ec844b06b43e7849103e602043eb831d0cca09042a984cd04490c7627a81f3065a0c743c947d783e606b40de808100ee03643eb8023020a0c2411e8a95024208b23ebce4d187a0cb4120855516a11f3e0f98bdd01b214740f987d7038200bc3e781330246047457047d780ee036427e81af187e124c2128aa90582348a3e7c1bd197e02046a547cb837a167a03bc07705f11e3628e8c8308ad175e18085d68f17087c0258d768f1300cc3c645658812064a229cdc708a5157e0998401032727e40c98022863b13345ba423f803e0a1206cc0d9063a157c11f431d8f12036418e8565047d1e2606c81f31cb91dde079827e847f023411f40d9835a036203ec4cb133a01f4616476b8eee29ba37dcc871859110609284410395127e1ee87ca85470a8c3b5442b885610b42178a6a8857284c2158a1c849b30b40e5848e844b1f646438b330dda226206cc0770f1203640f982250f1503660f980d9182a1e246d0802f01022ccc1268c73012e157c0d582131c8a2b7c17c4423899a127a126c4b51682093473740d983e603620facb35087e2e2206cc78901b204cc09d841f0fae124421181f51959108e6d081ab0a3e3a7c37d41f581b21f5c2118c61070d03663c481ab092612340fa84090a2e368463985011ac62db41098b4f01ae036404b82f88f971df4536478983e61f6c3e787d70182155c05f81bd04821e2c11e8da70aa6076c1af8789026e1bb45c787ca8f131d943c447db8fae369c1c347d99666127a3ebc1f50abe09023e7c1f30482157c24984910f1604cc09b8e9902e22cb23bdc031050908fe0f9877b047d110e14f844305351f2e0178ab90a020414202813c8f9310943c6479d945e28b4153897c8f2708b411e478d9a820a123c5c1f31b4e0e1c656478983e629ba221c4430b3d09366df824d02660a123bec8931b7a226a3bdc1c100e202da3bbcc51131d13a627d84f709d11dae52e898b054e299231fc63f0a511d6e38183b111b11b7636e83b110811ade35b83b10eb51d9e41a826d108519563f583bb0d9d117e22f86548d8305044a24277812a09da1f6c10d07d9196e29486590cb618d4360473b8d2e230a39ccda30cb11cde10e82150dad1cae42583bb0dd11b7e1dd86de8e53099c75840cd9a6e03340114727812a2d52388c2230bd11bce04a8ac68de30ee446746df875a1b7a2cac84d0b2909de13b83051b0631ba377ce45042509ce1398b948ddb0e8c55446eb877e31da371cc0d04ea3302066c0cd1d191b6e0aa8a2a8db3085410d877a8d9b1e1410b87fe8d930a9c4c7427189620ee413282708d7f087410d86be88bf087410a86c8820f149408340378a4a00da108c36d0421039e073845e86f30de474a45778a1615da049c50d01251a5e2718696874710141d146cb808a268a0e9c50311c101c60e98070860b0c1467846c3897635aa1bdc51d06f51b062828e488d7b00d458541298a3204a235dc02d168d1a662428e7e800b0ab400246978a8a38ca347c3c30f11003e0c8800e8ce335745db46558f92086436546458f0e087c36e462f8c5e1b6c10f87848c5f086c10e86bc89d713ac374821f0f2118a625f8bbe8c4b1c2410e885e8bcf147427e85e71729188614c8d228c331fa41de86ce8bb71ba41de883c86c7176c44583631109179e14c84568bc70c246a545db86d20dbc46b45d1837e33dc20e45cd8dae0ec440c45a590a20eac1d887068b2b3a6c41f456b8e2206843934563919e0ef438640ed818603b22abc0c100ce02fa19fc33f08ba11dc395454f8a9e1b0410d86e28a9f087410f878a8a9b1fcc1b687ea8a9335f46ca87908a8f14dc38183b90df914de1dd83bd117513ae10e821b0d8d13a66888a9289cf04342e244c9878e32ea252c4c5167d11a673a882088c70aa44c9445b94ca0ab44c5445188a2085410d877c88a31e3410b880284e309c41fac4eb06310ece1dd83b30e0d0e8e1398df6872b00bc07d439384ee37da112c22504790dfe41c84b10f190b56546837e80e701cc1c982d5096a0b5422c8401084e147c09981a903d63a2a1c9c3930a4a118c39d846b11490e4e240847b08d21daa1bfc083192501ce17b8072817b0434529407380e602f218ec1ad070d0a060998e7283ab17740f241cf86ee379a05ecc051ae901ce29282d5097633bc1bf80730066100428f8459063a00cc200851f08b22b641408b8f070e092c2b5874d156e07540e780bc80e70b54677803304e6147c22c840106fe34140a480231476149413b83871ac63a5c03981eb01790dfe71682d4863b3624682814906390d1e257856c867f21742358728865b008400d813c865711dc3b740e78b9a039c2e683a30e6d0c765468d7a860f34ec0e04279879a0c14546808304f20cb216ace43090211d43b442898aae1554270426f89f6) (ReplayFast.packedGroup 6 0x2b7c29b83ef89d61512072c31700ee139468585290cae176432c817d08be11540728c2f0b4a152c46184a70a25039603b852509ca0c5c2b3817d19fa039218bc4e51a1614a432c862302fa12dc2b181ab07de17340b68b8b0f62133418b812f026a030c25083fb056e2a8c3d484a711ce2d8c47e45cd82fa01dc2728d0b0ac60fbc29486590c6a104c275841d06ea31cc0b782790eb6151e2a388408ac705f403b84e51a1614a433185f30cae176432c845f08aa0fbc617854b0a26129c461854d8f1e1dfc2f445138ee6245428988208a97219439786e910a6129c1d88bfc87df12dc40284fb07de2e1222ac6350a0a1fe43fb86cf0f9a129c22a8e29183e097c32a868f0fe1039603b845f09ca342c29486630be619642f0863502fa14142a5841d0a9a158c617870d0f5a03942e64563896e3044402454d8fee1de451f871e84f30f241c082790ba1152e430872f147e1e422a3c4af17d5139617a817c89c71394271850f0ef21fcc3678809095e0edc1204545883a16943eb441d8a8a152c3d64415879a0c0c161868f0fde097c00e87a70829081e2638db483af0b0c70e81d709f6081a112c6b7076e1ad20bec413083a08942098547026a10740be807711821fa437e883d021a087459282210446218c4094547882610741128413083a05f403b862f1c1a153220ec0f9083914de0b68e68883b14940be8077095a17f429b85470972158c306841d0812159c2fc884d08bf1cdc3e7441d8a4a01dc0be84ad0bfa151c2b1845f0a52196431a841d04ce176a306c861043a1c2a2edc0651c6e31022b1c4ad0a9b33ac3eb454782fa01dc2568ceb09d61f5a29bc17d00ee12b437c87d70a8e139429b4547895a14a432c8635083a09b42ed4537895a31c4436850f0a9905f62b1817d044b11d423b873082fb01dc0be82250ac612e4292883d0fd21d1c46788510a1e068c59485fd15462f4409f88cb07f6131c7128b58844b05f42b184b9177e1bac3f488bd1176143c29486590c2621dc134862a82fb1a5c03b85630c5e05f411287d70dfa151c1d8890b117905f603b85630c5e1a5c70687e90dfa05f429b83b10bfa22f44658ce90df5151e3f486fd0e8e233c2a387ab0a1e087c5fe45638ac603e623a80f88ac7158c25c86d3095a041c133841d0c7618e431a860d0cbe192c294850f1a16355c30c84091085176e381821d1095158e03b86d3095a13ac3eb83bd0ac618642ed850f0d6221fa369c0770ac212cc43d84f30dd62efc1d484ad0fae117c63886d30a51117e2878d0b1c6e117a369c65907f618d4426841d04da1b4a43dc4b3177e01dc2a384eb10f521360d58b8b109a007c06b48899b4231cc0d586ee90131b3c10f87788bdb140c2f585ed101218ca43fc4ad179d21ee25687d690e70ef43eb486f812a1faa32dc5030cb613942718bf490d7099c4404863826e370203ac1ab00e91b0e26c86c287430ec41d04333812a0cca103c2f5040d21761b68b6090a312b425388ce909b0b1c70e470d91fa1c3460f88208faf1a5c3eb48418a062104319483f860635ea415c3b906de099441f412790561eaa055c0ab024d1d3e25584a90f0915ae2b5874e908739ec16984c71b5d0ca61808377065121062a087b6907f140c1fa86590a4e138c47643f58c260fd2378c6f111cd20ae25884a90f89206e47e8c6d11cd162e2c58a84901b205c03f8291103d202e28e8cb29013138c64f4805858639ba1fac3f50c651bfe1de86fe9007158470047ff8dfa12c4363462b86de31b22d0c62b0b411cee39d85430faf1f5c461473b8f9a143c39d478f8d720ec43ae47138f1e1c4a3fec1e5016230aa203c4071d2d1fae1bb8b9086af2a5465c83568fc70874335478f99fe218c67f878e8fc3020404880228dcf12ac373437583560dd410945df842a177a3c7c19f0f1d1f7e0b18ad48fbb088c6cf47c385222892072c2231be62c9411a80e50d611ea65468c928dcf067c5e846d58fba1ea425487c284331b54373821910091ec60b686ee89b7136c45745978a0a165a380c7b11172012c38046d5843a085436a47dd896212ac46647db9ac6008a2f3c5e70ac9199613a8082857b199415e47bb9c1a1eea3ecc96500260aac48d47d789ca09023d3c3fb0abd0ece1d98dda8eb71d6c1dd87a68f7b37cc3de8a888f9f201c10c86e88f7b058c0618e588f77232425887be8d8b150447f429985321e3c14c86c4834f201c0d387d48f5b14a432c88c319ba129c3e240f181e2345a3d3c3ad0e091dfe6b083b110a6173411187f081b303643e184a70f79085e10b877e84f710246c2427384f609ca10bc217043620123d2c0d1078a0c3c16283a48f330c2c668477f8efe08543c746bf89f2199a12ec4f709ea0972137c26f0d7e243a116c40f1c7a08b236cc81b10b6088c3f946cd8db21b3236fc89511b624020f4c1e912091b1610e86c48ccb3a241b786648dbb15043f846658cca12b425787a2857b0af443784b10f311afe25384ad119919963d684b11165191636f86dc8abf05c45a2432787060c9c2aa853a863b1afc3224299843e086c373426f8952129c463423d83562e5471e823c8483141455d423d89fa2e54116c2c11689089611284ab0952129c3d24225844a1eec25888c4844b12b425787a683d323ec1ea88f081b312ac257890e812f342c294407780ee))))) (q (q (q (ReplayFast.packedGroup 6 0x307401780b113a60184197833b06860fdc55c805d0f96008a030c29b053e09540de8438809f37444bc404d80b62844505818d12f200d44d38025008627bc157803f0af6013450c82ef0206180a026c9a713de016c5088979004a0abc01f85810b6e15f42c4857f006a282c06589e501c603f435d80a1009e013408780611886285450482c902e608c44e582ed1b262f7c507802f1426081424d8495190e094c55f8426819715f42c4857b00b62844505818d12f200d44d38025008627bc0658e130c06283c07f89d300de05141658a15073636e458680df01420824504414580a2013c0ba80df17c22822065c2ed05d2284c50a8c3907360bcc1ef405b941606344bc8035134e009402189ef00b6284c17682b9142e0aac01f857b0bee384c3018a0f020603f407f8a1913ca274c038c0c100de01c4197835306960a4c121810480e301bc0a2807103b610f4128812315721dc41cc80ca8573016c50982ed141606344bc8035134e009402189ef05720d5c2c785890d7a0326019802517c61094064832d02e601445ae82c913960c8c2de435793de040c2c68a1886932ffc5a942b993de0ae408180ff14320d044e942b980b6284c1768a0b031a131c4bc8035134e0094021858f0b121af44bc89a713de282c5f184250066032400f878d06fa123a064c2831bf20b2463189ca80b7282c0c689a7008627bc1258b5f15860cbc02d8ca1068a0cec50c89d305de0fdc02e8ab91795016e5af832f04962b0c5578a0b031a131c4d3804313de016c5a589d306920ba450a82d9155a0ae41c483db0812279417c844f0192120c67989ca86930cbc12583f700ba0d245e5405b92f227bc50b832f1416063401a89a7008628641f382ef0206169c02d80df01c60e241ab89e48e57141425386688e4707dc5154579844615e43de471f8ab6303a386ccd7147d137660d8a3e87670ecc12484dc8e07146c0f6848d0a711bee1e38dde8df312ac5e98d2f153d1bae4a98dee8dcf034c37646df800e30b22c3c2d9155a0be433a827f1b9230ec5d842b987360b1a123c24705960ae42c3804e8d1f0e241ee439586fa1a3a193c095072a0c9a36ec55d152d1b5e28b8d068da712ac69246c398f606e21cbc1f7072d1ade28b848c8d6b07dc605439d83ee0e722e8c5170ba1158620084850a2e2c2468244ff8a2e0f5e2438c7c875307b4204851f16062c8c12c802f0fb50e5627f8af2831314a428588a8808305b46614029949a283c5278983145600a40c482a702aa010215ec21b19c50a961e7809b1c2a2eba120c989131a0e2c4b5403b80e61f5a003c6b501e6001c08f8c87005e31240b840078d6a0bd40798007091e0cb4163899c800f001c1e58561180e00ea0c8ce4b190d001e17a80070aaa1ad4079803b872a321a003c6b517be0f5c3bb8b411d420cb40178077175e31241d482c7133a039c5f38ca7053a08ac1ef82410076281c0c8800712da1d0c4ff419194421d0c53a4007820608c45208a49148e28345228981070e0b9c0c882a7065e001a01dc0770075090615e87d90dbe319c424821b048108fe11f82a5056225d235acaf917bd1ac625b88048ca711fc26a434f8a0e194a1a4c34f06922ae2347c5190a79195621f829e86c70d8c6bf410b9ac62aa40de8798800b062400240118b3617dc19a82eb0022042a315c62b0346067c3c3462b8f5e0674423423f93fa0ab44b94017802e08fa30cc25b058d18362608a9a8bb7284c1758a1881572c0c0178133015634c22e8c4850a71101609c887483670eec56841398dea1e7c0ce8180815713ec20280aa826304c409c80228157148451d80ab004504b60d9812c89c71484271437f8e9e0dfa2e6c4c1080620120a4c1490e59158e20186c28a9b097c5a041b19d1e1b140d8840311b9152e73b8d53084d151e68d8b408a8b150447c4119881e04643d8451389720b1473744e58a3e30b455289ec88bf146c2ad8cc90a7602c40eac1a903a906ce18081b315f9090655e824107fa117a271c1b51b3902661e780990eda3772250cb3516be0b8a234c8d104da23a222fc41310e209b4435445587c22e1220ec4db122d105648483b511a10fbe070838e84b312e412c8b5883c708a40f1437581ce01f6204807c862f09240724279878a2a6465241a7951a3aca0bec4af0481039620984e5038e01dc272817d0826039429b84eb062e0dd40b18c7302de069c20a850f0a52107432c86350a8e0fbc13c875a882b14143fc871f0d9e1b743f88779094e068c1d88a9e834f05f403b84e501ca0c5c29b84eb10a615040d343178a4a2b7c179856681cb1394292807702fa1054072856719fa138c18b441580ee117c2728505185e069c20a850f0a52196433185e10be61154253854d0c65115641084691be5105603b845f185e069c27285050ff21c7c36787f1094e068c1d88baa834f139403b87d50a1e152a072c07701ca1024272817d189e38645d084c702c6145429486590cbe17842b98455034e1ef439184151041069e2f0845f10ca1ba440381a71c52080c39580c31bc111563fc87d50e3e10562538d14862f01dc27285290cbe15cc32c85e10c6a05f407284091c32058c62784c708be107420a8d69062e11543de86d707761cea22ac8650e5e1b9c3c843178ff21f5466d877881cb1394292817d00ee342c18b856701ca) (ReplayFast.packedGroup 6 0x92c1948282800b19d41aa8cbd09f2345c113806502a6123c17780cb000a03a21a2cba306e60f7a094c4a5189604a2194c01b00660ca2177c2ef1ab50b1e16384a2836b0c340da810909c505f61fe846102f9024e04988f486870c2454a433d884a2f6219dc4091bc6126422b432785c20be2085c10b0c2d0bce26c84cc85df0394703424d8926123c265824c805b253c555402b805a00aa11fc23f0e350bb639f88ad033e34aa174c57115050b9e06285de815f278c53780af13a10b5e40086b70db903ae10d84af0b9e03ac5f542cf8a0a19ca166c3ef17490b2e0398528857711840ce84dc85731c344434295894e11c41338c18852725fc51e85350f3906ce1b78cae83371dcc2448bbb0ee60cbc02881b303ee12240cd41b38ee60e0c1d9807709120cbc1ae873f0ede1d4c39786b90a220a440868c7d09ee13d45a1825f0366290c1ea86130eba18b452984550e8d08fe38b810d0d65040611f8100815738b4055420d8352083461b8da1023e2f9c069802f039108ce1de8232840b086c102427b89621bfa138c1c3062d094e2a187dc848f0dbc13842438a0e0fd2119c4b105ad08162558b7683cf00cc3e441db870a028c65641cd86fa29420cdc55b0d7e14e20ccc1f70dc5065e1ba876482ef329c18b4051897605dc677856104ea01420c6c2270e45062e25485730c1618e46eb826707f6210a0c3c48300f905de24383a30ac101c629a84b500e105d629486590cbe173c2b981678c8e389c66d4149858612dc13d83c317ca04ec11e8e41086e1b9c1d240e993a229245138999138e29fc50280e90b69051670b860c82271e94660411192fa14d44c0410f83ee0c9a085c2691919040e0a48c968203280c4ff82a712ed001653e8a39132a29dc50f82e5000903f624480f281c71cf400988750f3e1bd4417804b033a249c09c40cb81960acc1558a7a8197118c4cb40c98db6260a063c42b14e502864338909021a1c3a038c401084e2d7c34c406f8a363462036c22116de381a035c1c70a59018e285863f086501862ad8bf080bb36a44c8405b834611cc2538beb0b8617ac0ae8dc50bd101660a7801080a3317434c80330ced013e6ec8a54809b1f840e0403d890e1c7a01ac4f90db900ae0718246804b0d0c19d83e88023282c4d389ef12f2010c0128035009a2874008803f150a00f40278be31b1e13640158a13183a032421281cd0b12124c5048587030e2854172858e8057013450e8a0b12f2269c0088a8517c61364012803f009e363c4f7803d00b215bc32a843f19022864508832f068a0d0c5d68491091a090c12b89d3142a0b2c173810b0576272c302859d1b3100460268a1d12f227bc4d38a0b0af615f42bf85f50b12004401e804f142e00ac4e5805d1432014402d8a110562286c21f8c81175a090c50a82cb05ce0aea02dcaaf0496016c5af405192f200d40128a13183a176c156832300622c7c50d8a090b7a10941648c8702e6014202ec979009e285c01283f100b2284c60e82ad0062286c26c82f9059201440b98175084a321c5044059809e285c650833d142219541588a1a809f0abc15982ab1422286c2b78a12807b040c07f804f1432274c50b82af0556017450840118afa16242bd85f712f2269c01289ef1416004401e80590206040407e80ff1432283c4f289d3191201bc6dc8145142a0b2c508807100bb2d2c509403d8b0216dc2be85890af6168c4bc89ef134e282c01e89cb01d22d7408780a102e608c45048bdf023e283c0fd8bc5018e279201ec03d002215f42c4857b0b96013450e897913de269c50584991412061c050817501be038c0b389e503f6155c06a403d942a0174509804d143a00f400f806b00da111a02ec011142e15ec2fb804d143a36ec14a832f066210a450c84cd05ee0f8201eca15002216042db857d0b12013450e897913de269c505805d007a0f9417b8d130222044c45689e501be068406b8b57169a2d7c508405d97c615bc26c8a1100ba22b201eca17009a287401e8a1713de02fc39a835107ce286201ec29f0caa222c224853d0e6a0d9c39e4011809a28744bc89ef134e282c1ae804f0056272c0088063142a00f403040639416269c4f78979009a28741ae804f0056272c0088253166a2eb402dcac3067611140358104807b27bc0268a1d009e282c4d3897906ba00ac4e585810b6e15f42c4857b006a11340c58187141e282401e810f01be038c4f2806917c100f6505818b13960d744bc89ef134e251c4a482330332065c0cd858b007a2d5c45682cd059e19ac508866f05ee0c8c43e402b8b0216dc2be85890af600d44a3894901d22d74631802b0222043c0508177076a065c504849903ce113450a404f820603fc50c89d306821632008ca130af6166c0268a1d12f200d4505801105ca176c50a83f10b1a0cbc1a089d300c631344f240118af617dc2bf8b1f1412013c197858d1432004405889d2809f36ec24c8a14809b25e44d3802500b6013460e803f009a284c176804f1432282c0c68979006a269c02189ef0af6032c30180fd13c901360268a17009e018650c83f11c5501760cf8b56809f282c0c68979006a269c012804313de0bbc081858f0c0616242d986bd009e272c0748b5d033a043a027c9ef0206269c021897905de282c0c6804d142e016c5088035188615fc5ad8a1b009e)) (q (ReplayFast.packedGroup 6 0x2e35780550d4e1574000867d00ee1a5410e803f0d460ec4022804900860f1c09486a105fe0e4431385b101de01e40054055800219f403b8055043a1a5202ac03f0d5e01dc022804900861a8c34a810d07420bf417f869f0d42014e28c810e807f1abc0008077007e19f43498695043a01543538b6b021a014c2d786910be2146c0f682370442083464e40558d5e15741df8dea80a701dc0e1803f0a6e1a4a01fc0010cfa00fc35786a706f207dc0ed403f801e085435780450086011c1db8b6b021a2da42d685a90b5e18542dc85f1040613c4018869f0d2206dc340855b0b821ab2018c3d30d21003e03b8694801b1414654400b878e0e0437d8c93155a0fe45a786ca80031abc03b84d715f2000465386930d1a1a542a480450d22088c10085e10bd6221c3404009833a1a02000c03f0086012457c8001045226e2000c049007e010c00589c50116000457c86cb161a266c00689c3126224cc004805700a60154018832f0d2a1a4c34e8cfb02b6088c10a80a51d0e1682005c00115f200fc3658b0d001a012402182291372002c28c800f06b60c3406e400f865e012402186cb161a266c02389ad001e125c14e879906fa35e2007c0570092010c214844b001e26a2005c043009200fc57c86cb045226e40008b0d133600344e186a1066a26f414f80430092002c004805300aa10a422589a9038a027c0a3408b8092010c01f8d3915f21ab409b800d138624cc000803115ce1a5434986a30d520ecc10a81530e5500fe01f8043008e00344d78599124a2be400080310d4e1a5434986a3024608541d58153026e34e4354872b0d5900fe00680010086126401f85190a36145c3558db7150e00c407c403f95f20004114803f179a31fc6a2403f95f2011402189a10d2a1a4c111869103da267a018c6a10d4e0f54351400d87be00061e280f7078a37d4067800d0002062a006cc4d0115000618483c501f60124021839f12ce012402189a5008e26b40b584b9000231a420786210a250006197800d0012000402b8049008600c459980231cde092c21489bd052e17ec2ff8ac10b0a19744cd834113820aac01f418b87c2022e1e280fb011604bc13c4165826e1aa20adc6a302a716e456b80450092011c1c886930d2a13c46b34123961a2b2428c8c570c3103e64d589c9086226fa05dc1d501622c0a035c06b122e07b468e845f00d6245c57c806b122e02ec28d81a9025e347401781ed029a07940338119004502ee05d806b122e3474017813d190e048c3818553084502ee03589171a3a00bc28d81ed00ee06a409b8133015605340f280670162101c21e8d351cf20a8c1ee81e905da28d2035cca700e601ac2948cb102b501ae07c806b0cb2173c05d876f0e161f040ce878a8177198c2f980bb01f201ac292890d0ede1c2c3e088cb0b8a0434482828105ee12441d140bb80ee03e42a7806b00e6140c3b7870b0f82067425786970fae06041d888cb017623ea07ccca7035206e408c8c2a81770bd43588411081e39ca035c07710c100ee26080f3017500de01b8afb01c900de18b806b11820c5c03588df07b20ecc01d8413095a331c07580370f2d03ae23a81b2806f041c44b8e37006d01ae03580eb01f20842075c31710ee01ac1b6847510ba09a429684ed0cb218d420c406b82ca0c5c03b803b00d621a43f3815301d615dc3a0415386e20c5c3f38a910cc617cc32b85d90cbe15cc32c85e10a1e11d43d188b5031622dc253815309a2081c408418b9c6e30b43ef881080d701ac23a818a80d700ec2098107006e1e540358e371101062e256837104ce14b432c86351c3d05961d9831700ee00ec292884902ca089441987870fa2209425687290972143c23a89f30a56211432c865f0c12062c16981ff108d089618b8077107a01dc20984ad0e5208444f98475020e00dc3c18e371059059603b852510920ecc18b88350ece237c41484ad08ea32ba0a9c21515123554388816481d71e8c29b881080d712b42fe403b807605dc035403b80d60c5c0a980eb095e05cc20985fd0e16147c0d684eb007616fc2d2406b82a608940a982a502a612bc20981c700d6097c39c852d0a520d7457b8ca70a2901ae20981c702a6026c14183cf095e3a8c2eb8b9b06ba03d467d806b17da030c32c821b00ee188c429838f109d0a0e0a988c1054a241c3b0819f052a226a112c3d301c9054e03b852511aa054c039852d044a086c4188659076612bc614884a844b01cc141415382e603940a986df0449054e03b8153062e0bbc10d885b00ee20f4237821110950bbe2378283876612bc3eb422580ee0ecc2578317044a17f419587d6844b12bc10d85fd082621544228837067e08420a9c077076612bc0b9877308ee0c5c3eb821b151e215c108883881d7037c0728073043e12bc0b984130fae0ecc0d6821f095e039403987d7076e0ec41d985fd065a03ac29485090b7e38c2075c3b7076612bc32c86630c6a17cc20b83fb044a03ac370815310a903ae07585c4844b0ecc112875f02a733a441f40e981d20394256807302a60a0c10f8872850703a438384ad01ca0ed4275803a82a703a436380e500e612b41de803b0e9608441e9831c81d31efc3b4890310be1c24086819d0b8a032e69f878a80cb10bc5324005812a0ddc5c88dc906020f4c5758ba3068a035c33a8c45000a) (q (ReplayFast.packedGroup 6 0x440e0807901621e4c04480730042245c1af8064811329a44c782ab015d010e0d4851f04a20a0200cc077003208a40f581df008601ae28f85dc804301cc04489168033010c28f81eb003200840a681de8043010c28d851f03d61e4c035852109ee006c0ec80c703d62b8c00d84cd05ee0f8442c80be8033008400c404383d606a40f28251023a39ca00cc01d003207ac5718aa90509006e021825704aa006c00f802103520b746a4829e808707ac021408988ca11b417b8772810b064c200813c8087323c0d4807705360a740da804304523684082802f09f60d34659811d03c9010e0d48b9300860782026c4fd08160132041c51906160d62038c135025e362a02cc11d005e3a5a029c10f012a2ed2024c1ab0dde047c0c94047821a1642022c89300a623e4022807710a6011c46c804907a61fc2024c05311f21d7402288ff090201240e1850f04e200dc07288bd04161c9c46c4053808a23fc029850f03861d7424080490a5a197c2e38077026e214c3db8d3302ea23ec0c388fc80a7014c47d87f10eba011447f8481009214b433185f30cae186c32f85c70cb2173c03b813710a61edc0ce8de902ba088409f887903d6329c47581df0e0a0a4404e878b192a22f413b88d880a71fc4029848311fa1d7402288ff009204dc3b187b680a707ac02288ff00ee214c3ae8481026e1edc0ce8a36808b014c28b83d700ee016447e875d08fe0e0c46c805310a6068c02288f9090a01c43f881f1146d01c602c838311b2011447c875d034611fc1be8053038612140388a3680b31d7403b885300a62b4c47e81a3009207dc519405380a6020c246808500b21fc2042c8f903de214c022839d11b1020e02988f911f61d742ad80590fe2028c72b8aff076623ac46c810b159901663ae88fb0282070c02a405391f61d7402988fd0ab612ec244864f166205443f888eb0a961f0a029c75d11f6014c47b80a300b1014e267875d11f611b402483e500a604dc3db84ab033e1354325808315ba0df4429821b12b2255c31982f9039e0eca041c75d11f611b43db819f095613543268601009223ac14882b504be0a7c149405391f6014c26183e5099e100c5a082f905b239ba029c75d08da01243db84ab033e1354326860100a623ac2a682b480a70df45244049809223fc1b7837106d2236447b84c911d501263ae835d00ee214c02487f1010623e402288d900a623ac04288fd15a623ec74081410c820aec31a87b71d0a22f40fb8332810b020c47c805311d60d9447b84cf03ee0b5a029c07710a6011402988d88107020c46c836b06c223dc35a88ea8107014c475836511ee15741e384b50ab101261ae80a30a3607c447b853b06d60d942aa88d9025a23aa023c047009101160238045009323fc02488bd095a09b40758892808b224c022875d008e09a423c8083010a185c31c841907fa13fc47d4085959a0df447540838ab62b4c58088fb00b31fc40a0805583ee0162024c045062e01cc0bb870500922fec47b404986da14b4330863107d9011e022831507660bc466c4045862a011447f80470eb605dc66c404791fa011447f846f094e012445e80470e0a08743eb404991fa1d740d1804511fe11bc253821104da38c432d89f317a2085410d88fb098e20646da87b6808f01140bb88fe808b104c0228c2f008e2be43824047985e037c023404591fa1d742398045062a12dc02487051aca0ecc02a821515f2206202ac8fd0eba068c25385051755012647e875d0346129c282841301be0eec0fb88891032094c3f880a31a0223da023c1f71111011647e875d08e6068c45e826d094e3062018c4ab021a1944018402d92a200b2021c34d021100fe0c18c86806b27540598a26804b009422140318bd63192007c507165d002e10f817c80130eb437c40018002002432c800b0596142c355850d00e614b435083d30d3e0db41bd86a680171a04004865900021a44287852909021a6a004c045007e00c400585cf0b56003c0218047006a0024007868916d619e201acb9915d600d2022c03f0016173c0078043008e0f1c71f8045040a1a32022c00f0086011c3458d710ee500fe01881ab001604d45b7812f008a368401f83cf010a37ac11d81a6807f00c4005812f008a36840d58135151a2e2c5b78001026e05b425c85ab0c6a015400f80d3007e140420486ab02ca11740008135025e2a3428084090d56142c1fd8048807f13d40e8803f058d01560228da1035604d45c58b6f0972069c06b823b0bf101160d5809b0232020a018c00b0d26178400780451be600c2024c135000204bc20c8c71151a069c12f869d011231ba01fc00f00020c5c33d82d516d61a92005c69f001600fc311804500922d8c34e86a3001e08bc0008525025e04d467e872d00aa015e17a856680ab0fcc5c2403f8c460114024803f00aa2d8c02b86830d0e0bd40a485cc80af173c0078043008e002610d800902f101562e7800f0086011c342821b02f2067433f403f8d52173c00780430d1a3084340400b801605942e7868d001e010c023821b1c15002e304800b0d3d00d600080450d461a9c2b486a08017012402184ad1739000603b869500021a34340819d0d5e07dc02189b0800300fc357800100ee0114024804300aa1a8c33e86950d4e0ec410e800b0d3e2d8c31385b101de01e40fb803515e5) (ReplayFast.packedGroup 6 0x4c3d0821b00be0e5c1d986f8806300341178035002601440cc8137115a0ecc44287a105da141c10d8bd30df21272006c89b045e01bc01a80130dee00344518051026e22b43d082ed006207dc4a7400d821a01941db873f006a145c00980730b8217cc006406380c60eca039c3d7115901be02a88a880d7141425782bc80cb087403240558852006439f87e50282006402a803480cb01dc418405f806a006402f406380a600d202fc07f031900d601a8077003220c410d82150f42010629b880e806b22bc02080350032041a01ac041115e12cc00c803480b31b4c71388d2808301dc41888af0e7e04dc00c8041115a0bdc079801b0906011c3d0401b826e006403b807d0035010639f847d026e00643d087e50a1e05d201ac8a300ca00da00ac36f0029009e2a083b10c65006e17b805101e6006c0a78035004e010400d80730f721f043bc806b0d8d010610d8046804f009c2aa82f70e7e01041b8836906de1d5465d88de80831dbc39f803505ee01440798b050cc218c43b086b9017a0bd43a3403580362d04557814f05ee006c397879110c2216c41887d508d6316460b814106e21f0c512865f037e273414785c7006a057402f89f1032a0102013c2f7003612ec0a88b41155e138426380591a1601bc397886110b620c43ea846b18b2305c0a083710f86289432b81bf00c625ec4e6828d0bb200d427783ff004e017c000407388d612043cd406f80b22d0417b805101e612ec037873f0ede1d8435c8371160a19843188559017a0b7c3a3406f80a203cc27580590036054417b80470f421f043bc86c70f7211b4035c141021a27c2023cd0b033a01ac62c805b0cc61b3c02387f280d722a4482870b06e22caa02dcd33164e316202cc01b02a2014407982f7122e02843ba87fb115e050423689f080a3122425d855b05ee193c5988b0900a201ac57a8c7d00a615640fb807909ea14241d98dad0a7e109c1ae829f04be055c115876f00b61cfc02c831f0c22186c3ac829105f6052c19c406b826e12242ad84bb09c2014c099856280cf006404b40659a9e039202dc2f7099e1c640cd871a80b30bdc46f84cf03361d22021c127096212ac467401586e2237a000c0010029010600083f68073000401c40038002000a010ce9d1632396c3c8401983d62a74020801b003204fc01084590e7e01dc021848f026e22bc0c4865f0b8e05743d0819d1061010e00d8041023a010c0d4851f0876140474b8a8d1b1a010400c801b08b2010c445813f00421cfc03b80590b26120c176815d115e17242868be880b3006c02085bb04b1010e0208021003606a40218137091e04bc09a843b05b9010e5818041035200bc08e80850bb9010643c80770352006c010804300ca147c2148041003201646d083d3012202040f38d4900b604cc17b8e111d320bb4518897d145e28b4172824480b7006c249832d158a12cc189855880b306a400d80210086019428f81e100ee08a2021cb03194e006403b8041064a00bc03c888b0042006c22c8013035202541c381e706be0ecc24f8a5d008604cc396874d1922124417a89b700b20b4443b405996e22dfc3804043990e0932020c021003606a40e08137005e123c249812f0a3e333c03380231906167c26c8456804306a428d8021038200bc02081e100ee04bc0f28067026e006c653845f091a07247228b8b04510106010812f003605342dd83a880430064010801b00ee070c02081fb1b4200bc643813d0b260454008845f091a0bb42148a29022e063c0b4404180ee08a4010851b03520c1c0f04021815601dc5de801905da006c28d8019035204ec099841f1d2e028c1ee877d1469006e010801b00de329c0f58019035201dc0e08081008201cc3b281370dda038a020c1eb03520704040802f07a6010c00c8021115a006c037873f00ee29bc020812f146e068c4178c8305ba209a021c1eb00321cfc2ee815680830bb451b402180320084658888b003601bc0f583d3008229bc1af829f1d4e29a41f1833114e101060f581a9038202041e9801b00de329c00c873f002601dc03980e7105e220c09b86ed0a0e1012010c01b00de329c0f580190e7e004c0d480770a3e07041e9802f010200840398c83105e220c283803f027221d43768593065a21e46824021804200fe0978e991339008600d81eb14de06a40e0802f07a601bc272804305ee0d7a00dc03f177607ac00d8041023a00840d481c107a600bc040804d0dca0b7467783870b2612fc630403f803600fc020c1eb03521ff201fc1eb0042047400d8ca7035201dc0e083d3005e020402680590dca00fc7508cc2807f329c00c81f9115a07ac39f81a900ee1b445a088a300b620c2010c01b03d602ea00dc06b03d600640ab873e803307ac0108ca70032006c15181a900ee30ac0178095010202c401f8043070e146c22f81e503aa0be408e8e99039201042c98e170ba1010e0d48879196204740268d3d101500fe05880770452077c2c185dc804330ac65380a3005e020400c801b054602c400c801b054631840d4807705ee0084723810303c6035c10984b5007d008600c801b00421244021406585ee1242021ca610d9229a200cc04303d6006404e801b035200cc6158079012a02c459b851b0a3e123c07380888087006405481eb013a006c0d48043050209d4128851b03ba)))) (q (q (ReplayFast.packedGroup 6 0x9ba06cc00101b1038e000821681bf000474740dd80021c4a06bc0011d05034e0008e88819f00046ad40c780021fb205ec001107502ee00088cc8167000445f40af80021dd2055c00110cd02a60008918814b0004468409f8002208a04ec00111e9025e0008908812300043fd408b800223a2044c0010e410216000870e80ff00043a2407b80021d5a039c0010e3901be000875080db0004472406780021f1a032c2090451017e181804480b32e6c022404785422cd44ce4043873e0112020c265001900de1b0800c806b086c0bd80d917f63a22010c70f004233f40eb82bf00ae075c4118867043a13144018e830af206e43fd402190ce1c3c10e87750a0a011436283b100420f2471f8919094e0b3c6cf864b0442134c5b784c70d86356a010c70f008a219c0508021104603142ef80190ff50086262816d0309006e190877a802b297c52d838b13cd000600c8000800f0f0c0224001802a001c099813b080604dc2928001151a006c2128021030e13640e58077012a1fac291822b02e204ac61b4021801a001c03b80150002006c2928491027604cc2208037026e0084212813302761e740df82770069006e00380150002006c2018393168204ec0998665006b1ea417c4015800e003422c848108f6006c3b94001806a005400080070a4a010402380430921011e09d84b5001a2d0433b8c6100bd010e0038b0900820004099813b096a0034212803718c20a8a020c035002a0be201bc1f5087e179a01ac035000e061c17b852501e6010a00ac0350002001c099813b026e149411e80470a521964309801501e6061c17b805900dd00560038137027604cc11e80470a521964309800100ee00dc00a8a370c5615aa00ac525000e04dc000813b047a01dc099800d084a12440428d8b0582051400a8066806f149409b813b047a00341b780650292010201ac001000e04ec09b80770a4a003401a884b06de149c32c8613006e08f402c866700ee04ec11e884b0266019404281490b2a191418d4067870e0084519406588061ac42488547008901660038137027608f4006836f0a4a061c00d879317aa01065898044806f01dc01a800d000e04dc425836f0a4e197c2b986590c2618242e780010a4a00dc079806c806f04dc03b800d06fe00dc39287851072016431787330d9900de25a8403026e2f1c1dc826510560114421864902261142000c007026e04ec09981bb008e01dc00680370002008402085290cb2197c32b86630b9e184c2e385730c3617cc03284eb046a019c0b0815d00f6059c47387f906de34cc0e28915010a05244798073103501ee3d987790d8e05040e287c1010a1ed42ba8073854e3252033c77302ea1c52032c1bf158d011e68580850a29010601080350f2201044324001800e01dc292800d01e6061c17b801b1a161e4c00a852917aa196432f86570cc2011430986230b8e190c2ec863100861cbc3ea884b0dd2218442d8c6d023601ec0a082cd04d609840af82a7086a13bc1ff80008087003400a8077000e04dc2758d0b0a521984318806f0086011c35c83ed0ec1010e68585290cc218c436383ed0f7100de003813700ee003401b8065008603f424182f70ffe019c00a86590cc2198c30486310be601b403984b1017a1ee2032c037000e04dc03b800d00ca03f424182f709d633ac68585ed0a521964304806d00de20ac37e807391821d1c27387aa80df01dc003813709d61d4c02387b280db20f442587910dd209941194065806e001c099813b026e01dc292800d0922008404285150a52197c2b980650e5e194c43240658a5219643098bcf11ce1f14467821b048d00de003813b096a100c09b8077001a2d0400d8ba91692010c0108b890a12256c2638bd111ce21943e287f90de20dbc5eb4007800e039426b8036806b143c3ea4007800e01dc57d8034800f01dc42f80770a4a018c01a87f50a1e14a432c85cf00ca01b41108e0716da1efc0b180070c8e2442036c50f0a52198c2f987bf110e1da2032c0770a4a018c01a808d0fea01b429b8227158e09fc4718525001a0dbc464826514ea09343ef881c806b00d43fa406388b2065a02fc76b08b60aa4159898680b7099c006405584d20032024c411003a05bc0908e1901ad00d60e180e510be00d40e180e500921efc02d87688093070c3b485770a6e2072020c4ab179d00d60e180e5006a116402087090092071c20481c3133a30b426582f10586240c022810d04c623bc0928d588093070c07287090c4a00d402084590092071c0e18c2d099638dc0b18e07103a0a245448e3f0bc22bbc48140498386039438488c9077a189401a80410a061efc3dd80490baa15442a280e91d4e071a024c04b0f1605fc0d08163185a2442020c1c301ca243201ac50f0386039429486630be6197c2b986590c4600d43128709121a08d411c82211c0e01b40868c370f7e240c061804115162442020c4b3133a3a9c5df82b7008a2d8c47140358a1e070c07285290cb217843b4890d0346067448887bf185a38dc0b18a891039003602a8035001a15740fb83850a76145c454400d803201dc0064031835634f457a87e10122020420685e30091004e0fb8394801b20c403780350a2e0f5c03180311146141439f87e5045e22b40d184a7001a37c4020400d8e7e00c445188ad03461414006822f006a) (ReplayFast.packedGroup 6 0x6b4000c077000202a40458009010a02ac2838009006a000400e821d001e009c303800b01ba00fc0578d9f005a06fc49c403f844208740008607186e03740048035003239ac58b809113ae027400e836302fe256405a8938804f087400e80df034a17ac00c80cf0bd202ba007c009006a00740078507043a037c0d285eb03fa033c2f48237011201cc0708118801f01e410e8507001200d40008607001606ac6d080dd03d639ac00786f900cd003e4a28067012203dc58b893b038a08ac4aa4009994e003c004809e801f02ac0488249001e0ecc10a81fb019e00040468bc9018637cc2f085eb046a01fc1dc806d023a01ba007c1fb044e033c0008099003a003c046801d004604dc0e94023842a343c08c400f81ba1baa000c0010c0e027c00c800f000204dc0e98607003a033c011803501de02440bb80848047000409b81d318f202ac1d9801d0082181c06f82150cd216e404680f5018637cc048400f8116003c283800101720ecc30380df003a006402b86690b7202ac0528007012204fc6f9812f026a008a007c001008e000430380df003a09b40558215069e003c31c85e5004e04246168163007e2a2404840279d5202ba000c06b17f60ecc055806b010e0074033808b015e141c0ce8001133a30b409f81630a822a7a000c0af00ce0ecc055806b010e0424013810b02fa39f406f80010141009e045850700ce0ecc25e801d01e602ec04288d50bd6090c013825f018d02ee07980af02261712043c0eb0002038a035c06b01d602bc00e80a50156019c045808500960bdc05085c50bd624846ea406b815e0294033808b077203cc08580ab0002037c043806a803b02ec00e84b100cd007600e80a481a312b405240bb803a029403ec4ad008f04dc085401d808e01dc00e810b04920082023c01d021600ee2578066803b039c17b803b008e01dc00c813700fa0074055808501420244173809e803b100c00e400b8c0e002a01dc13700762cec0bc403b8176034401d40e7817602a2068c2f70151031e09f800705c5011e05d80a905ee0e1c1af8047003201dc735818702d6042414f80f914460504048404785ee0e1c1af8137045a011c00c8077030e033c584816b044e042450f8a770282056c06340bb894e042c09b80ba803b048c00e40bb899e05e2011c0c3017601140968022819b05240a387688173049c63b407d801201f2053c13f133901f603b800b801602a4005807d01ba02e428380cd02f2029a066c109015e119c4ad848b01f639ac36080908173001404540a781ba0424057803501d6119c5d5407d8356029c2008ced13f2048c03e81ab027605bc2b240a78016036400281d30356147420489f90a02048c2a0807d02c631cc0f980dd00ce00d40758a9e80fb06ac066400b8356002c28e899d081230b4280801900fa0494629833a801701dc033800b08060bdc6988109015e058405580a10122067417485c48017001417b80a70216042403380b91c9e001c2a0800a8173042c08480af0156028473e40a78212042c01a80e7065a0a1c05c80a7010a019c052810315c902e603b80ea814f034c08583fd03a62aea002c053014e01dc62a8004814f02541b98b9705f2029c212886e814f02543f58377012a02e404a84bb1b1209f45c68129172e10840538ea501a204c46c3400b806a02bc033800b010903360ac8212817b012c06e89290301026602080bd095a026408540bd87a20292043cca7019d01061e880a5010e0f2c09583cf011623540208cd4813312c409b8066810f002404f8057842a02aa004cd290272021c0558139000202a40d080bd0012022c1d685070a821be2000c0f300010026000813b1b22006413a813300ee0332000c0bd0a82000402b80091a5204e408584af0a0a02ac10d817b015d021e10d80aa80af000469480571cc100261d980b3010d00066948009096e029404c83af0a8202bc09c810b0a0a181c00080aa8013353c054813919c202ac0d0821b017a150408585050e4e002404540d1804605bc75284a281330f2c30380d103560644109408781a2017c04c83cf01a202ec090808701e904e6303806681ef0684109820f02c608842e940bd81a204ac07b40bb827204f4022407f817602f40d1807e82ff00dc5bf417980ce12ac0544177818a04620bac129008505c605280850096019a0b6c15f015d05860848161015d035604b83d5013902ce1d583af0165007609f80070abe011400e80d482d70144057400d854e00320b4c2ab0019059e156800c82cb0abc006416188da00320afc47900190576158800c82b70a44006415386ca00320a6c36b0019052623f800c828f11c400640db8712036a022c3a5008905161d38044827f0b0c022413d858a0112068c0d1008904e61878044825b0c44022412b878a0112094c3c10089049e1df804482470c24022404d881a013208ec2150e21006e127801a8233150c5fc41178032033a08ac0950df500d608b8115010a0ec401a4117810a0eec0454115812e0edc042411380ee0282087c9f70a6a2802080c1010019043604b80ab0fc6021201ac90b00890006000803482170004489402180020082049c0010125028600080a08213000448b410780021072081c00108d103f6000841481f700040d840f98002136a077c001043103ae000829881d3000436a40e58002)) (q (ReplayFast.packedGroup 6 0x5440b800f0db2054c1d98a430c2e18e460987810c2618b43088ad7002e298452e85330012131455380071ac1002600080030026207c01e800f05f1001e0a9800f156a01c4003801f01b6002200bc001000635cc703815f102a015400a8817001e1b640a983b31486185c31c8c130f0204d4309862d0c222b5c009881f0a2e380c00b827f0cda0a1459b8d9b098a093c61f801b1ac201d400e8007008900760a9800f00130b34004401b8002023455385330181005600080030026207c703800f0db2001440a814d00aa39541be855514ba00cc70180170cda0a146cd830b010632f41a48b14802700042148013091a156c72a80010006381c6b9800f00a6205c36c815307fa057c1d9881500aa0bec18c8e910c2d004e00080031ae6381c0af8053072a2054406805514d2354c530400f8002004c00780770006302c40b8053070a1b7440a8517006e203414f8a648027000403b800f18160e1436e85170006089c4c18a5102d205945278d531499003e05180008017067c6b640098d1e000c03b8019102a358440b86d9029a046c1ea89eb0c26031431683eb100d000e00d800103ee00540048003003a002c29c82db04ba00040fb8da1005e005400780491b15002e000801303ee368400a800f0016000c03b80191cd6156c2ae8773045608fc59c808113be1bb4066401d8002004c0fb8da10356005403b8019003a08ac59c8b6d010202fc08f852f0879006e000801303ee368400a800f0012000c0d580770032040400e82d905be157468b83e100d21bb40ac801b0085004e0018012803b0b844b740138026000200ac001000607dc400800103ee01dc00c82f900a231cc734400f95f20002005c001003207dc00180771cd6055a004c00103ee00040018395000206ac7088517053d000e00081ab001e14c41be8e11003201dc0d58d170002003c0d585351b4214c4005801515f2006403b80b11cd600441ae8b4f0006002401089dd003a25a44c38983066a0bac01c402180ee0064115400393b226144fa8a5f14b203fc19a82eb000628b200ac001001e14d46d0808106fa006403b81ab016214c40058e6b002214cc2808ab9020a013420f8e7715b6096c2468173099e13cc26c80f1180600540328029004227644c289f518be28b2010c0010a6a00441ae8459001200744b4811100ba07143e9401d802200344ed8a2f0296050a00ac0010a6a0d740a28241002a00340048a6314ce26d401589e8801f00040d58077003207dc57c8cad0a320184018848d1a2e0d0c5594009801225c2005c32306790026000800d004a043a000c00b026e00240008005003a003c17b8067015602740578085012e06740a98a4a801f00040058277001e03a400480dd003a03ac01a80a500ce02a405780850292012c4938baa801f002406e801d02e224a2005c10b02da0024011860700020014013802101aa1a3c005800f003200b411382f914f22a0425f8b350caa2d64247402380020014013802101aa002c05985410012003c085850501a6006400e809301d615b404e861f05fe015c19b402180420004303800b1a8600ea010c02101be009c016800b0216141400480d10219008600080270016006404d802d013e03f400081290042002c0858505014a02442568022804f009c00083c71c7d00ee04a8058804f000401386070016350c08a4027807e002c000803b004d00fe01680df0016039400480210216141400e80e301ba00d4555400b8002001401f800b01aa1a3c1e6800f001200640208607005a089c53c8ab5053e2cd44ce8566808300040028019008200fc004810b01d6019c257809d008e015e0a98096808f00040028093007e002c06a8541008200d4007810b0a0a18cc04e861d1c11002e000800b007f00fc1788047098a181c00083cd000a128402b403f8012011c303803e80af003c0168765092629ea023c001012a0c1400c800500c60a6c178800f001203742498a4480831bcc000403f8032089a01dc3cf011e0e043388bc8801f003c00ecafb0001003e00780a5003a00fc0008629001200040858505003a181c06f807d0076043201fc01d001e009e0108607001203bc07280350002009c01dc3d3019d009e00480df0216141406b8aaa80430024055401d801e007403380090216141404280bd0149007600e800f01a6002407580350216000405580a5010a019c025803b004204241fe8c250b2e106c31e82b70a8218ec118812900be009a01dc0a500b6042a00ec00f01a60024075810b003a0294042806700b60024055810b0042042415c80ae804f16bc07680448043012c4ce8c2d056e058c307827a803b003c00480eb0156029404280a900ce06840658234801f003c00e802100ce002408580ab0152051c2f74021801e00240758001006a042c002802100ce009c084815b147e01ea013c10b095e14140008005133a0bc415b813f01aa0e3417f809c804318dc013800901d600d40858505068e019a00ec021003a009e00080050a82029c083401d80420074007810b005a00ec013402d8012045a013c00901d6042c28280350ada18dc110828b097a00041e6810b00322db42ac8c871786339c08484df09d10086054800f003a019c06c800901d600d408580ab15162fac325401d82da042a007c0090042042a005c00507c204fc02f81748013) (q (ReplayFast.packedGroup 3 0x114a002c001000e003c01e82f913660b2400289830f1205cc2c540118006001c0648b090021002e0008003000e260c0b281cc801305440088003000e0024064876e8013001c21481510022000c005829f001236c2005c0030852054400880070016295c6d8842d175a29540098b890919004e7368000801700042148e6d09990026003842905e6013a001c0770006089a003c077003200040018d73000e00242428b0902ad0026000800f00061b6402988151ae60534004814f000200446c7815506fa203414f8a2e8013001c09b8001000e01440018d730f02002c4be40078002014c00080031ae6381c0af881500aa) (ReplayFast.packedGroup 2 0x103ee006400280090006001c0058a4d000200f40038983001e2d7c17c8327149e0b7c0b4816714a2399c52a400b800a000c003898302ca00340ae8a51149e295401281af037a02b405b400580020024003800300162934584803d0a2e003c17c8011000a121436b840104e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19655 : (runProg 6 (evenMask 217) (s19655,get4 s19655 0) p19655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 33] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  intro h28 h63 h64 h72 h76 h82 h84 h90 h94 h100 h103 h104 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u104 (R u72 (R u71 Z364 71) 72) 104)
  have u68 := (R u104 (R u72 (R u71 Z367 71) 72) 104)
  have u80 := (R u104 (R u72 (R u71 Z369 71) 72) 104)
  have u88 := (R u104 (R u72 (R u71 Z370 71) 72) 104)
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s19655 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5511,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1470,(R Z7470 u80 80),Z1470,Z1470⟩,(R u121 Z2535 121),Z3654⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z5667 u100 100),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z1760 u100 100),Z7794,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2686,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z713 7),Z5841,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u121 Z2112 121),(R (R (R u121 Z2964 121) u122 122) u125 125),Z5019⟩,⟨⟨(R Z1102 u18 18),(R (R Z6837 u68 68) u88 88),(R Z1102 u18 18),(R Z1102 u18 18)⟩,(R u76 Z2281 76),Z3355,(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5585 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1553,Z7603,Z1553,Z1553⟩,(R u82 Z2596 82),Z3733⟩,⟨⟨(R Z515 u12 12),(R Z5696 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,(R (R Z1817 u67 67) u103 103),(R (R u117 Z2769 117) u125 125),(R (R Z4619 u63 63) u127 127)⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z6043 u70 70) u80 80),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,Z2171,(R u121 Z3060 121),(R Z5113 u84 84)⟩,⟨⟨Z1197,(R Z6923 u70 70),Z1197,Z1197⟩,(R Z2344 u125 125),Z3428,(R (R (R Z5257 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5609,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),(R Z7710 u88 88),(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,Z2646,Z3786⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R Z5737 u63 63) u127 127),(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,(R u117 Z1903 117),(R u126 Z2815 126),Z4932⟩,⟨⟨Z926,(R (R Z6307 u80 80) u88 88),Z926,Z926⟩,Z2222,(R u62 (R u57 Z3130 57) 62),(R Z5138 u84 84)⟩,⟨⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z7023 u70 70),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R u126 Z2380 126),Z3505,(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5646 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1714,(R Z7746 u28 28),Z1714,Z1714⟩,Z2670,Z3863⟩,⟨⟨Z653,Z5777,Z653,Z653⟩,(R u104 Z1962 104),(R Z2926 u88 88),Z4984⟩,⟨⟨(R (R Z996 u18 18) u28 28),Z6615,(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,Z2244,(R u126 Z3304 126),(R (R (R Z5177 u63 63) u84 84) u127 127)⟩,⟨⟨Z1389,Z7263,Z1389,Z1389⟩,(R (R (R Z2452 u79 79) u103 103) u127 127),Z3591,(R Z5451 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5526 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1487,(R Z7568 u28 28),Z1487,Z1487⟩,(R u121 (R u117 Z2544 117) 121),Z3672⟩,⟨⟨(R u90 Z476 90),(R Z5678 u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,(R Z1764 u100 100),Z2703,Z4227⟩,⟨⟨(R u7 Z722 7),(R (R Z5852 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u121 Z2121 121),Z3018,(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R u7 Z1135 7),(R (R Z6842 u28 28) u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2295,Z3373,Z5240⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5591 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R Z7633 u28 28) u88 88),(R (R (R Z1603 u79 79) u87 87) u127 127),(R (R (R Z1603 u79 79) u87 87) u127 127)⟩,Z2613,Z3754⟩,⟨⟨(R u76 Z529 76),(R (R (R Z5701 u63 63) u100 100) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,Z1826,(R u62 Z2786 62),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),(R (R Z6059 u70 70) u88 88),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2186 u122 122),(R (R Z3093 u28 28) u64 64),(R Z5121 u84 84)⟩,⟨⟨(R u121 (R u90 Z1265 90) 121),(R Z6965 u70 70),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2348,Z3451,Z5266⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5615,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z1672 1),(R Z7728 u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2656,Z3824⟩,⟨⟨Z621,(R (R Z5742 u63 63) u127 127),Z621,Z621⟩,Z1924,(R (R Z2849 u53 53) u63 63),Z4952⟩,⟨⟨Z958,(R Z6411 u28 28),Z958,Z958⟩,Z2226,(R u62 Z3183 62),(R Z5148 u84 84)⟩,⟨⟨(R Z1364 u28 28),(R Z7035 u70 70),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u126 Z2388 126),Z3515,Z5418⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5653 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1726,(R Z7752 u28 28),Z1726,Z1726⟩,Z2674,Z3873⟩,⟨⟨Z663,(R (R Z5788 u63 63) u127 127),Z663,Z663⟩,(R u7 Z1993 7),(R u57 Z2942 57),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R Z1049 u53 53),(R (R Z6754 u28 28) u68 68),(R Z1049 u53 53),(R Z1049 u53 53)⟩,Z2250,Z3317,(R (R (R Z5182 u63 63) u84 84) u127 127)⟩,⟨⟨(R u90 Z1421 90),(R Z7355 u28 28),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R (R Z2475 u40 40) u64 64),Z3614,(R (R Z5463 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5532,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7589 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u121 (R u117 Z2551 117) 121),Z3707⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z5685 u100 100),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,Z1773,(R (R Z2717 u84 84) u100 100),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R (R Z5861 u63 63) u127 127),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,(R u121 Z2128 121),(R u57 Z3032 57),(R Z5063 u84 84)⟩,⟨⟨(R u7 Z1146 7),(R (R Z6847 u28 28) u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2320,Z3385,(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1614,(R (R Z7691 u28 28) u88 88),Z1614,Z1614⟩,Z2632,Z3762⟩,⟨⟨(R u76 Z576 76),Z5710,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1834,(R u62 Z2792 62),(R Z4904 u84 84)⟩,⟨⟨(R u82 Z897 82),(R Z6077 u70 70),(R u82 Z897 82),(R u82 Z897 82)⟩,Z2194,Z3105,(R (R Z5127 u84 84) u100 100)⟩,⟨⟨(R u121 Z1274 121),(R (R (R Z6982 u28 28) u70 70) u88 88),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u62 Z2358 62),Z3458,Z5275⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5625,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u65 Z1695 65),(R Z7737 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2662,Z3830⟩,⟨⟨Z635,(R (R Z5752 u63 63) u127 127),Z635,Z635⟩,Z1943,(R (R Z2899 u40 40) u64 64),(R Z4967 u100 100)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z6495 u28 28) u88 88),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,Z2233,(R (R u62 Z3194 62) u64 64),(R Z5155 u84 84)⟩,⟨⟨Z1374,Z7168,Z1374,Z1374⟩,(R u126 Z2394 126),Z3530,Z5433⟩⟩,⟨⟨⟨(R u65 Z427 65),(R Z5658 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1743,(R Z7766 u28 28),Z1743,Z1743⟩,Z2678,Z3877⟩,⟨⟨Z685,(R (R Z5810 u63 63) u127 127),Z685,Z685⟩,(R u104 Z2070 104),(R u57 Z2947 57),(R Z4996 u100 100)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R (R Z6783 u28 28) u68 68) u80 80),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2259,Z3333,(R Z5190 u84 84)⟩,⟨⟨(R u76 Z1430 76),(R Z7421 u80 80),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u104 Z2485 104),Z3618,(R (R Z5487 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5565 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u62 Z1510 62),(R Z7594 u28 28),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2584 u18 18),Z3713⟩,⟨⟨Z484,(R Z5691 u100 100),Z484,Z484⟩,Z1805,(R u117 Z2761 117),(R (R (R Z4509 u63 63) u100 100) u127 127)⟩,⟨⟨(R u1 Z825 1),(R (R Z5872 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,Z2157,(R u121 Z3047 121),(R Z5093 u84 84)⟩,⟨⟨Z1187,(R Z6879 u68 68),Z1187,Z1187⟩,Z2334,Z3413,(R Z5252 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5605,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z7701 u88 88),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2642,Z3780⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),Z5715,(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,Z1893,(R u126 (R u117 Z2807 117) 126),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨(R u82 Z909 82),(R Z6127 u88 88),(R u82 Z909 82),(R u82 Z909 82)⟩,Z2213,(R Z3119 u122 122),(R (R Z5133 u84 84) u100 100)⟩,⟨⟨(R u121 Z1280 121),(R Z7003 u70 70),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u62 Z2365 62),Z3498,(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5636,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u65 Z1703 65),(R Z7741 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2666,Z3859⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5767 u63 63) u127 127),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,(R u104 Z1951 104),(R u104 Z2910 104),(R Z4979 u100 100)⟩,⟨⟨Z980,(R Z6519 u88 88),Z980,Z980⟩,Z2239,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R (R Z5164 u63 63) u84 84) u127 127)⟩,⟨⟨Z1385,(R Z7249 u28 28),Z1385,Z1385⟩,Z2423,Z3572,(R Z5444 u100 100)⟩⟩,⟨⟨⟨Z440,(R Z5663 u100 100),Z440,Z440⟩,⟨Z1756,Z7779,Z1756,Z1756⟩,Z2682,Z4055⟩,⟨⟨(R (R Z703 u70 70) u94 94),(R (R Z5827 u63 63) u127 127),(R (R Z703 u70 70) u94 94),(R (R Z703 u70 70) u94 94)⟩,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u121 Z2957 121),Z5002⟩,⟨⟨(R Z1097 u18 18),(R (R Z6808 u28 28) u68 68),(R Z1097 u18 18),(R Z1097 u18 18)⟩,Z2274,Z3341,(R (R Z5221 u63 63) u127 127)⟩,⟨⟨(R u76 Z1439 76),(R (R Z7450 u28 28) u80 80),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2503 u80 80),Z3645,(R (R Z5507 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5518,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1472,(R Z7472 u80 80),Z1472,Z1472⟩,(R u121 (R u117 Z2538 117) 121),Z3661⟩,⟨⟨(R u76 Z470 76),(R Z5670 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,(R Z1761 u100 100),Z2693,Z4211⟩,⟨⟨(R u7 Z714 7),(R (R Z5842 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u121 Z2115 121),(R u62 (R u57 Z2966 57) 62),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u82 Z1109 82),(R (R Z6839 u28 28) u68 68),(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R u76 Z2284 76),Z3357,(R Z5235 u100 100)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5586 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1554,Z7614,Z1554,Z1554⟩,(R u82 Z2599 82),Z3735⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5697 u63 63) u100 100) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,Z1820,(R (R u117 Z2770 117) u125 125),(R (R Z4647 u63 63) u127 127)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z6051 u70 70),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,Z2177,(R Z3069 u127 127),(R (R (R Z5114 u63 63) u84 84) u127 127)⟩,⟨⟨Z1200,(R Z6926 u70 70),Z1200,Z1200⟩,(R Z2345 u125 125),Z3441,Z5258⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5610,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1659,(R Z7714 u88 88),Z1659,Z1659⟩,Z2647,Z3789⟩,⟨⟨Z599,Z5738,Z599,Z599⟩,(R u117 Z1905 117),(R u126 Z2816 126),Z4934⟩,⟨⟨Z938,(R Z6319 u80 80),Z938,Z938⟩,Z2223,(R u62 (R u57 Z3131 57) 62),(R Z5142 u84 84)⟩,⟨⟨Z1341,(R Z7024 u70 70),Z1341,Z1341⟩,(R u126 Z2382 126),Z3509,Z5310⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5650,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1720,(R Z7748 u28 28),Z1720,Z1720⟩,Z2671,Z3864⟩,⟨⟨Z654,(R (R Z5778 u63 63) u127 127),Z654,Z654⟩,(R Z1975 u70 70),(R u57 Z2938 57),Z4986⟩,⟨⟨Z1023,Z6619,Z1023,Z1023⟩,Z2245,(R u126 Z3305 126),(R Z5178 u84 84)⟩,⟨⟨Z1390,Z7288,Z1390,Z1390⟩,(R (R (R Z2453 u79 79) u103 103) u127 127),Z3593,(R Z5452 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5529 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1490,(R (R Z7578 u28 28) u88 88),Z1490,Z1490⟩,(R u121 Z2547 121),Z3675⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5679 u63 63) u100 100) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,Z1765,(R Z2714 u84 84),Z4243⟩,⟨⟨(R u7 Z723 7),Z5855,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u121 Z2123 121),(R u57 Z3020 57),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R u7 Z1137 7),(R (R Z6844 u28 28) u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2310,Z3375,Z5242⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5592 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R Z7688 u28 28) u88 88),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,Z2619,Z3756⟩,⟨⟨Z535,(R Z5705 u100 100),Z535,Z535⟩,Z1827,(R u62 Z2787 62),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u65 Z854 65),(R Z6067 u70 70),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2187 u122 122),(R (R Z3094 u28 28) u64 64),(R Z5122 u84 84)⟩,⟨⟨(R u121 (R u90 Z1268 90) 121),(R Z6968 u70 70),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R u62 Z2351 62),Z3452,(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z5616 u63 63) u127 127),Z267,Z267⟩,⟨(R u65 Z1689 65),(R Z7730 u88 88),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2658,Z3827⟩,⟨⟨Z625,(R (R Z5746 u63 63) u127 127),Z625,Z625⟩,Z1931,(R u117 Z2852 117),Z4953⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z6419,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,Z2228,(R u62 Z3191 62),(R Z5151 u84 84)⟩,⟨⟨(R Z1365 u28 28),(R Z7097 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u126 Z2390 126),Z3517,(R Z5419 u100 100)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R Z5655 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1727,(R Z7753 u28 28),Z1727,Z1727⟩,Z2675,Z3874⟩,⟨⟨Z667,(R (R Z5795 u63 63) u127 127),Z667,Z667⟩,(R u7 Z1995 7),(R u57 Z2943 57),(R Z4992 u100 100)⟩,⟨⟨(R u117 Z1056 117),(R (R Z6769 u28 28) u68 68),(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2253,Z3318,(R Z5184 u84 84)⟩,⟨⟨(R u90 (R u76 Z1423 76) 90),(R Z7359 u28 28),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,(R Z2477 u64 64),Z3615,(R (R Z5472 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5541 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7590 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2560,Z3708⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5686 u63 63) u100 100) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,Z1787,(R (R Z2718 u84 84) u100 100),(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R (R Z5862 u63 63) u127 127),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,Z2131,(R u57 Z3033 57),(R Z5071 u84 84)⟩,⟨⟨(R u7 Z1149 7),(R Z6849 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2325,Z3386,(R Z5247 u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5598,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1620,(R (R Z7693 u28 28) u88 88),Z1620,Z1620⟩,Z2635,Z3763⟩,⟨⟨(R u76 Z582 76),Z5711,(R u76 Z582 76),(R u76 Z582 76)⟩,Z1838,(R u126 (R u117 Z2800 117) 126),(R Z4906 u84 84)⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z6079 u70 70),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,Z2198,Z3114,(R (R Z5128 u84 84) u100 100)⟩,⟨⟨(R u121 Z1276 121),(R (R Z6992 u28 28) u70 70),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 Z2360 62),Z3469,(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z5631 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u65 Z1698 65),(R Z7738 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2663,Z3833⟩,⟨⟨Z644,Z5754,Z644,Z644⟩,(R Z1945 u40 40),(R Z2900 u64 64),Z4969⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z6497 u88 88),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,Z2234,(R u126 Z3201 126),(R (R (R Z5156 u63 63) u84 84) u127 127)⟩,⟨⟨Z1379,(R Z7217 u28 28),Z1379,Z1379⟩,Z2401,Z3531,Z5438⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z5660 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1744,(R Z7768 u28 28),Z1744,Z1744⟩,Z2679,Z3878⟩,⟨⟨(R (R (R Z699 u70 70) u80 80) u94 94),(R (R Z5815 u63 63) u127 127),(R (R (R Z699 u70 70) u80 80) u94 94),(R (R (R Z699 u70 70) u80 80) u94 94)⟩,(R u104 (R u72 Z2071 72) 104),(R u57 Z2948 57),(R Z4999 u100 100)⟩,⟨⟨Z1076,(R (R Z6785 u68 68) u80 80),Z1076,Z1076⟩,Z2269,Z3335,(R (R (R Z5191 u63 63) u84 84) u127 127)⟩,⟨⟨(R u90 (R u76 Z1432 76) 90),(R (R Z7442 u80 80) u88 88),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,(R u104 Z2488 104),Z3619,(R (R Z5493 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5571 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u62 Z1515 62),(R Z7595 u28 28),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2585 u18 18),Z3716⟩,⟨⟨(R u90 Z485 90),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,(R (R (R Z1813 u67 67) u100 100) u103 103),(R u117 Z2764 117),(R (R (R Z4511 u63 63) u100 100) u127 127)⟩,⟨⟨(R u1 Z827 1),(R Z6023 u68 68),(R u1 Z827 1),(R u1 Z827 1)⟩,Z2159,(R u121 Z3048 121),(R Z5095 u84 84)⟩,⟨⟨Z1191,(R Z6911 u70 70),Z1191,Z1191⟩,Z2336,Z3422,(R Z5253 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5606,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1639,(R Z7703 u88 88),Z1639,Z1639⟩,Z2643,Z3782⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5716 u63 63) u127 127),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,(R Z1894 u53 53),(R u126 Z2809 126),(R Z4925 u100 100)⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z6191 u88 88),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,Z2217,(R Z3120 u122 122),(R (R Z5135 u84 84) u100 100)⟩,⟨⟨(R u90 (R u82 Z1316 82) 90),(R Z7007 u70 70),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,(R u62 Z2367 62),Z3500,Z5300⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z5637 u63 63) u127 127),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u65 Z1704 65),(R Z7742 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2667,Z3860⟩,⟨⟨(R Z650 u69 69),Z5768,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u104 Z1952 104),(R u104 Z2912 104),Z4980⟩,⟨⟨Z989,(R Z6527 u88 88),Z989,Z989⟩,Z2241,(R u126 Z3301 126),(R Z5165 u84 84)⟩,⟨⟨Z1386,(R Z7250 u28 28),Z1386,Z1386⟩,Z2428,Z3575,(R Z5445 u100 100)⟩⟩,⟨⟨⟨Z447,(R Z5664 u100 100),Z447,Z447⟩,⟨Z1757,Z7780,Z1757,Z1757⟩,Z2683,Z4099⟩,⟨⟨(R (R (R Z704 u70 70) u80 80) u94 94),(R (R Z5831 u63 63) u127 127),(R (R (R Z704 u70 70) u80 80) u94 94),(R (R (R Z704 u70 70) u80 80) u94 94)⟩,(R u57 Z2086 57),(R u121 Z2961 121),Z5005⟩,⟨⟨(R Z1098 u18 18),(R Z6816 u68 68),(R Z1098 u18 18),(R Z1098 u18 18)⟩,(R u76 Z2275 76),Z3351,Z5224⟩,⟨⟨Z1447,(R Z7459 u80 80),Z1447,Z1447⟩,Z2507,Z3647,(R (R Z5508 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5519,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1484,(R Z7484 u80 80),Z1484,Z1484⟩,(R u121 Z2541 121),Z3665⟩,⟨⟨(R u90 Z472 90),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,(R Z1762 u100 100),Z2694,Z4215⟩,⟨⟨(R u7 Z716 7),(R (R Z5846 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u121 Z2117 121),(R u62 (R u57 Z2970 57) 62),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨(R (R (R Z1126 u70 70) u88 88) u94 94),(R (R Z6840 u28 28) u68 68),(R (R (R Z1126 u70 70) u88 88) u94 94),(R (R (R Z1126 u70 70) u88 88) u94 94)⟩,(R u76 Z2287 76),Z3359,Z5236⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5588 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1580,Z7616,Z1580,Z1580⟩,(R u82 Z2602 82),Z3737⟩,⟨⟨Z519,(R Z5699 u100 100),Z519,Z519⟩,Z1821,(R (R u117 Z2771 117) u125 125),Z4651⟩,⟨⟨(R u65 Z849 65),(R Z6055 u70 70),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2183 u122 122),Z3071,(R Z5116 u84 84)⟩,⟨⟨(R Z1205 u8 8),(R (R Z6940 u70 70) u80 80),(R Z1205 u8 8),(R Z1205 u8 8)⟩,(R Z2346 u125 125),Z3443,Z5262⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5612,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u1 Z1663 1),(R Z7716 u88 88),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2651,Z3820⟩,⟨⟨Z609,Z5740,Z609,Z609⟩,(R u117 Z1914 117),(R u126 Z2818 126),Z4935⟩,⟨⟨Z940,(R Z6407 u88 88),Z940,Z940⟩,Z2224,(R u62 Z3181 62),(R Z5146 u84 84)⟩,⟨⟨Z1358,(R Z7026 u70 70),Z1358,Z1358⟩,(R u126 Z2384 126),Z3510,(R (R Z5311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z402 1),(R (R Z5651 u63 63) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1723,(R Z7750 u28 28),Z1723,Z1723⟩,Z2672,Z3866⟩,⟨⟨Z656,Z5786,Z656,Z656⟩,(R u7 Z1990 7),(R u57 Z2939 57),Z4988⟩,⟨⟨(R Z1046 u53 53),Z6647,(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2247,(R u126 Z3306 126),(R Z5180 u84 84)⟩,⟨⟨Z1391,(R Z7322 u28 28),Z1391,Z1391⟩,Z2454,Z3596,(R (R (R Z5453 u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5530 u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7586 u88 88),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u121 Z2548 121),Z3677⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z5681 u100 100),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,Z1768,(R (R Z2715 u84 84) u100 100),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z774,(R (R Z5856 u63 63) u127 127),Z774,Z774⟩,(R u121 Z2125 121),(R u57 Z3021 57),(R (R Z5055 u63 63) u127 127)⟩,⟨⟨(R u7 Z1139 7),(R (R Z6845 u28 28) u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2316,Z3382,Z5244⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5593 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R Z7689 u28 28) u88 88),(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,Z2620,Z3759⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R (R Z5706 u63 63) u100 100) u127 127),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,Z1828,(R u62 Z2789 62),(R (R Z4727 u63 63) u127 127)⟩,⟨⟨(R u65 Z856 65),(R Z6071 u70 70),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2188 u122 122),(R (R Z3097 u28 28) u64 64),(R Z5125 u84 84)⟩,⟨⟨(R u121 (R u90 Z1270 90) 121),(R Z6976 u70 70),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u62 Z2354 62),Z3454,Z5271⟩⟩,⟨⟨⟨(R Z268 u8 8),Z5617,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u65 Z1692 65),(R Z7733 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2659,Z3828⟩,⟨⟨Z631,Z5750,Z631,Z631⟩,Z1933,(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z4954 u100 100)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z6463,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,Z2230,(R u62 Z3192 62),(R Z5152 u84 84)⟩,⟨⟨Z1367,Z7105,Z1367,Z1367⟩,(R u126 Z2391 126),Z3519,(R (R Z5430 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z5656 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1729,(R Z7763 u28 28),Z1729,Z1729⟩,Z2676,Z3875⟩,⟨⟨Z676,Z5800,Z676,Z676⟩,(R u7 Z1996 7),(R u57 Z2945 57),(R Z4993 u100 100)⟩,⟨⟨(R u117 Z1058 117),(R (R Z6780 u68 68) u80 80),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2254,Z3323,(R Z5185 u84 84)⟩,⟨⟨(R u90 Z1424 90),(R (R Z7412 u80 80) u88 88),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R (R Z2480 u40 40) u64 64),Z3616,Z5479⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5550 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u62 Z1504 62),(R Z7591 u28 28),(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2581,Z3710⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z5687 u100 100),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,Z1788,(R u117 Z2755 117),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z811,(R (R Z5867 u63 63) u127 127),Z811,Z811⟩,Z2136,(R u57 Z3034 57),(R (R (R Z5072 u63 63) u84 84) u127 127)⟩,⟨⟨Z1183,(R Z6852 u68 68),Z1183,Z1183⟩,Z2330,Z3390,(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5601,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z7694 u28 28) u88 88),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2637,Z3776⟩,⟨⟨(R u76 Z588 76),Z5712,(R u76 Z588 76),(R u76 Z588 76)⟩,(R Z1839 u40 40),(R u126 (R u117 Z2803 117) 126),(R Z4913 u84 84)⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z6087 u70 70),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,Z2207,Z3117,(R (R Z5131 u84 84) u100 100)⟩,⟨⟨(R u121 Z1277 121),(R (R Z6994 u28 28) u70 70),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 Z2362 62),Z3471,(R (R Z5284 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5633,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u65 Z1700 65),(R Z7739 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2664,Z3854⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5759,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,Z1949,(R (R Z2904 u40 40) u64 64),Z4977⟩,⟨⟨Z976,(R Z6499 u88 88),Z976,Z976⟩,Z2236,(R u126 Z3202 126),(R Z5158 u84 84)⟩,⟨⟨Z1381,Z7225,Z1381,Z1381⟩,Z2402,Z3534,(R (R Z5442 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z5661 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1746,Z7774,Z1746,Z1746⟩,Z2680,Z3879⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5816 u63 63) u127 127),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,(R u104 (R u72 Z2072 72) 104),(R u121 Z2955 121),(R Z5000 u100 100)⟩,⟨⟨Z1079,(R (R Z6786 u68 68) u80 80),Z1079,Z1079⟩,Z2271,Z3337,(R (R (R Z5192 u63 63) u84 84) u127 127)⟩,⟨⟨(R u90 Z1433 90),(R (R Z7445 u28 28) u80 80),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u104 Z2491 104),Z3620,(R (R Z5498 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5576 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u62 Z1516 62),(R Z7596 u28 28),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2586 u18 18),Z3718⟩,⟨⟨Z493,(R Z5693 u100 100),Z493,Z493⟩,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R u117 Z2766 117) u125 125),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z6035 u70 70),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,Z2161,(R u121 Z3058 121),(R Z5100 u84 84)⟩,⟨⟨Z1193,(R Z6920 u70 70),Z1193,Z1193⟩,Z2339,Z3425,(R Z5255 u100 100)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z5607 u63 63) u127 127),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),(R Z7705 u88 88),(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,Z2644,Z3783⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R Z5731 u63 63) u127 127),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,(R Z1897 u53 53),(R u126 Z2812 126),Z4926⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z6203,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,Z2220,(R Z3121 u122 122),(R (R Z5136 u84 84) u100 100)⟩,⟨⟨(R u90 (R u82 Z1322 82) 90),(R Z7016 u70 70),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,(R u62 Z2368 62),Z3501,Z5301⟩⟩,⟨⟨⟨Z387,Z5638,Z387,Z387⟩,⟨Z1706,(R Z7744 u28 28),Z1706,Z1706⟩,Z2668,Z3861⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5772,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,(R u104 Z1953 104),(R u104 Z2916 104),Z4981⟩,⟨⟨(R (R Z992 u18 18) u28 28),Z6603,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,Z2242,(R u126 Z3302 126),(R (R (R Z5171 u63 63) u84 84) u127 127)⟩,⟨⟨Z1387,(R Z7254 u28 28),Z1387,Z1387⟩,(R (R Z2448 u103 103) u127 127),Z3579,(R Z5446 u100 100)⟩⟩,⟨⟨⟨(R (R Z461 u12 12) u26 26),(R Z5665 u100 100),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1758,Z7783,Z1758,Z1758⟩,Z2684,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u7 Z707 7),(R (R Z5836 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u57 Z2089 57),(R u121 Z2962 121),(R (R Z5011 u63 63) u127 127)⟩,⟨⟨Z1100,(R (R (R Z6829 u28 28) u68 68) u88 88),Z1100,Z1100⟩,(R u76 Z2278 76),Z3352,Z5232⟩,⟨⟨Z1450,(R Z7461 u80 80),Z1450,Z1450⟩,(R u57 Z2509 57),Z3649,(R Z5509 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5520 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1485,(R Z7486 u80 80),Z1485,Z1485⟩,(R u121 Z2542 121),Z3670⟩,⟨⟨Z473,(R Z5673 u100 100),Z473,Z473⟩,Z1763,Z2697,Z4223⟩,⟨⟨(R u7 Z719 7),(R (R Z5851 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u121 Z2119 121),(R u62 (R u57 Z2971 57) 62),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u7 Z1132 7),(R (R Z6841 u28 28) u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2289 u100 100),Z3372,Z5237⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5589 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1602 u79 79) u127 127),Z7628,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,(R Z2607 u122 122),Z3741⟩,⟨⟨(R u76 Z523 76),(R Z5700 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,Z1822,(R u62 Z2783 62),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R u65 Z851 65),(R (R Z6057 u70 70) u88 88),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2185 u122 122),(R Z3092 u64 64),(R Z5117 u84 84)⟩,⟨⟨(R u57 Z1248 57),(R (R Z6961 u28 28) u70 70),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2347 u125 125),Z3445,Z5265⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5614,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z1666 1),(R Z7721 u88 88),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2655,Z3823⟩,⟨⟨Z620,Z5741,Z620,Z620⟩,(R (R Z1919 u69 69) u103 103),Z2825,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z943,(R Z6409 u28 28),Z943,Z943⟩,Z2225,(R u62 Z3182 62),(R (R (R Z5147 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z1363 u28 28),(R Z7032 u70 70),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u126 Z2386 126),Z3512,(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R (R Z5652 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1724,(R Z7751 u28 28),Z1724,Z1724⟩,Z2673,Z3868⟩,⟨⟨Z657,(R (R Z5787 u63 63) u127 127),Z657,Z657⟩,(R u7 Z1992 7),(R u57 Z2940 57),Z4989⟩,⟨⟨(R Z1047 u53 53),(R (R Z6725 u68 68) u70 70),(R Z1047 u53 53),(R Z1047 u53 53)⟩,Z2248,(R Z3315 u127 127),(R Z5181 u84 84)⟩,⟨⟨Z1392,(R Z7354 u28 28),Z1392,Z1392⟩,Z2461,Z3613,Z5454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7588 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u121 (R u117 Z2550 117) 121),Z3679⟩,⟨⟨(R u76 Z479 76),(R Z5684 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,Z1771,(R (R Z2716 u84 84) u100 100),(R Z4321 u100 100)⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z5860,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,(R u121 Z2126 121),(R u57 Z3022 57),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R u7 Z1141 7),(R (R Z6846 u28 28) u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2318,Z3384,Z5245⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z5596 u100 100),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1606,(R (R Z7690 u28 28) u88 88),Z1606,Z1606⟩,Z2623,Z3760⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5707 u63 63) u100 100) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,Z1833,(R u62 Z2790 62),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z6075 u70 70),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,Z2189,Z3103,(R (R (R Z5126 u63 63) u84 84) u127 127)⟩,⟨⟨(R u121 (R u90 Z1271 90) 121),(R Z6979 u70 70),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u62 Z2356 62),Z3456,Z5274⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z5624 u63 63) u127 127),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u65 Z1694 65),(R Z7734 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2661,Z3829⟩,⟨⟨Z632,(R (R Z5751 u63 63) u127 127),Z632,Z632⟩,Z1934,Z2878,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z6493 u28 28) u88 88),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2232,(R u62 Z3193 62),(R Z5154 u84 84)⟩,⟨⟨Z1369,Z7143,Z1369,Z1369⟩,(R u126 Z2393 126),Z3528,(R Z5431 u100 100)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5657 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1732,(R Z7764 u28 28),Z1732,Z1732⟩,Z2677,Z3876⟩,⟨⟨Z677,(R (R Z5806 u63 63) u127 127),Z677,Z677⟩,(R u7 Z1997 7),(R u57 Z2946 57),(R Z4994 u100 100)⟩,⟨⟨(R u117 Z1067 117),(R (R (R Z6782 u68 68) u80 80) u88 88),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2256,Z3326,(R (R (R Z5186 u63 63) u84 84) u127 127)⟩,⟨⟨Z1427,(R (R Z7413 u28 28) u80 80),Z1427,Z1427⟩,(R u104 Z2482 104),Z3617,(R (R Z5480 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5558 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u62 Z1509 62),(R Z7593 u28 28),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2582 u18 18),Z3712⟩,⟨⟨(R u90 Z483 90),(R Z5688 u100 100),(R u90 Z483 90),(R u90 Z483 90)⟩,Z1791,(R u117 Z2758 117),(R Z4471 u100 100)⟩,⟨⟨(R u1 Z823 1),(R (R Z5868 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2151,(R u121 Z3046 121),(R Z5089 u84 84)⟩,⟨⟨Z1184,(R Z6854 u68 68),Z1184,Z1184⟩,Z2332,Z3412,(R Z5251 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5603,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z7695 u28 28) u88 88),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2640,Z3778⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),Z5714,(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,Z1871,(R u126 (R u117 Z2806 117) 126),(R Z4914 u84 84)⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z6099 u70 70),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,Z2210,(R Z3118 u122 122),(R (R Z5132 u84 84) u100 100)⟩,⟨⟨(R u121 Z1279 121),(R (R Z6997 u28 28) u70 70),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u62 Z2364 62),Z3472,(R (R Z5291 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z310 7),Z5635,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u65 Z1701 65),(R Z7740 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2665,Z3858⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5760 u63 63) u127 127),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,(R Z1950 u40 40),Z2909,(R (R Z4978 u63 63) u127 127)⟩,⟨⟨Z977,(R Z6517 u88 88),Z977,Z977⟩,Z2238,(R u126 Z3207 126),(R Z5163 u84 84)⟩,⟨⟨Z1384,(R (R Z7238 u28 28) u88 88),Z1384,Z1384⟩,Z2408,Z3547,(R Z5443 u100 100)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R (R (R Z5662 u63 63) u100 100) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1755,Z7778,Z1755,Z1755⟩,Z2681,Z3881⟩,⟨⟨(R (R (R Z702 u70 70) u80 80) u94 94),(R (R Z5822 u63 63) u127 127),(R (R (R Z702 u70 70) u80 80) u94 94),(R (R (R Z702 u70 70) u80 80) u94 94)⟩,(R u104 (R u72 Z2076 72) 104),(R u121 Z2956 121),(R (R (R Z5001 u63 63) u100 100) u127 127)⟩,⟨⟨Z1090,(R (R Z6791 u68 68) u80 80),Z1090,Z1090⟩,(R u76 Z2272 76),Z3339,(R Z5210 u100 100)⟩,⟨⟨(R u90 (R u76 Z1436 76) 90),(R (R Z7446 u28 28) u80 80),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,(R u104 Z2497 104),Z3642,(R (R Z5502 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5580 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u62 Z1520 62),Z7601,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u82 Z2590 82),Z3719⟩,⟨⟨(R Z514 u12 12),(R Z5695 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R u117 Z2767 117) u125 125),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z6039 u70 70),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,Z2162,(R u121 Z3059 121),(R (R (R Z5101 u63 63) u84 84) u127 127)⟩,⟨⟨Z1195,(R (R Z6922 u28 28) u70 70),Z1195,Z1195⟩,(R Z2342 u125 125),Z3427,(R Z5256 u100 100)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z5608,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z7708 u88 88),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,Z2645,Z3784⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),Z5736,(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,Z1902,(R u126 Z2813 126),Z4927⟩,⟨⟨Z917,Z6263,Z917,Z917⟩,Z2221,(R Z3123 u122 122),(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127)⟩,⟨⟨(R u90 (R u82 Z1328 82) 90),(R Z7019 u70 70),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,(R u126 Z2377 126),Z3503,(R (R Z5302 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z5642 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1712,(R Z7745 u28 28),Z1712,Z1712⟩,Z2669,Z3862⟩,⟨⟨Z652,(R (R Z5773 u63 63) u127 127),Z652,Z652⟩,(R u104 Z1961 104),(R u104 Z2921 104),Z4983⟩,⟨⟨(R (R Z994 u18 18) u28 28),Z6607,(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,Z2243,(R u126 Z3303 126),(R Z5173 u84 84)⟩,⟨⟨Z1388,(R Z7255 u28 28),Z1388,Z1388⟩,(R (R (R Z2451 u79 79) u103 103) u127 127),Z3589,(R Z5448 u100 100)⟩⟩,⟨⟨⟨(R Z462 u12 12),(R Z5666 u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1759 u100 100),Z7792,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2685,(R Z4151 u84 84)⟩,⟨⟨(R u7 Z710 7),(R (R Z5837 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u57 Z2095 57),(R u121 Z2963 121),Z5014⟩,⟨⟨(R Z1101 u18 18),(R (R Z6832 u68 68) u88 88),(R Z1101 u18 18),(R Z1101 u18 18)⟩,Z2280,Z3353,Z5233⟩,⟨⟨Z1469,(R Z7466 u80 80),Z1469,Z1469⟩,(R u57 Z2522 57),Z3651,Z5510⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19655 ok19655)
