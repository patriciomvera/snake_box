import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s22921 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348502523990) (lf 90117) (lf 90117)) (node (lf 35736342749209) (lf 1008926175513018422) (lf 35736342749209) (lf 35736342749209)) (node (lf 56629748359235) (lf 6493974564656153624584) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175194321) (lf 936853182003937342) (lf 16175194321) (lf 16175194321))) (node (node (lf 684626317392527492) (lf 918817891968155672) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10847144907794593103878) (lf 131956697071716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989319) (lf 7305604284502109274124) (lf 6375989319) (lf 6375989319)) (lf 3293463)) (node (node (lf 1812127763) (lf 125354795368476) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 9150611993433217990732) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882073) (lf 738672808166719510) (lf 66526426882073) (lf 66526426882073)) (lf 3318163)) (node (node (lf 48930482233365) (lf 1144037462197927980) (lf 48930482233365) (lf 48930482233365)) (node (lf 9150449853405433594008) (lf 139653682085990) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1892455) (lf 936849888569327652) (lf 1892455) (lf 1892455)) (lf 94567060389932))) (node (node (node (lf 1204363) (lf 136355146457208) (lf 1204363) (lf 1204363)) (node (lf 106113677910169) (lf 131954281152576) (lf 106113677910169) (lf 106113677910169)) (node (lf 48933166964745) (lf 6494019600652427411464) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114783975) (lf 1071971067906162768) (lf 17114783975) (lf 17114783975))) (node (node (lf 112710479126669) (lf 8265096191712208519192) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450149) (lf 1008926176184107072) (lf 1450149) (lf 1450149)) (node (lf 53331750395977) (lf 792710506137124876) (lf 53331750395977) (lf 53331750395977)) (lf 3260711)) (node (node (lf 46732801155093) (lf 139648446414876) (lf 46732801155093) (lf 46732801155093)) (node (lf 819754100241744018) (lf 1144037464882282580) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122060489179290) (lf 8191210135125922136086) (lf 122060489179290) (lf 122060489179290)) (lf 3408241)) (node (node (lf 828750302635278472) (lf 981890283963154484) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1144019871287656606) (lf 10067050518) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2040049) (lf 891803991590617126) (lf 2040049) (lf 2040049)) (lf 864791193073483830))) (node (node (node (lf 4630683653) (lf 8855211858086892765208) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671624773776) (lf 15705145420) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 129206509461699) (lf 7305766411889671651336) (lf 129206509461699) (lf 129206509461699)) (lf 140204243271870)) (node (node (lf 1695889) (lf 8412724187497681911832) (lf 1695889) (lf 1695889)) (node (lf 26941055131685) (lf 128657088217160) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 828750302298767380) (lf 14295916739) (lf 14295916739)) (lf 3359031)) (node (node (lf 117108525670533) (lf 112161729380396) (lf 117108525670533) (lf 117108525670533)) (node (lf 170427993604118) (lf 17047437398) (lf 170427993604118) (lf 170427993604118)) (node (lf 1144036915530023070) (lf 101165405241370) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3416479)) (node (node (lf 18143888187405) (lf 8855392017465150701620) (lf 18143888187405) (lf 18143888187405)) (node (lf 869299194036617376) (lf 13959364688) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1876141) (lf 7305793455477668479024) (lf 1876141) (lf 1876141)) (lf 16644104312))) (node (node (node (lf 319495) (lf 112160387203096) (lf 319495) (lf 319495)) (node (lf 10773348923200854310916) (lf 16107044950) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758980293) (lf 8781587002582412951560) (lf 13758980293) (lf 13758980293)) (lf 3260681)) (node (node (lf 5435957257) (lf 8264916049926136627228) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 17047568456) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 891794095985967124) (lf 52232775721031) (lf 52232775721031)) (lf 3408201)) (node (node (lf 84023517438318590189256710) (lf 954857684774584364) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526455) (lf 139653413552230) (lf 12953526455) (lf 12953526455)) (node (lf 15369789635) (lf 855771896036704288) (lf 15369789635) (lf 15369789635)) (lf 83571944112152)) (node (node (lf 2080595991) (lf 1144040761269731380) (lf 2080595991) (lf 2080595991)) (node (lf 55530505150531) (lf 7305577260705321746440) (lf 55530505150531) (lf 55530505150531)) (node (lf 140203773452495) (lf 108863999901766) (lf 140203773452495) (lf 140203773452495)) (lf 128656551280651)))) (node (node (node (node (lf 286739) (lf 15705260171) (lf 286739) (lf 286739)) (node (lf 53330676293661) (lf 1144039661892304950) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 7305631303900850290696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16174948529) (lf 8191246189211708604484) (lf 16174948529) (lf 16174948529))) (node (node (lf 614411) (lf 1026904284635660312) (lf 614411) (lf 614411)) (node (lf 15503515811) (lf 17047535718) (lf 15503515811) (lf 15503515811)) (node (lf 14027448519) (lf 7231844329804901122060) (lf 14027448519) (lf 14027448519)) (lf 3162395)) (node (node (lf 12013707411) (lf 17046929436) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 1144046260438564940) (lf 16174686383) (lf 16174686383)) (node (lf 66526426865737) (lf 6494019608349008805910) (lf 66526426865737) (lf 66526426865737)) (lf 3473761)) (node (node (lf 10330573015638421454856) (lf 1144014372990271540) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 11732417495893667069982) (lf 81372987424776) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504007367) (lf 882795692824231972) (lf 15504007367) (lf 15504007367)) (lf 128654403534859))) (node (node (node (lf 1597587) (lf 7526974227183351070744) (lf 1597587) (lf 1597587)) (node (lf 106113677893785) (lf 1785928) (lf 106113677893785) (lf 106113677893785)) (node (lf 48933703852041) (lf 7305703361494888349704) (lf 48933703852041) (lf 48933703852041)) (lf 2039929)) (node (node (lf 6346382602072256233604) (lf 9150539907251877609496) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1515697) (lf 1117012567241195584) (lf 1515697) (lf 1515697)) (node (lf 53331750363153) (lf 7305766414088694906892) (lf 53331750363153) (lf 53331750363153)) (lf 3440941)) (node (node (lf 99516071190675) (lf 8486511165991677591580) (lf 99516071190675) (lf 99516071190675)) (node (lf 169328347742228) (lf 8855473099850629562452) (lf 169328347742228) (lf 169328347742228)) (node (lf 123710025195727) (lf 891795195497594902) (lf 123710025195727) (lf 123710025195727)) (lf 3506545)) (node (node (lf 1270031589404983306) (lf 1144019870548492340) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1581121) (lf 114359947362336) (lf 1581121) (lf 1581121)) (node (lf 15772246187) (lf 792726998811541546) (lf 15772246187) (lf 15772246187)) (lf 1080963975187660854))) (node (node (node (lf 11074084997) (lf 810731500642664472) (lf 11074084997) (lf 11074084997)) (node (lf 2886000675) (lf 14631469140) (lf 2886000675) (lf 2886000675)) (node (lf 8634004080183119200394) (lf 7453367386077380771848) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3187075)) (node (node (lf 1302663) (lf 9150593950447406153752) (lf 1302663) (lf 1302663)) (node (lf 1351104630041640972) (lf 14630436936) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1744981) (lf 738671708655091732) (lf 1744981) (lf 1744981)) (lf 3277119)) (node (node (lf 7822122132367603810436) (lf 125355869110316) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015642742935) (lf 139653009899606) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332689952801) (lf 7674737332057157451802) (lf 53332689952801) (lf 53332689952801)) (lf 9060401163)) (node (node (lf 88521223397517) (lf 1080962874132316212) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 5903588682303826657288) (lf 13356277955) (lf 13356277955)) (node (lf 62129856897103) (lf 936845485422542896) (lf 62129856897103) (lf 62129856897103)) (lf 2080907))) (node (node (node (lf 1368199) (lf 123155503644696) (lf 1368199) (lf 1368199)) (node (lf 125906229436579) (lf 15302606948) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912724033677) (lf 5903633720499123699724) (lf 114912724033677) (lf 114912724033677)) (lf 3244301)) (node (node (lf 9731940489) (lf 8855247889082935050268) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 8855392030659290234956) (lf 12819243183) (lf 12819243183)) (node (lf 1540282755513507910) (lf 828747003898052630) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 3293515)) (node (node (lf 711652314142883974) (lf 1144030865128063020) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16711622839) (lf 139654084640880) (lf 16711622839) (lf 16711622839)) (node (lf 15504007331) (lf 891800693055733792) (lf 15504007331) (lf 15504007331)) (lf 1116976279532273688)) (node (node (lf 6375858207) (lf 123157516910646) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 6051207670890045292552) (lf 55531042086981) (lf 55531042086981)) (node (lf 8855513644349823500462) (lf 111063023157322) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 119860995194891)))) (node (node (node (node (lf 1106053) (lf 1035951068658057312) (lf 1106053) (lf 1106053)) (node (lf 87045020344130017658339344) (lf 12885491776) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 126457193447558) (lf 6493992579054663139336) (lf 126457193447558) (lf 126457193447558)) (node (lf 2023603) (lf 1071964470836396100) (lf 2023603) (lf 2023603))) (node (node (lf 1663115) (lf 139648177864728) (lf 1663115) (lf 1663115)) (node (lf 8486322024707295297670) (lf 17047617648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972619) (lf 8781370831999322030092) (lf 14966972619) (lf 14966972619)) (lf 3178785)) (node (node (lf 14161207443) (lf 1053947876390469660) (lf 14161207443) (lf 14161207443)) (node (lf 16174817457) (lf 1080980466318360660) (lf 16174817457) (lf 16174817457)) (node (lf 53332287234073) (lf 891813891356016662) (lf 53332287234073) (lf 53332287234073)) (lf 3424613)) (node (node (lf 88520954912905) (lf 116560312827956) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691372703) (lf 81373255860236) (lf 106115691372703) (lf 106115691372703)) (node (lf 16577781959) (lf 7305703377987562766374) (lf 16577781959) (lf 16577781959)) (lf 918833285130780683))) (node (node (node (lf 872488965) (lf 9150287705672744402968) (lf 872488965) (lf 872488965)) (node (lf 123708011454621) (lf 1917000) (lf 123708011454621) (lf 123708011454621)) (node (lf 12101460473106039078920) (lf 882806691161735176) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 25233924184)) (node (node (lf 253969) (lf 1026904284635775000) (lf 253969) (lf 253969)) (node (lf 10994466657705893576714) (lf 8855464081656258527296) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 132506252353681) (lf 891789697939456012) (lf 132506252353681) (lf 132506252353681)) (lf 3211569)) (node (node (lf 117110136283283) (lf 1144040759659118620) (lf 117110136283283) (lf 117110136283283)) (node (lf 101167217918100) (lf 139653681938516) (lf 101167217918100) (lf 101167217918100)) (node (lf 140202833862815) (lf 7305631313796454940698) (lf 140202833862815) (lf 140202833862815)) (lf 3408249)) (node (node (lf 8043492070650799079562) (lf 1008905279020531764) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926222913568) (lf 12752191550) (lf 175926222913568) (lf 175926222913568)) (node (lf 1974507) (lf 7674737340853250474026) (lf 1974507) (lf 1974507)) (lf 1138774))) (node (node (node (lf 13221601413) (lf 8412526029114077249560) (lf 13221601413) (lf 13221601413)) (node (lf 12013887651) (lf 131955623329876) (lf 12013887651) (lf 12013887651)) (node (lf 44535388872717) (lf 7453376393276635529224) (lf 44535388872717) (lf 44535388872717)) (lf 3318163)) (node (node (lf 1695903) (lf 8855464059666025971736) (lf 1695903) (lf 1695903)) (node (lf 11611185293) (lf 17046356040) (lf 11611185293) (lf 11611185293)) (node (lf 1531272257522401300) (lf 891813891221798932) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3473729)) (node (node (lf 7822230220957885309060) (lf 8855301941074556616748) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651925158) (lf 139653412601942) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401054597152) (lf 747685504979615776) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 774702707851493400)) (node (node (lf 87971467575444) (lf 128657491656756) (lf 87971467575444) (lf 87971467575444)) (node (lf 13624729795) (lf 7231754255613330292744) (lf 13624729795) (lf 13624729795)) (node (lf 140203907735783) (lf 909831590682116158) (lf 140203907735783) (lf 140203907735783)) (lf 1008911878707740736))) (node (node (node (lf 40133852274697) (lf 131951596797976) (lf 40133852274697) (lf 40133852274697)) (node (lf 15369412773) (lf 2080986) (lf 15369412773) (lf 15369412773)) (node (lf 1695823) (lf 6493929530858903093260) (lf 1695823) (lf 1695823)) (lf 3260687)) (node (node (lf 10805715081) (lf 8264961085922410414108) (lf 10805715081) (lf 10805715081)) (node (lf 16040452267) (lf 1026940575498928204) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603593) (lf 7010483406417541988374) (lf 48934106603593) (lf 48934106603593)) (lf 3539277)) (node (node (lf 1253401) (lf 1116987273641639980) (lf 1253401) (lf 1253401)) (node (lf 136902151184565) (lf 1144039664710877280) (lf 136902151184565) (lf 136902151184565)) (node (lf 1876069) (lf 8781587015776552484896) (lf 1876069) (lf 1876069)) (lf 954848891969896476)) (node (node (lf 14966595743) (lf 17047142454) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289221) (lf 7010438362724686807048) (lf 117111747289221) (lf 117111747289221)) (node (lf 1974385) (lf 122058139484248) (lf 1974385) (lf 1974385)) (lf 128657088217099)))) (node (node (node (node (lf 1597573) (lf 128658162089995) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972785569808) (lf 14631305280) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 48933166964805) (lf 828753600028393480) (lf 48933166964805) (lf 48933166964805)) (node (lf 135255098540210) (lf 8781587036667273412678) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 81000833945388945089052676) (lf 1053954473191899160) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450151) (lf 981901279884902464) (lf 1450151) (lf 1450151)) (node (lf 16040845519) (lf 7305676342096147333132) (lf 16040845519) (lf 16040845519)) (lf 3309861)) (node (node (lf 29139004465171) (lf 9150539909450900865052) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170915) (lf 1080983771564343380) (lf 12148170915) (lf 12148170915)) (node (lf 122610245066907) (lf 999900282413105174) (lf 122610245066907) (lf 122610245066907)) (lf 3424615)) (node (node (lf 6789122479188201341064) (lf 15704948788) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 140200551833775) (lf 114359142055956) (lf 140200551833775) (lf 140200551833775)) (node (lf 1974503) (lf 101166210547750) (lf 1974503) (lf 1974503)) (lf 128654940471307))) (node (node (node (lf 1409392645) (lf 7822194189957278826520) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454609) (lf 116561923440716) (lf 123708011454609) (lf 123708011454609)) (node (lf 120410416455883) (lf 101164197281800) (lf 120410416455883) (lf 120410416455883)) (lf 140204310388927)) (node (node (lf 1187979) (lf 128657491427352) (lf 1187979) (lf 1187979)) (node (lf 1053937981860438154) (lf 1080976068271767624) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8855446076609906966672) (lf 7305586274501646270484) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3424565)) (node (node (lf 99516071190661) (lf 7084369473998944649260) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 123159932829782) (lf 1499191) (lf 1499191)) (node (lf 1008928926708908190) (lf 7305703371390492999706) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3506553)) (node (node (lf 1286173) (lf 1144026467618357300) (lf 1286173) (lf 1286173)) (node (lf 106115288670369) (lf 114362363281476) (lf 106115288670369) (lf 106115288670369)) (node (lf 1974501) (lf 936849889374634032) (lf 1974501) (lf 1974501)) (lf 15301640203))) (node (node (node (lf 7231862348606289805445) (lf 7084369463003828371480) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528357404707) (lf 15033172054) (lf 55528357404707) (lf 55528357404707)) (node (lf 1495239061920055308) (lf 8781541966586139164680) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3547567)) (node (node (lf 2214731789) (lf 1117021360649863192) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 1117015860944044104) (lf 4228259887) (lf 4228259887)) (node (lf 14295908548) (lf 855765298966937620) (lf 14295908548) (lf 14295908548)) (lf 3162439)) (node (node (lf 30238650343447) (lf 139649520042028) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719541) (lf 1035951074228093024) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101313184) (lf 909828290536620064) (lf 15101313184) (lf 15101313184)) (lf 10201686040)) (node (node (lf 2214846491) (lf 1144037462734798900) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 5534689829625983565832) (lf 15235375299) (lf 15235375299)) (node (lf 131407411994831) (lf 107764488273988) (lf 131407411994831) (lf 131407411994831)) (lf 123154362794056))) (node (node (node (lf 9740205143287027277830) (lf 8412580072309605793816) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1368103) (lf 131956428636256) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 8781325796003048243212) (lf 7449747535) (lf 7449747535)) (lf 3162391)) (node (node (lf 14027071633) (lf 112160655638556) (lf 14027071633) (lf 14027071633)) (node (lf 62126769446959) (lf 1053965471798001740) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526963769431) (lf 720658409657204758) (lf 66526963769431) (lf 66526963769431)) (lf 3539285)) (node (node (lf 18143619768329) (lf 128657491591212) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526425) (lf 1144040764490956900) (lf 12953526425) (lf 12953526425)) (node (lf 195719848296484) (lf 7305703376888051138596) (lf 195719848296484) (lf 195719848296484)) (lf 819749699241558060)) (node (node (lf 12819095703) (lf 8855392018564662329398) (lf 12819095703) (lf 12819095703)) (node (lf 1026932878448541828) (lf 675614716802023432) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 202317723467824) (lf 882809986475393086) (lf 202317723467824) (lf 202317723467824)) (lf 123154631229526))))) (node (node (node (node (node (lf 155653) (lf 123159932829707) (lf 155653) (lf 155653)) (node (lf 53328528793625) (lf 1035947773277290550) (lf 53328528793625) (lf 53328528793625)) (node (lf 47834058006599) (lf 828750301493461000) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507191877809) (lf 999903577189843006) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 106507) (lf 954846689523990552) (lf 106507) (lf 106507)) (node (lf 10847144912193109417990) (lf 136354743648356) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449731143) (lf 7453178237092054122508) (lf 7449731143) (lf 7449731143)) (lf 3326231)) (node (node (lf 1234000593027235859) (lf 15704752156) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 11216124835161333678096) (lf 1144040762880344140) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53332287332425) (lf 828753600967917590) (lf 53332287332425) (lf 53332287332425)) (lf 3342687)) (node (node (lf 48929945329673) (lf 1144040760732860460) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 1144046262183395430) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 101166076330020) (lf 61029808136231) (lf 61029808136231)) (lf 119858310512651))) (node (node (node (lf 1335435) (lf 1117024658043895920) (lf 1335435) (lf 1335435)) (node (lf 123705863954585) (lf 13690830920) (lf 123705863954585) (lf 123705863954585)) (node (lf 48933703852101) (lf 7674611221371986198536) (lf 48933703852101) (lf 48933703852101)) (lf 17114783927)) (node (node (lf 95118293049477) (lf 8412670144302153367576) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416491657) (lf 1026940574693621824) (lf 12416491657) (lf 12416491657)) (node (lf 62127843418185) (lf 936849886958714892) (lf 62127843418185) (lf 62127843418185)) (lf 3309863)) (node (node (lf 46732801187861) (lf 1026940572277702684) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 8855464092651374805076) (lf 1482805) (lf 1482805)) (node (lf 120410617757850) (lf 7305793441184017317910) (lf 120410617757850) (lf 120410617757850)) (lf 3441009)) (node (node (lf 828750302635262088) (lf 8412580087702768582708) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1144019871287591070) (lf 12349292570) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 136355549855972) (lf 936839987864404006) (lf 136355549855972) (lf 136355549855972)) (lf 100064618414134))) (node (node (node (lf 4630814725) (lf 9150359763266782461976) (lf 4630814725) (lf 4630814725)) (node (lf 8265006124671624741008) (lf 131955086458956) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 129207314800843) (lf 7674701293364533772296) (lf 129207314800843) (lf 129207314800843)) (lf 140204243140798)) (node (node (lf 1302667) (lf 8486511163792654336024) (lf 1302667) (lf 1302667)) (node (lf 26941055131661) (lf 1080980466318344264) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 7231844334202947633172) (lf 14295916691) (lf 14295916691)) (lf 3522871)) (node (node (lf 117110136348821) (lf 116559775957036) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091763) (lf 1026943867054456918) (lf 105015777091763) (lf 105015777091763)) (node (lf 1843297) (lf 1071957876719599642) (lf 1843297) (lf 1843297)) (lf 3383707)) (node (node (lf 1279039888305635348) (lf 9150539922645040398388) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115221553312) (lf 122059750096976) (lf 106115221553312) (lf 106115221553312)) (node (lf 1679533) (lf 882802289893998640) (lf 1679533) (lf 1679533)) (lf 16644137080))) (node (node (node (lf 581639) (lf 116558433779736) (lf 581639) (lf 581639)) (node (lf 10773348927598900822020) (lf 16643981398) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 112713566560397) (lf 999873890375893000) (lf 112713566560397) (lf 112713566560397)) (lf 3293449)) (node (node (lf 3288604689) (lf 8486276978811053899804) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 1117024657037197384) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 8191246162823429537812) (lf 52232775720983) (lf 52232775720983)) (lf 3457353)) (node (node (lf 84023517546408279848181766) (lf 981901278542725164) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115288719513) (lf 136355147104376) (lf 106115288719513) (lf 106115288719513)) (node (lf 15369789603) (lf 7305793446681575456800) (lf 15369789603) (lf 15369789603)) (lf 1008889888475185176)) (node (node (lf 4228112411) (lf 139653681676340) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 7674512142180183867400) (lf 46734412161093) (lf 46734412161093)) (node (lf 140203773452463) (lf 999907981276201030) (lf 140203773452463) (lf 140203773452463)) (lf 1080976069815566412)))) (node (node (node (node (lf 548883) (lf 131956026204272) (lf 548883) (lf 548883)) (node (lf 35736342700049) (lf 1144040761403949110) (lf 35736342700049) (lf 35736342700049)) (node (lf 98531217821735768159698950) (lf 7674566185375712411656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16174948529) (lf 909834882774548548) (lf 16174948529) (lf 16174948529))) (node (node (lf 1155211) (lf 128653061586968) (lf 1155211) (lf 1155211)) (node (lf 12282355879) (lf 16108044400) (lf 12282355879) (lf 12282355879)) (node (lf 14966989007) (lf 7305631306099873546252) (lf 14966989007) (lf 14966989007)) (lf 3195163)) (node (node (lf 14161191059) (lf 981890282352541724) (lf 14161191059) (lf 14161191059)) (node (lf 132504104607919) (lf 1008922871206690900) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972287513) (lf 7305703369191469744150) (lf 48933972287513) (lf 48933972287513)) (lf 3490145)) (node (node (lf 88520954929301) (lf 105565196386356) (lf 88520954929301) (lf 88520954929301)) (node (lf 11732417495893667069982) (lf 108860778528776) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 16577847527) (lf 7674737337554715590692) (lf 16577847527) (lf 16577847527)) (lf 1116987274648551468))) (node (node (node (lf 1597603) (lf 8264843990133075312664) (lf 1597603) (lf 1597603)) (node (lf 123705863938201) (lf 15033172040) (lf 123705863938201) (lf 123705863938201)) (node (lf 12101460473106039095364) (lf 7674638242969750470664) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 25233924184)) (node (node (lf 7526974222789667537028) (lf 1144030863785885720) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450121) (lf 8412724209487914467392) (lf 1450121) (lf 1450121)) (node (lf 123709085573325) (lf 7305793435686459179020) (lf 123709085573325) (lf 123709085573325)) (lf 3506477)) (node (node (lf 117108257235091) (lf 9150593952646429409308) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973740181) (lf 9150621005030519259220) (lf 101716973740181) (lf 101716973740181)) (node (lf 140202833862875) (lf 936831191771381782) (lf 140202833862875) (lf 140202833862875)) (lf 3539313)) (node (node (lf 120407194837147) (lf 918833285130944564) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356162593) (lf 10738139168) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407411962059) (lf 891813892698193962) (lf 131407411962059) (lf 131407411962059)) (lf 1105992))) (node (node (node (lf 13221568645) (lf 7822230218754297856024) (lf 13221568645) (lf 13221568645)) (node (lf 11208532131) (lf 123159530176596) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 7674728314962298044424) (lf 1679437) (lf 1679437)) (lf 3195139)) (node (node (lf 1433735) (lf 1144037460855750680) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 123151745466440) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 747678907909849108) (lf 48933972254741) (lf 48933972254741)) (lf 3350935)) (node (node (lf 7822230220957885309074) (lf 15704883244) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802505322663) (lf 1035953265466703958) (lf 135802505322663) (lf 135802505322663)) (node (lf 1585320401457315920) (lf 891797394520850458) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 123154362793995)) (node (node (lf 86322065875085) (lf 1116991671688151092) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 6051162634893771505672) (lf 13624713411) (lf 13624713411)) (node (lf 13503521126143398363182) (lf 999895880608448560) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 105562176553024))) (node (node (node (lf 1630343) (lf 125354526933016) (lf 1630343) (lf 1630343)) (node (lf 12148121765) (lf 1917146) (lf 12148121765) (lf 12148121765)) (node (lf 14027432077) (lf 6051207673089068548108) (lf 14027432077) (lf 14027432077)) (lf 3162383)) (node (node (lf 10805715085) (lf 9150395794262824747036) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 9150539935839179931724) (lf 16040468655) (lf 16040468655)) (node (lf 1540282755513507862) (lf 7305604289999667413014) (lf 1540282755513507862) (lf 1540282755513507862)) (lf 3391821)) (node (node (lf 819738705199775878) (lf 119858310856748) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 136901614297241) (lf 139654621511800) (lf 136901614297241) (lf 136901614297241)) (node (lf 15772442819) (lf 7674755349754201849888) (lf 15772442819) (lf 15772442819)) (lf 139648178380824)) (node (node (lf 10805829787) (lf 125356540198966) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289283) (lf 6124994647185017716744) (lf 117111747289283) (lf 117111747289283)) (node (lf 9372026984762365821102) (lf 1071967774337515594) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 1008922873824018516)))) (node (node (node (node (lf 1138821) (lf 128657893621771) (lf 1138821) (lf 1138821)) (node (lf 87046200935750735069642768) (lf 112163071557696) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 126457663250566) (lf 7231862342004387381256) (lf 126457663250566) (lf 126457663250566)) (node (lf 1859795) (lf 909835982286176326) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 7822338305145354944536) (lf 1155085) (lf 1155085)) (node (lf 11879637157) (lf 17047683192) (lf 11879637157) (lf 11879637157)) (node (lf 16040714443) (lf 7305649320498383061004) (lf 16040714443) (lf 16040714443)) (lf 3244321)) (node (node (lf 12013756563) (lf 9150449837458353291292) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607889) (lf 1117009263874195540) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769369) (lf 909828289865531414) (lf 66526963769369) (lf 66526963769369)) (lf 3457381)) (node (node (lf 101715631349909) (lf 14631206964) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200686117047) (lf 87970862596116) (lf 140200686117047) (lf 140200686117047)) (node (lf 15503777959) (lf 891813892429758502) (lf 15503777959) (lf 15503777959)) (lf 954862086109429812))) (node (node (node (lf 1409359877) (lf 1144000077459849240) (lf 1409359877) (lf 1409359877)) (node (lf 106113677861009) (lf 16107044936) (lf 106113677861009) (lf 106113677861009)) (node (lf 1663051) (lf 891813890416492552) (lf 1663051) (lf 1663051)) (lf 16712130745)) (node (node (lf 385055) (lf 128653061701656) (lf 385055) (lf 385055)) (node (lf 1342097980609806346) (lf 1144040762075037760) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1080987069898670284) (lf 936825694213242892) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3244337)) (node (node (lf 86321931657349) (lf 139653681479708) (lf 86321931657349) (lf 86321931657349)) (node (lf 828761849185206420) (lf 9150666041026793046100) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 140202699612367) (lf 7453205266386399789082) (lf 140202699612367) (lf 140202699612367)) (lf 3424633)) (node (node (lf 981871590655615114) (lf 1116991671688036404) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115691389105) (lf 13289062470) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925349) (lf 891806190613872682) (lf 1925349) (lf 1925349)) (lf 1785995))) (node (node (node (lf 11074183301) (lf 8486313005409049673752) (lf 11074183301) (lf 11074183301)) (node (lf 15235113123) (lf 136353669906516) (lf 15235113123) (lf 15235113123)) (node (lf 1495239061920104516) (lf 7674737322161552801800) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3449251)) (node (node (lf 1695919) (lf 1144039659879039000) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 17047437384) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 186922681532436) (lf 936849887495585812) (lf 186922681532436) (lf 186922681532436)) (lf 3506497)) (node (node (lf 1237015) (lf 954857684640268332) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 136355146301526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025113761) (lf 828759099197227040) (lf 123710025113761) (lf 123710025113761)) (lf 810731504870522904)) (node (node (lf 87971467575436) (lf 1080983769416859700) (lf 87971467575436) (lf 87971467575436)) (node (lf 14161600707) (lf 7305541231908302716936) (lf 14161600707) (lf 14161600707)) (node (lf 140203907735759) (lf 104465953390654) (lf 140203907735759) (lf 140203907735759)) (lf 128655746490432))) (node (node (node (lf 9739988966106397196292) (lf 136349643374616) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517413499013) (lf 125359358771296) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436465227) (lf 828744804203675660) (lf 5436465227) (lf 5436465227)) (lf 3293455)) (node (node (lf 11879456905) (lf 8412535038512355262492) (lf 11879456905) (lf 11879456905)) (node (lf 12819226791) (lf 128657491853388) (lf 12819226791) (lf 12819226791)) (node (lf 66526426882133) (lf 7305631311597431685142) (lf 66526426882133) (lf 66526426882133)) (lf 3391829)) (node (node (lf 18143619768341) (lf 139649520156716) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416622745) (lf 1144040764222521440) (lf 12416622745) (lf 12416622745)) (node (lf 23891583044) (lf 7305658340891777351716) (lf 23891583044) (lf 23891583044)) (lf 1008892084880637959)) (node (node (lf 10671579287) (lf 981890284097372214) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 7231799291609604079624) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856716849) (lf 130854232637528) (lf 62129856716849) (lf 62129856716849)) (lf 1080980467862077524)))) (node (node (node (node (lf 1204359) (lf 1080989263955099748) (lf 1204359) (lf 1204359)) (node (lf 88521357631641) (lf 123158187999296) (lf 88521357631641) (lf 88521357631641)) (node (lf 40136939708425) (lf 7231871349203642138632) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114800375) (lf 999907975236354118) (lf 17114800375) (lf 17114800375))) (node (node (lf 81000834017446539126980612) (lf 8855355973274968883224) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515687) (lf 1053958873922830400) (lf 1515687) (lf 1515687)) (node (lf 1712209) (lf 765688908372852748) (lf 1712209) (lf 1712209)) (lf 3162407)) (node (node (lf 29139004497941) (lf 1144030864054321180) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 8412724220483030745172) (lf 12148170899) (lf 12148170899)) (node (lf 122610245001371) (lf 1071957876451164182) (lf 122610245001371) (lf 122610245001371)) (lf 3162479)) (node (node (lf 720660063086346376) (lf 131953475846196) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 140200551833759) (lf 87970996813846) (lf 140200551833759) (lf 140200551833759)) (node (lf 2040039) (lf 7305793449980110340134) (lf 2040039) (lf 2040039)) (lf 1080962875676033076))) (node (node (node (lf 2483134469) (lf 774702704563159064) (lf 2483134469) (lf 2483134469)) (node (lf 7084274890716363292816) (lf 14631403596) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 120410282221763) (lf 999900281473581064) (lf 120410282221763) (lf 120410282221763)) (lf 140204310257855)) (node (node (lf 1187975) (lf 1080983767537811480) (lf 1187975) (lf 1187975)) (node (lf 1053936882281627786) (lf 1117004865827602504) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1080987069898670224) (lf 675621313871790100) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3473717)) (node (node (lf 117108257235077) (lf 981884785868062764) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638307581975) (lf 125358956118102) (lf 34638307581975) (lf 34638307581975)) (node (lf 1144037465621479582) (lf 891813891624452122) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3539321)) (node (node (lf 18143888236565) (lf 981901279079596084) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115624272048) (lf 13154058308) (lf 106115624272048) (lf 106115624272048)) (node (lf 1974477) (lf 101166881636400) (lf 1974477) (lf 1974477)) (lf 1916939))) (node (node (node (lf 1105927) (lf 1144014371111223320) (lf 1105927) (lf 1105927)) (node (lf 55528894275619) (lf 15301640278) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912724082885) (lf 909801897425715208) (lf 114912724082885) (lf 114912724082885)) (lf 3178761)) (node (node (lf 3288473613) (lf 139653681446936) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 139653009899592) (lf 7449485359) (lf 7449485359)) (node (lf 14295908500) (lf 7305793440084505690132) (lf 14295908500) (lf 14295908500)) (lf 3211591)) (node (node (lf 47830836387863) (lf 981896880496148524) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639157) (lf 1117015867520909408) (lf 12416639157) (lf 12416639157)) (node (lf 123709957996704) (lf 936849888300892192) (lf 123709957996704) (lf 123709957996704)) (lf 864774700399067160)) (node (node (lf 2214846487) (lf 1144039661758087220) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 5682263782215928414216) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411994799) (lf 999906881764573252) (lf 131407411994799) (lf 131407411994799)) (lf 17046757448))) (node (node (node (lf 9731907717) (lf 1053947876122034200) (lf 9731907717) (lf 9731907717)) (node (lf 30239724199971) (lf 136354475212896) (lf 30239724199971) (lf 30239724199971)) (node (lf 5302214727) (lf 5903651734897633214476) (lf 5302214727) (lf 5302214727)) (lf 3211543)) (node (node (lf 14027202705) (lf 116558702215196) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446957) (lf 9150593979034708475980) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287348761) (lf 6272631657866327261206) (lf 53332287348761) (lf 53332287348761)) (lf 3359063)) (node (node (lf 48930482233367) (lf 1117012565899018284) (lf 48930482233367) (lf 48930482233367)) (node (lf 16711688377) (lf 1080992568731107428) (lf 16711688377) (lf 16711688377)) (node (lf 15369789637) (lf 792723700276658212) (lf 15369789637) (lf 15369789637)) (lf 11543085067)) (node (node (lf 14966579351) (lf 1144030865799151670) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276495052932) (lf 8191029983444245594120) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1974511) (lf 7674737351848366751806) (lf 1974511) (lf 1974511)) (lf 125353386082390))))) (node (node (node (node (node (lf 286725) (lf 125358956118027) (lf 286725) (lf 286725)) (node (lf 35736342732825) (lf 8486529194683838267446) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630151028807) (lf 7010483398720960593928) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974481) (lf 7674737355146901635140) (lf 1974481) (lf 1974481))) (node (node (lf 221195) (lf 83568655663128) (lf 221195) (lf 221195)) (node (lf 88859811120685952352403462) (lf 17047519332) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 6125039685380314759180) (lf 7449862223) (lf 7449862223)) (lf 3408153)) (node (node (lf 10134659219) (lf 131951865233436) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 139653681872972) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769429) (lf 7305658333195195957270) (lf 66526963769429) (lf 66526963769429)) (lf 3408225)) (node (node (lf 48930482233353) (lf 139653681610796) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356211759) (lf 139654084771952) (lf 35738356211759) (lf 35738356211759)) (node (lf 196819964190758) (lf 1071957877390688292) (lf 196819964190758) (lf 196819964190758)) (lf 1008900880973791243))) (node (node (node (lf 1597579) (lf 6346382606463792283672) (lf 1597579) (lf 1597579)) (node (lf 123708011454623) (lf 14227767368) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120437257) (lf 765686709349597192) (lf 44535120437257) (lf 44535120437257)) (lf 16577781943)) (node (node (lf 112710479093893) (lf 1053958871238475800) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515685) (lf 1035947773948379200) (lf 1515685) (lf 1515685)) (node (lf 62128917192781) (lf 101164465717260) (lf 62128917192781) (lf 62128917192781)) (lf 3244331)) (node (node (lf 83418980732527781374738436) (lf 1117012564825276444) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 20669964324) (lf 9150611997831264501844) (lf 20669964324) (lf 20669964324)) (node (lf 1826911) (lf 882787996242837526) (lf 1826911) (lf 1826911)) (lf 3457393)) (node (node (lf 1269787) (lf 8486367063997741006900) (lf 1269787) (lf 1269787)) (node (lf 9371810785588483047582) (lf 12349341728) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16040943787) (lf 999890383050309670) (lf 16040943787) (lf 16040943787)) (lf 1008906381149601846))) (node (node (node (lf 9463472261) (lf 1144008873553002520) (lf 9463472261) (lf 9463472261)) (node (lf 8265006124671490523280) (lf 136353133035596) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 129207314768067) (lf 855758701897170952) (lf 129207314768067) (lf 129207314768067)) (lf 140203706269886)) (node (node (lf 1433739) (lf 1053965468308340760) (lf 1433739) (lf 1433739)) (node (lf 24741897609229) (lf 1117009263874179144) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 7305631310497920057364) (lf 14698569923) (lf 14698569923)) (lf 3162431)) (node (node (lf 117110136283269) (lf 14631141420) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015777091735) (lf 128657893621846) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332690018385) (lf 7305793443383040573466) (lf 53332690018385) (lf 53332690018385)) (lf 83571943604235)) (node (node (lf 1279038238836817932) (lf 1144030865664933940) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 5460866824533992112136) (lf 1597507) (lf 1597507)) (node (lf 1080992568731861164) (lf 7674737344151785357360) (lf 1080992568731861164) (lf 1080992568731861164)) (lf 2080775))) (node (node (node (lf 1122439) (lf 10201251864) (lf 1122439) (lf 1122439)) (node (lf 11611185315) (lf 2080854) (lf 11611185315) (lf 11611185315)) (node (lf 13758980237) (lf 1071931485487562760) (lf 13758980237) (lf 13758980237)) (lf 3178765)) (node (node (lf 5436088337) (lf 98966515908636) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 139654620708936) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 936830092259754004) (lf 48934106488855) (lf 48934106488855)) (lf 3490121)) (node (node (lf 100615582834835) (lf 8265096202707324796972) (lf 100615582834835) (lf 100615582834835)) (node (lf 136902151184567) (lf 17047568602) (lf 136902151184567) (lf 136902151184567)) (node (lf 15772475619) (lf 882793493800976416) (lf 15772475619) (lf 15772475619)) (lf 1035911486239457304)) (node (node (lf 4228112407) (lf 1144046258827952180) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 666607517547266056) (lf 55530505183301) (lf 55530505183301)) (node (lf 9372026984762366017742) (lf 1071965575314260038) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 116557292945492)))) (node (node (node (node (lf 548899) (lf 1026943869403299936) (lf 548899) (lf 548899)) (node (lf 53330676293657) (lf 1117021362663129142) (lf 53330676293657) (lf 53330676293657)) (node (lf 113263053914246) (lf 720650713075810312) (lf 113263053914246) (lf 113263053914246)) (node (lf 2023651) (lf 936856480538820676) (lf 2023651) (lf 2023651))) (node (node (lf 1269899) (lf 1080947480969412632) (lf 1269899) (lf 1269899)) (node (lf 15503581351) (lf 16644915320) (lf 15503581351) (lf 15503581351)) (node (lf 16040730831) (lf 7674566187574735667212) (lf 16040730831) (lf 16040730831)) (lf 3277083)) (node (node (lf 10403111059) (lf 8412580074508629049372) (lf 10403111059) (lf 10403111059)) (node (lf 12953460909) (lf 1026937269984608340) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865689) (lf 792716003695263766) (lf 66526426865689) (lf 66526426865689)) (lf 3514795)) (node (node (lf 101715094462613) (lf 12080185396) (lf 101715094462613) (lf 101715094462613)) (node (lf 1432179319744348190) (lf 114358336749576) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 16040911047) (lf 891802892078989348) (lf 16040911047) (lf 16040911047)) (lf 12080734260))) (node (node (node (lf 7158066364012550996100) (lf 8412417942723020161048) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677893777) (lf 15301640264) (lf 106113677893777) (lf 106113677893777)) (node (lf 12101424440460528091144) (lf 792708307113869320) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 3080313)) (node (node (lf 7527046280383705464964) (lf 119856968679448) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515657) (lf 9150593972437638709312) (lf 1515657) (lf 1515657)) (node (lf 132506252353743) (lf 882782498684698636) (lf 132506252353743) (lf 132506252353743)) (lf 3522861)) (node (node (lf 99516339626131) (lf 8486529180390187106332) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 1144040763417215060) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025195679) (lf 8191291199919214952470) (lf 123710025195679) (lf 123710025195679)) (lf 3252619)) (node (node (lf 120407060603027) (lf 954862082686779444) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028272) (lf 12349390886) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407411765419) (lf 101166478983210) (lf 131407411765419) (lf 131407411765419)) (lf 1138760))) (node (node (node (lf 10000375941) (lf 810731501582188568) (lf 10000375941) (lf 10000375941)) (node (lf 11476967587) (lf 125358553464916) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 882780299661443080) (lf 44535388921869) (lf 44535388921869)) (lf 3260675)) (node (node (lf 1695879) (lf 8486529178191163850776) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 15704178760) (lf 97318390243469) (lf 97318390243469)) (node (lf 186922882998340) (lf 792714904183635988) (lf 186922882998340) (lf 186922882998340)) (lf 3408193)) (node (node (lf 7822230218758660702340) (lf 136350985551916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802505322647) (lf 128658162090070) (lf 135802505322647) (lf 135802505322647)) (node (lf 1585320401457315872) (lf 828753601639006240) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 131950455947275)) (node (node (lf 88521223348365) (lf 139650057027636) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161584323) (lf 6272523563778688778248) (lf 14161584323) (lf 14161584323)) (node (lf 13503521126143398363182) (lf 882809992917844030) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 954868683179196480))) (node (node (node (lf 1122313) (lf 126454038577176) (lf 1122313) (lf 1122313)) (node (lf 11611185285) (lf 16107913328) (lf 11611185285) (lf 11611185285)) (node (lf 13758931085) (lf 6124994649384040972300) (lf 13758931085) (lf 13758931085)) (lf 3211535)) (node (node (lf 11879456909) (lf 1144013271868014620) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 1144030867275546700) (lf 11745452199) (lf 11745452199)) (node (lf 1540279456911376406) (lf 6493974572352735019030) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 3440973)) (node (node (lf 819742003801809030) (lf 1008900880974135340) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12953526453) (lf 8486529217773582450784) (lf 12953526453) (lf 12953526453)) (node (lf 15772442787) (lf 8781559994178788212768) (lf 15772442787) (lf 15772442787)) (lf 810733703893778460)) (node (node (lf 10805829783) (lf 15704965174) (lf 10805829783) (lf 10805829783)) (node (lf 125908377182403) (lf 6493929528659879837704) (lf 125908377182403) (lf 125908377182403)) (node (lf 9372026984762097385646) (lf 114361558040656) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 1008922871206674443)))) (node (node (node (node (lf 1204357) (lf 1080987064931844192) (lf 1204357) (lf 1204357)) (node (lf 87046201075363972919820312) (lf 116561118134336) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1035941177349128326) (lf 7305649318299359805448) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859763) (lf 936857580050448454) (lf 1859763) (lf 1859763))) (node (node (lf 42334217805837) (lf 8265060162915189489688) (lf 42334217805837) (lf 42334217805837)) (node (lf 1368229) (lf 128655745941568) (lf 1368229) (lf 1368229)) (node (lf 14966972615) (lf 738667310608580620) (lf 14966972615) (lf 14966972615)) (lf 3277089)) (node (node (lf 14161240211) (lf 139648446300188) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497320592) (lf 139652204511316) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426767385) (lf 936849887629803542) (lf 66526426767385) (lf 66526426767385)) (lf 3506533)) (node (node (lf 101715094446217) (lf 123157382692916) (lf 101715094446217) (lf 101715094446217)) (node (lf 140200686117039) (lf 12349243412) (lf 140200686117039) (lf 140200686117039)) (node (lf 9076870067985174806694) (lf 909828290939273254) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 98965106901044))) (node (node (node (lf 2483101701) (lf 94568200896536) (lf 2483101701) (lf 2483101701)) (node (lf 123705863905425) (lf 16643981384) (lf 123705863905425) (lf 123705863905425)) (node (lf 12175202411205714526218) (lf 909828288926007304) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16712122552)) (node (node (lf 647199) (lf 1116976278525362200) (lf 647199) (lf 647199)) (node (lf 783720904639398026) (lf 1117021363334217792) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1008921229322190992) (lf 5903633724897170210836) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3309873)) (node (node (lf 99516339658901) (lf 98967589650476) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517749035156) (lf 1144046260975435860) (lf 99517749035156) (lf 99517749035156)) (node (lf 140202699612319) (lf 7674566195271317061658) (lf 140202699612319) (lf 140202699612319)) (lf 3449251)) (node (node (lf 981870491076804746) (lf 139650056912948) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691389089) (lf 13960151120) (lf 106115691389089) (lf 106115691389089)) (node (lf 1925325) (lf 999892582073565226) (lf 1925325) (lf 1925325)) (lf 15033524320))) (node (node (node (lf 13221666949) (lf 9150395792063801491480) (lf 13221666949) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 17047388244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495239061920104460) (lf 891787498916200456) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3482023)) (node (node (lf 7600842271574581133446) (lf 9150620972045170425880) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 1026943867054456904) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522401300) (lf 101165002588180) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3522881)) (node (node (lf 30238247673875) (lf 119858310742060) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653869361651826838) (lf 17047568470) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101313232) (lf 792721501253402656) (lf 15101313232) (lf 15101313232)) (lf 819738704125280280)) (node (node (lf 86321998758028) (lf 139652607934516) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 7674476113383164837896) (lf 15235342531) (lf 15235342531)) (node (lf 140203907735727) (lf 891820490707484740) (lf 140203907735727) (lf 140203907735727)) (lf 1080969472745799744))) (node (node (node (lf 79791760533807327459983364) (lf 17046896664) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229436549) (lf 126458870415456) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436465223) (lf 7305586270103599759372) (lf 5436465223) (lf 5436465223)) (lf 3522835)) (node (node (lf 14026940553) (lf 105563585773596) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 1117012568046501964) (lf 16040583343) (lf 16040583343)) (node (lf 48934106603545) (lf 7453205264187376533526) (lf 48934106603545) (lf 48934106603545)) (lf 3473749)) (node (node (lf 13745439023113) (lf 1026940573351444524) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622837) (lf 9150666047623862812768) (lf 16711622837) (lf 16711622837)) (node (lf 23891583012) (lf 7305676355290286866468) (lf 23891583012) (lf 23891583012)) (lf 1008892084880637963)) (node (node (lf 12819095707) (lf 1053947878135300150) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276964839618) (lf 7305586267904576503816) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 202317723713616) (lf 1071978769453793374) (lf 202317723713616) (lf 202317723713616)) (lf 14630838358)))) (node (node (node (node (lf 1335431) (lf 1117019160485757030) (lf 1335431) (lf 1335431)) (node (lf 106113677910173) (lf 125357211287616) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933703852103) (lf 7305658325498614562824) (lf 48933703852103) (lf 48933703852103)) (node (lf 16712130791) (lf 1071965570348023878) (lf 16712130791) (lf 16712130791))) (node (node (lf 86321394720901) (lf 1144026465739309080) (lf 86321394720901) (lf 86321394720901)) (node (lf 1368201) (lf 119859653034048) (lf 1368201) (lf 1368201)) (node (lf 53331750412361) (lf 828759097855049740) (lf 53331750412361) (lf 53331750412361)) (lf 3211559)) (node (node (lf 46731190542357) (lf 1008892084881113116) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388643) (lf 1053965472334872660) (lf 12282388643) (lf 12282388643)) (node (lf 122060489244874) (lf 7305766419586253045782) (lf 122060489244874) (lf 122060489244874)) (lf 3285391)) (node (node (lf 828750302635278484) (lf 136351522422836) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 864796144030826654) (lf 12349259798) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1974501) (lf 882796792335859750) (lf 1974501) (lf 1974501)) (lf 1080962874132037643))) (node (node (node (lf 4630618117) (lf 981879286967664664) (lf 4630618117) (lf 4630618117)) (node (lf 8264866511433774596240) (lf 123158993305676) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 129207314784459) (lf 1071957875511640072) (lf 129207314784459) (lf 129207314784459)) (lf 140203773386943)) (node (node (lf 1302673) (lf 1117012564556840984) (lf 1302673) (lf 1302673)) (node (lf 1053937981793255562) (lf 116554004594760) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1080987069898653840) (lf 7231817312605183361044) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3506485)) (node (node (lf 117110136316053) (lf 8486322023603420708908) (lf 117110136316053) (lf 117110136316053)) (node (lf 170428463505446) (lf 126458467762262) (lf 170428463505446) (lf 170428463505446)) (node (lf 9371954918371161129118) (lf 909828290133966874) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3187075)) (node (node (lf 18143888236557) (lf 8265096207105371308084) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624272032) (lf 114362497499206) (lf 106115624272032) (lf 106115624272032)) (node (lf 1974445) (lf 1071957878195994672) (lf 1974445) (lf 1974445)) (lf 1917067))) (node (node (node (lf 73735) (lf 105563317338136) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 15435874390) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027432139) (lf 936823495189987336) (lf 14027432139) (lf 14027432139)) (lf 3211529)) (node (node (lf 2214731785) (lf 1144046256948903960) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 139653412601928) (lf 3154468903) (lf 3154468903)) (node (lf 117112082825364) (lf 882786896731209748) (lf 117112082825364) (lf 117112082825364)) (lf 3260743)) (node (node (lf 47832447000599) (lf 1053954474534076460) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107974297) (lf 128658163056740) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101198496) (lf 101165807894560) (lf 15101198496) (lf 15101198496)) (lf 83571943997464)) (node (node (lf 4228128799) (lf 8855473082258443518004) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 5903624711100845686792) (lf 1613893) (lf 1613893)) (node (lf 140203773485263) (lf 909835988728627270) (lf 140203773485263) (lf 140203773485263)) (lf 112159246434380))) (node (node (node (lf 10268778629) (lf 9150449835259330035736) (lf 10268778629) (lf 10268778629)) (node (lf 56628540203047) (lf 17047486560) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989323) (lf 6272586616372495335436) (lf 6375989323) (lf 6375989323)) (lf 3227927)) (node (node (lf 7674638256168252833928) (lf 14631010332) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446929) (lf 1053967670821290060) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526426882121) (lf 6493992586751244533782) (lf 66526426882121) (lf 66526426882121)) (lf 3424599)) (node (node (lf 48929945346057) (lf 139652607868972) (lf 48929945346057) (lf 48929945346057)) (node (lf 136902151184537) (lf 139653682069604) (lf 136902151184537) (lf 136902151184537)) (node (lf 1876165) (lf 882806693040783396) (lf 1876165) (lf 1876165)) (lf 918828887084204043)) (node (node (lf 14966841503) (lf 119858981945398) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276964839556) (lf 5903651732698609958920) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175194321) (lf 891817185730150462) (lf 16175194321) (lf 16175194321)) (lf 126452897726550))))) (node (node (node (node (node (lf 548869) (lf 15705260043) (lf 548869) (lf 548869)) (node (lf 53328528777241) (lf 1053967669344895030) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630687899719) (lf 7231844327605877866504) (lf 56630687899719) (lf 56630687899719)) (node (lf 1974449) (lf 891820484265033796) (lf 1974449) (lf 1974449))) (node (node (lf 352267) (lf 1008889885857742872) (lf 352267) (lf 352267)) (node (lf 12282290339) (lf 15705358438) (lf 12282290339) (lf 12282290339)) (node (lf 14027448523) (lf 828750301761896460) (lf 14027448523) (lf 14027448523)) (lf 3490073)) (node (node (lf 10403094675) (lf 136349911810076) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 9150666036628746534988) (lf 12953460911) (lf 12953460911)) (node (lf 53332287332377) (lf 747680007421476886) (lf 53332287332377) (lf 53332287332377)) (lf 3440993)) (node (node (lf 10330573015638421454868) (lf 8412535051706494795828) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 35738356211743) (lf 139654621642872) (lf 35738356211743) (lf 35738356211743)) (node (lf 16040911075) (lf 7305766427282834440228) (lf 16040911075) (lf 16040911075)) (lf 1026915282100977708))) (node (node (node (lf 1335443) (lf 85772107743256) (lf 1335443) (lf 1335443)) (node (lf 88521223381137) (lf 704584) (lf 88521223381137) (lf 88521223381137)) (node (lf 48933166948361) (lf 7231916385199915925512) (lf 48933166948361) (lf 48933166948361)) (lf 1144050661371723958)) (node (node (lf 112711552966797) (lf 8855392002071987912728) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351817) (lf 1080983770222166080) (lf 1351817) (lf 1351817)) (node (lf 62128917192777) (lf 1071957875780075532) (lf 62128917192777) (lf 62128917192777)) (lf 3260715)) (node (node (lf 83418980840614172431630340) (lf 8412724189696705167388) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 20669964308) (lf 1144039663905570900) (lf 20669964308) (lf 20669964308)) (node (lf 12913153249393488019486) (lf 7674737329858134196246) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3482023)) (node (node (lf 10404098780955983101962) (lf 8855301945472603127860) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1144019320927797406) (lf 108862389141536) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15772442827) (lf 7305703380186586021930) (lf 15772442827) (lf 15772442827)) (lf 1035927978913873974))) (node (node (node (lf 10000343173) (lf 98966247473176) (lf 10000343173) (lf 10000343173)) (node (lf 2617548835) (lf 17047322700) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 7305793433487435923464) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3162371)) (node (node (lf 1695883) (lf 8855446045267516456984) (lf 1695883) (lf 1695883)) (node (lf 26941055082509) (lf 139652204494920) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 720657310145576980) (lf 14698569875) (lf 14698569875)) (lf 3244351)) (node (node (lf 6641530511650192507012) (lf 123156845821996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642841239) (lf 1117015860944044118) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690018337) (lf 7453376403172240179226) (lf 53332690018337) (lf 53332690018337)) (lf 100064618266635)) (node (node (lf 88521223397525) (lf 1008905279020646452) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 5682227753418909384712) (lf 5033746499) (lf 5033746499)) (node (lf 1957999) (lf 891809489148756016) (lf 1957999) (lf 1957999)) (lf 2080779))) (node (node (node (lf 1237127) (lf 14630977560) (lf 1237127) (lf 1237127)) (node (lf 12148056227) (lf 15034171488) (lf 12148056227) (lf 12148056227)) (node (lf 14027432133) (lf 7305577262904345001996) (lf 14027432133) (lf 14027432133)) (lf 3195149)) (node (node (lf 5436219409) (lf 8412526031313100505116) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 981901280690208844) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 999880487445659668) (lf 52232641372183) (lf 52232641372183)) (lf 3162443)) (node (node (lf 6715326495144419672198) (lf 8855392013067104190508) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639129) (lf 1117024663613931632) (lf 12416639129) (lf 12416639129)) (node (lf 15504007363) (lf 7674737335355692335136) (lf 15504007363) (lf 15504007363)) (lf 1080947482513244184)) (node (node (lf 6375596055) (lf 12214403126) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 5903633718300100444168) (lf 55531042054213) (lf 55531042054213)) (node (lf 9372026984762366017710) (lf 936859785516154954) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 116557561380948)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026943867054456843) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293649) (lf 139653681692726) (lf 53330676293649) (lf 53330676293649)) (node (lf 1035941177349128326) (lf 6272631650169745866760) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023635) (lf 999906875724726340) (lf 2023635) (lf 2023635))) (node (node (lf 1400971) (lf 1116976278525247512) (lf 1400971) (lf 1400971)) (node (lf 15503646887) (lf 2081002) (lf 15503646887) (lf 15503646887)) (node (lf 13893198023) (lf 720652912099065868) (lf 13893198023) (lf 13893198023)) (lf 3391773)) (node (node (lf 12013723795) (lf 8486367050803601473564) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 128657088233556) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769417) (lf 882806692101259286) (lf 66526963769417) (lf 66526963769417)) (lf 3391845)) (node (node (lf 88520954929289) (lf 112162266251316) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691372719) (lf 9127526408) (lf 106115691372719) (lf 106115691372719)) (node (lf 16040911015) (lf 936838888352776228) (lf 16040911015) (lf 16040911015)) (lf 98960878764043))) (node (node (node (lf 1089541) (lf 8486204919017992585240) (lf 1089541) (lf 1089541)) (node (lf 123705863938193) (lf 15435874376) (lf 123705863938193) (lf 123705863938193)) (node (lf 12101460473106039095304) (lf 855785093397463048) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 25233924184)) (node (node (lf 7527046286980976582794) (lf 1008889885857857560) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 828759099600830600) (lf 1053967670015983680) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 123709085556881) (lf 7674737324360576057356) (lf 123709085556881) (lf 123709085556881)) (lf 3178801)) (node (node (lf 117108525670547) (lf 1144039660147474460) (lf 117108525670547) (lf 117108525670547)) (node (lf 101167217918116) (lf 1117021364676395092) (lf 101167217918116) (lf 101167217918116)) (node (lf 140202833862863) (lf 7231844337501482516506) (lf 140202833862863) (lf 140202833862863)) (lf 3375481)) (node (node (lf 711654513434574986) (lf 98961818452020) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 175926223028256) (lf 12349423658) (lf 175926223028256) (lf 175926223028256)) (node (lf 1071985919098699946) (lf 882798991359115306) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 14228217940))) (node (node (node (lf 11074117765) (lf 8264952076524132401176) (lf 11074117765) (lf 11074117765)) (node (lf 11476983971) (lf 15705210964) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 8191237149027105013768) (lf 42336231399437) (lf 42336231399437)) (lf 3293443)) (node (node (lf 1433759) (lf 1053967667331629080) (lf 1433759) (lf 1433759)) (node (lf 11879686285) (lf 136347495612488) (lf 11879686285) (lf 11879686285)) (node (lf 186922882998292) (lf 882806691967041556) (lf 186922882998292) (lf 186922882998292)) (lf 3440961)) (node (node (lf 7822230220957683957892) (lf 17047060524) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 139653278367830) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457250336) (lf 7674593220167616217120) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 702645113813434392)) (node (node (lf 720662262378037388) (lf 1026940573888315444) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 6493884492663606050824) (lf 15235326147) (lf 15235326147)) (node (lf 140203907735787) (lf 891817192172601406) (lf 140203907735787) (lf 140203907735787)) (lf 105562176667712))) (node (node (node (lf 40133852209157) (lf 15704719384) (lf 40133852209157) (lf 40133852209157)) (node (lf 12148056197) (lf 16644784248) (lf 12148056197) (lf 12148056197)) (node (lf 936861435992506508) (lf 6272568601973985820684) (lf 936861435992506508) (lf 936861435992506508)) (lf 3244303)) (node (node (lf 14026940557) (lf 7822239228152575868956) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 128656551362636) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348821) (lf 828750302432985110) (lf 53332287348821) (lf 53332287348821)) (lf 3490125)) (node (node (lf 819742003734659206) (lf 1035922479141011500) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115288703129) (lf 8855464099248444571744) (lf 106115288703129) (lf 106115288703129)) (node (lf 8634112179769926238370) (lf 936836689329520672) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 10470121500)) (node (node (lf 12819112095) (lf 131953610063926) (lf 12819112095) (lf 12819112095)) (node (lf 125908377247941) (lf 828744803935240200) (lf 125908377247941) (lf 125908377247941)) (node (lf 9372022478413690945710) (lf 1071971072872398928) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 1008922874092453972)))) (node (node (node (node (lf 1335429) (lf 1117015861950873696) (lf 1335429) (lf 1335429)) (node (lf 87046201075363972919787536) (lf 12885606464) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535120453701) (lf 738665111585325064) (lf 44535120453701) (lf 44535120453701)) (node (lf 1728691) (lf 8191291226307494019142) (lf 1728691) (lf 1728691))) (node (node (lf 80999653353768227677749252) (lf 8412634115505134338072) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879637129) (lf 981896881838325824) (lf 11879637129) (lf 11879637129)) (node (lf 16040714439) (lf 7305658327697637818380) (lf 16040714439) (lf 16040714439)) (lf 3195173)) (node (node (lf 1220629) (lf 8412670146501176623132) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 1026940576035799124) (lf 12282405043) (lf 12282405043)) (node (lf 103972048137830297584173080) (lf 101165136805910) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 3539301)) (node (node (lf 101715631349897) (lf 125356405981236) (lf 101715631349897) (lf 101715631349897)) (node (lf 140200686117023) (lf 108861583835156) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892581) (lf 936849888703545382) (lf 1892581) (lf 1892581)) (lf 1026919677798285323))) (node (node (node (lf 4630585349) (lf 774702703623634968) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454617) (lf 2080840) (lf 123708011454617) (lf 123708011454617)) (node (lf 1486230763019452426) (lf 936849886690279432) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 140204310388959)) (node (node (lf 81605370723245044590002182) (lf 139648177979416) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633859947400709554314) (lf 139653681774656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1080978823360118928) (lf 828744804740546580) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3391797)) (node (node (lf 117108525703317) (lf 981883686356418604) (lf 117108525703317) (lf 117108525703317)) (node (lf 101167217803412) (lf 1144050659022012500) (lf 101167217803412) (lf 101167217803412)) (node (lf 1144037465621479630) (lf 7305658335394219212826) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3473785)) (node (node (lf 981871590588432522) (lf 8412634130898297126964) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691323553) (lf 1507416) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925293) (lf 891813893100847152) (lf 1925293) (lf 1925293)) (lf 15301640199))) (node (node (node (lf 13221798021) (lf 1144013271599579160) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 1785942) (lf 1351717) (lf 1351717)) (node (lf 1495237412451287052) (lf 8191246156226359771144) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3514795)) (node (node (lf 1140957193) (lf 1144040759390683160) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 128657893621832) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 1071957876316946452) (lf 117112149942421) (lf 117112149942421)) (lf 3547567)) (node (node (lf 47830433718291) (lf 1035922479140896812) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076653868811560468630) (lf 139654083772502) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709957996704) (lf 891813892027105312) (lf 123709957996704) (lf 123709957996704)) (lf 10201653272)) (node (node (lf 87971467526284) (lf 8486511179185817124916) (lf 87971467526284) (lf 87971467526284)) (node (lf 14161633475) (lf 630578720528236552) (lf 14161633475) (lf 14161633475)) (node (lf 140203773485287) (lf 936856486981271620) (lf 140203773485287) (lf 140203773485287)) (lf 9060401224))) (node (node (node (lf 9740205138888510980100) (lf 981890282084106264) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 15705309280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6376005711) (lf 675616915825278988) (lf 6376005711) (lf 6376005711)) (lf 3195157)) (node (node (lf 11879587985) (lf 10469572636) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 8412724216084984234060) (lf 1450033) (lf 1450033)) (node (lf 53332287348809) (lf 7674566193072293806102) (lf 53332287348809) (lf 53332287348809)) (lf 3490133)) (node (node (lf 48929945346069) (lf 1035947772606201900) (lf 48929945346069) (lf 48929945346069)) (node (lf 136901614280857) (lf 1144050659827318880) (lf 136901614280857) (lf 136901614280857)) (node (lf 195719848296484) (lf 765702102512386084) (lf 195719848296484) (lf 195719848296484)) (lf 810742499986800684)) (node (node (lf 14966579355) (lf 139650191130678) (lf 14966579355) (lf 14966579355)) (node (lf 954875284410613892) (lf 7674521149379438624776) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 202317723713584) (lf 7305793463174249873470) (lf 202317723713584) (lf 202317723713584)) (lf 123154362794070)))) (node (node (node (node (lf 1597575) (lf 131957099724811) (lf 1597575) (lf 1597575)) (node (lf 123705863954589) (lf 15705047104) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120453641) (lf 747672310840082440) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712130743) (lf 999913472794493008) (lf 16712130743) (lf 16712130743))) (node (node (lf 95118293082253) (lf 954846689658306584) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879620745) (lf 128655746056256) (lf 11879620745) (lf 11879620745)) (node (lf 62127843434569) (lf 7305703363693911605260) (lf 62127843434569) (lf 62127843434569)) (lf 3227943)) (node (node (lf 29138736029701) (lf 1116978477548617756) (lf 29138736029701) (lf 29138736029701)) (node (lf 12282388627) (lf 9150593983432754987092) (lf 12282388627) (lf 12282388627)) (node (lf 122060489244826) (lf 855766398478565398) (lf 122060489244826) (lf 122060489244826)) (lf 3309935)) (node (node (lf 828746454143238280) (lf 17047126068) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1144019871287656622) (lf 114359276273686) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 2040037) (lf 7674737338654227218470) (lf 2040037) (lf 2040037)) (lf 12214951990))) (node (node (node (lf 2483200005) (lf 8264916047727113371672) (lf 2483200005) (lf 2483200005)) (node (lf 8265006124671624773784) (lf 125358016593996) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 120410416439491) (lf 7231979435594699227144) (lf 120410416439491) (lf 120410416439491)) (lf 140204243271902)) (node (node (lf 1433745) (lf 139652607705112) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 1008922871206674504) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 7305604288900155785236) (lf 14698586323) (lf 14698586323)) (lf 3522869)) (node (node (lf 99516339626117) (lf 11543314476) (lf 99516339626117) (lf 99516339626117)) (node (lf 170428463505430) (lf 136354072559702) (lf 170428463505430) (lf 170428463505430)) (node (lf 1144037465621381278) (lf 936849887898239002) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3219847)) (node (node (lf 15944730714125) (lf 8412670159695316156468) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624206496) (lf 13288276038) (lf 106115624206496) (lf 106115624206496)) (node (lf 1876173) (lf 7305766433879904206896) (lf 1876173) (lf 1876173)) (lf 16107044875))) (node (node (node (lf 188423) (lf 10201137176) (lf 188423) (lf 188423)) (node (lf 55528894275589) (lf 1917014) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912724082829) (lf 8191291192222633558024) (lf 114912724082829) (lf 114912724082829)) (lf 3227913)) (node (node (lf 3288473609) (lf 94568469331996) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 136355146301512) (lf 4228243499) (lf 4228243499)) (node (lf 14295793812) (lf 7674737328758622568468) (lf 14295793812) (lf 14295793812)) (lf 3293511)) (node (node (lf 84022336846697872777953286) (lf 1144026467081486380) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136901614297269) (lf 139653279334500) (lf 136901614297269) (lf 136901614297269)) (node (lf 15772459235) (lf 1071957877122252832) (lf 15772459235) (lf 15772459235)) (lf 954846692946640920)) (node (node (lf 6375612447) (lf 9150620987438333214772) (lf 6375612447) (lf 6375612447)) (node (lf 55530236715075) (lf 828743704423596040) (lf 55530236715075) (lf 55530236715075)) (node (lf 140203773485231) (lf 936857586492899398) (lf 140203773485231) (lf 140203773485231)) (lf 1026932871938015243))) (node (node (node (lf 10268844169) (lf 1144019868669444120) (lf 10268844169) (lf 10268844169)) (node (lf 10846928735012479320070) (lf 15705342052) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731147) (lf 7231817308207136849932) (lf 7449731147) (lf 7449731147)) (lf 3277079)) (node (node (lf 1543675923) (lf 123155772080156) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 8855464088253328293964) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106505241) (lf 7305649325995941199894) (lf 48934106505241) (lf 48934106505241)) (lf 3342681)) (node (node (lf 18143619751945) (lf 9150593961442522431532) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622809) (lf 1144046262049177700) (lf 16711622809) (lf 16711622809)) (node (lf 15369543845) (lf 891813892295540772) (lf 15369543845) (lf 15369543845)) (lf 954857688062918700)) (node (node (lf 1318945) (lf 139650191245366) (lf 1318945) (lf 1318945)) (node (lf 47833655337027) (lf 693629115311538184) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175194289) (lf 8191246185913173721150) (lf 16175194289) (lf 16175194289)) (lf 131950455947350))))))
set_option maxRecDepth 524288 in
private def p22921 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb4602782d108da02b23a0c2d70e7f036c01d82c70e3d1cf607c84b48e6b04140b4435588d612da1a7c34f0c220d52393c2831d4e102238fc0831d45199604186648e3b0184744471b85ae3b2a003c063000d1c660ed8e98886f022421b471383b63b8a388c1db1d911c360ed8e908e17020c767407780ba01da039c05d00e501d602e807484ff018413f409b8106026a0d3c085034d10260318408812f020c04b440b80c6102a142c06105090a0e030828282c3017c0b0416380be058a0afc05f02bd10d604484348133020c04c42b3810e0aca381c7350e311bf639a86fc8e031cd438846eb8e821baa347c7410d1d19ae39e866a87131cf41c446e78e7a1c6a36bc73d0dcd040e36b81028dab1b5c36a46bf8dae1afa356c6d70d591bfe386870a8def1c3437b46ef8e1a1bba372c70d0dc91b8e39386e28d971c9c38946998d961c0a34bc6cb0dfd1a56380871e8ceb1c0434c464d8e3a1a52323c73f0c8d192e39f8696820719d4081400f8c9a003a323c64b001d0e26323800e85bf037402e8ea883c7078c16f83889d0b01847424e67811e399a72fc0531cbd391607c8e44888f024422340ad811602b2224c09108910a460348290857b023c15e42b5811e0ad215bc08f056d0ae604782b89c6f023c71b42bb811e0aea0b3c06702cd05be033816e8157022c05540a9811602a2057c08b015d05a603381689c5b023471641b1811a06c20d7c08d035d06d604681b4882301ac208441380d6104a0c6c18d1d8139461e88e509c4f01a47134eef831a3baa754cea900e53bb62b5802c9dd704140b5c06702d53aae06f8eaa9dd316fc1b682769dcf07b40b6c06702d906a604281a8882b01ac20a468d83e215020d4c1a90d1a0aca772c1f10a7d1a9e72c853e8d1b1a9c34646a381f212da344c73d0d11193e007864f0d453b8e07f817302bd3b86014801507f519c60258e3e85030184140408180ca020205bc671016d3b7e07d848b01a91996332809a9dbb0c1c06a4edb85520ef276cc6d90cb51cae39586d70daa0ec2765c05d1d9510de1e384369d0b0b747424ed781ee08f274ec0b71d3a058276ac349074d3b4e24585409da30cec3404ecf8062026a766c65f0d493b2e1818e5b1d093b2602e817902c119ae33580b69d133a241404ea580ba3a92763c65f0d6501e602e80789d4b00d40394e9182f2037416b868180ba1a0438086a304fe00240028e908d03017433186811d491b2638e86c88cdb003c05b866d0c953b1606984ba9d87019c0fd81689d83041439646658cca02da754ceb304210ac604382b08d4f1c7435342cd811603b41668ea89d7f08dc2ae46cf8e661b3a327c7010c9d3af61dd8193077d195e32b86f6897b12f42a647338e6a1cca339c673016d1bce3a086f29d770d841dd429385260d4275cc231077d3ade1e18e7d81d639f275ac48d01a914f624c853c8c9303a4324472d80ce07e41a281668d3f1cb434f4eb38d26197e396865e9d5701847554eb182f20842757c0d1074d3ab61928e799cf218b272bc0471cad3aae01980728ccf1cfc3334e819d020c02754c04f01511a6e05b80990ccb19ac39e86648ca3036c16383008c93022c02280a8800f1a6c35186490ca2196c36f80068cdf19bc05b4007800e01da753c6a30e021b7a752c0730006057a751c09705fe3a86333873f0d613a7e048848701a93a6e74d80b68cfb1cb433e4e9d8cfa1cb43374e9b8ce239540af46b58ca21ad2003c007081139f604581cd1cf919e639e86789d33017c01a80dd02f23a5e0398e7f816e39fc32d4e8d9d1a1a6a74ac73d0d351a2e39f868a8db31cf436c466d8e7e19b2348c0e3042202dc73f8690836702340d94e93874e0ba41e1467f8cfe1c743504e9182be01cc747c6791d1b1cf432d46778e7e19da743c08f1d0d3a2e32886a281cb03941084e898d4602dc32886729d0f0bbc15c4e85849209fa741c2ff1d0302dc3578e7f8e7a19aa73ec04d01511c9605e8655817e0e9a1d0c6550e4906de04681b6873f0e84067839e8d87174432046598cb21b0a32bc6570e7139ee103854c9cf31cc435bc7410d6d194e39986530d9e0eb273bc40709d139d618b83309ce7187c1b286348da71c2c32b86d3075d1d0e10683ae8d831d0c3604e71844e04dc0e8433f82ba0cfa737c61b0c811a1e32b86868df708c42ae46b98e861bea189c7350d710c2e189830b01a939b601380290add39ae11680a103a539a627d815d09d5399e17782b484170bf410583b09ccb18ac2a584bd8e661cd438344b38966030425e4e6389e21332730c08f049a0bbc15b4e5f865a04240a34e5d86da0cba72dc69b0e7a1aba362c73d0d89396606080d104791036035840c9caf019407881910101395638e867e9ca7031c066802c9ca301ac247840c9c9f03c40f6818f0475393624c80d49c9707c429c4e4981e207b40c7823c848b04140a4423f848a02f411f4e478c3618d2722c5531c87122c25d4e4181ee0c5271ec61b0c42168a29dc091079638f2207c06b0792103a29bc53b01a214da71fc06501ea020271ec45b090e111a71dc27504d200b271cc5130c5d38de12782b49c6b18b4719c5751c631cc4387c7410e1d38be280862e9c5b04540d84e2b8982130c0164e2985f617e2713c24f05da0a42712c4f70942388a57dc4a3094e2bea711c4070855) (q (ReplayFast.packedGroup 6 0x33405d84bb1c3e34b48078e169a33019c0358df11bc63464807c42109ca1f5a805c0cd0192402a804c0cd0192019c804900d02fa402c68c500d819a03246f8900b8c6a186c29f5009819a032403286350c3614fc61d5007987205ec5f7500582e62fba660ccc102f205fc65b4cc1998205d46775003817603347ea4df59bc6160c6fa500180d6378a3e5c011003a16fc2e182768f431e9410687a08edb1f643ae820d0f951d4e3b687528eab0cec3aa4fff80d6019c0328d11186605e46ab4ffd8eca1d7420387609faf033405d8fd69ff70b5c38e4007800e0a0212ac6130c2e09527fcc24705c60a027fbc4d902993fd602280e901013fce24b84149dab0bcc76a46e98c46190234ac519036d172e21a85cb0d2a1ba2611c2bf05860adc611467380be079c3394ff1817602e41e580550059062e0c58168850b0b741424fef822205ba7a2c20d1e893fb611c84af0ab526fe0e981d7020e06da48bc21f0ab51e4e3c989bf105a048448b49bf8236048c451479390a2239c08e89be8ee3019c032823703351d4e3a7875f02461d4a3b6c7930eda04843b84793823a046c3c94feb9ec61cc27f4c6210c7d3f9e26083f89fcb187c1b486349fc70d7473a4fe18c460e4c3214fdf87ca15ca7eec3e71ec53da60e981d1009a02b25d8c6ef0e292ebe18d813106692e8e3808722973b15d43e1cf690e2d1ef618983248f3f022c047830d067b09ac16942b384d60cda0d4cfdd0f861ec43cf8fab05660e0c316808f011a1cbc3608baf173a2e8c19e82dd049207840d442b38f921ec47d580c5011e008c3de8291175e2eb45ce82b317611ef631086410bae1ef27eec7b10c6a186c3e446c38c421b0a7edc3830c813f66048808d0a413f5e30084ba9fab181425d4fd3846e06727e8c23707853f3e1f485729f9b1bdc2664fcb87d213327e4c5af0b6217b27e3c50d02423f0a7e2c1231f870c9c35f8fbd8e7618aa71cc6cb0d751ec61bd87b10f851ece045808d1f791ec61bc836d0eb21e3471c876f02360c9c35e86f70f621ebc7da87b28f633eec3d84e398f1a1d64045808d1f7208c43da8e390e621adc193811703a93f062e686950ce538d612e8e349f7f0244046852b0a413ef611881d29f6b02440468fb49f7713d426746f9864e1afc37c4fb981163ede04681d29f6b12fc29145878b0e18627d9c6cb0ae53ec614f83c29f5f08a41de4fad8116023411581d29f570084061816e9c6738cc3154fa999aa35040df8ca484a70144056425184a2094c30c4fa7810e0b54339438980c2091c1c44fa5811211f43354fa382720cda7d0c1f5035d3e7e0f780d49f3b03dc0f880d49f3737642128dec99a7334c2128cce9f33125c2094f97849a0ad2024c049010138c6718862c9f2b17dc7c9c3a10e6d3e460ba81831a193e3e0188f8d889a02627c5c429084a34920d3c053029904060f08101034d3a8e75186689d3b017c74e4f8980ae00b27c3c5670c4a18627c2cea106013e0e0f9810d02dd3db62478f6c9f03187c1af8634859f0b3c07680ac814f029c0eb4f7f9efe0f0a1fec23707f93dfe174855c9efb1c3c2ba4f7b861a0f0a7bcc3771eef04d41984f7584d60cba7b9c13d06de0cc20a8c107035d052e0a8801502953dc625f84d89edf0df431a4f6d87a210521fec55d0ab20f0c17483bc87eb0fd400c83fc9ed703bc0564f698d7e0c927b3c37f0c693d9625f84da9ec71c3c2b94f61897e13727afc36f066d3d7618b83328e671ccc3164f5b89e63d667a984ce9eaf08c41de4f55887a14727a9c6f70e7218aa7a8c31107853d3e398862a9e9b08342a8456387ba15ca2b0c5630ac200b27a5c4f90c553d2625f851c9e8f183c28e4f458c563d0e36783ae843f08bc10f80d49e83126c0ff855a9e7f050c19a4f3d826e136a79dc6f10d5a0b2279cc271065d3cde1c183ae9e6b02240418f33894a115223fc08908fe19aa789ce6b01aa022c0e94ed981f23c4a227c4091db201da01ec0db089e00f43324dc19e62371c2138dc09e63106c2108dc28c070bac301848d0bd13cbe046852f0a56035400d81b09e5b030405f8ef50aca17aa089c113035d3cae0f2833b02bd3a2606f82dd04923a22794c10703d6071c0d741b3835e06cc08a851c9e4f07bc1214f2583f205a2776c56d1dd93c8e245853e8d4b18f41d142b384920b7415986a50d3e0cec74241a9820206a2790c6230c7d0f561ea83d30c313c7e19d80ff1d0a19fc0af4ee389121052364c2cf1dc5078e36481e2986b0aac61a4e8d848e3a94746827e9e3b0c5c1974f1b80ce07e406a4f198aa6090a78bc0d71e2b00c40394f138aa60902788c1fd07390ba617481fd1dbd39360fe8e4c9e1f05240a88109065d3c36082816e9e170f341fd4eff89323bfa784c4950829393617a8e4c9e0f12542094f059d66084a781c3c91e0312542064eff8c7a3bd277cc4891df13bf619c839c9df712242064e55864a1adc36683ac801f058472a800e86ab181407583549df30f242064ef780560fe277ac2f50bd93bc601382769d9b3bc41ce4e89858600c474442b19d9a0ac2779c1f902d93bc617a863e9dc711ac0564ecf83f23b2e08281669d9318f417a83a49d83009c087833104ed3aa617a839c9d4f15fc1fd4ea38cbe01ca74cc0ef08d202b2748c3c907f53a261588ecd00e50f361e783cd0c31) (ReplayFast.packedGroup 6 0xa025edc06900ca307c16b806b18aa112c065805b003a172c2e185b508d6316c15b8bd708f62f6a3bbc44f102a119c1528553019601ac0338065003a2ff45fa8c0902f60aa461485c30b6a11ac15b8bd30ffe1d441b9877697fb154c033806508322fcc60381db0552309c071806500d2306c16b8c130896032c02d801d0b96170c2da846b18920adc5e8847b0ffe00ec3324bdb8ffe19923c5c0cb00ca007415f82b50ffe2f2c1608bcc8eef1ddc1bf878b177f39e419347ff85860b1c60747cf8ffe1f3c17d8780902b01940358c5718c61064627841d18be203606680bb0fd718143d1c467096d174616186648b97033405d860508ba12da227c44f09521d7440b80cd019201ac034880d083e10843d187eb102218ac39887370e1e0e842e58bbf0a7e18842ca85c70ba217d440a4bbf8b3234b2406c06517b62e3a3f5c4070fed1e8e20d841f019a02ec0348e0d1b3a206c5df84ba889f12a43ae8817019a02ec03580650f46113c3f5850918aa381c21283e71c2a3204406444f8f460334064806b17b6386c22784d88f4712a43a58755019201ac033806517fa126c5cb8bdb18aa378470d8d29054a03843af82a91b8e0b5c0e68d690f46076c38687190ec63b4419c847906f237f47648e1c839b032405d806b032608f412181b9039a0ea43a08cb09903167425d4bfd89521d7440b83dd17b610ac3718be38e6e18aa5edc4a90eba2f8c40b4b9780d601a46d090111b3d1d7e6c684291b151d563aa806b00ca2f843af8b8999be10a4670475f80ca01ac3aa8be119c6019c65c80cd01762e242a98ce1033605f42138cdb0ec213c43af8f6517b62e5c2348be98c0a12da5cbc06b197e33140e78b9718cd2e2625480cd01761d7440b84bb0b3220445c48be389fa1fda5c4c75d102e18ac39786b91cee1fda3aacb890eaa400c5cc4bbf8b0616644084b998842107c67247559712106c210841f19ce2e6406680c900d601a403380650aa633746658cbb198e066c0bc8ffd177e3d9426d85410c1e184c30b85950c7a33641ab8754977f007c008859707f52e5e0de874e971b05ec272876097172f9420e8be290473d4c26845cb87ba15ec2b9880c8953150c2549003031201945c644a9831212a42108e650b95098e123803501ba05e4039865d064e192c2b98262903b0aa46e447e385020ce471045cb895210843f185cb03121d7406680bb00d2207469684bb1b460a946c78035048e0aa46e480df05ae208c3b480731d1a0de41b3865b1c423a54140482380d2368c16b80671a56032405d817102f235bc11e8243037207341d4873f19652076254875d0b3220742038800903738347eb8e1089531d742548189019a02ec0358fd51c291f8e3f1806b172d1f8e0c48421200633922e5c189019a02ec03580690fc636646f08ded083612ec25a8fd71bb217c42258df308b6120c17185831bd20f1c2e547e38eba12a23d4c41b1bad1e6e00f80111d4d13a6318872f0d7213a23b6c76d1a6206fc645476d838206ec6404189893a10a40c4806b177d1d362ce83f88953143c27b8800893b06241f7c06500d62e2a0c4c4a70eba107420b8bfd104618c439886f303121fcc73187fe8313107c20e8065187212842538bfd0fc61d74411841d0c621cec36a8417083e127425483ef0311113e25f853887df1d34034806700ca016c5fc8c1f189a0fbc40d837906e60aa41528367089e1e6c6168c170f52097416b833b1d02076c1d741898eba129c5fe8823083a18c439c868709421f8c3a68417083e127425480c9017601a4032876d0312307c62683ef0b460aa41528581185a305c16b82470e3a07940ed8c45181a080e1da8242831301a4033806517d62fcc0c483ef0406168c15482a50b022fb45f48fc1848e3fea25ec4bd0c612ff620b841f083a01943ea8c4c886b0f1c21a4bdb8192006c0db47a180d2019460f805b18ca403c1718fc08c6f01a40328c1f00ce2fe431186370c4218ec80787a118892f263988bc78d6e0c925c4c06517112f165e38bdd178a06f45ed4bc7978e2f240df8bfc978f07040dd8bc6a01b09742bc47d5803e00442dd857d07f11f466a88c32889f1f4425387d4801b0034002844ea0170f9c2b94fb389a21bd67d986f4a01316843ff500182b205543364d51883e10946ea47a7803e00442be83fa8f430cec3d34765824213523aed00d20021d943ae87d720160dec1b487a08faf01ac0328c63083e386a3d0c0c90176090c03380650b3616843b68d510f462fe460687a102ba0cec6228ec9201e1ff23d1c06b00ce107c69481791ad11db63b184a70ecd1d768069001019202ec033875d20120dec1b482430eda1e8c67c815d0fad4036800837f201940063b287d906fe402c31a861b20022fec21487daa0031f5c20e9000a02301ac0348065083a10a460e4d199c7215ca3b2cd1906fe1d92807c06b00ca31942c18c549c43032403580671a56385419d85831c023b247104765a01e346406680c9017601ac034806700ca090c15482a50b36168425d87d918ba34ac6d18e151b1e35bc6e481790eda0b5c3a28765080a1c626a8c06900ce019460f8d0702f235423ecd0110fb21fdc28887d68fb313ec27f87d8a0231d8c3ae84f70ec1403e1bd8d1897f701ac033806518c62fec2728c569a3301948058c3b20163462696c06700d6))) (q (ReplayFast.packedGroup 6 0x118c6a382a9011211cc69c8eab05ae39fa3b3c1db0cad1d4634481008e9f019c1f7803702fe019408b875103361a040eb874e8ea301ac01b83ef0ea207044068cab084e32c23a8c1b90176004423580aa8e97138c3b041898a9206223a4c7f51eca1f9238cc039037e049234cc4e309ee13f43ae88168d03033405d846b17b612da339c33b0e19195e0bc85279e0a01ca23ec2c7013511de273876084c71a0c34c85268407080c61984271ba9080e21084191861073620d8dd8807b195c2664037806e1494034806700ca1d5401e86930eee073423b848108fa30b462e8bf9183e039c16b84e70e920a943398c171d16091c13f833b188a155406480bb04c6064c101447d88ee1494032841d09c215543ec87f703261daa23bc06b00ca14940338c5318aa2fd42a284e30aaa1fda0e6c6930a4a01ac033847d039a10a4693817d09c61d841bf81931002155c28787f6839b01ac5cb852500ce38546e38d2908ee0b5c152875f0aaa07346b485490e961c6223ec421083e2f0201ec0670ed200f420d842108fa172e4068d2488fb00dc01e87550ed21a0420d842108fa079c210841b019a02ec02d8605096e112c4068f3101be000c0378179054a35946c4835517fa32b223ec069101a367201ec76900d601a401e8da1084e20346cd403d8ed201ac033803d1a52109c4068d22807b1d543b4806b007a20346e0403d806e079c3b480cd019602ec035805b003a0b5c3a8817d02f235a44068e070c0a0d542e584b70b8632c470985b508fa0adc01e875b858636ca3a8c2d70ed2037c01b81e70d02400c2928ed10ea2138c3b0837f06e620045df87948ea301ac6708dfd0ab2064c1da875b0c0a033405d84b70b861fac3b340038902016c0f384e70e92037c16b866b1d3a196c00180728d031da401b80cd017601ac033868109763f5c3a884211a22138c3d1475180d601a40338de11a2e36646f984e70b0616643fe46818ed201ac3aa86810ea23782340c06b006e032c064806900ce01942108db71a22364c06f81e702fa138c16b86811da21d8419c8dcf034208dc1ce476980d601943b4878100ca2e3a3c0c0370eaa181406680cb017601ac03380650022007425b87ff18522fd427185c30b6a11ac3c087cf056e1fcc5e947ff8176033425b806509c210644068c2700ca032c008801d0b8616d423587810f9e0adc5e887f39dd21ffa3d1c0cd017612ec3fb85f10a1e4024400477780d61ddc5cc8b888eef01ac0328b8b17c11dae2a38c0a8eab01ac03282a90d261d543b4cc33187210644068c308eab1a4c03587511bc2109c4068dd48ea31a4c20d8421101a3762349c06b102a199633284210cd3107c6f646659bc217462148dde84c7019c0328c0d18ba2fe42a484e70fed00de3348037083e108413185d1055237b22e8c41b08422034227c2a91bb1098e33480370eaa098c22744a984921c7223fc25d065238e42bc426384c6108420d80cd019602ec034806700b600744068e0f1a4a367479885530c0a172c06f82d71aca12dc70581db0896170c2da846b08f60adc65685d11b5d098e210841b083e01a4033805b003e00446d18e0d1bda34ac6e4855d054a037c0c9857d1b1e0fe401a844b0b8611b465982c717d22ff201bc755089e19a40358067003e004401b8263084e10a47028ddf1a4e0a940be855d1b16064c154857d1b8a0fe42e1846d0ea20b1c6574263972e01ac033805b003e00446f08d291c2a10940708e07054a15746c68193006a15f415483f91b8e112c23085c308da0b5c7098cb108e6199201bc66900ce01ac3498d29089e1ddc2a98d6902f203746f084a904c6381c01b807300ce01ac69485531ad2076c0bc80dd00d2368406680cb019202ec02d801f0cb619843268213042e06e41d482a91b8e0b5c38683ab067237f41d28ec90a563cbc70e8d4b08fe06f47098cb108be111a131c06700d61a4c694844f0cd21ddc2a98d6900d236846f0849b07ba0a942158d8d0dc21c3c35b82628d27113c33487770aa6019c032869303423ffc3b084fd0ed218d430d876a8e9b1d3425b46938c0a19a4213844f0eee154c254806b0f46358c34982a91b811a4e03580671a46076c0bc80dd00d2366c05d80cd096e1c3419c833b1bee1fcc1d482170d2611ac32f8f1519551fce06580c90739174601885d08f4702ec06687a28fd70bec3a847cd8f9a0bec3f9470b81be01ac0348d73192e00d41638ea30e151dde06680bb00d6386c21384291c121fac70b4669889e1d5403580650eee20543348c55172e314c2118c4700ca01ac1528c1500ce2fd4629805b003e00442ae81930afa0aa41fc8c290896118423685c301ce0b5c6288bd308e600ec332c2c717d21992334c81500ca01a4033805b003e00445ea8bf9183e317420b8c4d054a305c123855d032615f415483f9185a112c23685c301ce0b5c5eb803b058e19a45f4c75102b61e025eac81500ca019c20e841917ee312c27280650196007c008801d0afa0aa41fc8c2b08da170c2da878118462f5240ac06b00ca30cc61c841d186d1dde227881500d6019c03285530eee30cc5f78c39180606845c647778eee02ec0668be897b700442de8f6a8eef113c40a855300ce019423382a50eee2fe46068c17189a076c02182a9185a038c5ed4bfd85ae091c16386698cca026c20286690d3e) (q (ReplayFast.packedGroup 6 0x16c1548c2d05ae038c05b8e9d0c9a139c5fd803909763f5c2f887a08073032c06480bb00ca150c10b8213075206e40dd83a51e5e2ffa00dc74503b6019407f805b06aa3a6c071827a80030074092809b006e019401c8c5d082e11d4626835500d60ac400d80ff00ca016c0af8e9b0cf6020c04480010cee2f5c62d84630e15006e131806500723174064801b03ce07840ad87d717fe14ac0db415b80ca026c01c8c5d082e313401b8117019a03240f387d70f4e3d942a0406b80ca026c01c8c5d04c6049401b80ff003a11d40ad8069183e032c06480bb06720cec62283a50aaa3b240358f2f17fe02143aa81e1185a019463280e70be61e82035c0c90672049401b80ff003a019401c8c5d013611d40ad80cb00d2307c19d8c45074a098c20b8c4d0aaa18dc764811700d608ac7fe85950f4e184c26d4263824a026c01c803701fe00740328c5d08ea056c06580c90602311477e8125013600e40328c5d006e03fc00e847502b60ac406480bb0482098c121835500b63a6c0f3849d06ce1e921aac06900ca307c16b827a85630194158430180ca032405d815b0482098c0348c1f00b60b8419d81e51d360ac6073827b855230b2131c083010a2f5c0e48bfe82b701a40328c1f00b60ee41da8c2d188a0b5c073833b03ca3a6c3a283630e8d00e604d8037003a400c07f80650a86154c63181e70902139c13182ca803b0194092809b006e045c06480bb02e205cc606801d189a105c62e80390486154c26f8c6309ce1f941f183e70fba16fc3fd4039822e400c26f8526803b00dc08b812500ca05cc6068069183e019c00f8011003a00e41dc83b5185a311419d87a70afa136c1fc860f0c2e170c23683571dd21e2c3bc40398136019401b812502e205cc606880d18ba11d40348c1f019202ec02d801f002208ec0dc82a90faa15f461683f905ae039c2e1844b08da1f3c5eb815b010600e434d4125806e0194092827b02ea05dc61c427b8136019c0328bef0842345a092c1250d25049e3658be2824b033405d8fd5024e049404d8037022e019c03285531872067c61d84e10ec1049e0328067024a2fbc04d8037022e06646018b8d1871049609280dd01be035c04d841f024e36e464e83551aa5049e09280d70136106c21080cd01761a4c30584b7194a11a46ec4125806e00cc039865d056209ec09380370136107c0338d1501fe19dc33380330192007c00d801107120fdc38584c91946049438c81b906010e26064801b0896118c6518099037206fc180c1af1a7d049e01b809b083e019c68a80ff00d2365c32e86770cb600cc00f80111bce02241e383891b021e6c2bf84c907f2049c19187ca84f70ac413d809b0842019c68b809b0842019404d8037022e019c0cf90030aa611dc6f8427b8cb619e432e80370066026c210811700d2019c032805b03321d141808d5d1a2e366432b871303b603fc6f4847b078e09ea180c065006e045c03381990e8a196c33c865d0136107c019806900b6356c68a8d970e26076c07f816107fe100c13dc27b0c8d0b2e0f384e702c109ee13d866a8563026c20d84211bb1026e1f7803700ce01ac04d8d1102ea0ac403281170cca37840cf90030aa61d2c6f1409b85620fbc01b80cd017601ac033801f00220aa4165809b1f22371c2148dc50e9a01ac1aa8c9f01ae00cc22583010cba01ca180c0d700d6019c68580691b2200cc00d866701320a940dc81bf1af234e43b48e8d1f420cec6df409b85960ac401b83ef00660c040ba80ff01360d545cb8eab0cba19dc236870b8176007c00880ab07ee06e43b34657803e004422d853b1eca0fda04dc30102ea037c019806b0cae2e5c755865b0cba19e4333864b054a1d7c04d8caf085232c204dc247003e004404d82c7089609842b883f88caf033405d801f00221d3422580ff02ea037c019806b01960324039865b0cba19e433382a50e160b5c795809b1952324c1da8efd1d19026e035801d013611f415f82c30cae399c6ba430181be00cc03580671a5210a40c18d2700e6197433186670d6a0d5463a83010896026c16382a519fd0c06033806b00d2341416b80cd0176007c00884b707f217c42bf8301058e33fa1aac0cd06a9195e035806719fe361c07f8f2a85970fbc03580370562195c165471182ea1d5a340c2fb0761195e154806b022e033406580bb003a370480184df0d02181425b85bf0b8616d415b85270f9e195c3c3877f0d330f9c2788e068caf01ac3e684f10eb632c2293c23704620db43a942cb859610a42138e048597381c2128e1485630ac40358ba685630fbc03580670e9e0ac4165852703b6349c2148d288a4f0fbc01b817f01ba00cc035806900ce149c6cf8d271b8a03fc755865b0cae19e42a187110d323852293c3ef006e05fc06e80330312149a3b3c4c902490b2e15883ef01ba00dc019806b00ce0b2c0c482a90ece34420c4c543031111ce0ed82de85971d3c03582a91bbd0ac63a783ef006e05fc06e80bb00d601a40338011037207040dd84731b3e349c6578d4903b602a415f876b059a0b2c6c58db11d4a091c16e82b08ed7006c033806b1a4e01a46cf87691da23e846fd4473803606e4064803707de10940d784728ed301ac00d82d705c23e846df4473837606e40bf80dd00d602ec034806700b600443b68d371a7633ac6a280ab03b6) (ReplayFast.packedGroup 6 0x3ac056465385f6194a3dec5050a121434443474b9642143c56343ef8e960fbc2e587bc80371d2c1f787991152006c589474b8f861d2c3df47c396162c7c27e8abe8f7f2b642788b468f7b2c4c27b8ac48f77129425389aa8f7304dc738825303a91e9e27c89ae8f4b124429f47a38f46212427d89ae8f47144427b884c8f431e844278501138d1e8628984f910991e7642184fb12e11e6e45e84fb167d1e6628984f90a1e22123cbc0b90186090c7dc47958f2a140428a8aca8f2b221c27e88ae8f23023404581d48f1f13e428988b28f1707440ea80eb04851e2627c850f15a11e1e11683be8ebb04dc3ae47858b8e17da3c1c2fb0bed1e0637e8e688eff04dc26f477d89f2143c56645698c4a15a430c42b785de0ada3bdc4a10a951de62878e328eef13f45a1476b9a320c9a3b4c4bf09b23d943b3c3cb0ec701541fc476187ba045c26e46538ca618b23afcfcd0e291d7611481d6899f0484267475b8a060f9c266475787d23d8a3aac0eb01511d4e08e88568e9f0c441dd474d8c4a0d4a3a5c4f30a122b2a37cc0cf0475049637c81248e93186c31f474784ba2e723a2c25d0f8615da396cbb10aed1c7e12e83248e37183c28f47198a0a1c4e1f48feb0c5515be243855487b30f642b7403d807a18aa388c123177d1c2e24384488bcf0c9c2f386bc8e030fa400146f191b213fc56f46ef8b2a168a376c209040a230222ac45512191b9e3738ad50a2a2302373c50f0a262222367c361069d1b2608381468d5b3ca42ac46ab8a1e13f45a246a980021f6a34dc1f507451a5601480190299086e10d80d489a7134c349c6f70e2919fe31085948cef13cc2848acc8ccb13c45a9465781f212ea31bcbc90c61179e37b84d28bcb334c5ef45cd8246048441943b98a0e0ee22e5c4f90a1e2af22dcc3e71fd516a6367862c8a4f3e6c61c44d5801a068224ec0cf048511f61f38e6288ef166c54644698a0613bc566446389e63f1222bc1eb01a911561038878889f08240e142ed89ee2c3a127c24f05da0af21ffc61b0c850fde083814e87df140c28284ef159d0ee628184ef11090e9637c84d48713046c43143578a263d121aac1051d810ca606d871e8627079478f430181be1c6a164c03b08f9062e0f6818a856307e476a428583e23b62131c0ef0d9102de0fb80b6842704d47f1408585da38da01cc0850b6200e43df4115809e09da044c5990829001e2c18006810b00e408a82130112020c043881f010a16e440c825d05921aa435583130dde115c40383dd07d21fc425f8262810b207c2de8788807304541428039010a201a124c4a50a9500e614281150426022404180870b6e16cc1588783100a00e412e83e90592092422b42b1822a021414240398b6616dc04180870f0620143f4825d1e7600e2124c6ad0de102161098301056100e604480830426115424d845707ba3cd412485b7010a021c2ae84df09b207c473e84bf0072320c2d48c7c860314ac3e34285822a084c0448083050a3cd422a824909361552158c2491e6a0a1637886ad05621eec2d98083010e1ee4142877a856316dc3dd428584ba0b2213dc25d1c65092610980890106021c40985b70b661e14407825d05921aa435583130dde115c1ee83e90fda0924131c4dd022e0ca2124c4bf1005085e118855a8427084c2d985bf0fc1084e10987df0b6a2062109c217042616dc2e187e0842f021c041825d05921ef435442138efa16d43c4412582423eea08ac1250f1e04543ce82170f2e0f9410942178b661e62109c0890106128c22a86ed0e0215ca0c4c4d902b7183c31a41258f2216d43cc41158b621e62066c3930dd1032e30b8352801b05b478681a2800f003400340c984920a1205dc4f309d902de08a8694813719fc0b1406b848e0b8413f4069897e147a033c1f702a101962b4802c80b716347f94039838e38b201bc3a31e420e7200fc10d0e5900762f280d30bcd006e27a84fb0a022c7a008c04b0101000e7f5862c8003000404d80030842019c20f8d2b0836172a001c06700ca2fe420e841917ee20345f94001806e03fc092809b022e01a40008421083e05d400880031b46006c3b882a91b92037c75582d70cb619e474a82a51b1e3a34123833905020b2c7108e1e8037004404d8001083e1084001803702ea049423b8e1f0aba20740348da302ea03fc06f8eab05ae196c33c8e95054a3cac6c78e011d1a091c1da87e2800700dc000800300ca045c033819b0e21000e40680110aa600dc00081750136106c21080691b3a383c22780031e61004601b800102ea026c0928011003a139c00d401d80221d743e04011819a02ec00884bb0be200dc00081750136107c20d842100d2182c00e8f311b3a206c75582d70906160c32d86e70b99007640680118136000420f84210836383401b8117019a032400f8011003a101c2738e1f0c5614e439c8f650dfe0fec2a585971021007601b800102ea026c20f8421022e019c03287f70ec218c40cd873903fe1bfc2a8401b90020dfc3b04001806e00040bb809b09ca049408b876106fe20042848748800300dc04d811700ce019400e80010336006c2018760803700740328037022e019c000819b0e8a30340348c1f024a026c00d83390676311401c8065006e045c033819b181a31740c4855d0ec500e60ed806900ca307c07f80cd0176)))) (q (q (ReplayFast.packedGroup 6 0x36d6118855893bf0aac1e1491985220aba402c2371009066e0cd82ad033923ae48c812111d5272e4e58121116922c628688b091ab235409089de9b670db43a74db1873605a25e9c35106a607e45e9816880cf148c033851c9b5f0bec2fb83ad0b8e3f6a6d4c0171ded3696078823c9b3f128c2fc4c818932320262dc05d00be018c5fa4045808a316a697c05509b1042e083810b0a3d33161ad8f1c99870b8414140078906001a65fc01d0bd212643214c8985e20af263fc4890825319e63e864283830dec1e041bf8aaa03e42ac41bb838206fc0dd8c88838331fc0e08d2e8f5f32fc633478d8f5e048c3c64cbd997a06f46614cbf998a06f465f47238e4617e26c8d007030a05e468b4d0d804e35ca5f6cbed030a05e46864bed97da05ec6164d8b804e051a6c4c02507f1361e01880969af7094415a4d7785860b5417f4d738afe33fa6b2c2511ccd11ee1e3847b0811358e05e80d1096d351600a8d449aa700a400a85b50b660fe26a4c1f7035d351e0fd816c9a8b00a41fc4d3f805600a419083cc921f0b54181482f9b260cec6e7478b925220bc106890e83e71e2c0f681d0821b04340f94d39808e053269bc0f1048534c624284790a9534b61bc874e9a4b14ac28f4d238a5215bc28e4d19827a0cda685c229100933fe02b827699d72e9c01681290661339e0a18e7499c7050c7b24cdf89460f945d1c5f5174615ca3eec3170fb9336e71584d899b3111428e4cd386b239d2665c3591e39331e02b8bf6998307ac0d74cbb83ce138c0b04cb99b320cec6e94caf80021eaa3e3c3830f8d01d606e82111d6601d2656c3790341193e08b8bbe80d7091c327806a8593036c164418b820a062a1b5c61f06d532ae02f90009953017c74d400580e600141404ca3974e3de2399c0470101178e31085e30c81180e30186448e471ccc3914ca182de327618d83308d171a2c0804c9b85f61c848064c97847231f264acf430c59320e08d8fc299030bac7ce4c7d872e0e5406a4c658a56156a631ccd5187205d468b45eb817e03042f54c5f9b76360c65287411b3105960b2835298b703a40564ad189e62b4262bc23103ad31460fe83a2989f12fc26181b6989302fc24e4c3b83d606da615c1d703a6041c0d34c2980aa05323ccc137045615640e780b709b509d613a879892ff0c5c7c3479d8f3a25fa613ccc1180640145ef4c239b5a36ec1618ca497ef02445fb4c15982636a465082c51af5304e60982c1058e326a609cc95058635da603c13504850b9e17382b483e707cc0b44bfd83e604340b34bfb83ea06da5fbc3cb0059172e2e58a2b0a12292a2e5c5050b952fce06982b497cb2fcc6638be502f232ea0b0c0ff02c12fce0b98bf902fe33e20b9c17302ea30325f4c3531e4a0d4240dc0bd10352f8e17a85ee97c3318c6da8dcb060236923e6c4c7035a2f843e6852297c3147428f8449035a394a5edc1ab0a3d1c3668b8c391b7636643868d5c8f3338ec5d3879897ab18945cb86188f3304b419847958f321e525e9c35317a3044430c4bc9817e02f41d14bb1825a00b25d3c319063600b25cbc31d172d01460288e98973307ec0d04b97863e00b25c7c48b09692e365c688830a262afa5c6c50d0a0a221a5c5c4a10aa12dde0a18336825f38ac016812f09b52b96572874b97161d2a59bc135066d2b965728b370a062dda5c5c5090a0a2b6a5c4c4a31c451f666e98dbb075635721dcc3b90fb10426084810b0c312d8e06080d10485089e18f83508437089c10d49bf89422d8a04fc21f01aa027c4df4b6387c6140c706495592d6255427f883c967f2d8c59f850b09e222da5b1cb15115613fc5634b3f95a213d44484b1f898a11224facedb077d1bc63788b52935f13fc46c48a593ea22924d5c9af1356142c27a8ace95ab2b8427e8b549597212c28a89ac913f142428a889e91671454459478580421e12564cac909e6143441d4ac992c2140441c46778cee2b0427e8b0e957314242798ac893eb27d445984f1111527d628584f51599229658788a509fe2b024d7cb13115213fc56249ab911e13c445a48bd93ea21ec0ae8a9e824f049c7ef48af9f060742456c5550aba14bc10f487987921042421c36d1ea120ce0ae840709d9207e403832e903b0f740014785802605343c8471f85f6097438f8e550d760e0c1d08784903703042a04817895e12ac06a48158c362d8a409c70f1fbd01962b380648ad315a4016481187d61372407c4f90a0a2582406c4f90a2622b2403c26704de00b2402c3791ea1200e1f48af290030f94001430b8baa0c2c3c380d48ff70fa41f38ab88fbb0d7c3fd47218e2e1c3c36a8721075a1f742fb47ff82420c9a372c6e50e291ff62778fca8ff7050c19843b185f60ec21b5c36b0c691fde7148f7d0e411fd617d872b8e5617e23c2c7851cdd1a1635b86848fe739bc24c83fe8fe314cc21c85208a73124429c47ed8b4217123f5c3cd07f115e634985788fd307440e9804d02991f9609083a48fc71c241d08e288fb31f6455e84fb11051f6e3ed8acb09ea221a3d2c7a50a451f8628589b08fbf188432047dd8b8e0e0c73747db89e2142c45747d989ee144444f47d7829a1efa394c6ff0e511f563df805103a9049609081248f9f030429f47cd892211223e5c3e31cc51f1e2928642876308341d847c38242223a3dfc1d103aa) (q (ReplayFast.packedGroup 6 0x26c13f411383ea044a68ec0d7000d320605e80d109752f662b584450b5d169e30985a70a452b3e0f6816e80e719046408642806700cc06e817f00e5270e07d84ba937b1e5456c84fb111d1aa63548964935b185c26084c3100e3cfa48dc795116a2b3c2888b46909f13842718d1c90973aac2ca48498d6e1d0a3f0c84912361f844de48499092213c281884a9237144428389ac8ca312942fc42c985923a8432847c7802636223a1c7050d9a08343e3874291ff3d4c3ad47c78f8e153208dc8f70236217a475c17b17b122a604582d28b9b1734707891b02362712136c0290032053a132c26504da00b21c4c8a90712211a454c11b023a264242ac85511d6047408d89c290ab22a4418812310a9209e106820511fd0e261c488fb0242209a1c4c1230711336e4cc89030246293a127c299049e0b4a09dc6110c2e386a087c10f1c2d04ae095813b0059227e2b2889e859703e416542e583d20b9213fc2e104fd10ee21d8dca9977036c6bb4c7183b631c2629c1f11e311f3601387cc98970dcc6eb480d82ee32ea0d8c1c703611f3600a87cc8f3720343cd4355802a0d520b9c17702e526ae3ed89aa988f0f241e984dc8a73146c29c467d828e052c02a8f70832b06546f340098cfa1a7c0048f2a971b0b0c6c341a780a600b40d3827707da336a331c2ab1b750e2e243866285cb0b941c54741983e305c5eb87411859025e06d8f85012d120e17184828197183c06541bf837e2e34210841d0832312a0dfc1bf188e109c2118c52988f38142148c46837f06fc70347d18fa2377a712c60d0c2a39fa3fec6310e621c3c7e187610ae51b963728e248d271ff43498fce8fc71f8c2a84db186c220da343c15d0d0d33ee187822d078531be721848b017a14fa353c1f10d4d2c2e1bf8e46957f05a41b5816e88fb1bd423e4abd8e4e0dac0b481050222136a393cfef1e1a136a36ccf7f1ead1b3e145828f0bd119e62e38f950c59102e14786ce8597123471641bf9caa38520b1c52b0e91020e0df84b70aa9002e06b803100e6196c33c86d9010601740f384810596139c74b800b02c609f420544838906160c393435d86ba33ac09c8e74836706cc29048a18a66177431f489f8bae16bc2db8084910b188c1a88db106a5143658a850d116d0bc617885ec8fb71f6c27e889e8fb71f6c280850d15791f6e44184f311090ee61dc87db157e228427f8b0a98d733ec6358c6e9d830c841ea4eb182ba061a13cc279069d0bce15782f305212f8e1ba8d16978f0dc44b8c32f0c2218d24b0c61b1edd0116022819892a70e4c14948379d62190a3fdc2331d911aa63fd85050d5220dc2778970906f141c41b837f1c8e25623fdc9530d53140c27b89608d4b09745e3434385ea07f431e8343074d17f63fd8ac307ca2ba21a1c6a91d8218f40e986a503ae041c04680b717c618942fe861906863b2618783c28d5318f435446a585ea07f43524be38c7a126477f85b117c517f60328f2d008e17f42ff80fc9d8f05e40bd8bd69d833edc726447382f211ca75ac4bf087a019c26e4eb38c4214bc2f0863e9d630ef41dd8c810c8106d60d781b503ee1472684c0550d2a0fea67dc09318d633ec1638d089d570f542064ea7802e009c0a44ea585e63c4237cc0bf0df102be07580ae9d47173c0664e9d86de0cba74dc6210c853a6676686429d1f28ac1068a10888f121c2234c1186e604f426d86170982130c6084e8d86ea3dd22b4c31712fe15a20d8c10703d606c2740c04d01551a1618d816a830f046c0c38685064d39fe1ea84109cf314b45ed4c4d8b7a313273bc373166d39c625285f49cb70fc426e4cb79996014c6694333862e0d7409c83328d0f18c40c386870e71318e1358cc485270c5c665835905260eea5efc0290032051a29cc1f70a71060e6318bdf196e060c5f74bdf82fa05dc5ef4e55971a109462a4e3b8e9e168a2afc5650abe168a254c08305aa0b0c74042dd85ba12a2677cd9119dd38e62798fca915f22bc0cc4e3783fa14fa139c273028a0cd2716c2f51f3d388e07f833b00d5057e0af8e8f1d4919d62c68f988cc7116c25b4077848e00d403b82610cea198a710c0fb1c4109fe19d827e8813120c2c184089c430bac75a4e1f8032020270dc2510579385e0fc816e97a3043c5e84e13879a3e22004c00904fd01de07080768953021c254458b9cb60a0a2c3c58b0b0d317626d8f3d02a131362dd8f68971b2e34626841f1c192e3620b841b18b91ef65c687bd0a2a143c4504cfd865e39d40298148963714342898b1a99df3574601817d19dd32d60be8183030a32d2638c0dd1d6131ae63582c5058231c2635cc6b058633f2707c5cd1155382e0f681689c1303fc65448ed80aa053a3a9c2230ab117362e6875311d9379e07a87329823201c1994bcf802e00ac1fd47f982861e423f7c1350f211f9e3f384f30a0a1fe23f3c7e709f21fba404c5b310112f36252855088b3025422c47af8116023411481d28edb1db43d74bcb979a30445e582c1179d304616182c51821308606280c303520e72607c0c7018a02440478fc8979b2f3460782c718410c8601580290641375e1358b369b9700a42628d498a46352428e4dc5887214a428e411982320c9a2c2c0f1009109e613c85849b7f3b1c1814db9848e0c92396c72d08b1117e22f80ef090e12da426c50d1099) (ReplayFast.packedGroup 6 0x246e6578c7c922f32bc64b48f7995e328a456ccaf19d5086e657821a90bf32bc5fb4275995e09d2097ccaf025d21266578ba6902f32bc40b481f995e2e5a04fccaf013d0c2e657830a900f32bc403421f995e087a408ccaf1e251f766578e4c85d332bc17447ad995e3b7a06accaf01a91e066578e2a8ef30fa44404753995e22b2304c52b1a4a2c7c29044b1995e14ac7df82170c1212c42568c7d1d711d0e65780d11ac6245a368c6230da11c8e29584eb0106183c6914707995e18847598c668e07045c7ae46fd857a322417786408da332bc1c98db08c9f188c4a945cf8aca175c2d745ab81de12da2d4c2090fc500b66578d8919b200b22a7c52b0c26183428e85ab08a5151e6578eec89d732bc2958fbf03ea114a25ec64f1ec908d611a8c6488a714ac31f4365995e207a13cc9bd1235054e0ae8ba0823728dc514815303fe046c1bb8a2a823728c42d88a310b6a046a0e0c3790781046e5198a230ef209e408d8a3506ca383c0e04365946e191429284528237046c5088a370c360ffc73785250b8e289c2758365049109e63bc811b142228dc13c85250c76289c22984bd09d713ec7b7885e897b150c25987790236284451b839313ce09e42928453144e288c51982490e0e1bf4734885f06fa2ed2229ca27102228d213cc7790a8612cc0a98bc30a8e2f020e0c5c70c563e4c7384153946e046c5088a3108a628d425e815307fe070451585b509661de413c83b517690d963948e7084f312cc3bc8ba8838332bc08d8a11146e054c7f089e70f5a28a45188453146a186c4508c6707fe3dbc11c885f144e3bcc7014153995e12f45148a37023628445188453146a186c45087ad0a5628ac0a989c304f201cc0e04279876e07065d485b50ef1054e5148a37144e14ac5158525097a114c51a811b142228c40a980cd13ce16d43bc854f12c21c1c3c0885e82a732bc5148a37144e14ac51585350a4a046c5088a3108a628d430d88a10f5a171c2eb85df0c7a28bc06a81c10466217c27d854d0e0e1bf43818e6909d6279c0a9836504f107062298a350236070450844bd88a6168451a4453946216c451b84bd1c7a12f451b8a31144e114c314863f0bae168a25ec5b31461114e5148a370a4a14ac25e8a2a875b0e4c7d7411b9462046c51a83ad0b6216dc519893f0b521a021d6c1ff1452046c51a8a31146e16c42da85b7146624fc17d872309361de46328a2a86ef14ac2ac4163827a3d9208dc11b131a28dc0b1835f86ee391a0b1c11b131a0ea4514885f02c63a3c1d68a2508a608fc5d2835f13ce289c0ae8b9b1a8e3e0c034445394520eb451284bf10be058c5158a37023626341d48a31028613743ee85b113ce1d4c51385b51aa61de4259815d1d862e7a1d6c163145628c42d9845282c728c40b185b7127d058e5148a370a56058c51885cf14660ffc1c185c705f60eb436883a10f05114e5168543099228c42d885b514461de425983f507d22ee208dc74308a628945158a37023628d430d88f710be141e090850710920c9a47bca3702362c2c51a47538c362f6c74c474382363a5c51a4453946e046c51a861b08a63d9c42f445388a628ac51b811b146a186c3a184fb144d114e51486b708a60c9a08dca2911ee28943a9885f023628ac28984531f8523de51884c911ee172c31587310de613342d98a2d07d216d451148f79f8e217c5148a370a56317409188f70456156262ecf5b144d1d4e5148a37144a12fc7178fc3144e13e4515852b1a4a1d4c62e4e2f94522894229c1171ec9046e6578e97146a28a451b852b14621eb442f8fc7144a12fc7a48a271eaa10cc22185011c5e288c7de8fc30e621b5408b811b0dd613741ee84530936245c2ad85df03fe3cdc3224e97995e28a451b852b0f5a186c0fa81628da71b4c2a84e7f8bae3fa261dcc3b03ad39560f581c7047538161f584d882bf037c0af4bb1995e04fc5d84bd197a205a268ec2e31a391a1e28086869aab0dbc11b83bc99db37846cc85831be51cb639683308433050c3968f3e842b1cb419a40b1843202c410a447d87ce11f2600cc0119da05f46aa4e0382ba2e6a0e7c0ad039d34860a184de89cb139469044bd89f212f265cccb91a2d37fe0a1896589ba185c19849078c3a18d2408c4f91cc91fee2b285d70cfd1f062728d1e8f5731f441b477186f21fea396c61709b51bbe14a86ee87fb04f41b78e7503521cb43b883fc8e5b3dcc30b813d0e5a13723bcc7791446129451947798942129c521472d86de04f4159813d1ebe015c1b78e7503523dcc18d89650e5a1de4000c02d00021eaa3bcc13d1ebe015c7b9831b0c2e20441e583ed1c0a3524534472d827a3d7c02b83dd1c060dbc73a81a91ee618447b782570636185c4b28779129a1f040168a35102238145228907094202543964779827a3d7c3bc8dff1c1f13e451347ab8f5600b26ffc13d1bfe3d7a702c13d06de39d43df822903ae01167c180448ef3095c3bc4e03827a3d945334dff84ae38ca4b2c3191ee5203e407896d09e625926efc1fd1fd20e7a22bc08d08ad375e31f83a69b97030c1d1497f9c2a17cc6e344e589ca139c2718dfc89cb37fc2728e0289c31384688435d812225fc1ae4d89898e13140164d879be617cc6dd497f87ae25fa6bbc36f07810b2e2ae81f10aa907d632185590596155204dc1e50676))) (q (ReplayFast.packedGroup 6 0x136234ec6171dd1192e06b8b8c8227184408945b981f2314a1a3c0290f99043e1a3810e89530934733439b80c2388a0cec37f033901ae030806a8683036c2544281862e33f2003c2e3000d09d613a8e9e84c338d44a541f39dd607ca08fc5990b2e046c09d89990c621cec36a872f0d821cdc1d087310d6e16041cd85b9155e2d3440c8a07119e2dec31b815d0416047c19f8341070a0e1c6dc82810e3a1a7424f864b1c5209822dcc13b0236266471a894b0b8618c4398870f0ffa15cc25f83e515e5117e486882d041a249a0e6c1cd18710e6e7e18998867b015478743059dd632740b540ab8b8602aa139c7cb1675093e307884a82770e6c09d859706e609ac68c824f0c52046c1f785b8849f0e6c09d8c4b06e63dd45478611022629aa09dc39b023609cc2e1826b06da3224186813b0f3e165c05583f5060a3c3a09dc04d008e093c15740ab861a32241b6826b16ee051409d824f015603ac1e1427384e6170c1cd427384e6165c3148db102350c167ba86150c2e0acc1358bb1027e04ec2cc824f0b260a741ed845f037d09ce1cd8273056605141358b771eea18442cb859918c6046c547833d02760c146e185c7151629fc66f8a409b8719046ef839c867b318c135824f051a163c74080bd073a190209dcf7504d60abc7fa8081067a02fc09d42738b2e18a408d82731b6326ac2dc45f39c1a370c2f98e1084e70e6c2cb826b151e18846d882731ee229aa6d8c32b042905461a9844901a2054470941138c2e044c692489387ce0f9444947eb8c4236c2139c2730fd50e6e2cb85990735372e1f383e5147119e633c811a87370e6c5454db180ca36c2062c0c51b952b4656887ab89fa142458a467989fa145445b439b951e0e6c76e811b0cee16e21cdc11b0d5616e408d867906b60a3c1cd86ab027a3d7412b8e3314fd0e6e18b862106a20e6c1a246798c4219e41b681a91daa1dc43d585e10c7e14cc5354ed58cf20db40d48ed51dfb1e545db4eed84de015419b48b38142075a3f1c4fd116519e631086790fc6046c355862b0e621c3c2dc813d14fe29ac2b18f608fc7188433c87e29b5f1cec36a8737074236ba33cc94b14d6287c17d867908a51f8e08d87951dda1e545358ce30fc516e653f862b0b72293a77bcceb100e0cda776ca7f149e23fc53b47e39296287c481886f14ee081425387e29dd30c646758e5b109122b61b988491159130e1b6861709863b7e26083649dbb2a3c3568a6a9db708c462b810703a522be1bc8229115d380e05e8e02915b22b401383649db30db436c4ed586da3932768c16b1dd6130c26d4e4d8c423acc72645ff834217fc70b4d5586e608dc6aa84d503f232b2766c48b091a3fa2761c26f02723d7a758c62109d53a8611b81a28c07180c1df4e2b891612346eb4c4d84122f322ffc1a3020a06820fbc0bd072e087462683bf03ee17fc3224b1b963638aa5e1c4df04a62f0a5d8ce9f04de099c5d84e9f865e0cdc09f884897632ec442483308ab708942ad4a2d863228b2022c37900893a5e1a98f64822714ac08940ed81da0e9c75c41138226190a73bc2711ced3a3e1f6831919d5011609b822903ae01140e84e6983ee14fa5cdcb9b035614ac74c4e4d906e1eac48b8ec89c7b2f542ab4e2f821205222eac3990baa1ba26a9c27119892e5e36c8d5291870ef42ac82e90ab9156e296855a917f33bc45f478b8f16081410488c2961b30e466a817f1ab9090606080d1048122c6311839b172d1c2e38588b1161938b67aa8b7c9c57230428288a29c4300540564e1380d212441a94e0f83160d3a701c21d03563da26e2c77d15ad0d4e25f8066868b0d141a94db18f0218623e7c0bd0f9d362625f86189a5f0e6406a4345862e0d140b48105066133ae0a28cea825734bc26d84d907d604aa697c4c10f0204ac1f884de959714fc0fb8522909b34bc26d44f3959613cc426450d8a1a13cc28088aa9ac312247554d538296335268fcfe1093203321d6c363075933ae09880008e17140427988a28ad31894147836702ca0ccc2b44165863e059221fc5290a3a371410b843f08861c2a199c26f0665336611c8ec8998f361c6f64caf840e2f32651c3791fa1325e0f786550479070611b81c0935b050c3fc89ad09b532261b682b295a32b4456346d984621ecc36c8db498fb17642ed80d498d7347c62281791ac1319e12882ba98bb081c27d8eb0979731ac0be8bca987732fc32041f583ea18fa356c4bf1eca349429586ac9823042c33e4bf7840a1a0201bc64503de00da5eac0c101a208ea5e1cf6509b6130c0ea4073876e01ca5d3c5470b5d2e861c98c2112352e7e2958c6508ba3d225cdcbfb036e2e5e298864288d71ecc050846b042e14bc29880d512360c1c75c41d59876075258fc1b703a528d62978531072a027a390c7210ae528ce1cc85e285131da47a4425585120952517c2a7115d07ce5fe81f286430c84755484b8c26185c4254a2d9d4e0cd24a9c30f12a5115e65784568f5732bc3d54a29995e36220faccaf03e90d76657835c935b32bc4d64073995e01ca132ccaf04c904ae657812a8db332bc36c4837995e20da0d3ccaf034d28966578c1080cb32bc0324569995e15a2511ccaf1d3d28466578e1293cf32bc66349bd995e38824c6ccaf1c5925866578bd48ac332bc2b04953995e3b7249fccaf18cd) (q (ReplayFast.packedGroup 6 0x2a6e1b682a11fa2002c4dfc5b5096526f620f8de08cd306fc51b460d80160a84739836d0776166c3068271114a19a4402c5b507e919a61b68469023518e657d8b07166626fc5ba453d9b42367420b8da2815f37843348c3880e70dc41e1400b80e602bc005884306da0dbe72b83368017002c0578a2d199601cc1b683058622166417942e38a4e046a151cc171b1e107c6c6410f80aa0fea057c00b00e602bc15185851ea102be1b6800b00e609ac2d089ab021e0c14302859d0b3209bc14a85bb0bf602bc1b7818305c50dbe1fa8149005210440e6c1bf0235043e421807281530dbc08783bc80170dbc039800b054e0cdc0c88f5080170dbc0398843062216641108a250016332c197831905e5002e08d80731086062c1968ec30ee209ac0548d2d1cc20a542d0880507de08842cc859d06220dbc0b885f1075226f41718f9905ea07340df8f0b07f60fd431c843b074e14f419c8be11872345c6f0800b19490b8e18885f107520b8a4dec36f02e20ea44de4a259cea2a6a4dec5f10c020b8a461c3ef0a4d2296467835f082522665128c1e86b3002c6f841cd983e368420f8da280e70734039836d054e22620e6c07306de0a9c155833703220f0a039c36d056e332c72e81a90c220c641ac81cd114a165c17988c300e62a3a452c1a906da26f42d18e4d170d073654f88a503990d6615b836d066e2a7c7878019067a229408b8bc706b2165c20885bf096606fc5608f5915bd2a7e15b8ccb03520db472e83190c222f1c1ac8597151e20dc17983b70bfd0d664de8a8c856f0ea41918271056d0a061ac8280953732840cf4a958bfe0ef215bc9bd056d2a1e1968129123d297e0148019029128c678783368cab195425b4a259b3a106c6d049ed817e27b2503c35f1902195425d49ed819e08f232fc36f0bfe35da002c0df05ae0bfc359865f0d3e00124dec6290276168a182c305062e09124b0c9bd1df61652493c40d037d0d1618b862506a20e4418b86250689247e2c883d51ca63aaa087c331021e066244cc337008e3c3a306c59b18fe226476184b309de18d406384870c1e1834456846707b50bce17983ba8fa3122c2ac47a9809202040a2833688d31f4423487a9186d22d648f851109ee22d248fc8c909fe2d1a34ec4c309b2136c1f5813106cb1a741b245d18ba230dc20e8c328ba310842e84911896606fa486cceb0661233e7838f990e910a0666982810c4a0422419c8331bb122f645a8b47040e247a44cc36f1fa20dac4b8829f1aa91bc676684ee8ccb128458342e39be630e46dd8d99194a0b8c06f8dbf1e2d13be4e18657078511a66a8841718610d7e0698eae85db07f471b80d3074d0ade15b8998848b0cbc198805304890ade1af86f107fa0adc1768adf0cca2cba176c3fd06de3dbc7398bc70c220cc444c8d5505da2b3456084ef15ad0bb6176846909e22d12176c2ed16390ade15b8a8c913306447d848339872106c6f042b786de3dbc308833102722f1c0b887711d1a0a8414a82a704ce02a46dd8ebd1b3230e46528e89056e36b2378c35f11321bc441988a491330d7c0e68a8c90f7396432b461d8c3e0c5c665837105260e4414a8344867b0cf419b41cd86e22f1c72386350c2218741988833039a2b82419c3710c6a1844198860f178e39cc26c81310afe06a405582671dee1f4e1f585c4839b014c0a48029082237842cf82a707f607321afcab506be2a5441987d3153e13c45128a9a906721ec27f8a9e86bf20cc1af8ab6906724442cf887b152a2abc4198a9b07ce04747d948339f0222f47688be2905b188c275481d90ee140454e46099162188c29584530366124c2248609005206ba40bc62308a508d64588eb31466205c11a80d490333e1c032896085fb39f4054819b895e15720b1c2fd0cd902ee50f80bb0336058c547862d12961cec36a873707422a2c53586811c521df62958f408177066c31680bb039f287c39b83a1129629dc2ce8a8b1c52129c51841638b3a02ee53f80bb039e18b47f58a6b02c6293c130c3e70235073e130819b8b861704520862d0e62066c05d81cf0e1e293c7e78a7e8337066c3be862d0e621adc4cc8cdb064d1df676e8a41143e18b40cd87390dfe240c53b82090efa2e2c08d47cd822e1e7a0cdc5c314821f3405d819b0c5a1cc43798677099a293a3e6ca410f9a18b439886f310322d143e58ad6903318b439886f30a0a133626687fd87c6046a3e6c5c1149e02ec62589990f9a2be457e8aef09f21ff425f8af28f9b18b4398870f14fe3f7c08d4691894a39c45e682490bf234c416d81df0d21142628487128c1737b43058dba814704dc051479f87ba3d823a1c621022618620e7c13d06e60aca051c22b03ae028c0538f3d1fce137a0cdc22b026e07447c1819a8177073c05d87e31115073e05d850114bd047e7e3886e817727b408f862b0e621bcc3a180bb161e2b340e785bf15dd073e1f184cc8177073c3a1813b0c561cc4379811f149e02ec44587cb0b7e226205dc0bb0c551d0e0e7813b023e293c3a1888b119e0f9c00147438c56297c05dc72f0d72057405d811b080e2a1a0e7c62907022eda0b6c16d1f063bac05e81ed039d1c7640e8d2084c326641308a7e8ddb033c3a1411f93da047c437862b0e5e1ae408d8a871066297a22fc6290b45115622f86ed08aa2aaa360c41107a6) (ReplayFast.packedGroup 6 0xa8414a844086ab0d540b543fd86e2099c13784470f020ff2220c7d9197221621feca71069700a41a5437186e20cdc787804700160f3e11f83cd9dd633bc43a4315862a24621b8c32f066e0c64675837114e109e62098bf304f10dc6222835286df1114538436d8c2e29c41a5c4451a910d1624785ae867b383c1e042e38ad616ba167c7a50a3d01260248081008e0cda0dac2d30b6e386a09fc593055d02a61a28cb280ef122c25b40738b0a0dba005c07706da01cc0058337053e0f0c114858480ef0db4039800b026a04fc72b8ec9010101ce005807706e21b6405486350c220cc40a183b90c1e3e047238bc7120e06d415080730776071c50388a505da0ade28f80af815e2b4a149cd2b1f162fe203bc2b70b7e06d4005807706da02a436c8085056e168c1498eed03521a74748811b08ce02ba15bc00b00ee15f413ac9ad07e909a66168dc9083e371a125cc771d8e323a03bc24b1aa6092c2df824b00160db42e081a904ea00640158d2104d21bec1f78571056e09c42cb85b305e60aec1678299187237b46c18dad194a36641628076856f002c1b682691a421bec461426980163b6412581b50b7e12ca125c00b1db2002c69080a9135606d42d1836d052606a408d8bb10a4e168c2b3836d09de0adc244848d0c1e185c377832e84332b8c55d84a515b106d6125800b0b3a09a40a18219036a136a134c59d049616ec1fa424b86da002c6ff80a90db20ee430282e2815308a409a80a880170db400541b58982015c2dd83f88157246c301405b911a220425288868017002c1fe805b0f520c3c07883c280b702ac2d880ab00160ff41258eed00b606d45d78ccb065e0cdc0d483191d1e111c42f85a306a616dc19e82af07760f0c44f8269192d0cf62d182e70b9e29c20dac00b00b60ff413886070352130c26d824b1dda09ac00580ab00b60ff413886070352099c22383cb0986168c150855f065a161c43d405b978e092c776859f001602ac2da8d450f8e151c6d4885f0b3621e41fe826b054206d403983bb1c8e0cf466c835f00b50d16214841f19610cf6353828915a612cc182c5d1015d0b3620e8bf4851b0a3446384a31129092e005824b095109a666c8299088208941e1424b8496002c1fe82710c0e09a2125c24b178d09e67288a248497002c1378267036a06a43c084d8836b0ff430e40ab801602ac0da8ccb065e0cdc0d48319028a111c12583eb1d1e0c142e2424b801612a40dac00b04f2092c0da81a904de099c6d984c3088e0b342d085990c0a136c2aa832d079a18ec31342cd836a002c134c1a9098613620dac24b0be2002c13c80ab07fa334c65b831702620b341a284d71f0216ec2bf8da907f21f1c15d89e7108636cc1888cd9079e0f240da822503160e3c30c80d5069611c425685fb0b1e09a456f888b0a022b32134cc5b04d20cf4445458f8b1e1f8c4d78b528b1f316c2c7826997fe30945eb8c2d04d22fe21a2c00b062e0ff426c860f0c260a545e9426983c20d02125c00b0496015c1a281a904d202ac1a281a900161a742e24345849615fc0058f8107fa181a149c28f0689092e005827909b2092c0d484c28497136430786350982184c7b88965065a04c40a283fd0c9e2f4c149824b0722394c2a080830b7e181a166c2cd1d6d181e2d18295068909e600583fd04f2332c19783370c220c640d48145088e197c30683cb06a617ec30383c3077627b472c8e4b03de375a32fc00b04f20cbc18c8337028a02ac66581a9088e183474787d28c1b09e400584a9865e185c26c42b7896613bc22e848907b509e600582b710860ff46d984a904f202142dd8e590e7a046c1fe81ef047a02e4133826f088e0f24057458f937a37b2254c00b056e210c1fe85bb1cb21cf42cc8413039909e62d082b6810b021413c426984d20fb422340ab80160ff4055444790922432146c4a1094e226a042c7951169002e005836d010a0cdc72b89de810b0a9c005405b9cce16bc4c683c28017002c2d8805b0c1a0db40058085051a332c5168a9f15550a36138800b100a0a3408d433d867a111c0be8d1118e6347468d4447994a378468e8df2867b36640be8d02851b002c1b6805b010a09ac19e828d037d0cf67288f991c4a16bc25483ba851b0db40428c7f0407080c4194281983a106460d408580b618341b6800b0aca0a0432f833d065e0cdc157811b1e1e164c146858f003206fc2db80850b5e16d41dd84470966358c08983a68cbf002c2cb88050236197c13582670016016c1b681bf1ca215942c6887b8b5e399c1dd465f8c1a002c2cb859b13560db432f85b519b20fd425b84890de320cc08d465f8c1a002c2b2828100b60db443d86f1140e0f0202dc36d0c1a002c188830d0542332c516833d065e0cdc2d986110c2a0b9c787801900b6197c5e385a28cbf06a4188811b037e0a644b085b51ac5016e728805b0b5d18361b6860d19963a7418c83051d86183466581a91d3a212418c836d00162a6c1578a9f0cbe08cc1108441155716cc2d14441851a03541dd8441113e0d7a54fc59b05e52a6e005860d1d3a185418c830d05ce16cc4028ccb1536046c2d18d55137e06fc728858d0b5d2a6e5e3860d801616c43064a87896e123451180c7174d28967cc85ae8c1b099c1388ec306da002c150860d0b462a6c1e18221144a2a1c2da83f50399))))) (q (q (q (ReplayFast.packedGroup 6 0x85403941d58016004c1ba837300e612a41b2407380e6046a0a4c149106106d6318873114aa2a143ab83e70be62c220b6c63909863832054c0a917ad056e4418779111104fe0f68726826b0b2c11d855c825b056c26d411d880e13fc6f0410f97321352044c0770ab1007672b801c80e7242452a80730a29020e120865680e7047443a4025804a0752009c00b002616c405d85a11525004e547808300260cc40a1832f04e23ddc12b811714aa2a1451b83e702d9004e04180130c2a303c5d880190632185c039826b04e20cb402485b5088a136c13c83f5036901ce04180130c2a303c5d8831916ee01cc2db859f0b6a09e41fa836f036901ce2d980130b450126196826b063607542da87bf004b02b405e81b6803b379c2ae40138016166c54980bb01060074005839f00263ddc7ba832f0b2e0d5415082a7052a166c1988143135609d4117826f025a099c48f811b0b6a123c08740138106007400585970b36046c03980251762004c05c80c70ff2012420683fb037e12dc2da808880e704d459b822b145d00962cd831b00160e7c041816b004a01cc1e485930b1a37fc4d58cb9043e04fc19682a70509087e05d8a0c827f0c6417185b7056a0b9c05f8049027d00962cd85970c2a184400e8083079a0cdc15386ef0ace0c6c0b580250bb2176c10f8446879b020c2cd8143079909d66778440803b020c00e8bb100160f3a00ec3fd003905b652a8a6510ea13d413a401d951e0064014802500560074041800b06de0b8c2db82b5017e033c06980ad02da14fc016416d836e05b200ec083001600745d883cf8fde1e5a00ec083003a01cc1e885b10b42002c05d83d3079d0f4600e83d1092e166c20943d1810600741e9807300160f4405d83cf879e2daa1e8c5b3003a16342d1407381220f445d8401d80e616ec03983db0b6a166c00e43db801612a4039416d83a6301c0ea407380e616840b643cf8a3a148c24c8e6884eb2a1452a857909a105b6039859f02da020c13a83cf1eee04d430b86151e7a0fd41ed879111ed09d6039859f010609d4039859b043601242c4421b817e03042f641b58c2e18540da4073801601cc2d884ac836b0f6c6078bb080e7020c0398b37054e04d46258e770b4606d41fa87c70f723e0c2e281990bb2176c10d407380e616f423440738016020c1cf8469135a18042ce801b07ea046c0df858700920cdc19780bf017a04b430b86111af6059c0394469810626b40b684b3146e043c1538049065e02e42f586170c2a2ec42d9880507b5043e00581bf021e0fd21ebc5b3017505b6041816d166e04d40488bb10796124c2c384b50e7a01fc0d141b58966046c153846882db05b40418091176216f47ba8611079609ac1eb81b50b13244408d458786da046a0b6c08301222ec400c816d0056161c1e58dff00160e7c1dc8a3700e701cc30084b28b0f16b415d4073801606fc7fa807305560a7415387d91972305449c456b8ad610742148c588ad731842108e188acf002c2564083951e16dc041455f823614565428a9314aa04a41f388228987159c2b58b2481072a3c2d8808307fb16d45474083810604e62d98a8e8107020c54741298f562a4a041c08302720ff41e7811b07ea130c1338a710a2a0cc40948587115a394c05c840d091e15740c881be8a2b185c18d85148987020c1e78337065e04a430b855e879f09bc7d14139951e16d426181390b3e28dc54283cf0e2a1bdc52a875b14f9161e0148025088a28a46a44139952604e4138825709862a145728e328ad70f8c1f38b008acf0f941f38aea82730cbc0418337027204a4549800b0c2e02ec2afca710a2b352404884451159086657d82188987020c1fec13d0e590c56103820515590526464820910f9020e041804900f6130c0a4808300e6012407a8557018201ec05e80b9054e0cdc197861707fa212470283150a81130e1538a3087d734142108bea8107020c00580c3017208ec7d58cef0eb1022605d88208107020c044826b056625c41e6c117023621d4549851507d5022604483310d0a0912142c16b048b060c43a4089801602242cf810f8b6612b2044c08314be002c08780890b3616844b88245100e0a5415083cd09860a14085c10b14e1130e1cf8cef167e11021e6ca5f0822043c3344089801602241e68bd501f2181425b84a98b6a12b2044c00b0236020c52f81bf079a2f54044800b0df2168c72085890b2212a41378e2e87d72a4c7ac8a54879f372c2b9408381063dd41598617063233ac1fe8e0506cb0c5453840838e5a0524005813107d613641b284c3062a0f3c5ea868d01061fb425640838b62020a277ce01188a107c6fe43cf829204c41f584d9028a0d942618da9062a002c7688cef09de16c42d083ce89df17142ae85591036123a261ce8f1e710fae30b8ede86cb0fac1b244ad81762a4a254c11b055e168c2c98468891f358c25b80d3056a2a1a0a4c7c90291111e6138874862b1da41a942459d4e002c1228ecb065a033c05e859b062905260a48a8e87fb185c74784d8879f02ec46c4149801605247ba826b0566185c30883cf036b01247fa80f3017e06d20a4c5b502910dc6493811a8293111c2d0844707fa0dc413784b30b3605242088271100a28dc1b6c2a7037d0526014814906da0cc2223c37104e20ff40058355003608fc1cf82a719de) (q (ReplayFast.packedGroup 6 0xb60098599005a054c12c402d935a025409e8fb505c600b41358f7505662ebc18c806702ca3bda016c13d1eca04f425f80130c4200b46338fb505c604c40a2806700ca21240b2c43b0ed100b609e802d0025054e0898013004a165c2da828a8287050c5e84113812a004c0058113062e18941478351027a054c109833302ca05b478e80c504ce28a440c416d9f7e205c11a85d70c11054e00981130c4a0c5c04a828f004a2f4c0a1c5651519019600980650c421fac30c826704a9044e012800b00260c5402c4095804a082c0128373022602544d680130b320b8c0b64113804a0cac005801306b601642cc81430b2e171204ac0250416004c2cc802506560094005835b06e60cb418d81130c2a185c02c801302a62a3404a85d71a92394433f4113865a0d6c0898058865b004c2cc8025041604f4012835b065a0b8c0098059151a18842b28d8905150cb6009835b00b2002c0128314865716dc546431582862a32171c5970025087e203888e841716d4546416d87ea046c259801b02d9004e105821f00263f9410f802515250a865898b2b080e2b12146c4c302350a2e1fa811b07de12cc0b6421f8416391c10f8259804a2a3210fc20b1c8e087a0ddc1bb197a2e42105c02506ea082c5464257873a30ea089c025022629ba10fc5b30b62168a105c5b106ea2aaa0a9cb6715522d6c492897b15ea1e6c0a941038b4a040a0e1cd470c8504f65378025804a002c63185b70175016e29a8bda80930a3402d4025804a354c012800b07ad00960248599051609640128317038604f415082950386009412c831704163d7409e8ce70262087a09ec259004a082c0e18317027a3d74311826704ae29aa105c1c30cee009412c81c304150a8631188851cda2f4a145c1c3151d0a1634d8c510a3d096600580bb038716c4024413b810a2eda024c02500920c5c09d825908bd04ee0e1804908be04ec18b862915a2159414786250bae19fc1ea840d1d660fba137c62307320a2c1a842598c4a0a3c09d856517a604f473a42579f6a36247b08e6d1421087e53586231b120d4c442828707b1082e7a7870f14fe15d452782570e063d620f9ca6d143236bc4a241c3804a2eda024c00b00b202ec024814308bd06963078f291a49050e31085d70aca3fa43ef80950a6216541ce8e5105de173a024c049004a172c5db40958bae188473f8ea50c81012600580bb004a02540d2814316ee34841988eed0091069600580bb0b6a002c04a8a6d128a28ec47e8a571432299c27c8153894a16a2033c4bf0286019a04acce30129040e6b28640812b002c05d86290b4600b625f834b1f6a016431085651b120c6467584da804b002c1ad80bb0b62054c1ad805906e6009401686ad10ce140452b402d80160dcc0a98025066a0dcc7b883dd00061b9a012c153135a0d6c00580bb004a0cb40a9805906e600b404a86210aca36241958f64812b02ec315873b0daa040c04a832e820718ac39c86ff143623d4509885d195e288204ac62b0e623fac7be83dd1ec2045c04a821f10e227bc3438a60812b0f747b08117008618ac39d86d50e721bfc17183e1012a06940348525049221a418a8946812b18ac39d86d50e721bfc39b83a10e621a3c04a88270542070c1058bcd020500b611f81f3050a21da012c15306b60164196800b01760dcc12c81431a421fe46d48d450faa2e6c3088f3f04de0094295802c84b302ec31482590a9e12fc3a185a2866b18b439d86d5103a29b443389450762299a196c00b06b6071212cca1903e718ac39d86d514da23f44338bf71289054e005835b017616c41ad800b00b20dcc0a981f30e16071451f8a4d0c5e1cc437984cc83e707143ed8fbd0c561b5439886f3065a07cc5098713142907ce3158737074209640f9894284b338cc12b862b1eb21c4c08b8941066a18446d741f39c521a043be8a4882a7002c1b9815316363ef436a832e82a718a41b9801b00160d6c1b98259066e21c44f781f302a6298219bc00b1f7a1b541b986310e620cdc431894314960ec450a43379fba046a197c86b143a2a0453983b112910cb65218fcb14a10b8e4a08a3d0762218212cc629038a006c7de86d504b2287422a8a810d02252212cc25905c6286c50a871914250b8e171871310c6250c18ac8270d010b8e4a088f9147a2184103868084b3290c53c871914a107162da80ba8207238447887730eea247449482590f060e141c3815d0b92040c336409585c620fc41581c5012a16d444a42e3889e209471485b5094a20a20e1c20503850a861ab8c950ca608144704285952e2a9c550890b094a081c2598ba884f30834102892a80b3002c009837500b212b213ac62f0e62204c08d40598b620162138c87d062a244a120c20d0da501660098375001612b42d98058843f21c41028904842b0fa42698fce83ab07540c2817b17e10756602817d19e106d673c80d480b3004c1ba80590b4504a65fe81d080b3004c156805880e7170c1fa405980b201cc0098375001626b440284ac80b3002c009837500b216dc25640598026002c02c8375095901660ea856500e63484009837505520a9414d83350c2204a402c85d90912165202cc0590b6a3dac35181d680b3016405285aa8253046c0df858d0b6a2a4c09481b483ab01cc009811706ea34842af407380260a941ba837303aa) (ReplayFast.packedGroup 6 0x12ac055402d8a5e14c41968eb91742028412a401b8d4a252a009ca8f0b6a0006000801b005a0d941868077023216dc009402d82620d94000801b023218a471a8153008a00b20a9c80f023304640a8c30d02a104c600d800106ca04c418680770f42054611887b31b6a3ae41bb8a3482630d9400d8001026204661188db50df60ddc2978531065a3ae413782548037006c13a80e38b6e290203bc37902a1006e3188731069609d43528940800300041058a47003601dc54886310e721bfc39b83a10e621bac15f83a9023209245e686511e6a39c424281df05b6038c3e28e828233000453e40ed8e721bfc39b83a10e621bac79a869080ef01dc1ad899e80ef00040a9403b8556149a000c36500020c3401d8eb8803f063400f81d08077006c1b2835f007607f41d380bf096e1bea000c01b0ae217141b2801b00ee0002054c23504b206da000c3650f66006c6518eb9007607f41d382b3017e0bbc17a82350232146c0768bd9035a16bc0a0856d000100ee1af87b3042e1bb432a401b8ae2006c1b283670b620dbc0d4803b14d612fc26c8da905122134097863b1a7d00ee08d81f70b6216f41888d0b075206e43618787077e0c2c3ca8645043a2f0c5c78f071b52094c6a28e5704d2069c15d80a9182613bc16c82a300760ca200dc5bd0c520d941b785b11a16046c00d862b0e621c3c4cc86a506e5087618886c30e9e1e1c1df821d061619145c78f07055a06fa1b7c36506de0d9a1b9cfdf12b90dbe1888eb90b7a12c41cb8255072a1ecc137875286cf16c454743479c6a250a0a9c153068d0ace159850d1e9d0d9600583530b860d9c1b2836f1c6a2efc08b80030f3e25e21b7ce3506a62514718836e86cb0d9c4cc83530c5a1cc4387836506df158c75a436786ce38d45df88df0246250a1b3c9990b6a0d4a1b2cf7d13260d8e12e894486bb014c7788146836b002c07d835314d20d745df81171eca03ec1a981b486bb03ec1a98996836b06d44cb43579162188c033863f0dd214bc697435380160d4c1ab898f1476000c3e68bbe86b7000c1ee8bbf022e3d8471a897c86af0d4c1ab8bbf1472048c47c43578016263a1aacdaf126d0d4e400811a824f143c09343518236143c3bb426b823613f4135434b8c563fac08d83e5131d0d1e4ec89c50e3226e219bc89711460f8c444415b9126056a19ac9c50e0226e2199c5631ee10cbe07a84b6865b0c3c18381a901a90cae564870b1c6a13ca18dc4db109a13646a2814680130cec00443198982381218bc03f07350c2e2e9830a862b0ea43c542eb8a0a23fa171c1b907110026170800885bf30447b242b38e1e0acc35289591fbe257a159c9b91fbe26d2137c0ef1ed608d400a8bfa84cf040c2e742139f6a1e120f9c71b0c7d06d64808a4d08c6296a0b6c7b3087e06d2009c78f0025054e71a898112be1c644b4411f87ca046a08cc267046903ee2cb85c102da0464314811f01f6054c3bf808482a716cc08c81530272188c109811e81f7046408f85b30b3a03ec0a981390c4618c41378f7103e509be311821394d60fb41f98fb5103e0d1c2b08d88823f16cc0b6800b0c52054c1f789990426047c527415f8fa2157208cc5b302be0464145415f81f6167408c86310e721bfc2d98a41143e2a2c53b8c4d120504662d9811904de054a08cc5b315aa16cc582800b02a616cc2ce83390c621cbc35c873707421b8c39886b713322d544998b8115c22e1420381191906128c21784ed09d218dc2fc81e702bd0a2e3558dc484d729642878a2684270d9c5db415184520f0a07dc15301f604e41c98151075a1e5475c859d00ed05460a98139019a188c1c985b304d618a40a985b301f604e41c98d1f04260fbc7f0879506c60f040a88e4a84df182453540778df601dc6da41519d2e3d947b883cb02a1082e3c4820b15b509ae17583110b2e32fa133cbfb04b3388412a423584623da207dc597046901de07d8076846b08d42d9815304ce16cc11a825905ee18ac39b83a1160a046c6cf8b8484cf0e4c31180cd05d60c4465f4259862208d60a985b304b208d41dd425986c2054a12ac2311db62c7a11ac393151d084e2d98a6b0b66054c3048a8e841713f45a441f983f601a20d2c3930c4620da0a9c5c102a6068e2d98a6a82a7054c2d9800b097a26620a9c00b02da16cc05d83a9133218b45df87310e6e1ce435b86eb0dc61bfc192803f0236252c2e58a4f14ee29041f1815282db16cc53581390b3a1c8a076c4bf1c06137462b8253017e03b20b2c00b133d054e2508b8b0ef610c422c81df02fe0b7a0a2c559078207f42a041318262143c3d341439f52317a09eca65146e101c5444131938e13f44d8411383462b3c0cf40c596522c445618407176500b6016879c812b1234245864480cb019431080950bc2031474d893f076a22ca062c5350a3239ac06a40958c7e190429985191cd62e82033c5df0bba0352032c3950bc501661bb81a509d500b6016851309f220ea016c83f0a0225b2012c397035d004e5a285011189002e009859b0026002c04a8113027a009402c83170c4a0a3c3a6835103f203141d180d305ea00b44258568805b0c5c3a6862506a207e40b4810d098e0b3a012c02d062e019401280950026318c1378cc504ce3e5c1ae85cf1519019604a802d062e004c147874d0c420d440fc80250285))) (q (ReplayFast.packedGroup 6 0x25c0b9818117cd025e65a88eb17b9021e0ea8c6a810b213c272406198821074621404f9e0e104c63f8e3c808b2d8c32b40438b7207d2020c4130822030470f403b83be104201acefd002900b644888d7080e22da00ac043002a054c23b40158086188c01680410076005472380850b4636642f880610192378401a8ff51bce011c72b808101e632946f68d5d1b7616c423a80af0dfa0d046d640358b4617542de8034802b010c31180411c8e021466a80150192378426d804e8087010c2cd813a8087010401d8043049202142d18b6b002a01146848dd90b760a32022c339109a01141a782851792033c184808104861c32021c249010a2dac043824b1bc100d604286230192378408d85f11872010c0dc82b51b5a20cc20f8cff0c1637b46c182c105aa014401a8097194903267838f990c7d010e042823f008635745868148808702140218bdf08223782020c0410b4204ea043cf6519aa013e15081b711aa101c4e54043810a08fc6ae8271117a09e410f831480830a3c12485a28077001411a800506c2167c0d285b3170d00ce2e68b94802b183c0d3400586c206941b08041000a3dec147803b07220e3c312802d1cce005418781f9151d00561b083c2800b0104147803b072200cc7398361075208c411c83b7000a3fd42c28e570102004400a81691982032c26e89ab0285001601d8033076e08c41b080410c4a00b414785811ce60ea4157804f057e010c3a680cb1cbe136c0c189ab187236ec0028d9880870e441b0818b02d2044426d89ab19aa0b8c021404f86c208c41c8804f04ee35cc00a805302d2330406584dd13563ea402140419ce60d9c2d1403b806639cc1b0803b07820c44183855d0ab21eb40fd840b0b4500ee0198361044a00ec312828f0816089c0b4403b9ce63aec18885a2806739cc1b083a9010a00cc0dc803b072201042d185810c4a0a3c0168043010e3fd40fb874d063e075c69c814101020c3c1538c5e810f0d846ae80af1b3230e404380dd061a0b9c4a98dad08e20b72057c1db03b2345c0868d40810f0ce410b870c80870d846cc838f07520ce41db8dbb05ae0a0c34f86b300863fd42c28c5e808736646dd82d718720abc06f82ff057e3e5c08a8c2280830e441c781b906c20ea41888f5119f636ec06a804118723fd42c28ca51b0616f439f804305aa36b2020c4711b7617c41d480411b5a16f4021c5b11d0d010606f805d03720ce4043830105aa243c6cc86b10d5e0ac4333866b1a2e192c0f08ca50392350201dc361008238ea019ce73010a0d841d4833900663fd46528043071e0e446d28d5d01b202bc2c08625051e00b46cc80c9057e0c346dd82d7007503261b083a906720ad46d680c90d3e1acc65d8662815f36947a885a280870d840428ff5194a01042d185f1062236ec1e080db1c92010c02f8d16806739cc04283611872017401985a30be20c446dd80df00860e441e180851cb21a9c11e841301f202bc16f814b0b9a3352021cdbb07520ce46e983c105b227b472c86a70606104c6f886af0d6a37840f486c51f4a12041728de91f4e37cc6d685ad0bdd00ce1b08625005a01041c780331b5a399c2db82bc806701041c88361051e366461c83a906723a1434f8e950d66196c0f18d5d0066335402187350cfa22fa0f1ced7047a03ac6dd8cbb194901061b0828f1b321894016858107520ce46e9840b0082330c086830d05ce1a846a081e31b59094e28e8a70842f043410b424f84ca0b4a125cf071eda10441e9851c8493187c31a404f809e1d5211ac5bf01f5054e14785d70ff63fa424a8152843b0b146d342199346083442842178e6a0742105c92f13b6048c59340a587ce02920fcc56518fa03541a2859483ef1cd40eb41df97be311a0dbc7c3136506a645b889108fa22aa0d3c6130c2e2f4a022c10d03f201120c6c15b1771054e14786230ff6175c2db8e51049e099a097c3e50dca3f7a082c319025e0fc40a084de80870c7c0828042826311f45a441298a961ca42fa411984ba1fda052c75f0aed023e08d80758dea1d6a032c21916ea19945714045897e0b3a021c28f0e99010614786250782102c1138e0a8077162c17f402f811e22a2016c027063a0a1c5f4401f855630ba00dc1c50003002c00040139d260ef2000c0010b8600042da8a8f002600041b285b5003608c42358045173e14c412a401b86ca00042da801f04521e5400d401f93ea0d940008013072e007c3ca80010b6a006a00fc1370eba07442368c4f09b9004e00085c306ca004c00082290ae216d4195801b8c621cc400d89988027004c4fa8365000215c400f83b3005a0aac54a402d872e0cb41d983a9037200b401780a508da098c02087e9004e04641958dd91a82357401d8d83055607646c8804300ea30e2020c1b903960cac66a8dd91aba345c02082ab08e630e2017c397072a075c0e98107185204c40db402d9d9e04a200fc01313ea00b41b280010ae20f0c2da85bb003e119453580a1174230843f8853303961474032845e803f16d474385bb00ee0f0c00f8397072a0ea40dc862903ae074c6158695020e34e4614814d036e00bc098811b0f7a3054206829b0b461d0444c85811b820b5c0028329049504c6299843908de14743078e2a82330454615402d8002004c1b285b5008a14ac01640458f6608c410b8fed0e0e) (q (ReplayFast.packedGroup 6 0x261c09188f282e710a416640819cae03c472d808082db0aa403c416b80160a2c0b5802514d505ae33b8b65097a278a0b4c4510591054609085e68257009c010812b1dc1005631483690b3e005206ac8750193054406a85a110ca046c43884a702d221b420380d50c36032443785430b6a12cc5de41698b36035643a80d510d608d443940d590e6002c42380d5006a21947a587310e1e05a4199886682d3219443187db0c561cc43798e3910c238d42e1883482a3219c012803481ab009443340cf908a009441e40c780aa2f7c0a380c70ec502ae06880aa809b013417e40ab81a638aa04ac37d1f5d00de01b87fe81231c0451e40378d7a1bdc2674035806e29ec11a8034806f167c01ac03514f6002c5398059132a38d42e18946806b002c01b83690f6a0dac01a4059812229ec00587b5012a0da402c8034812b024453d80378b3600da048ca2b147a2004539403780b228ac4348a7513d2296401b808b880e13fc045405986fe391c53e403790d2024452c89e902e2057401b8d4714fa0164737409190d227a452c815d1de6024453e8a590e920166515867500b23442048ce4705d90166203859b14e900de1ff8a7c802706ac0e38012804b3ac41bb8059105a009429580370c36033c74c4037804a00dc2d88090806f025429583ff006d02a642a83650f2502560f780251d5214ac3a480378b46009429580370a4214740f5860f1d3100de012852b012a114c3078d250b6602a401b822b01a6330401485bf089102a62958095004a16cc05480ab01e216fc70f844881570094295809508a6183c692874900160e042d980bb1f06060c43940a981a600da04ac4930a5616fc2aa859d0d4500962958555004a14ac1bb8231044a06cc7df89170c8a08e406a85df0c86183c6928cc1005211742244025804a14ac7f080d3018203440558c65090e12ac04a848d015206ca055c0d10a5608c42b781b2804b14ac0b48151004a348c0a88fbf0b8616dc2958169004a14742248029035e330405e855b0e0e02aa012c60f098e009432141698a56349429081f3098a170c24985b70891052669f87628287101c04541418f1a1dba09dc56b1c3904ce77981c2822b06a446940a99bae02a4307816c8223170c07d410982e20ee2080cacb0a6d0396214811a81c3109c08d40dd8846046a06bc41d0235031e2bd8108816b108408d40b38832046a058c425023502b630d87491e22190204cc0cf0485024605d8a8c811b116c29d838b1b520fd46a28ff11ec901e6182811a80c313bc03c8060810b02143e0408b867205c40ae80411a520ab47738eef18aa35a40bf8ce08083010443c841118fe00a40b5829280632694429820d13ad007e00b8d8a800f0aac018837906220c1c1878229000e007c1824079885210846fd400784520de418783070622001c00fc01f1eae390a00fc1fd05d21ecc0634007803e001c11483790556300a00fc00706f2007c1558c3300631ebc03c401f8062001c1bc817103720c3c1d4808b013211ec04686dd0dbe1934745809101ca077400f4099855630f42c18299183102360fe830f06f200c404583c7000e05c40dc83a908f61b7436f864d1d16023404880e503b60aac0568bee812330dc6f78297053e365c7fc8d80811b05c419c808d01ca30dc6f782970906365a046c3390166076c14182ab17de0d2460c408b84523ebc3ee808b068501e61148379092a0452018c00701220de461a4007812208a41bc817103720c3c18383a900da0444018814100f219843268099042207740ec80b11a7a37440468f1b0fba12546f58ddd000e02b41a48d94816305c41bc82290222050403c86610c9a0ea40dc80990162084405a81d903ba196c36b8e9500620c3421b854300da0de40568339075a14fc24a8dcf1a760d241a680b71aca364c7428daa81330de411480911ab205c41bc82290222050403c865d0cce06e404c8f8f01ae037424c89530116321a06ec22906f2357a06bc1b902e20de41148111028201e432e866701323e3c06b8d57190e1254045895281af08a41bc800705323532056cf0d115d02661bc82291ab500c6088806d012208a41bc81b9033200c406e80d701c204ec6b58c8d0116072c4a98d35092a12646b38d71078e026434586da8133102414c8d4e806308a41bc806d03320444048817103720c3c03c865d0cce050c0188099011a072c4a987dd029212546ac80ad1f1e356a056cc8b000e0a646424099806205c403c865d0cce196c04882290372026405681010ea205a2080cd351f1e31ea056c22906f2356204cc03102e201e432d86890452044404881b90116254c2388495013234cc0808cf481330c341bc806d04520664099830f015a05c403c865b0dae355c2258434806305c403c86610c9a0de40dc83a9042231c40ec8ce902e201e4330864d03720ea463881430cba199c114837900da06640888091061e02340e589530fba1254689803118f231d4003829918d900c60188099089a34520b4ccf71f1e31a20a4cd6d192200c47c68d7082870de47d7411184520de4088414181ba03846ad413b81ba038467b409186f208a40488491022b254c088c1fd0779031e04680c7102212e2086ceb3116228cc06a40df800202ea06dc3210819036605f80bd0739033e0f781f107fd02be5b1821b093a17b204bcbe5196a) (ReplayFast.packedGroup 6 0x351c2ac4021817e3b1200ecc5d024a292a00cccf3030a2fd2009c37b0b42002c0098e471ce626240098019108e167c04080131c8e27344da89db003a00d409789b90b6a266200ec0131c8e276c4e680cf08fa271200cc013010202244838e471ce627344da817102ba101c27f80411a523bac67040138b4200647238b570042004c2d08e470236007427884f71642012c0858b30803b00642d0811b0b3e00840098081120e391c02b801d1e0e02545258199031500762d080190042167c02b8b230102046c203801d1c8e381c0cc85fc80af046c2cf801d00ae168400c8e4716fd015e1f38bba8043168400e80191c8e0082009c5a1003a006472380211c8e2cfc1918089172e00642d0801d0646022431a860f120e391c7398b6900ae004c66a405782361f3c7838e4306da06fc155829d1fea1ccc666853d172233746728cc905ae05a2009c14b0026147a010cf7116d100762d0801d0032391c2cf8b7e803b0f74044876a8033006404089071c8e21e400e80210236015c5a4811d1195015e72389070be2006443c801d0042046c04084a700ae22dc288804d1bd9015e20384f71bc1008608d80570556008400e86350c1e391c03c8b4909e2292c26d8e57078501e601084f71c8e299202bc01d003217c402b82330236241c00c88790be218d43078e47060a39141c5825280af241c43c86350c1e391c739810f09aa06846408f830a3e0c145694021803a241c00c88790be218d43078e471ce6008402b810f09aa06846408f83056d015e010801d014a0064119822102e2241c739859f005a05bc02b8299052a39cc4838e270b3e391c1798da90b6a170c2368c151309015e43c85f119720edc15782d1009a2eb46f08c391a2e331c6528eff06b1013623384b2805b04ac6a240218112008472b8cd480430aac00e89070be2391c739811507820d7c39284bb198d007600c85f1011218d43078e470db2008401682ab003a025406781c11d7e01fc0fe8ed30b3e3b841c58d48803b007466a402d80421b64483801910f2029419180890c6a183c7238e730096335402a8eeb028e041c6f0802d19de345c0ae811b060a154c28f8b4080431b6400c83230c6a183c72380210afe015c153804b167e136c18d81470b863432025ce73012a08dc08740218db200642f883231ce6167c0108095046e033c0878ee10556012c0a781c11c2e0672010c6350c1e0c8c00c859f0db2241c43c8e471ce62cfc09184db109a0c6c2e1804d004215743388cef01a9008636c8323028e008472b80791c4e0a6406a8bcb12e613fc4ac4079844a0abc4a984ab00f102967398e4713e1006631a860f1c8e39cc00c89ff014a28244fb847d0259029600c8e471ce60292096c4d913f502962d98a0e8033046c2cf80190be2020431a860f120e391c253812d09ee02946f6412d8c6a183c7238b4f025a136458a412d8a060602052c40709ee150c63f8c810966381c79184d903320f9c7168b5e808f226414084270842366a00cc0470646046c04486350c1e241c7398203082231fc2098029003217940688ff709aa08a40c4826c808f18d430785f10102167c19180891c8e0aac14e82a7175a09f426c812d008e02945aa8ae116fa11f4598404789b2011c66b807f19f6052a096c089120e391c7398675022a395c6678cd50166334208ac3c106be3bd2052c59f01120c9c35d86e3023602042f8829d175a160c2e382ab00da391c0528b3f02162dc40988b20821716d475f809509160cba052cd87085d011e1d48cd71b7a361472b80470e663dec6af80770c9213641fb8ca71a8606f439f40818b3e18d43078081021604544838e470b4202945a88b7916e6260c5c18add09ee3dec25381ff0aa21c147ee8b2d1ee22d82052cb5116f22dcc56e825d09ee029426c8b2c82170f7408a8089120e391c2cf876b16f1020608a83230c6a183c36c812d0b42033c04085c30b820c6a067c1230c6a183c26c86d91c8e08dc75f8cad0b3e057c04682ab1d2e0512040c6350c1e04b426c83dd0db204541918089120e39cc2cf8879063606940ff80810216033c5a58a05125a23340c3811a819f11fc4b7893d11c6033c4ab818782ba17440c3410b825a18d430786d9022a0c8c0d284db09b201540a38e470aa6042a0d2c6350c1e04b426d84d900aa048c4838e470aba38fc67788d6825b167c04489071c8e2cb45bc8b81042a16d458141238c6a183c26d8e731da23c340fd8094822b002c4838114812b08dc2ac4089811218d430881170662241c04a81159c8e278204ac12d0112241c7238115012a24c40918b2c822b04b404489071c8e235c0908b2c8113022408a81171c8e2c547b28b408113045408b86350c1e391c04484db033316d459840898112167c08a8e47025a292c0cc8ac6825b045c0964199964e04bc576418b95d204bc59140898c6a184408b83310c1e391c36c84db031602242e6418b822e18d430784db0db2045430883311c8e173431a860f09b6391c73982371fa63a840af8f8305560514291843d166102262d082371d4201fc0448ebe822b062c0918121022a391c4908095116d0456264818b0242048c31a8611022e0cc4723859f0332025408a41998992245423e820a831718d430881170662391c4e6859f023611f44ed418187ce376204ace73012a08a44ef85fe82ff)))) (q (q (ReplayFast.packedGroup 6 0x3ec2db80388007000c088805a8007016c2e18a7f0006293c1f48a4080b700f402d894b00ae29fa02dc005007a073c316403d80ee019402d800b01120094458809f021a00f402d85c108bd02267d6878480ef016c2db808080b70094002805b0116046c052862d0e62022404e807701523f744ba40a9800a00943168e351b5e2a8a04ec02500160272044c005004a0294044862c814b00f40128a6c8117022c07d8065004a20245358357017e12bc3a9409d86aa2682045c00b004a01ea01ec62d0e6202742ce8025011616ec2d8803d10062d7204ec59d004a16ec3878b1702363f7c5734065836a16fc032407b80f6264c1b18a688113016c50a8daf12c501ee756899280cb0d940058025139e0d9401280a480b7016c03280250129019603285b300f50196311805b004a0274032801b14d1019604e806500b6009455c807b0b6e02a404e806500b6009431b862b0e621bcc044825d0e26256a054c0fb013b016c30d802514dd01ee311807b0103001405d407b80b6009440a406580b60094524405b80ca016c311808100f62932033c4a70235016e0328623010201ec52d80650c46020403d805b0c561cc40338a3f0de61f2c08d4093894a1cdc1d080ed1c5216dc4a4408995e209cc08d407b80ca188c03bc00507ad019e3118065000a0712032c0650b6a019a032c06500cf186c54640658b62016c30d84b300ca2f0202dc61b07dd001e0c180d4800b001c2d9800514d5001e00280070c5a1cdc1d080cd0b8e0e4c00283610da21d3c1dd82f70bee202a003c00114d1001600381b50b76001c005800500b63ed40a0405b800a045c00382350c52002c02d877100cd016e0058007000a045c11a862900b6019e7b280a880b7016c29a85331236254c1bc83ba800b001c0da8007004a002c0028fb50fce16d4067400580b614d42998953000a0de42da816b00ce00041c980cd0d9e0cf466a4067846a002c5df8996800b001c02d8525046a0094005800500021b9c31587310e721adc37f803501aa0c9c73d88e6800f019c005800704261b4406f400780b6001c03b406780b6009429980670a6a149411a800b174201ec0ff822904261b4400086e70c561ce437f854d006901ee1df83bd0f62254a033c05b0b6a16c42928235004a002c05c80bf045a0c3c1df83930c7a000431d85b70ee21b9c31587310d6e1bac03380890a3206b46bd85af0a8e027403d80fd0936399401a40898b6e002c29185a7097e02242d74067886614e40e981d10126045c1938035136e3ccc4cd405b8216040c02d822d1fb2045405e8953077e0e0c3b88fe1000208d401286e71f7a19644f580c9067e296a02dc1151fb2246c49f86450c1e016c033411588863d1c450410b8206041e2da81b482073f8406fc235000229fa067ca4f19b63d6201cc0391499022e2d8816a80730d1c4c8400f8072003a03ac0391c1101c601c831680d700e40354061807232a202ec0390c8d011e01c866e805f2fb460040198b4200bc538800b13a6046c00c8b1907ce011c58588ba808f142c3f2404380c2046a017c0191492010c02e811b07ce0064023802f02a216dc45c406187ce01d202ec0430032011c00585b713a1011e538800b008e017449b82fb14e2046c1f3872080bb046c538804707ce017403087150dee046c731896a80c3402c08d405d82360f9c64d8a70808f002c4dd871f12c5010e00c801302362a6423e8a9c80330064433802f961629c200cc09514e2391c1bd801906d2046c0178a7102e2186c0998a6d0b36233c0458a57008628040a18b58808705c4253820d0086101c501815d1a56011467c40439c2a01146b4402f89fe144459c401986d205c4538804700da29b408d861b1da2166c152829b0552233c04580df005e07d40218429084205f400c8e451a4d010e01c811b14e2233c04580df005e01c402e806d0c36033c17c80431b1a34a46d0825b02ea05e46708d69036239146a5897f1c2a078409d849f0cde18f434f827f00c1010e01c82f9023601c4037841b083e010c4fe8b3d173a10142008ba304b6160c6558d06808700e40b8811b14e2100c2038a0302ba34046838d2b1f82010c1008cf881172a744f9808b1549037e0b880df085225540c287f481bf033c17d896b1276050c4bb40cf80da371c5f6841f0e55011e1b482ad06f605c45368a710c36046c2cd829b055204cc46780cf14e205c42cd861b023604cc4678b3d13fa2a745ce825f04b6037c02383eb17ea05cc2c184191745011e0bd8177064e1aec35b86cb0d9a15cc1d783dd0676011a06fc03918b62fe462a8c1f185a05540ac8405080209f40b140cf89fe2fe462a815d080e280a052cb170e22248a04fc0bf0182027a04ac00b1325024616182c71ae9022615a8103002e009c05b87d680f3152401a4039801600e202cc01b0ae2016403c8057003625042db80de8103006c04080911495020608d82eb00f2006c51c4079824e046a02bc0791c6a0204005800307ba015a03fc35301021c7471a807e8103002c03c874b04f601fe4cf80799c6a002c03c898b006a09ac31887370742002c4cc85b500fe16c44cd407f8f7638a203cc62d0016000406685c7006a38d403c899b0e6e0e844cc8e710b6a263a03cc0011c6a002c751899880af3dc44ea4033829600ca025cdb71b9e0eac6ab40419dce) (q (ReplayFast.packedGroup 6 0x3c4060802b024a2f3c1b841698056024c0b48ee3034505a60498125004a06920a6c02b01263b8c0928bcf029a056c051414d824a05a425d80ef0cae005c005801d025a05340eb41698912024c246848b02d206965e780a28237302c08d8d6e83473c242aa41a194aa0984542419d892a016e20a840f0073130426c400180720002009c01300b506660098c48802b0054000405f8002004c02f40ad802602b4000404580260112018c0130061036600980d8815f004c057418b8026095a027c013009d06261248000830f004c10c4135802604d20c1c8cf000106060098e5482fb2af4000417b957e00020bcc0130df105de0098d3682eb391c000417380262d8a0b5c7f3000105a63a4800082cb3f9400041639cde00020afc0131c9d0576319800082b7186c00041598026285a0aac0131429054e0098ab082a3004c1ce414b8026090a0a3c01304750516009823e8287004c43f41418026269a09dc013134504e600989a8826f004c4a8413180262ada097c013156504b61bf80008037006c47740c78026031a091c0131e4d0446009839e821701a40888102818b071c00c408381a20304069848b024502067818080807721e43604033813a00ec42380c5040a020c4e6809313c202ec05b8033002627344f080b713ca211c05d8bd50df2104c2f68de11c3a0aa44bf89990b6a1a8a041c013000200ec062809d004a08fc2cd8001004a00d442382050f46233c08589c901062772085c001004a00d430d80671e9a09043848383074219042e38025021600d2062c0130076211c50b89a9004a00d411f820709f6024c4d28001119e020e05b8d6880770004585899e806700ec6b4401d8c6a000200dc0130002295404e800b142a04ac52582090066020c00d89c113f20074453837f0b36233c062412b804a2952019c00100160da4095802506d600ca095c0130002285452582090b42002c00d8a508107020c52580251629020e005801302562854104801b8026020c0a58543047e006c5c940838002004c2f8854306fe019c5d28083176904ae04e8b10807b06ec3b6803d178902ae000861b01561fca093c7cf00f501fe05b806700fd04962cf80008247288c03d40138026000208fc25d10890136302804c823b2eb46768df509c61382080c101023a31040708dfc823b02cc01e8c44820337e461f80b51bed03b66178dd3016a03846e788791b99031e0e3823e8127166c000408b81523782044c0030b82002c04485c3018e040a044c60f0b860c6a040ce5100f501fe0768f630dc101de0348077020201dc03dc06900c9015e01280348003022402b85b500f601fc005808b00ae16cc3a3800080f7170400080810016009401a808b023a024c03d411d80d2047c2b987170d7e0c9c08b84da81271a4c049411b816a359a08acc0d1816035c60441118ec61362086c9e30e8e2612085c0670be902960528554820f2fbc68b80b51a21025e04b83368037006c06a410380d2136a07dc42d023503b6215811a81c7100408d40df882e046a067c41f023501be037811a819b0f7c08d40c98a16046a05dc4ff023502de203811a815313dc08d40a78a06046a00cc523003102962948018813314b400c405f804a0262007c05f001d025e2b8815a8123025c0488c990582327a048c0910439028e08d8a65027a295434c8a84813f3b0420a409d8b4216c402b40979aea324c1618d788003000454140958002145a049c00114c5022e000899c8113000454940818002291203fc001129901ee0008a5280af00045464005812e0352000c23500ae29fc2da8000800701a426c4001846a022401280810b6e02042d8808900060004040815300ae0d4431687370dc6046c03d84bf09b20f740028af716de2db45c48b42800b18b439b83a1000a015c03f4089846a0222040c235010100160028057011616cc542408b800a2a3a03dc00b00f5000e00181390006022602b8a848103015c53f4069897e006202bc11b0c5a1cc43878fdf00ae01a40714077887a0062034c5c300ad019628e801880b301a400c405780ca016402b802502c9019671a8059801618b4398870f0d6e253c0018935003212fc2b98761064d0146278811a8073166c467401b85c623ec09088e4800300040408a8e800316cc00580010072014400d80030cf218c43988a550d6e1d5c44e87ff1371014600080390236014408b803900360004001862d0e621adc193833480a301641b2822b0006014405380650a12291a032c00314a9014600d88010c5a1cc4001898f0d4a257a000c03900b20d94000813700a100060008039004a0162000c001007219e431887310176267c35285b7129d014679e879904561dfc051805103a202dc2ab4039800228744f5803900ee000408d83510c561ce437f8065011206e405d8949150200d43db85c3147e2e2c1068092811316f44a44039800202ec2d8800100ee02ec1a882bf0b6a00e203bca85004b009400c4001800200145424019834601dc00c8a6880ef29ac04a8a6f00ee38d42db894480ef29a411a8a6e80cb0ce408380ba807b106c08d40398c561cdc01a8a3f074201da001c0390b62000a01cc0030b6a00e401e800301f600142db80350c5a1cdc1d0806500ff28fc03bca8100b61942032c62d0e621c3c03f8fcf1281016e4a48a8105f6287201cc0030016) (ReplayFast.packedGroup 6 0x3e2da84b6801b0024002817509aa33bc0a1400982ea04440038bb5012631fc0028009009605d409e400985560bdc0038bb5013a0a6400b89c308e200140038bb5013a320426a800d19de024c63f8c5b001e05d40768107175a232c0f2800905c2011c107872a802f001c5da809318fe00140ba8559021e010467780ed020e2eb419d885a801f05d404e800f002e2edc01a80a71669005e0078093007605d404e8093170600d45ab80a9002b02dc6f0400f812602740ba8b83013a05d400a809d000e2ed40498c7f001e05d46f08b5700a22cd2007c09d02ea003c00ac0b716ad003e00e860f09b2001c5da809318fe00146ab8de1001e05c40c286711865003e00e860f013a05d4005800f10ae3cf401988e8801f007430784db022e13641ee80050ab2001c04e8175064e1aec37188dd01f601b408740078126001c24d80050126003c6ec8d5d01be37847838df10aae01e2007c49b000a024c06e80d71baa104c78385570029001e43c8bb301ae2eda002c165000a05d40038125034100160078175000e001400f8035014e2c5200ac0d71baa12546ed8545006900166ec8175000a0d7c6e980d3012604940038bcf05222eb41708ee1001e05cc0b880d102de345c65c81e500121b1c1c6400f801e05d40038b3f176d003e0ba800506be001c092800b0456003c00b819f002a0a9c14e8bad0046374c66a8d171b0632e4038801b019a05fa011c005016603745da8489009d005e1158007000a03440928093031e05bc011802d00561bc200ac00f045605c40ba800506be001c0cf82a7053a2eb400a8dd91a1e35f46e6833b048e026c028801a802b0014003812507ea12ac052400f80160494003800f1cae00743078005012602741158023039a391401e400f9dc2342411588ec800f05d400380930279001e00a8007001e039406e80930076001423880c102ea375461980111cae0aac14e8171031e334426d8db7175a032c68880ff01ce0b5c1af806103ca373a00ac007001e0394049803b000a05d419c835f027e3444619829d105d003e00280831769001e049803b1bc1001600281250126027400580070cae39141158413002a00ac027800f033e005c014400f809e049400a802b003a183c04e8e4502e2024c1538191053a2eb4007808d00c9003e0598ccf1afa343c6ed80ff048e00fc27181e7001e038c52e404f824a0054015801d0c1e08ac2a1809d1c8a05c46888de309c6079c02782a700fa064414e8d7f09b633445d68247007e03fc406800f0d060f1434b83fb012a132c6ea404f824a0274005819f1866038400b8dd48057088c115815f02f600b40148c3301c23752014c0b3016a30c200ac2230456027472281251be23784014801502be05ec01686f0802b018c0498d1703ce139c52e80e3002900a604e8e45024a002c72b86f1002f00b4046807b11d9005668b8171033e3354153829d01fe05846c18bad0cf6091c01f805c800f2edc5da80d70126001c14e8bad000a06440c78171013a05d400a8ef505e2005c0148dab1a220c4c66840178126104a00ac0d701ba024c003829d175a0a9c15580050322063c03e816502e204940ba8111002a00ec7488415199e37346878d7d078a01c200ac02905c200a46888de519a236dc19d81e508f200aa003c007187202c40678dd9081e3782003c0dd01ca035c618840f18650016049809d02ea002c2098005000e02bc0cc83b9009e030c0f781ed002a005c1488cb919da282a027c00b029605dc05c80151dce01d2003c005009e024c209812502ea002c0c48ee70596001c11780a31a12004412240078126104c002804f02ea062400b817905220494005814701ee03c415781cd00e635ca002c04f012604940058007028a05e40c48135000a03dc078810301120a441ae82ae800f0494003801d045e183c08184d9030200642308766800f05940ba8ee50332013c0498413024a3b9c02c800501ee03c414882af039a001c02984d700ca02e40828d4510bd0166772819908ae0162027c09d0d460074307804f08ce1362027c09d01f2195c0c480410126104c027807582ea0494049800b000e3424051404f824a024c0ba8011014500f624380648057039c03a40299b9e035c6e940238312002c0278411005209b40894017802e008a013c02b004e039406b8c408057310c6fd80b51c01009e62280cf1bf9008e09280a2803f01440548a4a800b001400f82ad02e9007e00280f50046157401580c1081a024c07480f3017e049408580770b860ae4153813d0122253a00bc125179d00160b2802b024a0274002810b017a008c092809d000a009c005819b003e027405e80bf0126005c0ad8068802f02840118125013a0014060802b01261054093801702da03f200bc09d024a023400b4027825a135200bc125013a000c002c0c10056024c20a8027179e0734002816902990016060802b012610540e680ef017a002c0118027002e06bc0a7803d121205d40968167000903ae08a80e5019e35a2011c0f901e2030405e80bf0056005c2068093039a049404e83f90046056c0b280698b6a062a011c0f901e200ac06081a3081a073400b812507f203dc075802700460594034824f0219007e00f8102821b002c09285b5021a2df2063c0c700b101a604980f101ee389c12682af02ba01a412841a381f2))) (q (q (ReplayFast.packedGroup 5 0x40928a4d0e8e00040928a4d013a003c0028a4b02121aa403385c307ea12cc0c64005800204aa001c003006a00944cf40038002027400788470052024c0b28023000a150c3f0820d000e004c04f899b0026150c033800301b2048c25d811a800f000409289db00862712002c005006a009409c40058002049409d815504c200040aa8125011e04ea001c02302c6190c2e38525025100060928029000a002c00780010006009401a87a3108e0274003805f002207341ee8093001a00c40c3820d02b201fc0a0401382ca034c068815102d5000600080048023059404e8025015612ea003c005001605940ad80c101b600440e68093000d0046002815b0016059406080bf015a02740818149012616d42f440038126000a003c00502ca027401280ab0042001c2f480ac800700140c18029000600440e683dd000a02740b2801b0006170c0148183002207340ad800f0266040c08b8019064e1aec36580d5005e15cc0094011800a059404e802502b632040108068800700140b2815b0016000c0a48102800b059400780050022150c0b98ee5002900460018011000a150c08880810052013401340118006040c040802d0052005a002c01114fa00742ae85590072040c0168005002f299400780930036005c43a8a89027a02ec017803d1ad234a43398da0803b00ac0498011007604f4544813f14ca040c002801d003221d400b801f024a02ec01e806f150a34a47038d8d1b420cec0ab80cd00d500ae0818093007600a400c81cc8023044401980110056040c049803b003200fa019c0470aba00465a480110222008c01984d909be185c6b0803e806700cc0888ef9001e3b4404e8c6f010900ce0888033008f040c088802d000a021c020c00f01a900fe002810080733be401c8f008067024c2a9813f010a122402d401182220044015c0930aaa06740194011807e0444049813f000600ec04280270f9e00ac008403f8aba00d201ec0b701763152019c029004d00160ca8004805b3bbc002402b832e0012014c2ad0009008e0ae8004803f0a94002401d8326001200cc055001600742be8018803b00140c981c70d91006600e84d708c2006200ec0050016135c0c98767018a0c6a00dc2a90009005e14d8004802b031c081400f825a0012006c0eb0235002613087e4800f02744df400582ca00240498175025e00240ac80b7000a001c5da800902b2024c63f808b00690016002800d01321562006c009012605d4097800902b200340be815500a2001c5da809318fe0052006c00d0012024c0ba812e801b003414e8007176a03d40048159012631fc04e81750262003c246848b0239) (ReplayFast.packedGroup 3 0x1ff41d2400f800204941fa8007013a00142fe8bba801b00040028007013a04940078003114e234400682610e8a150c42085c300920042002c007013a000c0028001000604945268037008100460008125001e0052002c001024a003c0088155000a292c03381190026083441c85c3002b0fd425980971c19004e5d580451781004613085730e2a1bdc3b282610ae61c5c35f8011011e015a008c00104c204940078325023e170c1fa8bba800f003c00180070192029c00882610ae61c5c35f8057064a047c2db88da8023049400788c1004a234a006c00f118e009446e4007800202740078007114e04240128b34800f)) (q (ReplayFast.packedGroup 1 0x5540a982610e8a170c09b400980221d1c00480010b86259a008c00116462dfc012850716dd003e0008003001a0014003809d024a003c5918aff0242) (ReplayFast.packedGroup 0 0x58001001a0014003809d00460494001800f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22921 : (runProg 6 (evenMask 217) (s22921,get4 s22921 0) p22921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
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
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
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
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h84 h93 h100 h107 h108 h110 h116 h118
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s22921 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4614 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z764,(R Z5481 u45 45),Z764,Z764⟩,⟨Z1768,Z6782,Z1768,Z1768⟩,⟨(R u116 Z2910 116),(R Z7787 u108 108),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4838 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z940 u20 20),(R (R Z5574 u29 29) u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1995 7),Z6925,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3428⟩,⟨⟨(R u1 Z398 1),(R (R Z4973 u29 29) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),Z5741,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2252,(R Z7211 u108 108),Z2252,Z2252⟩,Z3756⟩,⟨⟨Z559,(R Z5297 u63 63),Z559,Z559⟩,⟨Z1443,(R (R Z5865 u53 53) u63 63),Z1443,Z1443⟩,⟨Z2613,(R Z7526 u28 28),Z2613,Z2613⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4716 u53 53),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z790,(R (R Z5518 u29 29) u93 93),Z790,Z790⟩,⟨Z1827,Z6818,Z1827,Z1827⟩,⟨(R u121 Z3055 121),(R Z7845 u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z288,Z4861,Z288,Z288⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5625 u45 45),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z2041,(R Z6988 u108 108),Z2041,Z2041⟩,Z3503⟩,⟨⟨Z456,(R (R Z5028 u63 63) u107 107),Z456,Z456⟩,⟨(R Z1282 u93 93),(R Z5773 u63 63),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7262,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3827⟩,⟨⟨(R Z597 u108 108),(R Z5344 u45 45),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1602 u93 93),(R (R u61 Z6219 61) u108 108),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7614 u108 108),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4781,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z808,(R (R (R Z5538 u29 29) u53 53) u93 93),Z808,Z808⟩,⟨Z1909,Z6849,Z1909,Z1909⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z322 71),Z4883,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1077,(R (R Z5668 u53 53) u100 100),Z1077,Z1077⟩,⟨(R u121 Z2117 121),(R Z7072 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3572⟩,⟨⟨Z484,(R (R Z5224 u29 29) u93 93),Z484,Z484⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z5795 u45 45) u63 63) u107 107),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R Z2453 u107 107),(R (R Z7358 u28 28) u108 108),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3875⟩,⟨⟨Z663,Z5379,Z663,Z663⟩,⟨(R Z1657 u128 128),(R (R u61 Z6675 61) u108 108),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u126 (R u118 Z2816 118) 126),Z7705,(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩,(R (R Z4414 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4815 u29 29) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z887 u20 20),(R (R (R Z5556 u29 29) u93 93) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u118 Z1956 118),Z6877,(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z3355⟩,⟨⟨(R u7 Z341 7),Z4930,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5704 u53 53) u63 63) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,(R Z7154 u108 108),Z2194,Z2194⟩,Z3653⟩,⟨⟨Z515,(R Z5268 u107 107),Z515,Z515⟩,⟨(R u84 Z1425 84),(R (R Z5831 u45 45) u63 63),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2541 121),(R Z7457 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4014 u107 107)⟩,⟨⟨(R u7 Z716 7),(R Z5411 u63 63),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1718,Z6741,Z1718,Z1718⟩,⟨Z2868,(R (R Z7750 u28 28) u108 108),Z2868,Z2868⟩,(R Z4539 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4636 u45 45) u53 53),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z774,(R Z5498 u63 63),Z774,Z774⟩,⟨Z1788,Z6786,Z1788,Z1788⟩,⟨(R u118 Z2920 118),Z7800,(R u118 Z2920 118),(R u118 Z2920 118)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4843 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z947 84),(R (R (R Z5580 u29 29) u63 63) u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2010 71),Z6938,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3441⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4978 u29 29) u63 63) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),(R Z5751 u63 63),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2256,Z7227,Z2256,Z2256⟩,Z3761⟩,⟨⟨(R Z571 u28 28),(R Z5326 u63 63),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R Z1574 u29 29),(R u61 Z5959 61),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u116 Z2642 116),(R Z7542 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4239 u53 53)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4740,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z796,(R (R (R (R Z5524 u29 29) u45 45) u93 93) u100 100),Z796,Z796⟩,⟨Z1836,Z6832,Z1836,Z1836⟩,Z3071⟩,⟨⟨Z294,Z4866,Z294,Z294⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5630 u45 45),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2048,Z7002,Z2048,Z2048⟩,Z3530⟩,⟨⟨Z469,Z5037,Z469,Z469⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5780,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2429,(R Z7274 u108 108),Z2429,Z2429⟩,Z3831⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z5351 u63 63),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1606,(R u61 Z6331 61),Z1606,Z1606⟩,⟨(R u118 Z2755 118),(R Z7639 u108 108),(R u118 Z2755 118),(R u118 Z2755 118)⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4787 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5543 u29 29) u45 45) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1920,Z6857,Z1920,Z1920⟩,Z3318⟩,⟨⟨(R u71 Z327 71),Z4887,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5672 u45 45) u100 100) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2136,(R Z7091 u108 108),Z2136,Z2136⟩,Z3610⟩,⟨⟨Z488,(R (R Z5229 u29 29) u93 93),Z488,Z488⟩,⟨Z1384,(R (R Z5801 u63 63) u107 107),Z1384,Z1384⟩,⟨Z2463,Z7378,Z2463,Z2463⟩,(R Z3939 u107 107)⟩,⟨⟨Z680,(R Z5387 u107 107),Z680,Z680⟩,⟨(R u65 Z1689 65),Z6716,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2831,(R Z7723 u108 108),Z2831,Z2831⟩,(R (R (R Z4420 u29 29) u63 63) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4819 u29 29) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,(R (R (R Z5560 u29 29) u45 45) u93 93),Z899,Z899⟩,⟨Z1963,Z6902,Z1963,Z1963⟩,Z3375⟩,⟨⟨(R u71 Z361 71),Z4949,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),Z5714,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2210 u41 41) u59 59),(R Z7178 u28 28),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,Z3668⟩,⟨⟨(R Z541 u107 107),(R Z5276 u63 63),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u84 Z1429 84),(R (R Z5836 u45 45) u63 63),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2548 121),(R Z7470 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4042⟩,⟨⟨(R u7 Z725 7),(R (R Z5424 u29 29) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,Z6750,Z1729,Z1729⟩,⟨Z2874,(R (R Z7755 u28 28) u108 108),Z2874,Z2874⟩,(R Z4559 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z779,(R (R (R Z5509 u29 29) u93 93) u100 100),Z779,Z779⟩,⟨(R (R Z1815 u100 100) u107 107),Z6795,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2957 121),(R Z7814 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4848 u63 63) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z969,(R (R (R Z5585 u29 29) u63 63) u93 93),Z969,Z969⟩,⟨(R u71 Z2018 71),Z6945,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3469⟩,⟨⟨(R u65 Z428 65),(R Z4987 u53 53),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1226 84),(R Z5758 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2260,(R Z7250 u28 28),Z2260,Z2260⟩,Z3778⟩,⟨⟨Z583,(R (R Z5330 u29 29) u93 93),Z583,Z583⟩,⟨Z1585,(R u61 Z6031 61),Z1585,Z1585⟩,⟨(R u116 Z2647 116),Z7581,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4271⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4749,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z800,(R (R (R (R Z5528 u29 29) u53 53) u93 93) u100 100),Z800,Z800⟩,⟨(R Z1844 u52 52),(R Z6840 u28 28),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z304 7),(R Z4870 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1044 u29 29),Z5640,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2076,(R Z7018 u108 108),Z2076,Z2076⟩,Z3546⟩,⟨⟨Z476,(R Z5050 u63 63),Z476,Z476⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5785 u53 53) u63 63),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2437,Z7300,Z2437,Z2437⟩,Z3859⟩,⟨⟨Z647,(R Z5356 u100 100),Z647,Z647⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u61 (R Z6535 u28 28) 61),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u118 Z2800 118) 126),Z7668,(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩,(R (R (R Z4388 u29 29) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z854 65),(R (R Z5548 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1937,Z6863,Z1937,Z1937⟩,Z3326⟩,⟨⟨(R u71 Z331 71),Z4891,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u118 Z1121 118),(R (R (R Z5679 u63 63) u100 100) u107 107),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R (R Z2160 u41 41) u58 58),(R Z7130 u28 28),(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,Z3617⟩,⟨⟨Z492,Z5244,Z492,Z492⟩,⟨Z1389,(R (R Z5810 u63 63) u107 107),Z1389,Z1389⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7419 u108 108),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3982⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5393 u45 45) u53 53),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1698 65),Z6723,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2856,(R Z7735 u28 28),Z2856,Z2856⟩,Z4442⟩⟩,⟨⟨⟨Z159,(R (R Z4823 u29 29) u93 93),Z159,Z159⟩,⟨(R u84 Z905 84),(R (R (R (R Z5565 u29 29) u45 45) u63 63) u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1977,Z6906,Z1977,Z1977⟩,Z3386⟩,⟨⟨(R u71 Z365 71),Z4959,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),(R Z5726 u45 45),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2244,Z7193,Z2244,Z2244⟩,Z3679⟩,⟨⟨Z546,(R Z5283 u107 107),Z546,Z546⟩,⟨Z1433,(R Z5842 u63 63),Z1433,Z1433⟩,⟨Z2560,Z7482,Z2560,Z2560⟩,Z4082⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5430 u29 29) u63 63) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1756,Z6755,Z1756,Z1756⟩,⟨Z2878,(R (R Z7763 u28 28) u108 108),Z2878,Z2878⟩,(R Z4575 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4679 u53 53),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z784,(R (R (R Z5513 u29 29) u45 45) u93 93),Z784,Z784⟩,⟨Z1820,(R Z6808 u28 28),Z1820,Z1820⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7826,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z269,(R Z4855 u53 53),Z269,Z269⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5609 u45 45),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u71 Z2023 71),Z6975,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3495⟩,⟨⟨Z446,Z5019,Z446,Z446⟩,⟨(R u121 Z1270 121),(R Z5765 u45 45),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2334,(R Z7254 u28 28),Z2334,Z2334⟩,Z3787⟩,⟨⟨Z593,(R (R (R Z5336 u29 29) u53 53) u93 93),Z593,Z593⟩,⟨Z1597,(R u61 Z6151 61),Z1597,Z1597⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z7593 u28 28) u108 108),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,(R Z4299 u53 53)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z804,(R (R Z5532 u29 29) u93 93),Z804,Z804⟩,⟨Z1899,(R (R Z6844 u28 28) u108 108),Z1899,Z1899⟩,Z3255⟩,⟨⟨(R u71 Z318 71),(R (R Z4879 u45 45) u53 53),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1073 u93 93),(R Z5660 u100 100),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2080,Z7046,Z2080,Z2080⟩,Z3566⟩,⟨⟨Z480,Z5209,Z480,Z480⟩,⟨Z1341,(R (R Z5789 u45 45) u107 107),Z1341,Z1341⟩,⟨(R Z2449 u107 107),Z7346,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3863⟩,⟨⟨Z652,(R Z5372 u63 63),Z652,Z652⟩,⟨Z1649,(R u61 Z6611 61),Z1649,Z1649⟩,⟨(R u126 (R u118 Z2809 118) 126),(R Z7692 u28 28),(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩,(R (R Z4399 u29 29) u93 93)⟩⟩,⟨⟨⟨Z87,Z4800,Z87,Z87⟩,⟨Z871,(R (R (R Z5552 u29 29) u93 93) u107 107),Z871,Z871⟩,⟨(R (R Z1950 u46 46) u54 54),Z6868,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3339⟩,⟨⟨(R u7 Z336 7),(R Z4899 u53 53),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R Z5691 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z7141 u108 108),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3642⟩,⟨⟨Z499,(R (R Z5257 u63 63) u100 100),Z499,Z499⟩,⟨Z1421,(R Z5818 u45 45),Z1421,Z1421⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z7447 u28 28),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,(R (R Z3996 u29 29) u93 93)⟩,⟨⟨(R u7 Z707 7),(R Z5402 u63 63),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z6731,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2863,(R (R Z7744 u28 28) u108 108),Z2863,Z2863⟩,(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4832,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z917,(R (R Z5569 u29 29) u93 93),Z917,Z917⟩,⟨(R u7 Z1987 7),Z6916,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3422⟩,⟨⟨(R u71 Z369 71),(R (R Z4968 u29 29) u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1191,(R Z5734 u53 53),Z1191,Z1191⟩,⟨Z2248,(R Z7198 u108 108),Z2248,Z2248⟩,Z3715⟩,⟨⟨Z551,(R (R Z5288 u45 45) u53 53),Z551,Z551⟩,⟨(R u84 Z1437 84),(R Z5856 u63 63),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7515,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z4194⟩,⟨⟨(R u71 Z748 71),Z5470,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1761 u100 100),(R Z6760 u108 108),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7772 u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4596 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4623 u45 45),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z765,(R Z5483 u45 45),Z765,Z765⟩,⟨Z1770,(R Z6783 u28 28),Z1770,Z1770⟩,⟨Z2914,(R Z7791 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4839 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z5575 u29 29) u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1996 7),Z6926,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3430⟩,⟨⟨(R (R Z410 u25 25) u41 41),(R (R (R Z4975 u29 29) u53 53) u93 93),(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,⟨(R Z1207 u20 20),(R Z5746 u63 63),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2253,(R Z7217 u28 28),Z2253,Z2253⟩,Z3757⟩,⟨⟨Z561,(R Z5306 u63 63),Z561,Z561⟩,⟨Z1553,(R Z5867 u63 63),Z1553,Z1553⟩,⟨Z2632,(R (R Z7527 u28 28) u108 108),Z2632,Z2632⟩,(R Z4223 u45 45)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4722,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z791,(R (R (R Z5521 u29 29) u93 93) u100 100),Z791,Z791⟩,⟨Z1829,Z6824,Z1829,Z1829⟩,(R u121 Z3057 121)⟩,⟨⟨Z290,Z4862,Z290,Z290⟩,⟨(R u84 Z1010 84),(R Z5626 u45 45),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2042,(R Z6996 u28 28),Z2042,Z2042⟩,Z3505⟩,⟨⟨Z459,(R Z5030 u45 45),Z459,Z459⟩,⟨Z1288,Z5776,Z1288,Z1288⟩,⟨(R (R Z2346 u110 110) u125 125),Z7265,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3828⟩,⟨⟨(R Z598 u108 108),Z5346,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1603 u93 93),(R u61 (R Z6255 u28 28) 61),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7623 u108 108),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4782,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z809,(R (R Z5539 u29 29) u93 93),Z809,Z809⟩,⟨Z1911,Z6851,Z1911,Z1911⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z324 71),Z4884,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1079,(R Z5669 u100 100),Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z7074,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3579⟩,⟨⟨Z485,(R (R Z5225 u29 29) u93 93),Z485,Z485⟩,⟨Z1368,(R Z5796 u107 107),Z1368,Z1368⟩,⟨Z2454,(R Z7361 u28 28),Z2454,Z2454⟩,Z3881⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5380,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1658 u94 94) u128 128),(R u61 Z6679 61),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u126 (R u118 Z2818 118) 126),(R Z7708 u108 108),(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩,(R (R Z4416 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4816 u29 29) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z888 u20 20),(R (R (R Z5557 u29 29) u93 93) u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1957,(R Z6878 u108 108),Z1957,Z1957⟩,Z3357⟩,⟨⟨(R u7 Z342 7),Z4932,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z5705 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,Z7155,Z2196,Z2196⟩,Z3656⟩,⟨⟨Z518,(R Z5269 u45 45),Z518,Z518⟩,⟨Z1426,(R (R Z5833 u45 45) u53 53),Z1426,Z1426⟩,⟨(R u121 Z2542 121),Z7461,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4022⟩,⟨⟨(R u7 Z719 7),(R (R Z5414 u53 53) u63 63),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,Z6743,Z1723,Z1723⟩,⟨Z2869,(R Z7751 u28 28),Z2869,Z2869⟩,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4640 u45 45),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z775,(R Z5502 u63 63),Z775,Z775⟩,⟨Z1791,Z6788,Z1791,Z1791⟩,⟨(R u116 Z2923 116),(R Z7804 u108 108),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4845 u53 53) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z948 84),(R (R (R Z5581 u29 29) u53 53) u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2012 71),Z6939,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3443⟩,⟨⟨(R u65 Z422 65),(R Z4983 u45 45),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1217,(R Z5754 u107 107),Z1217,Z1217⟩,⟨Z2257,Z7241,Z2257,Z2257⟩,Z3762⟩,⟨⟨Z573,(R (R Z5327 u29 29) u93 93),Z573,Z573⟩,⟨(R Z1578 u63 63),(R u61 Z6003 61),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u116 Z2644 116),Z7547,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4744,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z797,(R (R (R Z5525 u29 29) u93 93) u100 100),Z797,Z797⟩,⟨(R Z1839 u52 52),Z6834,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z295,(R Z4867 u63 63),Z295,Z295⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5632,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2058,Z7009,Z2058,Z2058⟩,Z3533⟩,⟨⟨Z470,Z5040,Z470,Z470⟩,⟨Z1317,Z5781,Z1317,Z1317⟩,⟨Z2430,(R Z7283 u108 108),Z2430,Z2430⟩,Z3832⟩,⟨⟨Z629,(R Z5352 u100 100),Z629,Z629⟩,⟨Z1614,(R (R u61 Z6335 61) u108 108),Z1614,Z1614⟩,⟨Z2757,(R Z7645 u28 28),Z2757,Z2757⟩,(R (R (R Z4374 u29 29) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4789,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z840 65),(R (R Z5544 u29 29) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,Z6858,Z1924,Z1924⟩,Z3319⟩,⟨⟨(R u71 Z328 71),(R Z4888 u63 63),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,(R (R Z5673 u100 100) u107 107),Z1105,Z1105⟩,⟨Z2151,(R Z7103 u108 108),Z2151,Z2151⟩,Z3613⟩,⟨⟨Z489,(R (R (R Z5231 u29 29) u53 53) u93 93),Z489,Z489⟩,⟨Z1385,(R Z5802 u107 107),Z1385,Z1385⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7379 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3947⟩,⟨⟨Z683,(R Z5388 u107 107),Z683,Z683⟩,⟨(R u65 Z1692 65),Z6717,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2848 u53 53),(R Z7727 u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4820 u29 29) u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z901 84),(R (R (R (R Z5562 u29 29) u45 45) u53 53) u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u118 Z1966 118),Z6903,(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z3382⟩,⟨⟨(R u71 Z362 71),Z4950,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),Z5715,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2212 u41 41) u59 59),Z7181,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,Z3672⟩,⟨⟨(R Z543 u107 107),(R (R Z5277 u45 45) u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1430,(R (R Z5837 u45 45) u63 63),Z1430,Z1430⟩,⟨(R u121 Z2550 121),Z7474,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4046 u63 63)⟩,⟨⟨(R u71 Z733 71),(R (R Z5425 u29 29) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1743,Z6751,Z1743,Z1743⟩,⟨Z2875,(R Z7758 u28 28),Z2875,Z2875⟩,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4659 u53 53),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z780,(R (R Z5510 u29 29) u93 93),Z780,Z780⟩,⟨(R (R Z1816 u100 100) u107 107),Z6798,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z2961 121),(R Z7819 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z247,Z4849,Z247,Z247⟩,⟨(R u84 Z997 84),(R (R (R Z5586 u29 29) u63 63) u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2019 71),Z6952,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3471⟩,⟨⟨(R u65 Z430 65),Z4989,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1228,(R Z5759 u107 107),Z1228,Z1228⟩,⟨Z2261,(R Z7251 u28 28),Z2261,Z2261⟩,Z3780⟩,⟨⟨Z584,(R (R (R Z5332 u29 29) u45 45) u93 93),Z584,Z584⟩,⟨Z1586,(R u61 Z6111 61),Z1586,Z1586⟩,⟨(R u116 Z2649 116),(R Z7590 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4274⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4750 u63 63),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z801,(R (R (R Z5529 u29 29) u93 93) u100 100),Z801,Z801⟩,⟨Z1871,(R Z6841 u28 28),Z1871,Z1871⟩,(R u116 Z3106 116)⟩,⟨⟨(R u7 Z314 7),(R (R Z4872 u53 53) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z5646 u63 63),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R Z2077 u100 100),(R Z7027 u108 108),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3547⟩,⟨⟨Z477,(R (R Z5053 u53 53) u63 63),Z477,Z477⟩,⟨(R Z1338 u122 122),Z5786,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2441,Z7301,Z2441,Z2441⟩,Z3860⟩,⟨⟨(R Z649 u93 93),(R Z5361 u100 100),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1637,(R u61 (R Z6543 u28 28) 61),Z1637,Z1637⟩,⟨(R u126 (R u118 Z2803 118) 126),(R Z7669 u108 108),(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩,(R (R (R Z4392 u29 29) u45 45) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4794,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z856 65),(R (R Z5549 u29 29) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6864,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3333⟩,⟨⟨(R u71 Z332 71),(R Z4893 u63 63),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1123 u94 94),(R (R (R Z5686 u45 45) u63 63) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R Z7132 u28 28),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,Z3618⟩,⟨⟨Z493,(R Z5248 u100 100),Z493,Z493⟩,⟨Z1391,(R (R Z5812 u53 53) u107 107),Z1391,Z1391⟩,⟨Z2489,(R Z7434 u28 28),Z2489,Z2489⟩,Z3986⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5394 u45 45),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1700 65),Z6724,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2859,(R (R Z7737 u28 28) u108 108),Z2859,Z2859⟩,(R Z4456 u53 53)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4824 u29 29) u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z907,(R (R Z5566 u29 29) u93 93),Z907,Z907⟩,⟨(R u7 Z1981 7),(R Z6907 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3388⟩,⟨⟨(R u71 Z366 71),Z4960,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),(R (R Z5728 u45 45) u53 53),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2245,Z7195,Z2245,Z2245⟩,Z3708⟩,⟨⟨Z547,(R (R Z5284 u63 63) u107 107),Z547,Z547⟩,⟨(R u84 Z1434 84),(R Z5846 u63 63),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z7494,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,Z4093⟩,⟨⟨(R u71 Z742 71),(R Z5435 u45 45),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,Z6756,Z1758,Z1758⟩,⟨Z2888,(R (R Z7765 u28 28) u108 108),Z2888,Z2888⟩,Z4578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4682,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z785,(R (R Z5514 u29 29) u93 93),Z785,Z785⟩,⟨Z1822,Z6810,Z1822,Z1822⟩,⟨(R u121 Z3045 121),(R Z7827 u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z270,Z4856,Z270,Z270⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5613 u53 53),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z2030,(R Z6978 u108 108),Z2030,Z2030⟩,Z3498⟩,⟨⟨Z452,(R Z5020 u63 63),Z452,Z452⟩,⟨(R u121 Z1271 121),Z5768,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2336,(R Z7256 u28 28),Z2336,Z2336⟩,Z3818⟩,⟨⟨(R Z594 u108 108),(R (R Z5337 u29 29) u93 93),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1598,(R u61 Z6175 61),Z1598,Z1598⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7605,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4302⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4775 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z805,(R (R (R Z5534 u29 29) u45 45) u93 93),Z805,Z805⟩,⟨Z1902,(R Z6845 u28 28),Z1902,Z1902⟩,Z3256⟩,⟨⟨(R u71 Z319 71),(R Z4880 u45 45),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1074 u93 93),(R Z5661 u100 100),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2081 u100 100),(R Z7049 u108 108),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3568⟩,⟨⟨Z481,(R Z5214 u45 45),Z481,Z481⟩,⟨Z1358,(R (R Z5790 u45 45) u107 107),Z1358,Z1358⟩,⟨(R Z2450 u107 107),(R Z7355 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3864⟩,⟨⟨Z653,(R Z5374 u45 45),Z653,Z653⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R u61 Z6615 61) u108 108),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 (R u118 Z2812 118) 126),(R (R Z7693 u28 28) u108 108),(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩,(R (R (R Z4407 u29 29) u53 53) u93 93)⟩⟩,⟨⟨⟨Z88,(R Z4812 u63 63),Z88,Z88⟩,⟨Z873,(R (R (R Z5553 u29 29) u93 93) u107 107),Z873,Z873⟩,⟨Z1951,(R Z6870 u108 108),Z1951,Z1951⟩,Z3351⟩,⟨⟨(R u7 Z337 7),(R (R Z4900 u53 53) u63 63),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R (R Z5692 u63 63) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7145,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3644⟩,⟨⟨Z500,(R Z5260 u45 45),Z500,Z500⟩,⟨(R u84 Z1422 84),(R Z5821 u45 45),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7448 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3998⟩,⟨⟨(R u7 Z710 7),(R Z5407 u63 63),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,Z6732,Z1706,Z1706⟩,⟨Z2864,(R Z7745 u28 28),Z2864,Z2864⟩,(R (R Z4510 u63 63) u100 100)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4834 u53 53),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z928,(R (R Z5570 u29 29) u93 93),Z928,Z928⟩,⟨(R u7 Z1990 7),Z6917,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3424⟩,⟨⟨(R u71 Z370 71),(R (R Z4969 u29 29) u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1197,Z5736,Z1197,Z1197⟩,⟨Z2249,Z7203,Z2249,Z2249⟩,Z3716⟩,⟨⟨Z553,(R Z5290 u45 45),Z553,Z553⟩,⟨(R u84 Z1438 84),(R Z5857 u53 53),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u116 Z2589 116),(R Z7518 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R (R Z4199 u29 29) u93 93)⟩,⟨⟨(R u71 Z749 71),(R Z5472 u63 63),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1762 u100 100),Z6761,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u118 (R u116 Z2905 116) 118),Z7777,(R u118 (R u116 Z2905 116) 118),(R u118 (R u116 Z2905 116) 118)⟩,(R Z4598 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4627 u45 45),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z770,Z5494,Z770,Z770⟩,⟨Z1771,Z6784,Z1771,Z1771⟩,⟨(R u118 (R u116 Z2916 116) 118),Z7798,(R u118 (R u116 Z2916 116) 118),(R u118 (R u116 Z2916 116) 118)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4840 u100 100) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,(R (R (R Z5576 u29 29) u63 63) u93 93),Z943,Z943⟩,⟨(R u7 Z1997 7),Z6933,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3433⟩,⟨⟨(R u65 Z415 65),(R (R Z4976 u29 29) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1209 84),(R (R Z5749 u53 53) u63 63),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2254,Z7220,Z2254,Z2254⟩,Z3759⟩,⟨⟨Z564,(R (R Z5309 u53 53) u63 63),Z564,Z564⟩,⟨Z1558,(R (R Z5870 u53 53) u63 63),Z1558,Z1558⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),(R Z7530 u28 28),(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4734,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z794,(R (R (R Z5522 u29 29) u93 93) u100 100),Z794,Z794⟩,⟨Z1831,(R Z6825 u108 108),Z1831,Z1831⟩,(R u121 Z3059 121)⟩,⟨⟨Z291,(R Z4864 u53 53),Z291,Z291⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5627 u45 45),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z2044,(R (R Z6997 u28 28) u108 108),Z2044,Z2044⟩,Z3521⟩,⟨⟨Z462,(R Z5034 u45 45),Z462,Z462⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z5777,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2401,(R Z7268 u108 108),Z2401,Z2401⟩,Z3829⟩,⟨⟨Z599,Z5347,Z599,Z599⟩,⟨Z1604,(R u61 (R Z6311 u28 28) 61),Z1604,Z1604⟩,⟨(R u118 Z2749 118),(R Z7627 u108 108),(R u118 Z2749 118),(R u118 Z2749 118)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4783 u63 63),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z810,(R (R Z5540 u29 29) u93 93),Z810,Z810⟩,⟨Z1914,(R Z6852 u108 108),Z1914,Z1914⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z325 71),(R Z4885 u53 53),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1082,(R Z5670 u100 100),Z1082,Z1082⟩,⟨(R u121 Z2126 121),Z7075,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3606⟩,⟨⟨Z486,(R (R (R Z5227 u29 29) u45 45) u93 93),Z486,Z486⟩,⟨Z1373,(R (R Z5798 u53 53) u107 107),Z1373,Z1373⟩,⟨Z2459,Z7370,Z2459,Z2459⟩,Z3895⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5381 u63 63),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,Z6713,Z1659,Z1659⟩,⟨(R u118 Z2821 118),Z7713,(R u118 Z2821 118),(R u118 Z2821 118)⟩,(R (R (R Z4417 u29 29) u63 63) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4817 u29 29) u93 93) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z891 84),(R (R (R (R Z5558 u29 29) u63 63) u93 93) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u118 Z1960 118),(R Z6880 u108 108),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3372⟩,⟨⟨(R u7 Z343 7),(R (R Z4938 u29 29) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R (R Z5707 u63 63) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,(R Z7163 u108 108),Z2198,Z2198⟩,Z3658⟩,⟨⟨Z522,Z5270,Z522,Z522⟩,⟨Z1427,(R (R (R Z5834 u45 45) u53 53) u63 63),Z1427,Z1427⟩,⟨(R u121 Z2544 121),(R Z7464 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4030⟩,⟨⟨(R u7 Z722 7),(R Z5416 u63 63),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,(R Z6744 u108 108),Z1724,Z1724⟩,⟨Z2872,(R Z7753 u28 28),Z2872,Z2872⟩,(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4650,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z777,(R Z5504 u53 53),Z777,Z777⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6789 u108 108),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2955 121),(R Z7808 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4846 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z950 84),(R (R (R Z5582 u29 29) u53 53) u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2013 71),Z6941,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3446⟩,⟨⟨(R u65 Z424 65),Z4985,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),(R Z5755 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2258,(R Z7244 u108 108),Z2258,Z2258⟩,Z3763⟩,⟨⟨Z575,(R (R (R Z5328 u29 29) u93 93) u100 100),Z575,Z575⟩,⟨(R (R Z1579 u29 29) u63 63),(R u61 Z6011 61),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u116 Z2645 116),(R Z7548 u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R (R Z4260 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4745,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z798,(R (R (R Z5526 u29 29) u93 93) u100 100),Z798,Z798⟩,⟨(R Z1841 u52 52),(R Z6835 u108 108),(R Z1841 u52 52),(R Z1841 u52 52)⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z296,(R (R Z4868 u45 45) u107 107),Z296,Z296⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5636,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z2064,(R Z7012 u108 108),Z2064,Z2064⟩,Z3534⟩,⟨⟨Z472,Z5042,Z472,Z472⟩,⟨Z1322,(R Z5782 u63 63),Z1322,Z1322⟩,⟨Z2431,Z7284,Z2431,Z2431⟩,Z3854⟩,⟨⟨Z632,(R Z5353 u100 100),Z632,Z632⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u61 (R Z6411 u28 28) 61),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2761,(R (R Z7648 u28 28) u108 108),Z2761,Z2761⟩,(R (R (R Z4376 u29 29) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4790 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z843 65),(R (R Z5545 u29 29) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,(R Z6859 u108 108),Z1928,Z1928⟩,Z3323⟩,⟨⟨(R u71 Z329 71),Z4889,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,(R (R (R Z5676 u53 53) u100 100) u107 107),Z1114,Z1114⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),(R Z7124 u108 108),(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,Z3615⟩,⟨⟨Z490,(R (R Z5233 u29 29) u93 93),Z490,Z490⟩,⟨Z1386,(R (R Z5803 u53 53) u107 107),Z1386,Z1386⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7413 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3963⟩,⟨⟨Z689,(R (R Z5389 u63 63) u107 107),Z689,Z689⟩,⟨(R u65 Z1694 65),Z6719,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2850 u63 63),(R Z7733 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4430⟩⟩,⟨⟨⟨Z141,(R (R Z4821 u29 29) u93 93),Z141,Z141⟩,⟨(R u84 Z902 84),(R (R (R Z5563 u29 29) u45 45) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u118 Z1969 118),Z6904,(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3384⟩,⟨⟨(R u71 Z363 71),(R Z4951 u63 63),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R Z5716 u63 63),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2213 u41 41) u59 59),Z7191,(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,Z3674⟩,⟨⟨(R Z544 u107 107),(R Z5278 u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1431 84),Z5838,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2551 121),Z7478,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4058⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5427 u29 29) u53 53) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1746,Z6753,Z1746,Z1746⟩,⟨Z2876,(R (R Z7759 u28 28) u108 108),Z2876,Z2876⟩,Z4563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4662,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z781,(R (R Z5511 u29 29) u93 93),Z781,Z781⟩,⟨(R Z1817 u107 107),Z6799,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2962 121),(R Z7823 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z267,Z4852,Z267,Z267⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5594 u53 53) u100 100),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u71 Z2021 71),(R Z6955 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3472⟩,⟨⟨(R u65 Z431 65),(R (R Z5001 u63 63) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1232,(R (R Z5760 u63 63) u107 107),Z1232,Z1232⟩,⟨Z2262,(R Z7252 u28 28),Z2262,Z2262⟩,Z3782⟩,⟨⟨Z586,(R (R Z5333 u29 29) u93 93),Z586,Z586⟩,⟨Z1588,(R u61 (R Z6131 u28 28) 61),Z1588,Z1588⟩,⟨Z2665,(R Z7591 u28 28),Z2665,Z2665⟩,(R Z4278 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4770 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z802,(R (R (R Z5530 u29 29) u93 93) u100 100),Z802,Z802⟩,⟨(R Z1893 u45 45),(R Z6842 u28 28),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨(R u7 Z315 7),(R Z4874 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1070 u93 93),(R Z5648 u53 53),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z2078 u100 100),Z7038,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3550⟩,⟨⟨Z478,(R (R Z5194 u29 29) u93 93),Z478,Z478⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5787 u63 63),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2443,Z7302,Z2443,Z2443⟩,Z3861⟩,⟨⟨(R Z650 u93 93),(R (R Z5362 u63 63) u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1638,(R u61 (R Z6551 u28 28) 61),Z1638,Z1638⟩,⟨(R u126 (R u118 Z2806 118) 126),(R Z7682 u108 108),(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩,(R (R Z4396 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4797,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z859,(R (R (R Z5550 u29 29) u63 63) u93 93),Z859,Z859⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6865 u108 108),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3335⟩,⟨⟨(R u71 Z333 71),Z4896,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),(R Z5687 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z7133 u28 28) u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3619⟩,⟨⟨Z496,(R (R Z5250 u45 45) u100 100),Z496,Z496⟩,⟨Z1392,(R (R (R Z5813 u53 53) u63 63) u107 107),Z1392,Z1392⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z7440 u108 108),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3990⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5396 u45 45) u63 63),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),Z6726,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2860,(R Z7741 u28 28),Z2860,Z2860⟩,Z4458⟩⟩,⟨⟨⟨Z163,(R (R (R Z4825 u29 29) u63 63) u93 93),Z163,Z163⟩,⟨Z910,(R (R Z5567 u29 29) u93 93),Z910,Z910⟩,⟨(R u7 Z1984 7),Z6910,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3410⟩,⟨⟨(R u71 Z367 71),(R (R Z4966 u29 29) u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),(R Z5730 u45 45),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2246,Z7196,Z2246,Z2246⟩,Z3712⟩,⟨⟨Z548,(R Z5286 u45 45),Z548,Z548⟩,⟨(R u84 Z1435 84),Z5850,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z7505,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,Z4095⟩,⟨⟨(R u71 Z745 71),(R Z5439 u53 53),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1759 u100 100),Z6757,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7767 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4590 u45 45) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4702,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z787,(R (R Z5515 u29 29) u93 93),Z787,Z787⟩,⟨Z1823,Z6811,Z1823,Z1823⟩,⟨(R u121 Z3046 121),(R Z7829 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z284,(R Z4858 u63 63),Z284,Z284⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5617 u45 45) u107 107),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2035,(R Z6982 u28 28),Z2035,Z2035⟩,Z3500⟩,⟨⟨Z453,(R Z5022 u107 107),Z453,Z453⟩,⟨(R u121 Z1276 121),(R Z5770 u53 53),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7258,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3823⟩,⟨⟨(R Z595 u108 108),(R (R Z5338 u29 29) u93 93),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1600 u93 93),(R u61 (R Z6195 u28 28) 61),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7608 u108 108),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4303⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4776 u45 45),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z806,(R (R Z5535 u29 29) u93 93),Z806,Z806⟩,⟨Z1905,(R Z6847 u28 28),Z1905,Z1905⟩,Z3257⟩,⟨⟨(R u71 Z320 71),(R Z4881 u45 45),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1075 u93 93),(R (R Z5663 u100 100) u107 107),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2082 u100 100),Z7060,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3569⟩,⟨⟨Z482,Z5217,Z482,Z482⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z5791 u45 45) u107 107),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2451,(R Z7356 u28 28),Z2451,Z2451⟩,Z3866⟩,⟨⟨Z654,Z5375,Z654,Z654⟩,⟨(R (R Z1655 u94 94) u128 128),(R u61 Z6635 61),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 (R u118 Z2813 118) 126),(R Z7696 u28 28),(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩,(R (R (R Z4408 u29 29) u53 53) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4813 u29 29) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z882,(R (R (R Z5554 u29 29) u93 93) u107 107),Z882,Z882⟩,⟨(R u118 Z1953 118),(R Z6874 u108 108),(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z3352⟩,⟨⟨(R u7 Z339 7),(R Z4902 u63 63),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R (R Z5701 u63 63) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7148 u108 108),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3647⟩,⟨⟨Z503,(R Z5264 u53 53),Z503,Z503⟩,⟨Z1423,(R (R Z5824 u45 45) u53 53),Z1423,Z1423⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R Z7449 u28 28) u108 108),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,(R Z4002 u100 100)⟩,⟨⟨(R u7 Z713 7),Z5409,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z6733,Z1712,Z1712⟩,⟨Z2865,(R Z7748 u28 28),Z2865,Z2865⟩,(R Z4518 u107 107)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4836,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z935,(R (R (R Z5571 u29 29) u63 63) u93 93),Z935,Z935⟩,⟨(R u7 Z1992 7),Z6920,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3425⟩,⟨⟨Z386,(R (R (R Z4971 u29 29) u45 45) u93 93),Z386,Z386⟩,⟨Z1202,(R Z5739 u53 53),Z1202,Z1202⟩,⟨Z2250,Z7204,Z2250,Z2250⟩,Z3719⟩,⟨⟨Z555,(R (R Z5291 u45 45) u63 63),Z555,Z555⟩,⟨Z1439,(R (R Z5859 u53 53) u63 63),Z1439,Z1439⟩,⟨(R u118 (R u116 Z2598 116) 118),(R Z7523 u28 28),(R u118 (R u116 Z2598 116) 118),(R u118 (R u116 Z2598 116) 118)⟩,Z4211⟩,⟨⟨(R u71 Z751 71),(R (R Z5473 u45 45) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1764 u100 100),Z6764,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u118 Z2907 118),(R Z7778 u108 108),(R u118 Z2907 118),(R u118 Z2907 118)⟩,(R Z4602 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4635 u45 45) u53 53),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z771,(R Z5495 u53 53),Z771,Z771⟩,⟨Z1773,Z6785,Z1773,Z1773⟩,⟨(R u118 (R u116 Z2917 116) 118),(R Z7799 u108 108),(R u118 (R u116 Z2917 116) 118),(R u118 (R u116 Z2917 116) 118)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4842 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z945 84),(R (R (R Z5577 u29 29) u53 53) u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2007 71),(R Z6936 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3437⟩,⟨⟨(R u65 Z418 65),(R (R Z4977 u29 29) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),Z5750,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2255,(R Z7223 u108 108),Z2255,Z2255⟩,Z3760⟩,⟨⟨(R Z569 u28 28),Z5321,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1559,(R (R Z5871 u53 53) u63 63),Z1559,Z1559⟩,⟨(R u116 Z2640 116),Z7532,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4737 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z795,(R (R (R (R Z5523 u29 29) u93 93) u100 100) u107 107),Z795,Z795⟩,⟨Z1833,Z6831,Z1833,Z1833⟩,(R Z3069 u107 107)⟩,⟨⟨Z293,Z4865,Z293,Z293⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5629 u45 45),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2047,(R Z7000 u28 28),Z2047,Z2047⟩,Z3522⟩,⟨⟨Z464,Z5036,Z464,Z464⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5778 u63 63),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R Z2426 u63 63),Z7273,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3830⟩,⟨⟨(R Z621 u45 45),Z5349,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1605 u93 93),(R u61 Z6323 61),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u118 Z2751 118),Z7636,(R u118 Z2751 118),(R u118 Z2751 118)⟩,Z4350⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4785 u29 29) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z814 1),(R (R (R Z5541 u29 29) u63 63) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,Z6856,Z1919,Z1919⟩,Z3317⟩,⟨⟨(R u71 Z326 71),Z4886,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1088,(R (R Z5671 u63 63) u100 100),Z1088,Z1088⟩,⟨(R u121 Z2128 121),(R Z7078 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3609⟩,⟨⟨Z487,(R (R Z5228 u29 29) u93 93),Z487,Z487⟩,⟨Z1379,(R Z5800 u107 107),Z1379,Z1379⟩,⟨Z2461,Z7377,Z2461,Z2461⟩,Z3915⟩,⟨⟨Z679,(R Z5383 u107 107),Z679,Z679⟩,⟨(R u1 Z1672 1),Z6715,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2825,(R Z7714 u108 108),Z2825,Z2825⟩,(R (R (R Z4419 u29 29) u63 63) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4818 u29 29) u45 45) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z892 84),(R (R (R Z5559 u29 29) u45 45) u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u118 Z1962 118),Z6894,(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z3373⟩,⟨⟨(R u7 Z344 7),Z4946,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R Z5709 u45 45),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,(R Z7167 u108 108),Z2207,Z2207⟩,Z3661⟩,⟨⟨Z540,Z5274,Z540,Z540⟩,⟨(R u84 Z1428 84),(R Z5835 u45 45),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2547 121),Z7469,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4038⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5419 u29 29) u93 93) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,Z6749,Z1726,Z1726⟩,⟨Z2873,(R Z7754 u28 28),Z2873,Z2873⟩,(R Z4556 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z778,(R (R Z5505 u53 53) u63 63),Z778,Z778⟩,⟨(R Z1814 u100 100),Z6794,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2956 121),(R Z7812 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4847 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z952 84),(R (R (R (R Z5583 u29 29) u53 53) u63 63) u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2016 71),(R Z6942 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3452⟩,⟨⟨(R u65 Z427 65),Z4986,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1225 84),(R (R Z5757 u53 53) u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2259,(R Z7249 u28 28),Z2259,Z2259⟩,Z3776⟩,⟨⟨Z577,(R (R Z5329 u29 29) u93 93),Z577,Z577⟩,⟨Z1584,(R (R u61 Z6015 61) u108 108),Z1584,Z1584⟩,⟨(R u116 Z2646 116),(R Z7557 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R Z4267 u100 100)⟩⟩,⟨⟨⟨Z35,Z4746,Z35,Z35⟩,⟨Z799,(R (R (R Z5527 u29 29) u93 93) u100 100),Z799,Z799⟩,⟨(R Z1843 u52 52),(R Z6839 u28 28),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨Z297,(R Z4869 u107 107),Z297,Z297⟩,⟨(R u84 Z1017 84),(R Z5639 u53 53),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2071,Z7017,Z2071,Z2071⟩,Z3545⟩,⟨⟨Z473,(R Z5046 u63 63),Z473,Z473⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5784 u53 53),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2435,Z7299,Z2435,Z2435⟩,Z3858⟩,⟨⟨(R Z646 u93 93),(R (R Z5354 u100 100) u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R u61 (R Z6455 u28 28) 61),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2771 u125 125),(R Z7663 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4384 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4792,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5547 u29 29) u53 53) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,Z6860,Z1931,Z1931⟩,Z3325⟩,⟨⟨(R u71 Z330 71),(R Z4890 u53 53),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u118 Z1118 118),(R (R Z5678 u100 100) u107 107),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),(R Z7129 u28 28),(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,Z3616⟩,⟨⟨Z491,(R (R (R Z5234 u29 29) u63 63) u93 93),Z491,Z491⟩,⟨Z1388,(R (R Z5806 u63 63) u107 107),Z1388,Z1388⟩,⟨(R (R Z2478 u46 46) u64 64),Z7418,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3974⟩,⟨⟨(R Z700 u110 110),(R Z5391 u45 45),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1695 65),Z6720,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2853,(R Z7734 u28 28),Z2853,Z2853⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨Z156,(R (R (R Z4822 u29 29) u53 53) u93 93),Z156,Z156⟩,⟨(R u84 Z904 84),(R (R (R Z5564 u29 29) u45 45) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1972 u110 110),Z6905,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3385⟩,⟨⟨(R u71 Z364 71),Z4956,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R (R Z5721 u53 53) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2243,(R Z7192 u28 28),Z2243,Z2243⟩,Z3677⟩,⟨⟨(R Z545 u107 107),(R Z5280 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1432,Z5840,Z1432,Z1432⟩,⟨Z2556,(R Z7479 u108 108),Z2556,Z2556⟩,(R (R Z4068 u29 29) u93 93)⟩,⟨⟨(R u71 Z739 71),(R (R Z5428 u29 29) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1755,(R Z6754 u28 28),Z1755,Z1755⟩,⟨Z2877,(R Z7762 u28 28),Z2877,Z2877⟩,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4666,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z783,(R (R (R Z5512 u29 29) u93 93) u107 107),Z783,Z783⟩,⟨Z1819,(R Z6802 u108 108),Z1819,Z1819⟩,⟨(R u121 Z2963 121),Z7824,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z268,Z4853,Z268,Z268⟩,⟨(R u84 Z1002 84),(R Z5600 u45 45),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2022 71),Z6964,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3489⟩,⟨⟨Z440,Z5015,Z440,Z440⟩,⟨(R u121 Z1265 121),(R Z5762 u45 45),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2265,(R (R Z7253 u28 28) u108 108),Z2265,Z2265⟩,Z3783⟩,⟨⟨Z589,(R (R Z5334 u29 29) u93 93),Z589,Z589⟩,⟨Z1589,(R u61 Z6143 61),Z1589,Z1589⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7592 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4291⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4772 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z803,(R (R (R (R Z5531 u29 29) u63 63) u93 93) u100 100),Z803,Z803⟩,⟨(R (R Z1897 u45 45) u53 53),(R Z6843 u28 28),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,Z3254⟩,⟨⟨(R u7 Z317 7),(R (R Z4875 u63 63) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1072,(R (R Z5649 u53 53) u63 63),Z1072,Z1072⟩,⟨(R Z2079 u100 100),(R Z7043 u28 28),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3564⟩,⟨⟨Z479,(R Z5200 u45 45),Z479,Z479⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5788 u63 63),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R Z2448 u107 107),Z7325,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3862⟩,⟨⟨(R Z651 u93 93),Z5367,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1640,(R (R u61 (R Z6555 u28 28) 61) u108 108),Z1640,Z1640⟩,⟨(R u126 (R u118 Z2807 118) 126),(R Z7690 u28 28),(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩,(R (R Z4397 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4798 u63 63),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z864,(R (R (R (R Z5551 u29 29) u45 45) u93 93) u107 107),Z864,Z864⟩,⟨(R (R Z1949 u46 46) u54 54),Z6866,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3337⟩,⟨⟨(R u7 Z335 7),(R Z4897 u63 63),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R (R Z5689 u53 53) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,(R Z7136 u28 28),Z2171,Z2171⟩,Z3620⟩,⟨⟨Z497,(R Z5253 u100 100),Z497,Z497⟩,⟨Z1393,(R (R Z5815 u63 63) u107 107),Z1393,Z1393⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7446 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,(R (R Z3994 u29 29) u93 93)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5398,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1703 65),(R Z6727 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2862,(R Z7743 u28 28),Z2862,Z2862⟩,(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4830 u45 45),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z915,(R (R (R Z5568 u29 29) u53 53) u93 93),Z915,Z915⟩,⟨(R u7 Z1986 7),(R Z6913 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3413⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4967 u29 29) u93 93) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,Z5732,Z1182,Z1182⟩,⟨Z2247,Z7197,Z2247,Z2247⟩,Z3713⟩,⟨⟨Z550,(R Z5287 u45 45),Z550,Z550⟩,⟨Z1436,(R Z5852 u63 63),Z1436,Z1436⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z7508 u108 108),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,Z4190⟩,⟨⟨(R u71 Z746 71),(R (R Z5453 u63 63) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1760 u100 100),Z6759,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7769,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4711 u53 53),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z788,(R (R (R Z5517 u29 29) u53 53) u93 93),Z788,Z788⟩,⟨Z1825,(R Z6814 u108 108),Z1825,Z1825⟩,⟨(R u121 Z3048 121),(R Z7843 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z287,(R Z4859 u107 107),Z287,Z287⟩,⟨(R u84 Z1008 84),(R (R Z5621 u53 53) u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2036,Z6985,Z2036,Z2036⟩,Z3501⟩,⟨⟨Z454,(R Z5027 u107 107),Z454,Z454⟩,⟨(R u121 Z1277 121),Z5772,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7261 u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3824⟩,⟨⟨(R Z596 u108 108),(R (R (R Z5339 u29 29) u63 63) u93 93),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1601 u93 93),(R u61 Z6215 61),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7613,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R (R Z4316 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4777,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z807,(R (R Z5536 u29 29) u93 93),Z807,Z807⟩,⟨Z1908,Z6848,Z1908,Z1908⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z321 71),(R (R Z4882 u45 45) u63 63),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,(R Z5665 u100 100),Z1076,Z1076⟩,⟨(R u121 Z2115 121),Z7061,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3570⟩,⟨⟨Z483,(R (R (R Z5223 u29 29) u93 93) u100 100),Z483,Z483⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5794 u45 45) u107 107),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R Z2452 u107 107),(R Z7357 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3868⟩,⟨⟨Z657,Z5376,Z657,Z657⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R u61 Z6639 61) u108 108),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 (R u118 Z2815 118) 126),Z7698,(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩,(R (R Z4411 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4814 u29 29) u93 93) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z884,(R (R (R (R Z5555 u29 29) u53 53) u93 93) u107 107),Z884,Z884⟩,⟨Z1954,Z6875,Z1954,Z1954⟩,Z3353⟩,⟨⟨(R u7 Z340 7),(R (R Z4923 u29 29) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R (R Z5703 u53 53) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7153,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3649⟩,⟨⟨Z514,(R Z5267 u63 63),Z514,Z514⟩,⟨Z1424,(R (R Z5827 u45 45) u63 63),Z1424,Z1424⟩,⟨(R u121 Z2538 121),(R Z7452 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4010⟩,⟨⟨(R u7 Z714 7),Z5410,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1715,(R Z6738 u28 28),Z1715,Z1715⟩,⟨Z2866,(R Z7749 u28 28),Z2866,Z2866⟩,Z4531⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4837 u63 63),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z938 u20 20),(R (R (R Z5573 u29 29) u53 53) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1993 7),Z6924,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3427⟩,⟨⟨(R u1 Z389 1),(R (R Z4972 u29 29) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),Z5740,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2251,Z7208,Z2251,Z2251⟩,Z3732⟩,⟨⟨Z557,Z5296,Z557,Z557⟩,⟨(R u84 Z1440 84),(R Z5861 u63 63),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u116 Z2602 116),(R Z7524 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4214⟩,⟨⟨Z758,(R (R Z5480 u63 63) u107 107),Z758,Z758⟩,⟨Z1767,(R Z6775 u108 108),Z1767,Z1767⟩,⟨(R u118 Z2908 118),Z7779,(R u118 Z2908 118),(R u118 Z2908 118)⟩,(R Z4610 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22921 ok22921)
