import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s29104 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260711) (lf 90117) (lf 90117)) (node (lf 12819095703) (lf 1035940071326973963) (lf 12819095703) (lf 12819095703)) (node (lf 12685107373) (lf 8486484158687564480566) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 1044936278686892054) (lf 1826911) (lf 1826911))) (node (node (lf 352267) (lf 3440993) (lf 352267) (lf 352267)) (node (lf 1368103) (lf 136348770959472) (lf 1368103) (lf 1368103)) (node (lf 14161600707) (lf 9150566950839874437184) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 104464745218086) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812111379) (lf 819749693805658123) (lf 1812111379) (lf 1812111379)) (node (lf 3020251149) (lf 819749697698054188) (lf 3020251149) (lf 3020251149)) (node (lf 8634004080183119200394) (lf 8634085149367948017748) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943791) (lf 130855843250256) (lf 16040943791) (lf 16040943791))) (node (node (lf 1261025489527685140) (lf 1008906381149601846) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 169328347742228) (lf 8633941016587685855284) (lf 169328347742228) (lf 169328347742228)) (node (lf 5704933395) (lf 81373255860236) (lf 5704933395) (lf 5704933395)) (lf 16577847519))) (node (node (node (lf 1138823) (lf 3408183) (lf 1138823) (lf 1138823)) (node (lf 123708011454623) (lf 1035944469373550603) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691405495) (lf 900822187572265018) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245099727) (lf 6272631660065350516762) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 13758734477) (lf 3506547) (lf 13758734477) (lf 13758734477)) (node (lf 12416508069) (lf 8486367048604578218008) (lf 12416508069) (lf 12416508069)) (node (lf 954875284611940484) (lf 8265096218100487585864) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 9076870068535266164902) (lf 12349423658) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 29138736029715) (lf 1053936879865249836) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 7896107278036934131756) (lf 7449485359) (lf 7449485359)) (node (lf 990906280989769868) (lf 1053959968065929302) (lf 990906280989769868) (lf 990906280989769868)) (lf 811059)) (node (node (lf 10404368998033136959498) (lf 918836587893719098) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11437512784544503480342) (lf 9150503893848021368884) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 22817710162) (lf 828755799320117260) (lf 22817710162) (lf 22817710162)) (lf 3187075))) (node (node (node (lf 2483200005) (lf 3162439) (lf 2483200005) (lf 2483200005)) (node (lf 2886000675) (lf 1117010364392734806) (lf 2886000675) (lf 2886000675)) (node (lf 175926223028256) (lf 1008908578629353530) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345490641) (lf 828753601639006240) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1695883) (lf 102263641554955) (lf 1695883) (lf 1695883)) (node (lf 15637880969) (lf 9150503878454858579992) (lf 15637880969) (lf 15637880969)) (node (lf 8486430125394151096454) (lf 1053952271484534856) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908937) (lf 909831590682116158) (lf 1908937) (lf 1908937))) (node (node (lf 12147925125) (lf 900818890580885556) (lf 12147925125) (lf 12147925125)) (node (lf 62126769446959) (lf 8043735273822407524396) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972619) (lf 9150639029324633423974) (lf 14966972619) (lf 14966972619)) (lf 7986667575)) (node (node (lf 14832328845) (lf 900825487650652224) (lf 14832328845) (lf 14832328845)) (node (lf 101717107974297) (lf 8634112153373526245428) (lf 101717107974297) (lf 101717107974297)) (node (lf 12618104419007622332438) (lf 114358605185036) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178765))) (node (node (node (lf 1237127) (lf 3473749) (lf 1237127) (lf 1237127)) (node (lf 1315079680977813508) (lf 123152819290123) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 7121298999747529801888) (lf 8265060184905422045248) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1859779) (lf 96768029491236) (lf 1859779) (lf 1859779))) (node (node (lf 3288604689) (lf 864774700399067160) (lf 3288604689) (lf 3288604689)) (node (lf 129205167038635) (lf 7822230229749414133804) (lf 129205167038635) (lf 129205167038635)) (node (lf 15638077641) (lf 1008918474234003532) (lf 15638077641) (lf 15638077641)) (node (lf 925803) (lf 1071984267011932264) (lf 925803) (lf 925803))) (node (node (lf 118207768879251) (lf 98963563118603) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187603) (lf 8486511174787770613804) (lf 3557187603) (lf 3557187603)) (node (lf 101553901283135817486237712) (lf 828753600028393480) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 141303956185273)) (node (node (lf 2214846487) (lf 954873081225707592) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814629418) (lf 900819988549009462) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245066907) (lf 6272586621870053474326) (lf 122610245066907) (lf 122610245066907)) (lf 3326231)))) (node (node (node (node (lf 155659) (lf 3244331) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 112159246647372) (lf 1318945) (lf 1318945)) (node (lf 1581245) (lf 8634085132875273601078) (lf 1581245) (lf 1581245)) (node (lf 53332690001999) (lf 108861718052886) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1400971) (lf 3457383) (lf 1400971) (lf 1400971)) (node (lf 10846928735012479320070) (lf 8486276976612030644248) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13758963907) (lf 1035933474928508992) (lf 13758963907) (lf 13758963907)) (node (lf 65427854647335) (lf 122056931524646) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 5570256915) (lf 864785690750451723) (lf 5570256915) (lf 5570256915)) (node (lf 3020201997) (lf 8043618180232095678508) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 9150621005030519259220) (lf 1679437) (lf 1679437)) (lf 7584211049)) (node (node (lf 88520954929289) (lf 1053942377423388726) (lf 88520954929289) (lf 88520954929289)) (node (lf 846777897163571348) (lf 8043681235024925491252) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6107586579) (lf 6272586616372495335436) (lf 6107586579) (lf 6107586579)) (lf 140753999085790))) (node (node (node (lf 1204363) (lf 3391803) (lf 1204363) (lf 1204363)) (node (lf 12953329809) (lf 1117009264881107028) (lf 12953329809) (lf 12953329809)) (node (lf 12953575583) (lf 8265060181606887161914) (lf 12953575583) (lf 12953575583)) (node (lf 14967070879) (lf 6494019610548032061466) (lf 14967070879) (lf 14967070879))) (node (node (lf 253963) (lf 3424633) (lf 253963) (lf 253963)) (node (lf 15637815463) (lf 7822320290746845429784) (lf 15637815463) (lf 15637815463)) (node (lf 47834058006599) (lf 8043744296414825070664) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243913) (lf 114360618450986) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10182836929063844724740) (lf 94565516541963) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7449468967) (lf 8633977040986658373676) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 8634085152666482901082) (lf 6376005711) (lf 6376005711)) (lf 2023635)) (node (node (lf 12550627475) (lf 963872583899070522) (lf 12550627475) (lf 12550627475)) (node (lf 105015777091735) (lf 954862084565925940) (lf 105015777091735) (lf 105015777091735)) (node (lf 22817710100) (lf 93467883945996) (lf 22817710100) (lf 22817710100)) (lf 3293443))) (node (node (node (lf 1122437) (lf 3293511) (lf 1122437) (lf 1122437)) (node (lf 11476967587) (lf 1035947770391609434) (lf 11476967587) (lf 11476967587)) (node (lf 106115691421857) (lf 1053944574903140410) (lf 106115691421857) (lf 106115691421857)) (node (lf 1153045214564942032) (lf 936849888300892192) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1433759) (lf 119855827861515) (lf 1433759) (lf 1433759)) (node (lf 1044936279761125512) (lf 8486466127796380549144) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1646665) (lf 8634031101774372962380) (lf 1646665) (lf 1646665)) (node (lf 7181459499) (lf 936857586492899398) (lf 7181459499) (lf 7181459499))) (node (node (lf 7822230218758660702340) (lf 954862082686615563) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11215908654132681342992) (lf 9150539918246993887276) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040845519) (lf 76974940848136) (lf 16040845519) (lf 16040845519)) (lf 16712130743)) (node (node (lf 12684894349) (lf 963875882433953856) (lf 12684894349) (lf 12684894349)) (node (lf 16711622839) (lf 9150639001836842729524) (lf 16711622839) (lf 16711622839)) (node (lf 999917328870719638) (lf 828744804740546580) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293453))) (node (node (node (lf 40133852209157) (lf 3408215) (lf 40133852209157) (lf 40133852209157)) (node (lf 11611185315) (lf 126452897808486) (lf 11611185315) (lf 11611185315)) (node (lf 9445602264933327044768) (lf 9150503900445091135552) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504007331) (lf 111061680865316) (lf 15504007331) (lf 15504007331))) (node (node (lf 10805715085) (lf 954846689523597323) (lf 10805715085) (lf 10805715085)) (node (lf 129205167022243) (lf 8486313016404165951532) (lf 129205167022243) (lf 129205167022243)) (node (lf 1044949476249747592) (lf 9150621000632472748108) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 925741) (lf 127556100358206) (lf 925741) (lf 925741))) (node (node (lf 118209782145171) (lf 837769590141796363) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170915) (lf 8634112148975479734316) (lf 12148170915) (lf 12148170915)) (node (lf 123709085556937) (lf 96766150443016) (lf 123709085556937) (lf 123709085556937)) (lf 136905708339384)) (node (node (lf 4228112411) (lf 1008916276754251848) (lf 4228112411) (lf 4228112411)) (node (lf 105016045559963) (lf 8633995060882726027318) (lf 105016045559963) (lf 105016045559963)) (node (lf 999920078253801626) (lf 87970996813846) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277083)))) (node (node (node (node (lf 548883) (lf 3244337) (lf 548883) (lf 548883)) (node (lf 53330676293649) (lf 1117004865827602443) (lf 53330676293649) (lf 53330676293649)) (node (lf 1564735) (lf 1035927977370370102) (lf 1564735) (lf 1564735)) (node (lf 12913153249393488019486) (lf 111060741341206) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 9887797105876965343236) (lf 3309935) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 88859811120685952352403462) (lf 7527082313574408159256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14295867593) (lf 7822338331533634011208) (lf 14295867593) (lf 14295867593)) (node (lf 127008828350631) (lf 7010555475006696325162) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14161191059) (lf 918828891312324652) (lf 14161191059) (lf 14161191059)) (node (lf 792728653582860428) (lf 9150422824656682041388) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1495239061920104460) (lf 8486484176279750525014) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 62129856716849)) (node (node (lf 6789122479188201341064) (lf 100063074762763) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1499191) (lf 9150485879449511854132) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 7453178237092054122508) (lf 14295916691) (lf 14295916691)) (lf 135255903944894))) (node (node (node (lf 1597603) (lf 3309887) (lf 1597603) (lf 1597603)) (node (lf 123705863905425) (lf 1008923970718318603) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819325103) (lf 8486457139288823463994) (lf 12819325103) (lf 12819325103)) (node (lf 1843297) (lf 7674611231267590848538) (lf 1843297) (lf 1843297))) (node (node (lf 81605370723245044590002182) (lf 3539321) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416589989) (lf 8486403077401597247512) (lf 12416589989) (lf 12416589989)) (node (lf 98530627489893313900199942) (lf 9150548940839411433544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016103) (lf 108863462883376) (lf 16712016103) (lf 16712016103))) (node (node (lf 12147925139) (lf 1116987274916986924) (lf 12147925139) (lf 12147925139)) (node (lf 16040468655) (lf 7896125292435443646508) (lf 16040468655) (lf 16040468655)) (node (lf 7449731147) (lf 1053962167089184858) (lf 7449731147) (lf 7449731147)) (lf 1728691)) (node (node (lf 8043618172539877081226) (lf 1035930177937129530) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 7010591510958326464662) (lf 963869283820683316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 7674638245168773726220) (lf 1761367) (lf 1761367)) (lf 3514795))) (node (node (node (lf 1220741) (lf 3457353) (lf 1220741) (lf 1220741)) (node (lf 12013887651) (lf 119855828041818) (lf 12013887651) (lf 12013887651)) (node (lf 141300197744801) (lf 7896107289032050409536) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214430625952) (lf 104464342564896) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1187857) (lf 136348502523915) (lf 1187857) (lf 1187857)) (node (lf 58827831877675) (lf 1008889886931681304) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729796874249) (lf 8634040108973627719756) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407411962027) (lf 1071965575314260038) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 47832447000599) (lf 981883683873701940) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460911) (lf 8634040091381441675308) (lf 12953460911) (lf 12953460911)) (node (lf 62127843434569) (lf 82472499068936) (lf 62127843434569) (lf 62127843434569)) (lf 16577781975)) (node (node (lf 846764701211852940) (lf 1035933476472012864) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12416622745) (lf 7896071254737473241142) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 90169885884436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260687))) (node (node (node (lf 9740205143286557491204) (lf 3391835) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1417381) (lf 1117019159478976523) (lf 1417381) (lf 1417381)) (node (lf 5570617411) (lf 8043744292016778559552) (lf 5570617411) (lf 5570617411)) (node (lf 1859749) (lf 6494019617145101828134) (lf 1859749) (lf 1859749))) (node (node (lf 11879456905) (lf 1008889888475185176) (lf 11879456905) (lf 11879456905)) (node (lf 8633913990596238000266) (lf 6863008545114027376684) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129206509478091) (lf 8265105231896812109908) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856897103) (lf 122059079008326) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7896026202252887867526) (lf 918834388602028086) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282388627) (lf 9150638997438796218412) (lf 12282388627) (lf 12282388627)) (node (lf 941365585509941392) (lf 104462731952136) (lf 941365585509941392) (lf 941365585509941392)) (lf 1810621)) (node (node (lf 6375858207) (lf 1053952273028038728) (lf 6375858207) (lf 6375858207)) (node (lf 102816351084699) (lf 8486457137089800208438) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853197) (lf 6494019608349008805910) (lf 14832853197) (lf 14832853197)) (lf 3178789)))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1138821) (lf 1138821)) (node (lf 12953329823) (lf 981901276059746388) (lf 12953329823) (lf 12953329823)) (node (lf 35738356211759) (lf 1116992771199991862) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321435) (lf 130851950936086) (lf 15101321435) (lf 15101321435))) (node (node (lf 13758505101) (lf 3359091) (lf 13758505101) (lf 13758505101)) (node (lf 15503646887) (lf 819738702581776408) (lf 15503646887) (lf 15503646887)) (node (lf 1745101) (lf 918844282663174216) (lf 1745101) (lf 1745101)) (node (lf 9076870068535266394310) (lf 8560081977201117233194) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 12013756563) (lf 981879282806915083) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 864785693971841068) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 8634085150467459645526) (lf 13758980237) (lf 13758980237)) (lf 974947)) (node (node (lf 828750302635278472) (lf 864793392096739386) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11437260579116744491030) (lf 8265060178308352278580) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14698569923) (lf 90169349013516) (lf 14698569923) (lf 14698569923)) (lf 17249018081))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 1053959969877868630) (lf 1335331) (lf 1335331)) (node (lf 7084410014100092207262) (lf 963872582355566650) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1585320401457250336) (lf 12349292570) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1433745) (lf 3383707) (lf 1433745) (lf 1433745)) (node (lf 15637717129) (lf 7896125281440327368728) (lf 15637717129) (lf 15637717129)) (node (lf 118211393167559) (lf 1008916275210747976) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712016103) (lf 122057602613296) (lf 16712016103) (lf 16712016103))) (node (node (lf 12147957909) (lf 837768490630152203) (lf 12147957909) (lf 12147957909)) (node (lf 12819226791) (lf 8633995055385167888428) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 1053965465624068192) (lf 14027448519) (lf 14027448519)) (lf 8121147479)) (node (node (lf 14832378011) (lf 102262098051083) (lf 14832378011) (lf 14832378011)) (node (lf 9076653869361651826838) (lf 981883682330198068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641372183) (lf 12349177868) (lf 52232641372183) (lf 52232641372183)) (lf 3211529))) (node (node (node (lf 188423) (lf 3342673) (lf 188423) (lf 188423)) (node (lf 29140078338053) (lf 1035951068658057312) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115288670369) (lf 900825486107148352) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913024035) (lf 122056528871456) (lf 6913024035) (lf 6913024035))) (node (node (lf 5435957261) (lf 810731504870522904) (lf 5435957261) (lf 5435957261)) (node (lf 102816082665643) (lf 1053925883205468184) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027399367) (lf 8634058123372137234508) (lf 14027399367) (lf 14027399367)) (node (lf 130857656139946) (lf 1071971072872398928) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 84023517438318590189256710) (lf 1053941275965161479) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 864788446912544912) (lf 8486484153190006341676) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 62128917192781) (lf 828750301493461000) (lf 62128917192781) (lf 62128917192781)) (lf 206716307161192)) (node (node (lf 990895282450497676) (lf 105560632983563) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 16711622809) (lf 7896107283534492270646) (lf 16711622809) (lf 16711622809)) (node (lf 1558297154224275482) (lf 108861583835156) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162391))) (node (node (node (lf 7379382255801213173892) (lf 3318163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 99517413499013) (lf 128652189499498) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 963875880890449984) (lf 1663171) (lf 1663171)) (node (lf 57731273482311) (lf 936849888703545382) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 14027202705) (lf 1116976279532273688) (lf 14027202705) (lf 14027202705)) (node (lf 26941055131661) (lf 7896026213243641315372) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206509461699) (lf 9150548947436481200212) (lf 129206509461699) (lf 129206509461699)) (node (lf 13503521126143398363182) (lf 122059347443786) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 18143619768341) (lf 954863182198259723) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 837768494254080052) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 114358336749576) (lf 1728595) (lf 1728595)) (lf 17249001663)) (node (node (lf 14966595743) (lf 954875276826345483) (lf 14966595743) (lf 14966595743)) (node (lf 846779546229620890) (lf 8043744286519220420662) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843421) (lf 891813891356016662) (lf 1843421) (lf 1843421)) (lf 3309861))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (node (lf 14966579351) (lf 1035940073810214988) (lf 14966579351) (lf 14966579351)) (node (lf 1548475) (lf 8634058111277509328950) (lf 1548475) (lf 1548475)) (node (lf 53332690034775) (lf 1071957876451164182) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 614411) (lf 3490145) (lf 614411) (lf 614411)) (node (lf 30239724199971) (lf 6641602569237720039448) (lf 30239724199971) (lf 30239724199971)) (node (lf 15235342531) (lf 8486511185782886891584) (lf 15235342531) (lf 15235342531)) (node (lf 61029808365607) (lf 108862791794726) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1812127763) (lf 819749699509993516) (lf 1812127763) (lf 1812127763)) (node (lf 26941055082509) (lf 9150404810258172526636) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478226456714) (lf 1008922872280514644) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040911055) (lf 127558247841886) (lf 16040911055) (lf 16040911055))) (node (node (lf 1261025489527685128) (lf 1008906378532012043) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 101716973740181) (lf 864790092018352180) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107619411) (lf 6272568601973985820684) (lf 6107619411) (lf 6107619411)) (lf 16577847487))) (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 10805780625) (lf 1053958868151468043) (lf 10805780625) (lf 10805780625)) (node (lf 12953575611) (lf 7822338323837052616762) (lf 12953575611) (lf 12953575611)) (node (lf 14967070935) (lf 7453223280784909303834) (lf 14967070935) (lf 14967070935))) (node (node (lf 7527046280383705464964) (lf 3252619) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11208532105) (lf 8633941001194523066392) (lf 11208532105) (lf 11208532105)) (node (lf 1630279) (lf 8486457146985404858440) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 1044936280029069354) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46732801122323) (lf 1053936877918584843) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 8043681230626878980140) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 9150639020528540401750) (lf 1695823) (lf 1695823)) (lf 679987)) (node (node (lf 10671579283) (lf 954865384644313146) (lf 10671579283) (lf 10671579283)) (node (lf 105015777091763) (lf 7896161325630509187124) (lf 105015777091763) (lf 105015777091763)) (node (lf 186922681647124) (lf 7010528436916257636364) (lf 186922681647124) (lf 186922681647124)) (lf 3195139))) (node (node (node (lf 9463472261) (lf 3211591) (lf 9463472261) (lf 9463472261)) (node (lf 3422871587) (lf 1008926169741606923) (lf 3422871587) (lf 3422871587)) (node (lf 1441187619047604256) (lf 8634112156672061128762) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025113761) (lf 91270202834976) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1302663) (lf 109960223064075) (lf 1302663) (lf 1302663)) (node (lf 828759099600830600) (lf 8634031073187070640152) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8486466154191170060422) (lf 9150639012831959007304) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016073) (lf 936853188446388286) (lf 16712016073) (lf 16712016073))) (node (node (lf 14295408773) (lf 918833285130780683) (lf 14295408773) (lf 14295408773)) (node (lf 62126769446957) (lf 8265096202707324796972) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714443) (lf 1117019159479058534) (lf 16040714443) (lf 16040714443)) (lf 2040055)) (node (node (lf 10805747853) (lf 918839886160166976) (lf 10805747853) (lf 10805747853)) (node (lf 12953526455) (lf 1035926877858742324) (lf 12953526455) (lf 12953526455)) (node (lf 12618104422856248573974) (lf 122055186694156) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3195149))) (node (node (node (lf 1368199) (lf 3490133) (lf 1368199) (lf 1368199)) (node (lf 1315079681447600132) (lf 1117015861950873696) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 9445602264933595545776) (lf 8486421113790339317824) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859747) (lf 12349374500) (lf 1859747) (lf 1859747))) (node (node (lf 5436088337) (lf 900803497418096664) (lf 5436088337) (lf 5436088337)) (node (lf 102816082649251) (lf 7896017206044386557996) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027399305) (lf 9150593979034708475980) (lf 14027399305) (lf 14027399305)) (node (lf 876621) (lf 108864402407486) (lf 876621) (lf 876621))) (node (node (lf 100615985504407) (lf 1116991672695062580) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959873587) (lf 8634085127377715462188) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461298487312) (lf 91268592222216) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 140754200477928)) (node (node (lf 4228128799) (lf 963880280480464968) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814629402) (lf 9150485880549023481910) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245001371) (lf 7305604289999667413014) (lf 122610245001371) (lf 122610245001371)) (lf 3490073)))) (node (node (node (node (lf 286731) (lf 3309867) (lf 286731) (lf 286731)) (node (lf 53330676293663) (lf 112157702848523) (lf 53330676293663) (lf 53330676293663)) (node (lf 12685058221) (lf 1008906379606097974) (lf 12685058221) (lf 12685058221)) (node (lf 53332690001951) (lf 8191246163922941165590) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1663115) (lf 3342697) (lf 1663115) (lf 1663115)) (node (lf 10847144907794593103878) (lf 8633850929201975492632) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646787) (lf 9150620994035402981440) (lf 1646787) (lf 1646787)) (node (lf 108203214782563847118798918) (lf 127554489745446) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10134659219) (lf 900814492534374444) (lf 10134659219) (lf 10134659219)) (node (lf 97318390292621) (lf 8264979109117012951084) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436448843) (lf 1053958868554301524) (lf 5436448843) (lf 5436448843)) (lf 7584210993)) (node (node (lf 101715631349911) (lf 1053942375476805643) (lf 101715631349911) (lf 101715631349911)) (node (lf 828761849185206420) (lf 8486403092794760036404) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14430150867) (lf 6493947545257412608012) (lf 14430150867) (lf 14430150867)) (lf 140753999085758))) (node (node (node (lf 1335435) (lf 3440955) (lf 1335435) (lf 1335435)) (node (lf 15100813457) (lf 1117009265149542484) (lf 15100813457) (lf 15100813457)) (node (lf 105015911309487) (lf 8633995063081749282874) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967038159) (lf 828755800259641370) (lf 14967038159) (lf 14967038159))) (node (node (lf 385035) (lf 3449251) (lf 385035) (lf 385035)) (node (lf 12416508041) (lf 7896107267041817853976) (lf 12416508041) (lf 12416508041)) (node (lf 56630151028807) (lf 8486466154184659615816) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755017) (lf 127554758180906) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10182981044251920580612) (lf 94567329038380) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11879702699) (lf 900814490990870572) (lf 11879702699) (lf 11879702699)) (node (lf 7449747535) (lf 1008926170815397978) (lf 7449747535) (lf 7449747535)) (lf 2023603)) (node (node (lf 14698111123) (lf 963872580610506763) (lf 14698111123) (lf 14698111123)) (node (lf 105015642841239) (lf 9150539922645040398388) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916693) (lf 8560054939110678544396) (lf 14295916693) (lf 14295916693)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 3342663) (lf 10000375941) (lf 10000375941)) (node (lf 12013838499) (lf 1053962168632688730) (lf 12013838499) (lf 12013838499)) (node (lf 106115691389105) (lf 1116994970223247418) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976714698912) (lf 12349341728) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1695903) (lf 123154362793995) (lf 1695903) (lf 1695903)) (node (lf 1044936280432230536) (lf 8634040080386325397528) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729796874311) (lf 954875278705459276) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076604459) (lf 13289062470) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1237015) (lf 954862086377865268) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 8043744281021662281772) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8781650092566125297862) (lf 828743704423596040) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023655)) (node (node (lf 14832377997) (lf 981890280943468608) (lf 14832377997) (lf 14832377997)) (node (lf 136901614297241) (lf 1116991671688364084) (lf 136901614297241) (lf 136901614297241)) (node (lf 1108007568553951382) (lf 82473304375316) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162383))) (node (node (node (lf 9739988966106397196292) (lf 3424599) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148056227) (lf 126451354222603) (lf 12148056227) (lf 12148056227)) (node (lf 9445602263833815416992) (lf 8486457142587358347328) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15772442819) (lf 114360215797796) (lf 15772442819) (lf 15772442819))) (node (node (lf 11879456909) (lf 963853892201398296) (lf 11879456909) (lf 11879456909)) (node (lf 6862972516324592599178) (lf 8633886968994110799916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 1053954470507790412) (lf 1663051) (lf 1663051)) (node (lf 630829) (lf 130854635290686) (lf 630829) (lf 630829))) (node (node (lf 118209782210711) (lf 837769595577647158) (lf 118209782210711) (lf 118209782210711)) (node (lf 12148170899) (lf 1035922479812231212) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 891813890416492552) (lf 123709085556881) (lf 123709085556881)) (lf 140754200363192)) (node (node (lf 6375596059) (lf 1035937874518523976) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276715) (lf 918834387058524214) (lf 105015911276715) (lf 105015911276715)) (node (lf 990912328639266970) (lf 90170020102166) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293467)))) (node (node (node (node (lf 548899) (lf 3309873) (lf 548899) (lf 548899)) (node (lf 10625612834976808763408) (lf 1117004867103031372) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 35738356244535) (lf 9150620988537844842550) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913148743045081579550) (lf 114359276273686) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 81000834017446539126980612) (lf 3342703) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282290339) (lf 7896017195049270280216) (lf 12282290339) (lf 12282290339)) (node (lf 1679561) (lf 7896125307828606435400) (lf 1679561) (lf 1679561)) (node (lf 135805726941383) (lf 7305703380186586021930) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10403111059) (lf 954857684640038923) (lf 10403111059) (lf 10403111059)) (node (lf 846773498580123788) (lf 7822284272944942678060) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027432139) (lf 8634058128869695373398) (lf 14027432139) (lf 14027432139)) (lf 7584161841)) (node (node (lf 720660063086346376) (lf 100064887177270) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638307680295) (lf 7822338320538517733428) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698602707) (lf 8559982881516640485388) (lf 14698602707) (lf 14698602707)) (lf 2105593))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454617) (lf 1035945571099918422) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325087) (lf 8634031091878768312378) (lf 12819325087) (lf 12819325087)) (node (lf 53332689952801) (lf 93468823470106) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1187979) (lf 3187075) (lf 1187979) (lf 1187979)) (node (lf 11879620745) (lf 900803495874592792) (lf 11879620745) (lf 11879620745)) (node (lf 98531217785703672605851654) (lf 8265123239698251857992) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257865) (lf 111062486171696) (lf 15638257865) (lf 15638257865))) (node (node (lf 14295408787) (lf 819754097288069172) (lf 14295408787) (lf 14295408787)) (node (lf 11745452199) (lf 8043699245025388494892) (lf 11745452199) (lf 11745452199)) (node (lf 6375989319) (lf 9150639022727563657306) (lf 6375989319) (lf 6375989319)) (lf 135255098540210)) (node (node (lf 10805797013) (lf 1035930175722176523) (lf 10805797013) (lf 10805797013)) (node (lf 9076653869361651925158) (lf 9150548929844295155764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641470535) (lf 96766418878476) (lf 52232641470535) (lf 52232641470535)) (lf 3547567))) (node (node (node (lf 1351813) (lf 3490121) (lf 1351813) (lf 1351813)) (node (lf 15235113123) (lf 119854284357643) (lf 15235113123) (lf 15235113123)) (node (lf 106115557171377) (lf 8043681241621995257920) (lf 106115557171377) (lf 106115557171377)) (node (lf 1859683) (lf 108862389141536) (lf 1859683) (lf 1859683))) (node (node (lf 1140957193) (lf 774702707851493400) (lf 1140957193) (lf 1140957193)) (node (lf 58827831894059) (lf 8634112137980363456536) (lf 58827831894059) (lf 58827831894059)) (node (lf 1477237857751474246) (lf 963882477960216652) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 131407411765419) (lf 13557497930) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 47832446984211) (lf 981883680853491723) (lf 47832446984211) (lf 47832446984211)) (node (lf 12953460909) (lf 963864885774172204) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192783) (lf 8191029983444245594120) (lf 62128917192783) (lf 62128917192783)) (lf 16577781943)) (node (node (lf 990879889287708812) (lf 1053947873035026443) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 16711622837) (lf 8633941017687197483062) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 91269397528596) (lf 1794139) (lf 1794139)) (lf 3293455))) (node (node (node (lf 9740205143287027277830) (lf 3440987) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12148056197) (lf 1117019160754192486) (lf 12148056197) (lf 12148056197)) (node (lf 6644359235) (lf 8265105220901695832128) (lf 6644359235) (lf 6644359235)) (node (lf 1908901) (lf 93469628776486) (lf 1908901) (lf 1908901))) (node (node (lf 14026940553) (lf 1035911486239457304) (lf 14026940553) (lf 14026940553)) (node (lf 8633913991695749628042) (lf 7379517379178834346028) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410282221763) (lf 8486466160781729382484) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856897071) (lf 127556637229126) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7896026205551489900678) (lf 918834384642424843) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12550824099) (lf 1116987273641852972) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322190992) (lf 108860778528776) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17181671612)) (node (node (lf 10805829787) (lf 109960223391816) (lf 10805829787) (lf 10805829787)) (node (lf 855787295844221098) (lf 8634031089679745056822) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1810651) (lf 93468555034646) (lf 1810651) (lf 1810651)) (lf 3195173)))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 1204357) (lf 1204357)) (node (lf 15100813471) (lf 981901273039798283) (lf 15100813471) (lf 15100813471)) (node (lf 34638576148527) (lf 8043645209526441345082) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321431) (lf 8560289131788860375062) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552868493) (lf 3391859) (lf 112711552868493) (lf 112711552868493)) (node (lf 127005875298467) (lf 8633913979596758794264) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295867525) (lf 9150503904843137646664) (lf 14295867525) (lf 14295867525)) (node (lf 9076870068535266394278) (lf 8781442906086034505770) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161240211) (lf 981879286095626284) (lf 14161240211) (lf 14161240211)) (node (lf 3288719403) (lf 9150449846254446313516) (lf 3288719403) (lf 3288719403)) (node (lf 14832771277) (lf 9150593984532266614870) (lf 14832771277) (lf 14832771277)) (lf 974931)) (node (node (lf 828750302635262088) (lf 864793387331960843) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11437512784544503578662) (lf 8486421107193269551156) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698569875) (lf 6272640659568023879692) (lf 14698569875) (lf 14698569875)) (lf 17249018049))) (node (node (node (lf 2483101701) (lf 3506497) (lf 2483101701) (lf 2483101701)) (node (lf 2617548835) (lf 117656804786262) (lf 2617548835) (lf 2617548835)) (node (lf 1581121) (lf 981886980865081402) (lf 1581121) (lf 1581121)) (node (lf 1585320401457250336) (lf 108861986488346) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1695889) (lf 83571943604235) (lf 1695889) (lf 1695889)) (node (lf 12416589961) (lf 8265060162915189489688) (lf 12416589961) (lf 12416589961)) (node (lf 127008023060679) (lf 9150593976835685220424) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257865) (lf 127555160834096) (lf 15638257865) (lf 15638257865))) (node (node (lf 14295441557) (lf 837768496066019380) (lf 14295441557) (lf 14295441557)) (node (lf 16040452263) (lf 918828889500385324) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 9150639026026098540640) (lf 14966989007) (lf 14966989007)) (lf 8121147447)) (node (node (lf 10403094669) (lf 102263910432826) (lf 10403094669) (lf 10403094669)) (node (lf 9076653868811560468630) (lf 9150566944242804670516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 104463000387596) (lf 65426780905495) (lf 65426780905495)) (lf 3227913))) (node (node (node (lf 319495) (lf 3375445) (lf 319495) (lf 319495)) (node (lf 10773132750418740527108) (lf 1035951066443415563) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 141300197695665) (lf 7822338327135587500096) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181459523) (lf 127554087092256) (lf 7181459523) (lf 7181459523))) (node (node (lf 2214731785) (lf 819738704125280280) (lf 2214731785) (lf 2214731785)) (node (lf 129204361732267) (lf 9150638986443679940632) (lf 129204361732267) (lf 129204361732267)) (node (lf 15638012103) (lf 981896876469731404) (lf 15638012103) (lf 15638012103)) (node (lf 130857655943338) (lf 14899675230) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 84023517546408279848181766) (lf 1053941275965161483) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1466419) (lf 8634058105779951190060) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 7674566185375712411656) (lf 62128917192777) (lf 62128917192777)) (lf 206716307161192)) (node (node (lf 990895282853150860) (lf 1116998269764829248) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 9150449853405433594008) (lf 8043681236124437119030) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1558295504352788506) (lf 114359142055956) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227927))) (node (node (node (lf 1138699) (lf 3342687) (lf 1138699) (lf 1138699)) (node (lf 12148121765) (lf 1117021359777448042) (lf 12148121765) (lf 12148121765)) (node (lf 1728707) (lf 8486484164185122619456) (lf 1728707) (lf 1728707)) (node (lf 57731273482279) (lf 12349390886) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 7674638256168252833928) (lf 1116976279800709144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288703019) (lf 8043600165833586163756) (lf 3288703019) (lf 3288703019)) (node (lf 129207314800843) (lf 981901274516242516) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943847) (lf 127556905664586) (lf 16040943847) (lf 16040943847))) (node (node (lf 13745439023113) (lf 963870384875814966) (lf 13745439023113) (lf 13745439023113)) (node (lf 169328347856932) (lf 7896071253637961613364) (lf 169328347856932) (lf 169328347856932)) (node (lf 5839167571) (lf 122054918258696) (lf 5839167571) (lf 5839167571)) (lf 17248936159)) (node (node (lf 10671579287) (lf 963882479503720524) (lf 10671579287) (lf 10671579287)) (node (lf 855786745484361882) (lf 8486466144289054965814) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832804045) (lf 936849887629803542) (lf 14832804045) (lf 14832804045)) (lf 3162407))))) (node (node (node (node (node (lf 286725) (lf 3326247) (lf 286725) (lf 286725)) (node (lf 14966841503) (lf 1053954470104891403) (lf 14966841503) (lf 14966841503)) (node (lf 12953559221) (lf 981884781841825846) (lf 12953559221) (lf 12953559221)) (node (lf 53332690034767) (lf 104463671476246) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1155211) (lf 3514795) (lf 1155211) (lf 1155211)) (node (lf 56628540137507) (lf 7822194189957278826520) (lf 56628540137507) (lf 56628540137507)) (node (lf 14161633475) (lf 1008911877164236864) (lf 14161633475) (lf 14161633475)) (node (lf 56631493189671) (lf 111061815083046) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 3422740499) (lf 837764092583575563) (lf 3422740499) (lf 3422740499)) (node (lf 3288703013) (lf 7527109346167288709164) (lf 3288703013) (lf 3288703013)) (node (lf 8634058123378647646346) (lf 9150593983432754987092) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911023) (lf 130857453863016) (lf 16040911023) (lf 16040911023))) (node (node (lf 88520954929301) (lf 1035927978913873974) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916265447573) (lf 7822320306140008218676) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839151171) (lf 82472767504396) (lf 5839151171) (lf 5839151171)) (lf 16577716415))) (node (node (node (lf 1335431) (lf 3522871) (lf 1335431) (lf 1335431)) (node (lf 12953329817) (lf 116557293158484) (lf 12953329817) (lf 12953329817)) (node (lf 12953575607) (lf 7896125300132025040954) (lf 12953575607) (lf 12953575607)) (node (lf 122610245099679) (lf 90170288537626) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 139275) (lf 3375481) (lf 139275) (lf 139275)) (node (lf 12416589991) (lf 864774698855563288) (lf 12416589991) (lf 12416589991)) (node (lf 47833655337027) (lf 954873079682203720) (lf 47833655337027) (lf 47833655337027)) (node (lf 1908841) (lf 108863060230186) (lf 1908841) (lf 1908841))) (node (node (lf 46732801155093) (lf 1053936880133685292) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 8265042159511796252716) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 1117010363386036310) (lf 5436465227) (lf 5436465227)) (lf 1666396739890462770)) (node (node (lf 12550660251) (lf 954865381221548043) (lf 12550660251) (lf 12550660251)) (node (lf 101717107957927) (lf 8043735278220454035508) (lf 101717107957927) (lf 101717107957927)) (node (lf 186922681647124) (lf 7305676342096147333132) (lf 186922681647124) (lf 186922681647124)) (lf 3227907))) (node (node (node (lf 10000343173) (lf 3227975) (lf 10000343173) (lf 10000343173)) (node (lf 6644097059) (lf 1035947770123173978) (lf 6644097059) (lf 6644097059)) (node (lf 175926222913568) (lf 1035930176393625658) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709890896033) (lf 96767761055776) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1433735) (lf 116557292929035) (lf 1433735) (lf 1433735)) (node (lf 1044936280432230564) (lf 954846691403137048) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8486466157489772093574) (lf 1117002666804641864) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1925227) (lf 12752191550) (lf 1925227) (lf 1925227))) (node (node (lf 14295670933) (lf 918833289358835764) (lf 14295670933) (lf 14295670933)) (node (lf 62125695672337) (lf 8634031084182186917932) (lf 62125695672337) (lf 62125695672337)) (node (lf 14966972615) (lf 1117021358502314090) (lf 14966972615) (lf 14966972615)) (lf 16712130791)) (node (node (lf 12684894357) (lf 954868683179196480) (lf 12684894357) (lf 12684894357)) (node (lf 106115288719513) (lf 9150620987438333214772) (lf 106115288719513) (lf 106115288719513)) (node (lf 122609976631495) (lf 127552744914956) (lf 122609976631495) (lf 122609976631495)) (lf 3244301))) (node (node (node (lf 1630343) (lf 3539285) (lf 1630343) (lf 1630343)) (node (lf 11611185315) (lf 1053968763756265483) (lf 11611185315) (lf 11611185315)) (node (lf 9445602264933595545760) (lf 8633995066380284166208) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15772475619) (lf 104464611000356) (lf 15772475619) (lf 15772475619))) (node (node (lf 5436219409) (lf 918817891967762443) (lf 5436219409) (lf 5436219409)) (node (lf 129204361715875) (lf 8043591158634331406380) (lf 129204361715875) (lf 129204361715875)) (node (lf 15638012041) (lf 8634112166567665778764) (lf 15638012041) (lf 15638012041)) (node (lf 876589) (lf 114361960628286) (lf 876589) (lf 876589))) (node (node (lf 118208171548823) (lf 1116991672963498036) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282405043) (lf 1008900882047959084) (lf 12282405043) (lf 12282405043)) (node (lf 101553901350691461298454544) (lf 6494019600652427411464) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1153058410315186360)) (node (node (lf 6375612447) (lf 963880280748900424) (lf 6375612447) (lf 6375612447)) (node (lf 1414162721943142426) (lf 7822338321638029361206) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999920078253867210) (lf 84672461881366) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195163)))) (node (node (node (node (lf 548875) (lf 3178801) (lf 548875) (lf 548875)) (node (lf 35736342700049) (lf 112159515082828) (lf 35736342700049) (lf 35736342700049)) (node (lf 1548469) (lf 9150593966940080570422) (lf 1548469) (lf 1548469)) (node (lf 105784551419033653416149022) (lf 8560181045397803286550) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1155085) (lf 3244399) (lf 1155085) (lf 1155085)) (node (lf 10847144912192639614982) (lf 774702706307989528) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679555) (lf 1053947873438023744) (lf 1679555) (lf 1679555)) (node (lf 108203214782563847118798886) (lf 8560289140584953397286) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403094675) (lf 918828891043889196) (lf 10403094675) (lf 10403094675)) (node (lf 95119232770189) (lf 8633913990591875072044) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921869) (lf 9150639019429028773972) (lf 44535388921869) (lf 44535388921869)) (lf 62129856913489)) (node (node (lf 88520954912905) (lf 1053942377691824182) (lf 88520954912905) (lf 88520954912905)) (node (lf 846776247694688404) (lf 8633977045384704884788) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14698586323) (lf 828747003226963980) (lf 14698586323) (lf 14698586323)) (lf 140753998954686))) (node (node (node (lf 1335443) (lf 3506491) (lf 1335443) (lf 1335443)) (node (lf 15101075617) (lf 981902375571374166) (lf 15101075617) (lf 15101075617)) (node (lf 105015911309471) (lf 918836586081779770) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967038111) (lf 7010528444612839030810) (lf 14967038111) (lf 14967038111))) (node (node (lf 647179) (lf 3473785) (lf 647179) (lf 647179)) (node (lf 15637880999) (lf 8043681219631762702360) (lf 15637880999) (lf 15637880999)) (node (lf 56630687899719) (lf 8634040106774604464200) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642313) (lf 12349472816) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10268876947) (lf 1116987273641295879) (lf 10268876947) (lf 10268876947)) (node (lf 11879702695) (lf 9150485875051465343020) (lf 11879702695) (lf 11879702695)) (node (lf 5302214727) (lf 8634112174264247173210) (lf 5302214727) (lf 5302214727)) (lf 1859795)) (node (node (lf 14698373275) (lf 981886982408585274) (lf 14698373275) (lf 14698373275)) (node (lf 100617327796375) (lf 8043744285419708792884) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832803989) (lf 8781415867995595816972) (lf 14832803989) (lf 14832803989)) (lf 3449251))) (node (node (node (lf 1155205) (lf 3408201) (lf 1155205) (lf 1155205)) (node (lf 15235063971) (lf 1053962166686400523) (lf 15235063971) (lf 15235063971)) (node (lf 106115691389089) (lf 7527172407557188288576) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214564941984) (lf 999900283084193824) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1695919) (lf 126452897726475) (lf 1695919) (lf 1695919)) (node (lf 1044936280432214152) (lf 9150548914451132366872) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 44535120453641) (lf 9150539935839179931724) (lf 44535120453641) (lf 44535120453641)) (node (lf 58830516477995) (lf 999907981276201030) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 30238247673875) (lf 963869285364187188) (lf 30238247673875) (lf 30238247673875)) (node (lf 11216124835161333678096) (lf 8265105209906579554348) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1712209) (lf 81372987424776) (lf 1712209) (lf 1712209)) (lf 2023639)) (node (node (lf 12684796045) (lf 1008911878707740736) (lf 12684796045) (lf 12684796045)) (node (lf 12953526453) (lf 8043618185729653817398) (lf 12953526453) (lf 12953526453)) (node (lf 1108003719927611542) (lf 828750302298767380) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211535))) (node (node (node (lf 79791760533807327459983364) (lf 3490135) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12148121765) (lf 126453166243942) (lf 12148121765) (lf 12148121765)) (node (lf 1597507) (lf 8634031095177303195712) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 122056797306916) (lf 15772442787) (lf 15772442787))) (node (node (lf 14026940557) (lf 981868290710913048) (lf 14026940557) (lf 14026940557)) (node (lf 8633859947400709554314) (lf 810742498443296812) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829979623499) (lf 9150639015030982262860) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 111063962566726) (lf 1957999) (lf 1957999))) (node (node (lf 6715326495144419672198) (lf 864791193073483830) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550856883) (lf 9150620983040286703660) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322191048) (lf 12349145096) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2105565)) (node (node (lf 4228112407) (lf 1035937872303685643) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276699) (lf 9150503894947532996662) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305051) (lf 7305658333195195957270) (lf 15101305051) (lf 15101305051)) (lf 3244321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756950164884619280) (lf 963886877550231636) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 35738356244527) (lf 1053942375879884854) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025195735) (lf 122055857782806) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 9887797121270128132100) (lf 3457393) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 15503515811) (lf 810731503327019032) (lf 15503515811) (lf 15503515811)) (node (lf 1745097) (lf 8043699260418551283784) (lf 1745097) (lf 1745097)) (node (lf 131407143297191) (lf 7453277332776530870314) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013723795) (lf 954857688331354156) (lf 12013723795) (lf 12013723795)) (node (lf 846771849111306380) (lf 8043645201829859950636) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724082829) (lf 981902374027870294) (lf 114912724082829) (lf 114912724082829)) (lf 7583965233)) (node (node (lf 828750302635278484) (lf 1116992772206690358) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 30239992635415) (lf 7896125296833490157620) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430134467) (lf 8781343810401557757964) (lf 14430134467) (lf 14430134467)) (lf 2105569))) (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 123708011454609) (lf 1035945568885194763) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819292335) (lf 954865383100809274) (lf 12819292335) (lf 12819292335)) (node (lf 193520556818512) (lf 8191120065332397817882) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1187975) (lf 3219847) (lf 1187975) (lf 1187975)) (node (lf 15637815461) (lf 9150485864056349065240) (lf 15637815461) (lf 15637815461)) (node (lf 98531217821735768226848774) (lf 981894677446475848) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908967) (lf 114361021104176) (lf 1908967) (lf 1908967))) (node (node (lf 117110136283283) (lf 819754091852234763) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 8265060173910305767468) (lf 12819226795) (lf 12819226795)) (node (lf 7449731143) (lf 1117012562409291866) (lf 7449731143) (lf 7449731143)) (lf 2023543)) (node (node (lf 10805797005) (lf 1053944574500093963) (lf 10805797005) (lf 10805797005)) (node (lf 9076653869361651925142) (lf 8486484157588052852788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641470487) (lf 855785093665898508) (lf 52232641470487) (lf 52232641470487)) (lf 3383707))) (node (node (node (lf 1105927) (lf 3457357) (lf 1105927) (lf 1105927)) (node (lf 8338730055520019054755) (lf 1117012563415990362) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115557171361) (lf 8265042170506912530496) (lf 106115557171361) (lf 106115557171361)) (node (lf 7181492323) (lf 111061412429856) (lf 7181492323) (lf 7181492323))) (node (node (lf 2214731789) (lf 774702701744422923) (lf 2214731789) (lf 2214731789)) (node (lf 90067113590792198824411146) (lf 1035911484695953432) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12101532530700077023240) (lf 9150548943038434689100) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 129207851638955) (lf 1044946176573243466) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 47832447049751) (lf 981883684142137396) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879686289) (lf 9150548925446248644652) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395977) (lf 6272586614173472079880) (lf 53331750395977) (lf 53331750395977)) (lf 16577650871)) (node (node (lf 990895282853200020) (lf 1053947875249963072) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12953526425) (lf 864791191529979958) (lf 12953526425) (lf 12953526425)) (node (lf 52232909840411) (lf 96766955749396) (lf 52232909840411) (lf 52232909840411)) (lf 3227925))) (node (node (node (lf 10268844169) (lf 3490139) (lf 10268844169) (lf 10268844169)) (node (lf 1482917) (lf 128651921064042) (lf 1482917) (lf 1482917)) (node (lf 6644392003) (lf 8486466149786613104704) (lf 6644392003) (lf 6644392003)) (node (lf 15571108004) (lf 96768163708966) (lf 15571108004) (lf 15571108004))) (node (node (lf 11879587985) (lf 83571944325144) (lf 11879587985) (lf 11879587985)) (node (lf 1417261) (lf 7527091331768779194412) (lf 1417261) (lf 1417261)) (node (lf 129206375243971) (lf 8634040113371674230868) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076833839) (lf 130855172161606) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7896026205551422750854) (lf 918834388870463542) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824083) (lf 819754095744565300) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322158224) (lf 8191246156226359771144) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17249001711)) (node (node (lf 10805829783) (lf 109960491827272) (lf 10805829783) (lf 10805829783)) (node (lf 855787295844221082) (lf 954863184077553718) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101305045) (lf 96767089967126) (lf 15101305045) (lf 15101305045)) (lf 3227941)))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (node (lf 106113677910169) (lf 1008922873824018516) (lf 106113677910169) (lf 106113677910169)) (node (lf 11732417495893935505438) (lf 7896107285733515526202) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321423) (lf 8781695096670051434518) (lf 15101321423) (lf 15101321423))) (node (node (lf 11610988677) (lf 3424627) (lf 11610988677) (lf 11610988677)) (node (lf 8486322024707295297670) (lf 837753101091291160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679493) (lf 7896161336625625464904) (lf 1679493) (lf 1679493)) (node (lf 8781695141208057757862) (lf 855785095679164458) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7748434236364146507923) (lf 1008900880973791243) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 7527172396562072010796) (lf 3288719399) (lf 3288719399)) (node (lf 14027432077) (lf 8634112172065223917654) (lf 14027432077) (lf 14027432077)) (lf 974899)) (node (node (lf 1269787) (lf 900822184887795723) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578646) (lf 8633995059783214399540) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8043744303020015894674) (lf 91268860657676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17248821441))) (node (node (node (lf 1409392645) (lf 3522881) (lf 1409392645) (lf 1409392645)) (node (lf 2885984291) (lf 117655261069323) (lf 2885984291) (lf 2885984291)) (node (lf 35738356162593) (lf 9150566947541339553850) (lf 35738356162593) (lf 35738356162593)) (node (lf 193520556703776) (lf 111061009776666) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1302667) (lf 94567060045835) (lf 1302667) (lf 1302667)) (node (lf 15637881009) (lf 8633995044390051610648) (lf 15637881009) (lf 15637881009)) (node (lf 127008023044291) (lf 8634112164368642523208) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712016073) (lf 130853695766576) (lf 16712016073) (lf 16712016073))) (node (node (lf 99516071190661) (lf 864790093561856052) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040583343) (lf 9150503889449974857772) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 1117015860944175200) (lf 16040730831) (lf 16040730831)) (lf 7986798679)) (node (node (lf 12684845205) (lf 1116994971229945914) (lf 12684845205) (lf 12684845205)) (node (lf 106115288719541) (lf 8634085131775761973300) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104422856248672326) (lf 108861046964236) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3260681))) (node (node (node (lf 581639) (lf 3391829) (lf 581639) (lf 581639)) (node (lf 1315079681447600162) (lf 1053965467167572064) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 141300197695649) (lf 7896125303430559924288) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892579) (lf 91270471270436) (lf 1892579) (lf 1892579))) (node (node (lf 3288473609) (lf 837753102634795032) (lf 3288473609) (lf 3288473609)) (node (lf 102815948431523) (lf 1116976278525575192) (lf 102815948431523) (lf 102815948431523)) (node (lf 13490512009) (lf 9150566957436944203852) (lf 13490512009) (lf 13490512009)) (node (lf 129207784521898) (lf 15570763880) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 84023517546408279781031942) (lf 1053941278180196404) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691421747) (lf 981879284283686956) (lf 3691421747) (lf 3691421747)) (node (lf 53331750363153) (lf 87970057289736) (lf 53331750363153) (lf 53331750363153)) (lf 25233924214)) (node (node (lf 1302559) (lf 1116998270033264704) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 8486403093894271664182) (lf 1531963) (lf 1531963)) (node (lf 122610379350219) (lf 122055723565076) (lf 122610379350219) (lf 122610379350219)) (lf 3277079))) (node (node (node (lf 106507) (lf 3375457) (lf 106507) (lf 106507)) (node (lf 11611185285) (lf 136348502524016) (lf 11611185285) (lf 11611185285)) (node (lf 1859779) (lf 8634058116775067467840) (lf 1859779) (lf 1859779)) (node (lf 61029942616135) (lf 999900283486847014) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1204243) (lf 810742494416699403) (lf 1204243) (lf 1204243)) (node (lf 24741897609229) (lf 8486322023603420708908) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314768067) (lf 9150566961834990714964) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994799) (lf 122059750096976) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143619768329) (lf 963870381587218443) (lf 18143619768329) (lf 18143619768329)) (node (lf 169328347856916) (lf 8043645206227906461748) (lf 169328347856916) (lf 169328347856916)) (node (lf 6107603027) (lf 127552476479496) (lf 6107603027) (lf 6107603027)) (lf 17248936127)) (node (node (lf 12819095707) (lf 1008918475777507404) (lf 12819095707) (lf 12819095707)) (node (lf 12953559227) (lf 8634040096878999814198) (lf 12953559227) (lf 12953559227)) (node (lf 1810645) (lf 12349259798) (lf 1810645) (lf 1810645)) (lf 3211559))))) (node (node (node (node (node (lf 548869) (lf 3195179) (lf 548869) (lf 548869)) (node (lf 8191210140627843104918) (lf 1053954472319729740) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953559213) (lf 9150566945342316298294) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034719) (lf 8560145016600784257046) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 1269899) (lf 3539297) (lf 1269899) (lf 1269899)) (node (lf 56628540203047) (lf 8043555118842196099096) (lf 56628540203047) (lf 56628540203047)) (node (lf 15235375299) (lf 8634112159970596012096) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 114360350015526) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5570224147) (lf 837764098019508268) (lf 5570224147) (lf 5570224147)) (node (lf 3288702989) (lf 7822257251347178405932) (lf 3288702989) (lf 3288702989)) (node (lf 8634058124478159274122) (lf 1035944470044786772) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1076488969238724782)) (node (node (lf 101715094462613) (lf 1035927976698888203) (lf 101715094462613) (lf 101715094462613)) (node (lf 846777897163571364) (lf 7896107282434980642868) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 5839151123) (lf 6125012663782550487052) (lf 5839151123) (lf 5839151123)) (lf 16040845503))) (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 15100813465) (lf 116555749425163) (lf 15100813465) (lf 15100813465)) (node (lf 12953575599) (lf 8043699252721969889338) (lf 12953575599) (lf 12953575599)) (node (lf 14967070927) (lf 6272640667264605274138) (lf 14967070927) (lf 14967070927))) (node (node (lf 253969) (lf 3408249) (lf 253969) (lf 253969)) (node (lf 11879637129) (lf 7527172385566955733016) (lf 11879637129) (lf 11879637129)) (node (lf 56629748359235) (lf 9150539933640156676168) (lf 56629748359235) (lf 56629748359235)) (node (lf 66528037642343) (lf 111062083518506) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 46732801122309) (lf 94567060602924) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228243495) (lf 8486403088396713525292) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 8486511200076538052698) (lf 5436465223) (lf 5436465223)) (lf 2023651)) (node (node (lf 14698143899) (lf 954865384912748602) (lf 14698143899) (lf 14698143899)) (node (lf 105015777091751) (lf 8634031088580233429044) (lf 105015777091751) (lf 105015777091751)) (node (lf 186922681647124) (lf 7453250294686092181516) (lf 186922681647124) (lf 186922681647124)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 3260743) (lf 11074084997) (lf 11074084997)) (node (lf 11208532131) (lf 1035947767908483083) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421881) (lf 9150620990736868098106) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345375905) (lf 891813892027105312) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1695879) (lf 117656804573195) (lf 1695879) (lf 1695879)) (node (lf 1044931881714614408) (lf 9150539907251877609496) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8486466157489704943750) (lf 8265096220299510841420) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181459531) (lf 1071961177267748926) (lf 7181459531) (lf 7181459531))) (node (node (lf 117110136283269) (lf 954862086109429812) (lf 117110136283269) (lf 117110136283269)) (node (lf 62126769446929) (lf 954857686519414828) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040714439) (lf 6272523563778688778248) (lf 16040714439) (lf 16040714439)) (lf 16712130775)) (node (node (lf 14832378005) (lf 954868679756480523) (lf 14832378005) (lf 14832378005)) (node (lf 12416639129) (lf 1053941276368257076) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951430) (lf 130851279847436) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3260685))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 1351843) (lf 1053968765970890854) (lf 1351843) (lf 1351843)) (node (lf 9445602264933595480224) (lf 918839884616663104) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15504007363) (lf 108862657576996) (lf 15504007363) (lf 15504007363))) (node (node (lf 9731940489) (lf 954846692946640920) (lf 9731940489) (lf 9731940489)) (node (lf 129205167055019) (lf 8264952087519248678956) (lf 129205167055019) (lf 129205167055019)) (node (lf 128107132035209) (lf 1035940071998275660) (lf 128107132035209) (lf 128107132035209)) (node (lf 925773) (lf 122058542137406) (lf 925773) (lf 925773))) (node (node (lf 118209782161559) (lf 837769595309211702) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550840499) (lf 9150593961442522431532) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573325) (lf 93467615510536) (lf 123709085573325) (lf 123709085573325)) (lf 140754200477880)) (node (node (lf 2080595991) (lf 981894678989979720) (lf 2080595991) (lf 2080595991)) (node (lf 105016045559979) (lf 8043699250522946633782) (lf 105016045559979) (lf 105016045559979)) (node (lf 999920078253867162) (lf 828750302432985110) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244315)))) (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (node (lf 53330676293657) (lf 1117004866834595916) (lf 53330676293657) (lf 53330676293657)) (node (lf 1548461) (lf 8634112154473037873206) (lf 1548461) (lf 1548461)) (node (lf 12913153249393756454942) (lf 8781541974282720559126) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 9887652990688889487364) (lf 3285391) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 10847144912193109417990) (lf 9150359763266782461976) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1745091) (lf 1116998268758130752) (lf 1745091) (lf 1745091)) (node (lf 131407143526599) (lf 828759099868315690) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 12013707411) (lf 918828887084204043) (lf 12013707411) (lf 12013707411)) (node (lf 846773498580123812) (lf 837764096207568940) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5167996941) (lf 1117009263874408532) (lf 5167996941) (lf 5167996941)) (lf 62129856913457)) (node (node (lf 101715631349909) (lf 100064618741814) (lf 101715631349909) (lf 101715631349909)) (node (lf 846777897163456660) (lf 900818889037381684) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14295916739) (lf 7305604284502109274124) (lf 14295916739) (lf 14295916739)) (lf 140753462083774))) (node (node (node (lf 1597587) (lf 3277119) (lf 1597587) (lf 1597587)) (node (lf 106113677861009) (lf 1008923973335646294) (lf 106113677861009) (lf 106113677861009)) (node (lf 12819325111) (lf 9150503897146556252218) (lf 12819325111) (lf 12819325111)) (node (lf 8265145767599913156766) (lf 7453250302382673575962) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 385055) (lf 3506553) (lf 385055) (lf 385055)) (node (lf 15637733513) (lf 8265042148516679974936) (lf 15637733513) (lf 15637733513)) (node (lf 56630687883331) (lf 963880278936961096) (lf 56630687883331) (lf 56630687883331)) (node (lf 13282196226605860044872) (lf 104465416306736) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 99516071190675) (lf 1116987273641295883) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 7822338316140471222316) (lf 12819243183) (lf 12819243183)) (node (lf 6375989323) (lf 1035947768579670106) (lf 6375989323) (lf 6375989323)) (lf 1859763)) (node (node (lf 120409073868947) (lf 981886979388424203) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642742935) (lf 8486466143189543338036) (lf 105015642742935) (lf 105015642742935)) (node (lf 120960574963860) (lf 7010555458514021908492) (lf 120960574963860) (lf 120960574963860)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 3424585) (lf 11074183301) (lf 11074183301)) (node (lf 11476983971) (lf 1053962168901124186) (lf 11476983971) (lf 11476983971)) (node (lf 106115691323553) (lf 7822320312737077985344) (lf 106115691323553) (lf 106115691323553)) (node (lf 9445746397716005126304) (lf 1044936279357980704) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7600842271574581133446) (lf 9060614155) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1400875) (lf 9150566928849641881624) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 8043744298613848326220) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407411962059) (lf 1044943977549987910) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 30238650343447) (lf 963869282075574283) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702701) (lf 8486466138791496826924) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412361) (lf 828744803935240200) (lf 53331750412361) (lf 53331750412361)) (lf 2023607)) (node (node (lf 14832279693) (lf 1008911876090232843) (lf 14832279693) (lf 14832279693)) (node (lf 136902151184565) (lf 837769593765707830) (lf 136902151184565) (lf 136902151184565)) (node (lf 1108007568553853078) (lf 87970862596116) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3244303))) (node (node (node (lf 9740205138888510980100) (lf 3359067) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611185285) (lf 1117019160485757030) (lf 11611185285) (lf 11611185285)) (node (lf 5033746499) (lf 954868681635692608) (lf 5033746499) (lf 5033746499)) (node (lf 1908963) (lf 130852890460196) (lf 1908963) (lf 1908963))) (node (node (lf 10805715081) (lf 981868287690473483) (lf 10805715081) (lf 10805715081)) (node (lf 8633913991695816810634) (lf 9150395803058917769260) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 120410416455883) (lf 1117004865827897420) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929895) (lf 114362497499206) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7895918115861830975622) (lf 900819990092513334) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282388643) (lf 1053936878321745964) (lf 12282388643) (lf 12282388643)) (node (lf 8265082710607389065360) (lf 999900281473581064) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2105533)) (node (node (lf 6375596055) (lf 1035937874786959432) (lf 6375596055) (lf 6375596055)) (node (lf 105015911211163) (lf 7896161326730020814902) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853205) (lf 91269531746326) (lf 14832853205) (lf 14832853205)) (lf 3326241)))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 10805829785) (lf 963886874261880843) (lf 10805829785) (lf 10805829785)) (node (lf 35738356244511) (lf 9150639002936354357302) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025195727) (lf 127553416003606) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 11611021453) (lf 3482023) (lf 11611021453) (lf 11611021453)) (node (lf 12282355879) (lf 8633895965198249279512) (lf 12282355879) (lf 12282355879)) (node (lf 1646725) (lf 8633995070778330677320) (lf 1646725) (lf 1646725)) (node (lf 135805189808295) (lf 96768432144426) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161207443) (lf 963864887317676076) (lf 14161207443) (lf 14161207443)) (node (lf 846773498580074636) (lf 8633941012189639344172) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832738507) (lf 9150566962934502342742) (lf 14832738507) (lf 14832738507)) (lf 13577312605488242360368)) (node (node (lf 828746454143238280) (lf 1116992772475125814) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638307581975) (lf 8043699249423435006004) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 87970325725196) (lf 14430134419) (lf 14430134419)) (lf 2105537))) (node (node (node (lf 872488965) (lf 3408193) (lf 872488965) (lf 872488965)) (node (lf 8265006124671624741008) (lf 1053959967663112203) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12819292319) (lf 8634040099078023069754) (lf 12819292319) (lf 12819292319)) (node (lf 193520556818464) (lf 7453277323980437848090) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1302673) (lf 3416479) (lf 1302673) (lf 1302673)) (node (lf 15637880997) (lf 7822338305145354944536) (lf 15637880997) (lf 15637880997)) (node (lf 98531217821735768159698950) (lf 9150566955237920948296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915977) (lf 8781587024572645507120) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10268876933) (lf 837768495797583924) (lf 10268876933) (lf 10268876933)) (node (lf 16040452267) (lf 8486421102795223040044) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 1035951067114553440) (lf 14027448523) (lf 14027448523)) (lf 8121147495)) (node (node (lf 12684894363) (lf 102263641997370) (lf 12684894363) (lf 12684894363)) (node (lf 9076626847213796245654) (lf 8634058110177997701172) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 47834326425623) (lf 909828289194442764) (lf 47834326425623) (lf 47834326425623)) (lf 3178761))) (node (node (node (lf 73735) (lf 3244369) (lf 73735) (lf 73735)) (node (lf 1351717) (lf 1117012563684425818) (lf 1351717) (lf 1351717)) (node (lf 106115557105825) (lf 8633977051981774651456) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913024067) (lf 114359947362336) (lf 6913024067) (lf 6913024067))) (node (node (lf 3288473613) (lf 774702708119928856) (lf 3288473613) (lf 3288473613)) (node (lf 90068884478223274941366282) (lf 9150620972045170425880) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1477237857751474184) (lf 8486484170782192386124) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 130857656139978) (lf 13960151120) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 84022336846697872777953286) (lf 1035926879402246196) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953460881) (lf 8265123224305089069100) (lf 12953460881) (lf 12953460881)) (node (lf 62127843418185) (lf 84671522357256) (lf 62127843418185) (lf 62127843418185)) (lf 2039929)) (node (node (lf 990895282853200012) (lf 105562176880704) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 16711688377) (lf 7822320307239519846454) (lf 16711688377) (lf 16711688377)) (node (lf 1558297154224275530) (lf 12349243412) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277077))) (node (node (node (lf 13490135177) (lf 3277151) (lf 13490135177) (lf 13490135177)) (node (lf 1351813) (lf 128650377510923) (lf 1351813) (lf 1351813)) (node (lf 1630403) (lf 8634040102376557953088) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 891813892429758502) (lf 1892455) (lf 1892455))) (node (node (lf 14027071633) (lf 83570400100363) (lf 14027071633) (lf 14027071633)) (node (lf 26941055131685) (lf 7822239236948668891180) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314784459) (lf 963886876006727764) (lf 129207314784459) (lf 129207314784459)) (node (lf 110620845065368920025317422) (lf 114362765934666) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1253401) (lf 954863185621057590) (lf 1253401) (lf 1253401)) (node (lf 6863008549520194945170) (lf 7084387492795500675124) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008921229187940496) (lf 111059801817096) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17249001695)) (node (node (lf 12819112095) (lf 1117002667811340360) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844155546) (lf 9150539923744552026166) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101305037) (lf 855785094336987158) (lf 15101305037) (lf 15101305037)) (lf 3260709)))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 123705863954585) (lf 1035944471588290644) (lf 123705863954585) (lf 123705863954585)) (node (lf 11732412989545260630046) (lf 8633977048683239768122) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321375) (lf 6272613645666841002010) (lf 15101321375) (lf 15101321375))) (node (node (lf 112711552835717) (lf 3473779) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879637157) (lf 8043645190834743672856) (lf 11879637157) (lf 11879637157)) (node (lf 1745029) (lf 8043735289215570313288) (lf 1745029) (lf 1745029)) (node (lf 9076843046387410583718) (lf 909828291207708714) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1220629) (lf 1035922479140667403) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 7822320301741961707564) (lf 4228259887) (lf 4228259887)) (node (lf 14832738445) (lf 1035945569556414550) (lf 14832738445) (lf 14832738445)) (lf 811091)) (node (node (lf 10404224882845061103626) (lf 918836583665713163) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11437512780695877238806) (lf 918833287546896436) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1744981) (lf 6494019602851450667020) (lf 1744981) (lf 1744981)) (lf 3162371))) (node (node (node (lf 2483134469) (lf 3547567) (lf 2483134469) (lf 2483134469)) (node (lf 6644080675) (lf 117657073221718) (lf 6644080675) (lf 6644080675)) (node (lf 175926223028272) (lf 8634085135074296856634) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025212113) (lf 90170691190816) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1433739) (lf 100064618266635) (lf 1433739) (lf 1433739)) (node (lf 15637815433) (lf 918817894384107544) (lf 15637815433) (lf 15637815433)) (node (lf 7896134315035445444742) (lf 1035937872975020104) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2040041) (lf 891817192172601406) (lf 2040041) (lf 2040041))) (node (node (lf 117110136316053) (lf 864790088797028363) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 7896161321232462676012) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 1053968764158951526) (lf 13893198023) (lf 13893198023)) (lf 7986798647)) (node (node (lf 12684845197) (lf 1116994971498381370) (lf 12684845197) (lf 12684845197)) (node (lf 12416639157) (lf 1008905280094470196) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856248672278) (lf 111060070252556) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293449))) (node (node (node (lf 1122439) (lf 3424597) (lf 1122439) (lf 1122439)) (node (lf 1315075282931302404) (lf 123154362925152) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 141300197630113) (lf 8043699256020504772672) (lf 141300197630113) (lf 141300197630113)) (node (lf 1925347) (lf 93469494558756) (lf 1925347) (lf 1925347))) (node (node (lf 5435957257) (lf 837753102903230488) (lf 5435957257) (lf 5435957257)) (node (lf 129204227498147) (lf 7527082324569524437036) (lf 129204227498147) (lf 129204227498147)) (node (lf 128107132035271) (lf 8634085144969901506636) (lf 128107132035271) (lf 128107132035271)) (node (lf 1071985919098699946) (lf 15973417070) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 100615582834835) (lf 98965107114036) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959857203) (lf 9150566939844758159404) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192721) (lf 90169080578056) (lf 62128917192721) (lf 62128917192721)) (lf 25233924200)) (node (node (lf 2214846491) (lf 918844284206678088) (lf 2214846491) (lf 2214846491)) (node (lf 34638576050203) (lf 8633977046484216512566) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 127553281785876) (lf 122610245066955) (lf 122610245066955)) (lf 3293463))) (node (node (node (lf 221195) (lf 3408225) (lf 221195) (lf 221195)) (node (lf 12148056197) (lf 136347495825419) (lf 12148056197) (lf 12148056197)) (node (lf 13624729795) (lf 981890279399964736) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616103) (lf 1071957877524906022) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1543675923) (lf 810742500255236140) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 8633895976193365557292) (lf 3020251173) (lf 3020251173)) (node (lf 8043708269824413548682) (lf 8486511196778003169364) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943823) (lf 127557308317776) (lf 16040943823) (lf 16040943823))) (node (node (lf 18143619751945) (lf 981884783385329718) (lf 18143619751945) (lf 18143619751945)) (node (lf 1387137825643986964) (lf 8486367063997741006900) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5704933443) (lf 8781650052977196253192) (lf 5704933443) (lf 5704933443)) (lf 17248805055)) (node (node (lf 14966579355) (lf 1035940073541779532) (lf 14966579355) (lf 14966579355)) (node (lf 12685107381) (lf 963870383332311094) (lf 12685107381) (lf 12685107381)) (node (lf 1810637) (lf 999900282413105174) (lf 1810637) (lf 1810637)) (lf 3227943))))))
set_option maxRecDepth 524288 in
private def p29104 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22417942eb81120baa176c08905d90bbe04482ee9e47022479142f181120bc2260c065098105b6030816c82e701840b9417580c205d203cc05f00f105c6030817082df01840b744c380ca130a262c065098912fe03284be9e8f11fc7a34f1180c63c42817c7950ee540b603081f5031605b2400d00900d506160fa8061030a2002815c66b00653fae28e857083a703747f541d183a61dc40e8502988ba1dca7fcc7470ec53efe18f80e1087a0d22263c065098d11a607b857088c311a43b784608fbf07b43ef47c9863a035c7df82f90f91200e00a8ff91005409e07f817902ad409608680329e6f057c08e4f2581123c923e8c0491e6d0a2e02d828a81631f44058500380b6400a811c0f90a7714ec0674ccf8b72333a3fdc7fb012540861a880ce8faf223c3eb501f90821eda80ec3c70765406e1918fbea033022419580ce8a07022c2814fdb81623f6c0ac45078116141a196c063065a033a80bc3970fbd404e3dd88088f4f037429687a68a4b149402b846f2025405602b9013899a12ca808c0dd0a661a043d3500f8ff6023a7e1c05702fa05623d3c4cf00ae1e9a3e5c7cb016122de7e1828a913722dc44d87248f93023c3e48802a01b015c806407380ae01ca806c03b00d53f860be80db063a1f7a7e5c05711291f7e02b87df10f2200c144800f000a3f2a3efc0570f7e1f7c7f0482f911e20ba801c10303ce02041ef8397033e400c3f3c7db0fcd3f3600a80b11f9a1e8a405c8791015212e419884a906320c443c87ea8ff71fec05847cd8f9a02c23f2c3df01621f940cf500b9ff61112804cff10425401e02b80d3011e01b4802c7bb0f89400e081815685ab0f7c16a50018b06180c2ec4fff81020b52414c8b710513ff640587c990f21f227fdc8a910713fe643c87a89f3315f47db47b18f62218a2bbc5770c6d21c645b8870904f3e6441348a9915622a23e9c7d30161217645b885c9fef0d7c1be47b5887e1ed4413429f853e0eca7d7cfaf06f53fd61af837a9fe714f406747ff91461ffa7f8c7ed0f77228c3dd4feb80b63faa7f7c05901623f6c0ae4fed9172209a7a8cfaf0eb501160228f509fd700e40354fb19f621d6a3e1c8b50f853f96040805b04823f9416b87fd100f22d44034fd7845a11aa422c05b1fc91fee3e588b30f811eae06b830306951e863fd88030f421eac3db88491fad1f3e3e780b08f4f02c43e587cf0f421e9c3db88451faf3f5c0374fe9914621127f3c80310f221227f2c24105153f8e23785b9096d3f86035800302ad3f7e04783490f8622d44074fdd811614dc0674fd99fb202c23edc8a30fb53f6e3ed88a30f9d3f663e88f4d02ad204e3d588129faf001c25947d991661f627eac0590076036c0be889580d602c444a87b68fd3223c3f44fc79f8e1fea7e9c1e702ad3f4619c83b69f9f22cc3fd4841916621023f2c7e51f9b22d43e64801821605b23eec7dd111e20027e5c15700d63f263ec8fc791661eda7e0c0891f813f163d588029f87200c05887ab0fa53f0619a82ee8363021c0d84fbf84820a220d8c1130361225645987ca8f5f1ebc44a4fbd8dc22dca7adc2751eb53eee04381b09f73151432448258ab61ab47b447b38f6620927c5cf8b104d3dce20485ff1ee51ade35b87629f6f168c7dac8630eba1ec63d888ae9f671cdc35587589efb3df44134fb186fa3ebe4538817916e205a7d6c8a70eb91eb645487ad107210fa7d5c57b0b453ea639e84ad0b793e9e1b283889f4b1ec444186369f471c8c1be4835849a00ca3dac7b510693e8642f85a29f3f220c3d8883b08813e762be85d89f37083c2204f998f6a20d42204f97906a207e45c881e9f2b18d442e88b710fd3e4e111813b03a93e462c185d89f1f162c7c6c5fd027616ba7c5c8b910293e261ae837c9f0f01dc2744f858be21dca7c1c1510739227644e872490bf22ac42f4f818e861e2a3f1c7b10fc53dfe42d886f917221ba7bec8b911493dee42d88679172219a7bcc3f507ee0dcc1764819915620627bbc5ff013208ac0eb4f7584a60cdc1764f73845202640eb4f718e8205442df4f6f88121dca7b6c33505d508361a3820d08893dae19982ec9ed31d647b3c6350aef22a445588808adb15b405d85769ecb15ec2d04f63803600bc2504f61849609241fc4f5f87ea0fe40448249066a0bb27aec42307e9173e23f85ce9eb70f347acc405070d3d5e6bc84cb1ae520361a587fb116620327aac40107f11da63a187689ea71e5c20387729ea3017c077818d00f13d3e4238f4d911e1f727a5c3ff06ce0e1a7a4c0c1018e00ca126c24b049a1cca7a3c0650a7e12fa7a2c1110b393d0e2fb85209e831c9c39685ca9e7f07e4317476b8f361daa79ec7450ed13cee3a187668c8f14ec2ba45cf811614fc27f45c98b9e1ca42e446458c8e19143b94f398c8218fc3b94f35811611e479a44d98a72019426c847709813cde02f80f309c601e279ac5130a6e13fa799c5950b2e1cc4798c3871e5f09fc13580329e5b17fc795c40f0ee53ca62048f278bfe1dca792c33705dd3c8e12782ea9e4317dc3b94f1f8222046c0ea4f1d8e721d7278dc73b0eb93c662c7859100653c5e3ae871d06f53c5678a86e504ea2f1a78ac27104ea2bb2789c36308260f82788c24f06660a72787c6031e1b160c2eb4f0b8aaa3c1a784c5570ab6338a783c4ad09a5) (ReplayFast.packedGroup 6 0x439e0fd811302e9433e29f90cea1cb0d942068388a1c707f41f78335087143861f78f6ca1bf206441c50dd88420db41f950db8bfe02840ed432f88d60cbc32850d986a611aa86bc26d070d43562fa8772a1a7164c2f350d181da15ca867c47f0981433635f8762a197028418b50c981da028a863c04d0a32431623c84a0a18717bc2c685aea1830d9c1fc50bf84f60e3285ec1ad03b142ee3aa85d0a1731d541da50b7880a09d41c750b58e5a19d4029847b094142a62c585aea14f10143b950a3905620647fb50a185c23d5284ec85f1055426e32f86d69f4308b42324a718be213dc2f24a6b8be6291a532c87f0c69296e3aa81670b95291e0d685e6946b198c0194a21915e1d72500c07f010642342be8fa110e5261e43f888110ba22a42d1871b0eb9247e107863c919b29ac8518a6b119a01ec03f808300fa1ba4370891f14ca02844c38a4709ee40ec6c882df091a12740d58032930f261c416887500fe020c84690a693db42e41be49b38cc619840194987a13a1e5452d8a21115e220c3c98a71130e26cc5238623146a1ce43008a6b104a18d44f6855909262802510d09d0f2629c44c389b3148e188c78e8a34936742744c387770ef629ac03f8081216a1ba4370891f14ca197c39986d906b60b8484d498780fe020c8508a471366288484688731152261a4d9ca6b0dce12645004987a142291c85a909d0f2629c4535876f1e36261c3a790b70e6642ec4d9842f0f220fcc36890a8a17701fc04083e521731c743ae50b780fe02041ad836d213542d6535807f010615e42ed887310be1b9c50085a1214f126451050a1a13a1db4466807b010601f485a8a65214e1cb48508a0109ee17a436e86d7066e1bfc0d380cf013236fa853d09d14d61db485385e4a16b1b8453550b38e721d74858cffb0881086e115821b019d42be0a2838ca15b0cf438350ab84ea0e1a854c6e114c9429e27b90a38dce280284ed09d0bfe428a852c4110881428e50090a18dce29aa84fc2e10db142763b9840f123e1ba4535509b87ca26ca84cc65f0ce9425e17083f2a12b0d7c1f2509386a6118a848c78507e9423e800887311521d72846c57d0bb53fa63a687909093016c4248fe91f8a1f3c005828aa117020c29887caa113021407480ce9ee717fc7b98409019e02140eb50878be217aa44cc8891131107e1ef841ea10b11e42834db181be034c06e8db0a03f11bc2678f4f8966227e80f806e82bb01642dc889f1e9e0572841c6650dad42062fc81da8c43188483fc5930bc919f6386867d0ded41f621e81e3100141ee0f6839702ad3f9e06e832304823f9a83cc5930bda18542f250778f6e01ba83ac1c90ee540ae336902aa0e700bc0878111098e41c634786930e6541be2fe8772a0db17fc05144838e9e1e22240c48309021cca3f2c081064a1f92835c40d070d41a645a828a88bf3f94250445788be115c3b950678a721302832c1490bfa075a435c86b10e6175a831c57d0bad3f1e11d900d1f8e0a22830c7270ec9417e1b28386a0bb136c260505b88a61dca82cc74d0f2a186c3c65057840605b282ac33106b1414e37f8788a0a31424048504f8f2e1e2a826c5fb0ee5412e1ef81e9033d20262078314865f0cbc102902285af08f416b880904bd412633286dca08f3fc410a504586be0f82821c391087141062fd85aea07f0dec40b8837087d40f641688750bad1f9e1048192834305643f381a0a037406c21c503b8cbe1b7281cc477098d3f9e17c80371fcd40de2a3903588ee1302819c7430ec5409e21c874d20370cf43c44fd3821605b23eed01b0fba3f4a80ac86d0e49404e3dd806aa023077c01c8800a00f03b428e80a29fcf0b5c809806a9fcb11f423d87329fc701ac7e48fd29fc31e4c79d4fdf8f2a1d3430d87889fab207c40a48098fea20227e1c31d1167035c01f8303116522e62be85a0877319142ba43b187621cac1dc48b785ea142405148b59fce12ca459c07d1fbd1f2603e87c88ff701f43fd48ab80b622da3d3c0830f4d228e18e90108f4301743d048a183c23f5216ac08105a9227e2978fe2913b01f4803489783c2409a449c1e11f8522460f08fe0911f149c80a488586463f92037c05700dd01ae02b806a80e3015c038406d80ae01b20cfc07f033d0a2602d8288812701f4049409580fa025216bc08105ad068603f81a089670174259408f80fa023a258c05d096112de02e84b6896b017425a428d80b60a32148c05b05210a3e02d828e82bb01640ae415980b205620adc05902b5055e02c8156812301f4048486b91562272427c8ab10d520fe455884e904722ac41147a591461e923fac8a30fe91f5645187d48f9722cc3e5479f91661e7a41ec83f1079207641f881c910722144414875910a21d2436c88510d9218e442886290a722144294889912e222242ac89710a9214644b88508f5322e43d448339066224a445c833111521ee419887a90b320cc42c487990f222423fcc8790ff121de44788768f4722d43d147f3916a1fca392c8a10e49226644f87248f53226439240158f5200523d2c7a500291e8e3d180148f3f1e7c00a480181b6015c400501b80b6406a7e9c10300b23f4a7c9c5fd1f2540c63a387669eeb02247ba4f6b81123daa7b6c0891ed913fe04584fe81470214051450181161402282c08b0a090a76031829c85e7)) (q (ReplayFast.packedGroup 6 0x347c51f8a3b0f2a1e343c5861f0c3a1c14748c6fb1c5b38b40674e718dc6334a716cd210dc6334c2b58d210ba61b945a9809b210a3d0a710c19d07c537c61fe90dc9b5f0ff43b94dad8e961e226d5c7370eb136962c587550e65368e3a483c90ecd367e38d871d224d366e2fc864e87830f048724d8b8e9e10947ea4d838b26179486785d09acb07dc879495587ae25526a3c67500a643124eec65f05b61b624d3c7550b8d26861b581350719263620780a10625261e2458497006525d60458089209125563cd876486230c4420d4931810a02244aa4311810a02241a9826d06212496136838e8837448c20d89251d8224c24b5c11f0b45257604580870be617a24a2c46f1f9924963cd80211e75143e06080b30116021428749158b16186c3a685ca920f15a432849038116022481d47258e4a218c2d048ff8bfe148237cc8a71e35106e4ee80211206106c48a83630e761be247dc5ed225d1be604580890eba229c37c891111f6226c32986dd124a1b1c3648e9e91f7022c04385790afa421c48d441b9206106c04280870812076408f81451e3623fc46bc8a7102e3fda20dc5fb0df22442010c3d711f6008420d897512060f541e689070bfa23fc46b8363122a0494892493b824a237a483c3cd07aa102481480188df3022c04486f891bf0df443cc81d11621d723d3c9870c6d1be6371903b1249106e01080850112241c1a98271062100861eb88fb0042106c4b5469588120214043912c88370f541e6841a8a6317d4854441b92760d7446f8085010e102478d88a7102e0df408f812503b217f44d3402187ae23ec01080850112021c1ea83cd0812006422c844d131a251471083d5079a102400c8459089a263405f808b010a01ec044802b12ba14c420d86950606360c1cb8d9a8d2b37c41cb8e7088370ab414e82ab083514c604280891d220c0c6d1441b8cee07a420d86f91b4e360c6cf8dab1a8e01643d380dd1b4a1a546d6870f0a611be633b8303007e37c46b28e991d2a01640698e9d1d261a5474d908b0a621edc356806e8a6314c437c88790fa525761e6808b011240ec372895c931b022c042808905a226841ef8daf13192686168808b0112362c4c6d03b131a25764ae89a11fe938866c48de11c5238b41cb83031c4e0a847104daf85fa0bdc6d75131914e205c7fa4d8b810a021c17e82f71b1544be04580870c3217a2896c5f9045a075a7c1c6a50ce9295e2be85a29457022c04385ef205926fe3a08f8291f723ec4df49659036218c7d548fb932e0d8c20483d5079a23ec4b2801908ba1dcc2fe85f31456295c895c57d024a449e2d1906586fa20744324019810a00a400c808720ca0742818c08501120c4a816c58d0bd5407e042808906293f563cb878c9ee71e4c1ec903092eb101c042808912e93b063748a8093bb022c04489dd0dd240ec53c4e9d8a5a407a503c08b01121b84373903b140d284e4ee8a790dd224924eec6e10dca24aa4bac3530625255613683148f671cec1ce875d0f6622c24a5c61b0c99251604580890dca252a287c5750a410c0604580870b2617aa010c301005202f40b68a1313ba143c01480bd02da05d47c783010296030405f8021011602140448087082210e420482251ee607440eb811f027217cc4a289750dc6252e81d898c928b022c04483630e763a744a5894512aa15f42d1885b0f521b8c32986dd12b93a7639d836306fa3f541ce4db5810a021c2fc822703ad277604480871c723a841ef8ec48a1f00a405e816d14260c040ba80bf0a1e1dbc207840908722772509c085010e062c0c381d093bb022c0449031132e277449884131d3a0b4481d8a7a8a1f00a405e816d02ea0c0405f808b010a021c8938225030a40b421c81d90eda17fc8188a13132e27742098db50a1e3b02893c029017a05b40ba8f8f010a021c0e881d7023e04e40c3876d0be640c452b8a2b12ca169e2be8ff71036218c2d34301805202f40b68175010a021c1808187030a449c4df90310eda1dbc0eb51298f62168a893c029017a05b41808139127625ac1ae811f224b0df44d0c81d11623c6a180c029010a022404381d1205a268420789071b720c0475049a1810a021c0ec85ff1342022c0428db90a1e3b4a86cc40721b1448e48386e913753f267e48156a243013405147198e321c7c2de4309902e0c241c0425184a2094c399511f8ede0dcc399825307f1447620790c8a23703e42b9511980b608ec3cf505d88ee417288bc5010a0e17c48695115810614bc3e551138476096a888c0eb0616028a887c1f7019d443607a910b83f2033a7f7c547098912be12482ea8523040c0f380590f9a1f3c7f787a30ffe12bc1485109906e20e440b88a91e2d011e0238078a20f3c1474586871de544163ca86489c1f01847074a478b26291a881d0f3019e021c1fc50eda1da0f6c0fb840d046e44062fc902ea1ff42c478d50ed83ee08dc2fc87470f3243b487ec4030ee543ee03e8fda9c1f01942e44ded8a8e1e221d0ce0d1c1e19fc6f6439987321c741d04ffd85f23ff287cc04f02913ff60478ffd1ffd43de3cc8772a1db07dc21c90ed017208da87ac1e70206067a802d005011d414606980370c8641442b750f381120cd406750f182323eea7edc0591fb543be0298032a1db10e419e861b21d71e543c450e98ea61cca1a6c7110699) (ReplayFast.packedGroup 6 0x1576264903c801301942bf8ecb139a224c2ad855d0aaa15fc0048f7b02ee134406380c300ca018c030805f22aa3bcc7048e831bb2064c3178a09007203fc2f886731cce40343db87b90fb21f0c83d8ee30efe1dcc0e490409ef7002444989cd09a215fc86680c70186019403091551c123764317817b218623e447588e70a9f1d7c1b0c7b11ec9002606180b50012063c8144009939a13442bf854f0aaa15742ad90cd00ca454c0bb8ef31ca628247bd836100113dee44989cd22aa156c2aa857f00ca13447798a09023e031c061862f0be2019403187730cde12643bb877b144a1a8c7bd436180ca01847048385023e0d8443488a70ebe258c7e4837d1036218c7b2849914513f26391871d0b790d860f08177023e205c42e8f6522ce0e041be900d06ba0d847e451678932251a8a9c9cd0ab6454c47a4893939a224c0bb916722a6030c05a9029a27e08dc0e39028a2cf224c4e6857f00ca01848b3817b1c11459e2bf915180ca3762845c17d1b95224e4e6857f0aaa1574449915109a2019477985b10ce60194030805f1c1237640c98e67007203fc80687b70f721f643e1815903ce38ec0da9041812236f2752c58b2081354e27b86d691272734268857f0a9e15742ad88f50b6201940c78ef31ca6002603080651c1207840318e83004a19cc733803b201a08ec3db87b90fb21fcc449815b04be0024081839705ea228471d8ee30646438475249cd8afe233e02f80651ae515fe2a7855d0ab6433426584cd14fa1d7c45388a5115e217440f888322ce28947b285a90b4218dc38d87230b0215fc2be8a51228627340bc88cf11e9273651d806100be188c6a948cf82ee233c0f08fdb02b21f8442584b707aa0f1c4e6898f050e422a8b3c55b0aaa12645045165889a08da8b1c0c3004626ec7dd51618e9a452a8afc8d70ebd457606180b502ee08dc8a049cd939a156c4eb515b87921da27a7c013000a3d3a89dc40322753ea62bd8fa89ef729a451d857b1f523dec7d5514180c2017c8a05159881241ba0a6c14f029a3f328abc1250b514556032805f1af6133477850cd8e861e4c866515380ca01842668e0902fa394a8a8c55b11e940fe1ae903e9e0301940308e131dde0e5c3438ee50f0e3c028a7cdeb1abe05f471f514d80c6018402f8d631bde05f4721514b80ca01842c585cca2930f5c7f0514780be35ea8a2c0c7016a15d477e514380be35b28a0cdc92282352c030805f1a9f05e46a7514180c2372402f8d589b9b008c00b840d029137266e6817d02fe37226e6cdcd02f6379a7c2c0c7016a3e142b7513f818602d42048236a27b019476650db881e436a89dc5f3035a075289cc81706f944de3b985fd226b17fc2505133881a3c9a897c8d91fea2372896c8830c75449e2f98772a24b018c030842f06da0eea891c06500c2017c6fc8d6b02fa391a872c8f311c612b447550dd80c601841b283b6a11710641cd508580ca018c83cc65d0d3d405639e90151f5141262bd8fa90c6a219c43e503d818e02d42ba4ffd80c6018421283b09fab15ec7cb8f7b1ee13e5e0928faa9d830c7445547a18f420a2a74fcf9708813a76396873104a93a6e20083f49d3308ec673c3290515264e02180e700f1202e7a484c08fd7151c26047c78cca1b7a2f0c51907bf11e427f42d58e9e1e2a0cfc5e11f75003e1ef82f905aa067c001800f13250b563f587e910161f1c16a8005011d28fe05189bb88063c9a4c9c31b1ff9221602c81ef0fa520ce24387328c4317c427786208def079c081817903410d1634380830d960904455828b110a20141a288330ded0f861078301a1621d7a076c7370e761e541f090591fbe186c19e80ed0602264c62289bb136e2f3c38186fb086e033c62486e3185a15ac10d864e93270f8482c8fdf067a1cec21789930866263c39b8c110e06033c076861b06021e5410d864f147e15ac5f54a3f9fbe1b8c51f43018bee0c042178a3f122b1b8c5f54301988a30b437d86e3189103b61ee83e120b23f7c19e861b0f2a1cdc39d8301122a28fc21b8e9914da29a469f86ff019e17e410d864f0ad603b467386eb16d53a661f090590e761cdc7ef8915147e10dc18083dd20b23f7c19e87030df629d453c80cf0c361e542fc821b0c9e15ac0768e9199d61bac5b7491587ba0f8482c8fdf067a186c3ca87370e7624546088993131e1c0c3718beb0bee3a440fb864c9d2317dc21c80cf046a15ac32749158bf22452495c6e319cd24561f08fdf0c361e5448a853d0c9124563728795122a3cac49549158f2a0f8482c861b1fbe0cf421b89150c920f8482c8fdf067a3a44067861b0f2a3a5607b864c9d231b8c50440ed819e086c0768e909d271b8c6654e91881e075c840810d1f7538b63718abe922b19242b58e0f019d0c061f08fdf0bda0c0483c8543122928fe60886fb1829245682c8fdf067a186c3ca894b1c1e086a347c61b1fbe41643ca85311296245432481850756162c2e384d90d1e1cca1f0c7950e6e1ce439d873517fe28ec51f8d1f07c2345430c878d0f1210d421b87030df6033c69085ed0e721b8c669856b0c910f8639b87391a3e1cec5ff8e93082210d421b842f18723a44300861d0f0e38b4332871d0e360f82716ca3f147638b2748ca3f14761e5439a87890e063a421f0d0830db213ac167903d07c13a4e39c87350e6e))) (q (q (ReplayFast.packedGroup 6 0x19046c2470f8992003c1a287c90ff615743dd84cf11ae1804707870f1bbe3aec31f88bd0c8a05f472d470f801e1eec2dc84c9068a1f243fd855d099e235c3008e0f0e1e375445e817d056e373c6e88645081e072448b83031b011c3e2dc84c90c02383c06380b50c7e1c3a46bc6011c1e031c05a806300c2374c6f78e8b0c7e16e4387c5710e1e28ea3ddc00f0aba180403287bb1bb122f6299805503de16e4463800381ba0c743e58fdb0f6e000c03547fb8f9201947bd834500c6017c3e9c67305851f262ae800f0c0245143ddc63f205d1c3e15b851d062e1ba448b463f8ede18fa1a2c05f068a35341a29151099e377c15e8dd688a701948a28ddd1bb10d1600784530e1e0d142a8470f8ede180426480c7016a15d431fc1c50c99114e007805f08a635b42a884c9018e02d403285751d9615443008e0f00c2017c6fe85b90c8a066450488ea8aa301948a18ecb099a3b5a229c453068909160e6824488a71dcc26480c7016a1e542ba43e78c02383c030805f1aba35e46a886330b7228ba1a2c33f057a09140e69162848b019402f8f571af9073626684cf1dfd003e26482450aa2400c00784c920061e5406280b50ee6103c2048358829f00ec0a6c0db02fa07841c2400f848a15443ca902f001e0714328400f848a15440a6879508a640bc0e2864d099e0314061806500c601840078f7b1cb63a2c70b8ebb01b605f40f08891063a405c1c88ee9088e10e430c878707ce3cd47828eab1df614d41a2400f848a15440a6902f038a01840a78de91bfa37d406d82b71bd600ec207840300c207346c280631bde0c7406280c300aa00940de82eb1bca37cc0ef87c9001e0e4470284090871053e122814d038a1f4c0a78ead1c8a0adc06d817d03c218fc730414f848a05340e287d300c603740a78e7b1c86453415b81e11cba18fe01d8385a08e01aa0a7c14d08a61fec2848513070a147417a863f029e020c6df4385829a114c3fd8513048a07343878453048a031c06280c300c2017c012866f093237340cc83850812100c17586dd0d6a1afc1e3870722e210e43dd898f14d20e5c3438eea8f770d0c49e899913a2235c7d9470f8992031c05a88bd0ae218fe18e85090a26053c6dc8d971b7e0adc29688a11b31053e18e80dd00c2015401b80930f8a1eec3ff806b141205f415b8e3f047619040a7828888a709142a8879508a61324801915288a715440a691670f2a019403180610c7e190c7658e091d06394c06d817d03c245d4779877308a63ac418e90171dc61e1c34e8ef50cfe1c3c534445380ca114c1588e67007601940318e83018a02d403587b90fe60d6411d917985ea097a422c323108945d6352806100ca38242a8814d22ce190c729817d01b6018c7418ecb0a9a0adc2698e67109a00ec11d900d102e1ee43f982bd1d6222447c4830504b545c653e834313b545be37d9082a2cf0194778516380ca134415e8eb09d733b6c78182bd1d7105362a88245029a1324801879522a719440e28772a007009c00b85ad0bee12820a6c05f1ada132406380b5029a15c2407c7f3101d1fee26491628c830c7411d83030ff6024c25587c50ffe0a2a0a6c551048a451c3208f3922a605340628025081e06f420182eb2005053624c814ca007017c06280c300c601840bb83c7087235446b18d571ace400c6b8515388123ce2892c73b20533d447c44a5d835a0db41fa4a1d8e9e449243cc8791fed15462a887d300ca018c50e9167099a133c8a98a59205219bc3a586a30df6297c3708a5ca2cf459c26480c7016a019402f8d7d0aea3d5a8b3ca1d0aa21f4c8668a6300c2017c3528d5122a629648b38a2f0b761d6435288ad10a2135c52f8557093227f28a9c4ad22e928763e990cd14c6287402f91530992019481e8f571f85454e3e990cd14c615442678a1d1f8745bc3af45518fa609148b89153093215426b9c0c3016a01940c78237038610ec7e18dbc8aa315348b888cb00ca018402f91731ae63b2c7788e0909a20adc73382bd14be3ac42a8831d0e22228477a8e530ef6063c0a65177914e205c7c45175a2c228ba8b8d17113f945ce03280631d05134677784d11de545c63738a5ea2df229c872c85d0b5109160328dd9228a133c6ef91450992091481e8ddd899a376a122c4c9228a13341228ddd1bb6018402f86431b96373c0c9817d0d6a43928b1c0c7016a15c2122cddd0a6218546ed8027002e190432184a10a3a458c0e84243848a090c3d4516d8eb245ae3d488a4a28b017c6a6504180be01843f348938f621d623e9c6310012224c26480c7016a017c2ba8d788f9b197433a46898e5a1c9c2e6414d8046005c8998148820b0c7402a87cd0fa63b043d18fc50d121a14082810705121ea40a688a50eb223e23eec17d0fb93f261939016912741047e488930012132406380b500c645142ba8e87056e39ac01d823b057a3ad406e831d22d201ac7e387b71e023f3c145516980c63a1c18e80611c26030c05a817702fa395c11b81c3087622cc6e051538992454a8b3c7512295454e06380b500ca454a820c0090992031c05a80652082454e2ba8eeea083133c00490298992031c05a85751dfd1a8640b83808d3b1a84393869c9f930024264903d1bb5224e00484c9018e02d44494f7b9d96133c76e4a099bfa05f472548938aea3b5a2bfcf670ebd) (ReplayFast.packedGroup 6 0x22f43f0887b0c2103561c284cf001e00e40ab80631e063a246e18ef91d7201f423781d30f6e446415b8e6c8123003c004817b070a055c04880d50c0216e4707803d11d503561c2809101aa0024007817b099a03fc0ab811f00c6018402f90cd11f2064c104863b110e20f42ae82451d0e0f544ed82bd1d6a074c3db87d920f6110206ad0cd14c5024626480c7016a15d4007800902f60e1426784cd02ae0194030824501221724300857f11e2018c74383c70d6a26047808a5881230e1400484cd048a133c04884ad0b7216ec3ac88af110618d435a8a588123003c004817b070a133c266811f00c2017c51788eb0ebe064c4578209110618f201ec3d9148100260078385023e132402f80090a4e14b46bc8d731aed0026120805f001e047c030803d032635740318d6302ae0e1426480c7016a015406a8391072e35c40048d730aa235dc6a4846f012214242b7908103a2111c442400980be003c08f8061032635742648d79001223c41a287950ca1035645d81e100be03fc264805511b607247ec80e301aa35e42a88d488393018c02f8d63063a35a415e8d7d11ea0f2435688f8807b055c00780ff0482017c1418d79070a149c148803d09920d140e4403d82ae0e141418245078a003c07f824100be35e42938291018e03140618055077207b46b8845308b20e4421c83dd007a02c47ed87e90b6216e48a390f51e7e06b46ab403d80be003c0ab80ff04820e1414182451af2149c0f68d71052200f40f781e722aa355c3bf81b90ee511660ab83850506091402f8d79001e03fc12085270522114c06180b5077208dc1e280551fb207bc4e683c713010f16031805f1ac60c741e2445380be114a0f6c05f0772018c6b18055064e0e5c0f68fd908a703941e2c2bd1ad10ee603e807f1a9206d46ab429180c6017c6b1805508b211346b48d71063a03941cb81ed1fb222ec1e288be850709041c284c9018e02d42ba805f0c86383c6bd85b9044e23aa120c05f001e05e46ae817702ae132406180b5004e005c1208237227e117489b42418992003c0ab805f02f235741a2824108ba11543b9424189920d141c2805f001e047c0bc8d5d050635e40e4d02f007b149c031805f1ac603fc06280c300aa00940e481b7081e100c6a48d5705d601f401e80d903ce359c19182410fca0a448218d708507017c6b98d77207a0d1432186451c1e35ec2dc81b708a6355a0abc00f00be0ee40ab817b1ad9055e0308dfc812300f403e80ff03c2024406a87c50f821f6c3d287cb0506055a1dcc05f077235b22a8c0c7016a3faa1dcc3b901a6132406380b50aa215c428e8db8894b1fe412f43b9801e00e40358551077201846fe805f070a003c08f84c900c2065c81e86431c1e3b6c2dc88ea87731edc3ec87b9001e00e41c2811f0992018c030805f00aa064445d84a51c9637f473d8d73112e078407f8ed30a5a11bc1dc44a580be003c08f8061032222ec3db87d90f720e14266803900c601547248dfb1cf2225c0f080ff02b2129425483b987721e8a45ec1ef0b7205621dcc2830f950e160328ecb070a233c03283b91d620e1400788cf007201944e8817b13f622f48b981d30f721fcc15b8e6704760c1412f48bd80ca132406380b5002e22f4268856f223a19124fdc9d1023e13240328a0909a236f46b9817b01ba031c05a806500c601547418eed063a074c3db87b90f8641444fd8ef09ae7009c00b85131e6a430c2504a0993a205ec01c806522e6074c3dc87f3056e399c6de823b0606097a4fdc1ef2229274603280611c11023e181823b063a22cc047843b0f8a1fd43ff911305120de41c883da811f0c0c04748d786861112465c2b10ce90ee615e8065099213441dc840f11950ee606380b50771232e22c80c5016a0d6245ec51d09a10e161c280651ca51fee0f68fc8870b019403087fb070a0784704438580ca3bbc467800f02fe036c01c8385001318c4004480183c22002450c5f10a41221606280c307d210e23fdc4c9018e02d403280610ff607840ef81e51bc6382c44284a70c3215d2442c7fb03c2018403281e51c163ce42ae47fb8992031c05a8575119e003c0bf80db00721fec80987ec8ff718c4467800f02fe036c10a40098c660022048c0d501211f267078a408f7717f48544345804e005c1a2470f80ca018c3a8869e8c971b9c4fd4641872e2242049c3030125116e22d905a8c7f08ec14445ad85a23c4a28dc7b10ebd129e061802308063eea229c5e90baa28b21f3c73100d31cac2e8400f801e1324013801700d20d162fb85f5094104163d885a080d301a400784c9018e02d428d856e80d3003c2648027002e114c2d69134801f003c3008e0f00c6018402f83450c7e15442298069119e14cc1228d691af235446b180e5063a16e446382b7110a357c7e2823b05120e5c6b89105018602d41f3818f22c901a62a8806900ca13448b9860100c23bbc7588e0901be14a418e81ef056e399c01d81051ae6394c31988cb1141041603280550c96070c6de807d0606403a034c5510c02383c03180610a66073426784cd1d0e384c75a82b703de16e406e88bd1cd6231c0bb8069047645a47608649094e1d84082463f868a003c30084c9018e02d403080550f921fec2ae87bb099e235c3878dcb1bea385c31f80dd056e19146f585711bd200ec284851d03ca)) (q (ReplayFast.packedGroup 6 0x466e2c18b3e8f5b1eb43ad519986da0fea8c5c33f2315345e2bd8d16a32f04942d1519586ba226c7d6517f853245fa8c9c1251b3d46461678314a31f41942d4516d895a1aac3ae88ad11121a2a852c20921491cfe1ae873f0f5128d633a849d1469405e20185f122da13bc0d68a090bce1cc41fa83350a32127417681d7202e00946b24ee99dd23eaa148c2910e6538fe32e87531c7d454e8a98f1a9f5f0d747d7875ca02f02640eb901703b146368328f96a317082422251898e861e228c3c35d06f528262f98403141120ce2428832a30b1b8c3728b3ca3071b943718adea3030ff41b6842107e945fe3a98896a2fb2dc43758ceca2f72bac3758b9ca2ef01842e85175867e0c3a8b8c5370c9138fe14c869e9b3f367c71f516d8b3606bc2f351698e5637528b3c5370a014596217874f0f19458e23f853f0a014556138830ea2a70d747d751518e9a1cca8a6c0bb0a0d45163a886a29df7101c77d46a18d421d728a1c6e1176144fe3018824a04b022c2d78479204944de0178506a26b0f0c1d85115882643fa889c7931c91441637089f0a1eb00244fb49c1801227024f8c00913e13f6606480cb1fb129964388a64a1db00bc00f8148a0fb04143af507b8dc22f0a839c02d1f7541b678d8c14a0b7103c0508ea2a027009c809505184121102827c5950065402e805875c9f3304947cc504782ce1722821c8170e460dea819c217019d405e1118148a027031c2835003885e400a808c85d0b41403e3cb8788a00b195439b916ca0071d3c3c84f8b9f1641127fdc543066e3f627f5c253049219d27ecc2f30062141a7e4c6e11a193f163538daa9f4719747d14fb78d4a1d7a71fc75d114e205c42e8e3e9f6703dc2ba4fa38d6a1a627c0c2571ef73ebc3af4ea386a63a8a350c6a1114d3dd60198375094f165c39941cd839a129a7b5c57d211a3dfc2d04f5d8b2e05a485d4f579f123d3e86f84449e7311147fd875a90fb21bc43e4eed8af63bb2791c4bb0b753c167da85a89e07009406282f29e0342547c58ff49dff1b846374efd895a1a2a77dc353062d3be606280329deb15a43244ef38d6a19d2776c7391f6d3bae8bb8f1a9dd3219440e8f889dab07cc0674ec18dc22ea275dc6e118f13ae600489409d5709c433a4ea384e20c5a745c00913c10cce03b8192849f093c19982f29c931d0c3c64e4386aa0c5a71fcfa30b4538162c98a5a869b03941a6415d83de057220fc325083d19f629a867c9bcb151c83945278e72149a049c03f0125378e01d911292971e544a54ddd82fe404244ec037113928be2f98a2e919717bc465468f8e9a1a3a523c5f3148d37661e690b69bab0ff47ae4dd38d0e23323f2c7970fc91f861b387e0833f07fc0cf4dcd8f2640ca498c40b12610f0609c83c09b871b447ba4d818f263e026b9c3331e45339e23c850094c7007400f82ed019a140252cc6870c2128be0d685e8941306b44fdc5e70e620fe24e6c07f010242524c0c549122f0cdc06748f18ab218d2467c20906a6119a3d8c7b11e39232e0d68458917f1ac43b1489786da0eca442c6b90ed11fa6211878a8fcb109416a47e187fe0fca3e5c74d209d1f061bd87230b411e8639883b68d971134876466986ce0ffc1fa46458a860cdc36987068c233d3c3d045bb8e9a164c31185c68aff188c869456f8f2a1e322aeced51dc21b2c7514551968a1ba468545278af61702268c5f50b5d12a655a86a7156107360e68f56894f35f40e6c1cd09a10e1601b8384833f046c0cf448384760c9c14444598b1a179a229c7331fca19a40194447849e3daa1c2c0d3200a01aa1a2c4830871090633584f50dad07ae170830e83cf01fc08181e71f99074e024815789ca01e20a6c68719cd003e05a801720d9002603084c9070a002422384cd1c2640f4030806300120e140078157088e37bc264805f099a384c2678e17057a37d42a88d8501a600e408f814d1c2a190c79c81931bd20adc0bf907d1bd610241208e05011e0f24442414d899201842238345099a384c2a8811f0c020534326876f21010536264844700c2133470983450c02383c0318def099e385c15e8df50aa23614069811f1ae6384401c8645056e37ac181814d081e06dc04789171bca17a435c84ad0baa29120a6c06100c6111c6f784cf1c2e0adc6f5823b0c02383c26484cd1c260af46fa831d0aa23614069811f1ae63844237852d010600e402a817703a61edc3e5814d03d6430c2538de4888f018402f8d50878b17fc0ed43b98f8a1fd412f414d80aa3f3c1458677095a0534463879f07a2048c06a42918af21682147c2bd11950a0e0f080e11fb5091606280b507aa0d620f6c75f039315f4082414d942a12b450f40d5929a12b44ab40918b3a1cca004c00f01fe055c1c28063001213340bd8091048a3a1c15e8eb501ba074c18e87b70fb23f3c15b8e6b1f8e08ec14588bd1e023bf2048c091001e00240bd838501fe047c030805f0392064c0f680d5029a186c475414d870a12a42568091001e00240bd805f023e01840e4819311761324267815700c601542a8814d1b2e396c72180d3057a39140e9831d0f6e3f3c3e58155051d053631880390299090608f81d081ab1324007811f1ae6154406a41ed8c0216e470788ea8393003c08f80910c8618c42648385001205ec07f8d730aa203540f785330b72) (ReplayFast.packedGroup 6 0x1e5c3e5862f0f1d473e2ca915094cb29942eb45038a82140a8c6c5950e65114e201836708a606a48bd91f10a9619d42468f2ea307083c31b517b828209fc1c64f959f2a22e28bbc873227f217c45c50fb8ab2155465250e9944241b602681d8a02f18042e85013a19a05723b2c3d90ec9255635f89549f6b04948c64f798a8214027b5c54d0c0218d27b3c12514ad3d86300878c9a531d4c6944f178e561e2a694c4bb0d3d34161ea819a99e3083c2224bbb8c02175a5bec73b1f6a22e2531cf670eb9291e8c1917a944307540ec80e9014527c600e80310941225e02482c688a7114c7af867490171974874415d82ba2ce22a5c6630cc2472a171c623148d05762498fbd0a9619bc2ff815d05c615fc24e840308a6143c40586a5112e123438789f11441152e33785ff02ba0b8c2bf849d0806114c287848d0a95202e337815d05c617fc2bf849d0806114c287848d1015225e20184530cea12347b091ca85c717fc28789bb02ba1d340d6849d091a0b8c33788970a9627c47de8a218b42218c457907d0d4a19d48ec826712be472a4f8c5790afa45444a891c88a973ef440586a50cea095c13391cb0012152c2be89e6912f1ad484291ef0ce9202e83e85790afa45448e4800913cd19be8d785518aa21b843728b4685c71d34201872d0e5e198c32e82e323be1dfc1f9454b8b422194431881d115e3c5a28dc51b0b4913ce1ae873b0735114e397866323490b8e0d48087237e202c8bb91ca82bb26ec2ff91af080605740d682e30efe0fd41fb873106ea02242f5849d09e50b8e80b8a2e82bb26ec2ff91af08061234249849d0f2e057408f8f450a1e152c17191c9239643ec01691fd1fd6114c39a874f0ef21dd435283f5057a06740dd866f23c2225c290854d14c616a4431885d115e21fc3ac8bbb0c69225e2758f3516fa3dac5d48bab174644fc5c2466f944247d42a8920511be0d743708bf48a9717fc249850f02ba46bc24e848d1376152c8ff90fb0046225a2a5c48d093a17fc249850f235e05747a289bb0cde152a44bc05f00c202d40639013029206642ba81c30a41152e2018897235e0b8c8e491cb21f61ccc01684470e961ddc3bc87751cf6130c76d91ed1d8a3b7c7658dfd0b721a1c8e78bfa82bb26ec24e8493091a17fc8d78403238e0b8c8e590fb02ba3faa171c9f100121b94485415d8d4a057420185ff238e26ec3cb91af0926127424691cb21f600b48fe82e30e6a1d3c3a587770ef21dd47bc83db098647b40ce81a5238a0b0406781930412152a531cba523ce2e8a2a5ca630a961534510863d110222a48f94a2199e228846958cff8dc234a2510c57d0b42218c5108fbc99e333c46804a6389d6298c8368cff1ed647dc7de4cffa40a1d7c45388710dc2480a678ccf11a0633fc6828ca1229b1954377916ca1f7100c8e491cb07e61de48fe4b7d96fa2ee20aec9bb0f2e124c0ae805f00c245740cb85238012238a0aec403091a12742ff91c7112e26ec3cb91af092647248e5802d23fa1d2c3bb87790eea130c8fd91d307e647b40d282e3240e0f142918237229a0572291c40302ee088c1ac80cf0a4643ec29b815d9bae37f47698ec51db63b2c76f8e7b01fe473c343815ca1f7375c6fe8ed71d5a3b1476d8ecb1b7203fc0f780d9063e16e487d52078132431c28e854b019d225e217874f23f6225a902cca71a1e33f467c855b23cd480e67d900119ed480602f8198a3ff3fac8ef51fd805a16748df51fb80c6111c8fcd1c907e547de3ac81050af61b8468a51dfa3be472a8fac5a910c622bc8f9c7591f7947c6043802b234947be13391ca8fbf37f473d8d6d1d5a375c7628327072e05ec06e87dea3db439c0ba80c91ef147ae1ea8198a3d31b8456e4f938bfa04ec7c9912103b1479e800860314c9479628191e38a82150c8c44eb78b063dc25dbc6e915d52df65728bb716fa2e245da83430ab61bbc75b4bbb9776180c5d951e1a0da2ef28efc0c505d9477623282b108cd476e2018ef907ea07dc0ea51d99f8a475e3568b8aa3ab2f1c3568b8ca3a70fd41fb808923914746043808907ed473e208839707e6111c73d51cd8b16454200cc0b3017a08dc00c51cb8806472401981a923493b9e05d862e9ca3394477286331dcd47261b983750065471e043808503b1471611181db01ce064a5e8c73b0e722f428e1c23703ad45a68b491c0a23f108c2324ef983aa0764074823689e706b420189bb09e61ddc3bf911f1df23de28e0c79708461e328dfc3730cc61cca8d7c49916732ce437186e50dc22cea8d5c5590aaa33028c2d1851a621b945ae51858dc246aa7ded1af0dca3ef28bed18522f946f637286e1160146ee3748afea3731d4c14c865d0d6a1a6a8dbd06d235146c634f869b0a8e12fa836c6e50dc22d92801c36d085e0fd25adc36d085e0fca531c47923622d6c28285011412033453182ed1fd61b042504b5b88f2124c4dd90170f26141c2a190030aa241b43748b2916b62dc435681eca0db34c46a281c920d946d641b844488a71d2c22951b3991a2c5e3748b16a363126459c4e9188f2141259cce910dce1ba459c51af9a8a1ba45b851ad8b7a213c43951898f2646228d5c6e916b546a65b186e91a71469e0b685d0a34b0fe41fa833505d9468e1ae88dea3431cbc1f945778aee1d728cfc66304ce19d28cec7510e65)))) (q (q (q (ReplayFast.packedGroup 6 0x17bc7b74e7980c238526fdc00913ee12443a789950e9629bc53e89e9018e02d4032806300c2283c2b985591d9239e46fd83970d0e3b0c3c18ed8a3d708948f54a5f8c02383a4f4c9e914bd44663a6806500c2164c31185d0a0ef1d2c8424e7780ca018c73b85b91cf9387603180610e5e1c9c1db4e1b86be1ea2703c03b223241da0c1c0df01c6060a1c9ce1d0f061e047038e1b072616cc44d520f8bde1dca894c57b22521d628d0c36308260e6a84bc06500c601843a992670e5e0eea4fec401212d27a600489e90dce124c4fe4ef5a13e0b848d048038476200c2414ea3880e3a8a1a6c5f71de90c86190834c9e9f05e47a7511f8f2e447a901c40d244945ee2f992029ff710348bd41eb8da63fea06bc40103d5024e06b80929c931e4c72451b58be6483a3a4c3ff24991a3e2fa868e87971d243cc83ca811f034c04748bf8e8a22fa45ac687116a05327a7c1e124890c267a78ff6860f0c1c18491b4a5031e542f692808cdf3e5c1af866e9c931d0c3c4833d1c914a6620790f6a52f09c43e650d78816435a94ac74b0e0a1e2a949c4ad1d954a0e8cf898695ff30549418c150dd22bfc948c40f205d3cee3ca8f3aa51f102c3b9528d80a21282945c7391f594a260fb833d0c9203dc7f950b1a1621d6a943cbe9250b1b9c60a50d58f2a4352941c5f70dce2fa2886c331221910a62148427019d4a0630c864ea23f0ff488f4ceda50235143738ceca5031b843718ceea4ff375c6b6817b1bf949f636c8d730d4502ce0438085016549ee043808b0bd505a60b492798b9a15142e55277876a0a841dd44a7a466129a93ac15f076d434e8e48033025a06a42cb90d2a4e71974938c753053246c2937c0e7014549b633a8661094149ae0e890e7032149a6397872707694206204822d2101009e00b80270941499e3a9869e9343127c4d052658bfa471c09d8018a4c7198c1348674a4c33fac179525f83e63eea92ec0510291062e0c585c8a31b00cc0d491d2a1a7058408e4dc98eaa4632418c13b044e19340e8819f0b5d09fe13f88309a9f18546a781b70c99353e30a90d29a9737246ac8d4f1a95496e17b843ea4b30bdc82251c38ede076a839d07305d502ce05980bd2385495e7dd81d69b9f022c6e742f985f23a5c6d982fd1cc10be617c82f7060636a217ccd9905f2397a92ac139046d483e0d5920ea4a70cac19886d8a4a307ec0b7524f84920bc2926c367071105b60fd811302d9422e0fe8fba9b9f11e40194d4da096373c8458d4ca48b03fc0ac504ba09635440bf8de8a09705e40bd8d5c890b121427f4831881a491220fc101209620c420f45458a8a13020d1c1a303aa07d408e524b8be6166c0d5924b1ef217aa925c5f32426179c28081ab1e91345e8ed8d1719f949260d385e6a48b3cbc91c9244a48f1d4c9198732a48b04c41c4524388ee48e26f9cdeb1be60bdc6fa5241876e48fe08b8732894f1d54253523d8cea1cbc3308663071a48ee0988032a4730da41b580329343103424789a0a4670dbc9195007809a401a034c12d02c2165c034811ca46f05840c852358b26484a919c3710065000e02d8002934305144d05215a42a3be24d0c9a1071a0da40195231836a044c0c8522f8eaa165c1b88732a45b17f478c8033026616ba52dc16714b617242ca84c0a457085c10348ff814223fa914c1670761489e6b683851b71489609c838ea447155c78352219d8a3ab421e8e4aa43f0144250814906ca3f9290ec5f3034e17aa90dc10f02221cca90cc0bb019608da90bc371076540ce1119032a42b07e40ea52138be61792908c1150b99483e2cd85e6a4171a143d449fb881e197c17086d9241606b42f989fb0f0e0fda905d20b05c2483620780a104e20c52905c2e12413197c36e86d920af150c1ef45c78b9a415c2e3520797a62a8c0a88c76a40b00244855203835a17aa8ffc303070947f612b82c2a3f70a4c1db51f78bf2100c81751f58c92194430e821aa3e711dc26151f18afa15ec68a51a5915e3eda7bbc1511bf93bf6113894a92d7186453546cb8dde3bf235bc2270d9513be42e896a885b1d1435b442b885610b427746b78f321ada277c40323e205740d691a51eee009406784ef0c2e28ba8f6c403086606941fa50f78bf243da8cdc57d2335476e2be858319f1159e2b58567019d1b1e363914ca39706b41fa508f8e7237540ce908ea353083c0a88de6a32b047c7d551778c561e228a6c73b232918361078d5d02f637a2058c0b110ee183286fc35d024a0df2832c34319e10f2e1e58766a05b3e6c86f837ca02718ac25c85c89f8715043174f5fa2ee3e7253ac5fd035a40b2493c1ad23b5248608f85a88ec3180c31b466f824a4192025c04b029105760ae866e8a971ce48a6445395d61ba45e3415d82ba404a135c6bd1b99057659c826b035a100c1b38f5f1e964694012815d1376114c3b08fbc82bb100c13581ad0eae05741b38f5f234a009459c840306ce0e3408f84530d4a3f0a135d1af0aa2461449391a904d62ce44dd87931f7909ae493826b12421ba453a426b8afa249c2018b3913761e4c0ae836723e21274229854b0d4a47b47af826b033a472c8f091cf23df34843748b50924f46bc2a88927230947b61b3838d023e146a493cb3913761e4c0ae8fbd0dc21b9449384530d4a07b28f0c739211d477e066833723b3) (ReplayFast.packedGroup 6 0xd7446f874b1466162450a8637024618d406a87b309e610fc14382830aa628ea06ac411082626a420183f5033a06b47ce8a2c80e71d5c00780730e9e0f6c06a915d020f1d3447540d580e61d3c39a811f0e9a25348d1897a80e71d3c06a873513d21d5c007875d114a207c1ed80b5018608dc39580650e96041c46c88e111e6236c039835d0f021e1446f811f03ce237420991a11d8e1a1c75f41e78be6249a083c74b0e6a1d5c3ae88a510ce207c453881700120f6c39580612246450408f810700e63fdc3c0878503ce259c0f8c1ad08060fd20f3c35d02a23dc41bf8e03073e16140acc535047622d2083c061127a46a449940d58b62003c05a80c3046e1d5c06380610c5e1d2c3a783db00e624cc6ff815111b101ce032806300c2017c6ff8ecd1cfa35bc72685b702fa23cc1d088da801f1d3406380c3001e18bc038c7970a51003e4e889e901aa1d343cb807102b214a420487350e961d3c3ae88af1106229440f88a71052205c21d800f08221e0c31a863701c6041c039887110521cd4393897b12ce160c787835f208a226c27586cd059e1b7c4c440738012219c40f88711052205c02a835d07360e740398a331362160c78790011fee3fd482285bd048611bc29680410646079a039c1f102fa0784804807283e3019402f8d750d0e35fa083c43b00be28b44bf89ad06ba3fdc1ca839d1bba05440838d6e801f07c406180231f761e5c39a874f0eba22bc44188a510ce229c40b8637041211941ea800f135223744b38eb71359003e7fb811f0ee6003c0e841f18f2e1cd43ae88af1106233c31b41598f2e01c406a89d10e9a1cd439589e922d206742af81591b5e17f450c908f142905663ae88a7115e217443888831f3a18dc51682091f2e447c083c3d511d901c606a89e913a21d340f8841d02b21cd43a5875d114e2174301879700e229147618f65143d01c639a874f0eba229c41488170b6a16e4301841d0f2e180408382850b66184c761897713460d740a98ff71fea010403846138012279c24a8a188b671ca42af8f8d1431157e3948a6a850b232446289cd0bde36bc460410790ba20a43948fab020e157c14288c90b47273453588c08abf25fc294c5f31edd0a16093873506ba01c6004817700ca017c02a83d51cee35ac142807111361edc32b879e82b305dc3a7874b13d21cd4031806100be231c519897b00121d7445388af102e21744418589142a0f5451d810702b218f41048191223e047c7fb89a882b307bc0ac8f4d0f7a14a42af8fdb050e01cc6b04107820e03fc2d14589801212544f1441d8e9e1e5c2049127083a25ec301897e883b1e5c39a8409224e0e644758a2d1f32456450a43998c060544476439586be0f8a1c9c125218628520f8c0d513a21d341c9874f12f600244f1835d0e9628cc3cb860108761cd403280610eba1ecc45388ad114a104440b8889103e1e3c1cf86ed050e0a140f883a1072a19ec3608e0c83e307c400488c700aa1c7c1ca853308e212c44218847105e21dc20e86131fee3fd42c480410f450e5639a868b0d4e28ea1c9c74f0e9603544f489d10e6a180c3048395130a29141ae8f1d0f66229440f839f073215ec1c98a1e87330c9c43380090b82090c3d4847320d10e564f4860313a2180406a8735072a1d74452881f10ce17041cc835d073e0e86342914c87331cd43a7875d114a219c2e0806300c225fc1cc8def0e6a482a1ccc74f0e520d7c5358966872b019403085b31c110e4e3cb8ec281ab27a43a6894d0f2e03543018951072615ec761894687271d344a680d513a23ae430087970e6a1d7445388ad114a222440f839507261d3c499874b12ae1cd41cf83990e4210443c786ed0d1a1a9c4af439390ce1cd42e0874f12661d2c4ab80610d0e1a143408392872b1cd43a589570e9e24cc3ae88a50c0201942dc815111b20e841ca83d51cf21e0c3d486831da10e860a888d907aa39da06ac9d10e9a019403183a11d061d344e883a10e9e24cc4a687350eba229440f80d50e4616dc1cf40d58e6a27444f4874d129a1d2c3a7893301aa25043ae88af1106229443388a710ba018402f8f7111b212544a38fab0c6e047c1048e1887431d3c499874b12ae253439a80610742035434386850d0225043ac88a7114a21b41c9c6c1072521b62db83950f510e863a789330e96255c39a806500c6018470587810f0a39e42e183a110da469273cc06502a20e5c46c83d51d7d382e03280611c1644f40a883d511b127464e8874312c5274673c874d13a21d0c3a78995244a2904514873500ca018c7f88e82a44b290451480610046005c47c814902a204946e54ff18af601941ea8ff11f56216c4328867103a17041cb8ebf1fee108c4de4ff180c2017c08f82250321084e06d821300db3fc40364e798e861d345208e790e9629bc2dc84ad13ee3f56537806300c237bc34086c11c2d39e63a689d10e8629044f4874f132a28a473c887f1faa0d7431b924510ca20741be820911f2018402f9224a48b08247ea88f900c2017c7d59225823e386273ccfd511f2018402f885d1f56047c1128e1987aa06424e8c74313a137ee06380b500ca017c248857309d127463a68a411bf60f0c4ca83d511f205444f480610e9629bc73c89d11c32018c03086871bdd39e63cb83c3132a0f5447c81510f0239e43018a551d87)) (q (ReplayFast.packedGroup 6 0x23e478e88af1106041c02a86c1072a13a47b591c0820f03540a888f902aa0d743a08391018e030c05a823707b6041c76d862f11be0e5408f913a83c739ec1cb8ec4804b03541c88009018a02d4031806100be005c0128d511bde37f41ed843b0f2e078c15b82bd1bd637d401d831d01ba01bc3df881306920bd46f9830305d628fc6c241e381aa0e440308dfd07b61e5c0318def00be35440328e0902aa0d7400789e91c2e078c3c68e150822112c3058df50f66234445141e380ca017c274854d01aa0e440308dfd07b610ec6a8815506ba1d0400489e90046005c3008dfb029248946e587b3047e239c2bb812703c6084a11fcd4d1e3a082489688ae82ab03543a08391001e018475c88d902a237f4135896307b63c74452881f10ce0e843008f710af612544a3415392ca3fda02ac0d502a605543cb89e91e3a22bc44188a510ce207c45388711052205c46c835d11761d0400780c701860154317839911da1e348e085831e1e104446e912f0c6a18dc44d85bd0a5a11d427990450b6608fc071832300823f321d0c7970f1a4704208893706c60e721cdc4111ec103564f480c7018602d406a86010c5e43341cd82370742236c50e83948743018402f8023002e412c6a68149074228742da84951d7116d62da89db137a083c7fb8fa5103516d678e85b3115e220c8c1899887430f6c4b6820f1c950e6e06a90cd0186031c3178797073624cc46d89951e3a229c42e8f971d8625da1cac8d911f20e5446e439b87863ff206ac0d507420e6a22ec6c322b50e864f480c3016a16d41d089331b1624f411b820f08b916d600785b52382362c4b345b593d2180c06180b500c2017c0118017046e35340a4845d041e266446589ca88bb019403085b4874327a4083800f018602d4032806100be0e8422e8237209616cc4ed820f0b6b37a42dc8e528b671ce443c445d80c2017c3cb8d8b0f1a26542268739209621e21d0d11308220e841eb83c912d90e861af89e9018602d4030805f087640b411b860c873727a406a86030012236446d88e311da287446e839504d623e21cac7391e3a21e4453811f10ba430c7b288e6850b234c37488f481ab27a406180b5219a035447c88d911b63c746c58a1d114e22c411b88e111ba205c41e85b31fea018c03091471d12385472c88911f8e079e20a843e81ab003c06180b500c23b6c8a38e1502fa396411b845d089a1e32039c73107e9003e007807301aa0a14866896307421d3c2da8395219a1ca439a80d50e9629bc3a7899506ba3e34514857b03ce208430490cd0e9e265439a872b23420e6c4de8411080616dc1fa8a55033a3d7a304c35d0d0a1c922dbc72b0e5206b4535840321210e564ca89e9018602d403083948b6b01cc866800f0e9e1ca406180b50b6a3e3447c823707b6448a2dac073050a43341d087351452168e2bd85bd03ce21a21d0c073219a1d34520428580e6180414287430f910e5647c823707b646a2142c74300e627a43a790f50e96180c52a8601050a16e47ea428580ca01848b98e0900e626541cb800f0e52031406180651dc629ac21c410780ca018476585b91bf903563a189da80e7003c06a893d00e6180439a81071c1e27243a7896d0eba229c42e835d11be047c7b290c31389041e30089e900ca01844e586030b92272206ac07313d21cd43ae88a710ba297c06a86030b1222e450a40d581aa01cc4f485b5050a041c52f874f0e6a1d74458883d114e21c442e872b0e52018402f8a2d12fe0d7446f811f032627a410484411f1a3d941d0410791da180c08342858e9e1cd44f485b50eba22c441e8757001e018c02f8177041e111419f83db22ba047c8fe86a081ab17cc39a89e90b6a1d74453882900e61804394806500c2179c0ce85b703ca083c108828501aa0e542e48682872b104c1ca40d5801e01cc2da87290c02179c0ce85b703ca27a41078211050a0e443ab80c50186168c1ed8a6b0872237420980d48b4727a403985b50e6a1ca430085e7033a16dc0f2820f04220a141ae88df023e4102142c9e90e52180439a875d114e20a42d1881700aa1b34304874f11b6184c5358f8d12ce25dc142835f072a3fd420a90950af6048c09387cf047a226c32b87a48d9b1d3c346c06500c217244bd45b78b6e01ca341ca6b135119ee12b82c68c271d2c4c245b78e6a27a43ae88b1107a111445788830c7a1c5439a875d116220f422086010e5229ac3a7898f082626da2dac0730c0227a4394874f12663c6c45388290e9a253430189510b6a104c53589368b6b29ac2f989370bce0d8c71040d580ca01846fb85b91d7d01ce3a789e90e6a1d744578883001201cc030805f01aa3ae44b7835d11be047c3f386368b6722c441e88af1106084431d824381ca111206ac7350eba0354453885d00e61ca41218f651f1a251a121c73501aa1ca4039875d1f1a229c42e82430abf3d944bb42438e6a03543ae88a710ba3d944f4873501aa090c39480730eba3e344538817230e095c458883d10e21cac031805f074210fc19f841d8d820b1a1d0c4110826268c20183f5033a06b48008a18850b1d74453885d1f56237c1ae897684870354039800f0e6a1ca41218f8d1389090e1b0875c83cf21747b240d593d201cc007874f0e9a1cd43ae88b1107a22bc44188a5103e229c43881770e56231c4a689c912f6) (ReplayFast.packedGroup 6 0x2b743738ac09ebf07fc7e14f5583fe3eea7a8c7290e620ed27a6c79d08123e82781cbc10d4e2f1a123c063048d3bce4628e4a9d9f18842c983310e0e188c5384ecd88160dac09890be9d8f10348574ec389fa1b5a75fc35d0e424a2a75bc2e10db93a6e27b86dc9d2b100c8374e7d8e5e1c9c1d94e7984e21ec273bc33d221d39662048466999f17546674e538eda470a28ac5152192007c8b344b1880a12c2727c04d1b9d393628c91208c270d9c3094247848e37fa71fc2f5069537de2668df68f7f097c3fc87be9c2b03e470a4e218da62322144c39705111b3e36786978a0e14042f885e68d231e0439942ed85e63a6c17644478d221a5c39943fb9d36111c1fd4e198f061b443994e1586623fca706c7950c99094612882f29c1708040ba4e0780c60eb43998fe5022e3c642ce4e03822a48fa6ffcfe521dd37ee101816e9bef037c03748b782c60ed22b1c0e506521334467452b81ca14ac3888563116e0d2a6f9c40f012e076a6f4c58b0b9529e691990b88fef17cc92447d78fae1fda536c0db1fc5299e10f864c94070144085814893df05146f4469f9206284c481869f13de09c43d8849314ce1b8c50686a71405299e34f8a790d4e299a4f7c69f0d4a29b44fa86a7252e27ba536c69f0d4a1aac356929714d937a620685fd238d377609c91c69b9709d43d84a07940e28343718a789aff156431e4d758116022404383f707f61dc439885ea9adf0d0c3da4d6b9e363df47894d6184ae1ec26adc4bb1c7d008622680208623295418847c7811602243e3469f8d3e29ee54089458dc2240c53d452d8a5a2512682c4930a1d2f66044808706da3d52537c089010e10bc8cc4a5f8eda3fe252cc089010e2962010c089010e0f0c0108a5987fa0fda52ac089010e0ffc86046998e96199434c4a41a19e419c2904a3f806200bc1bb4a3384da480a517c315062e3c0c80c41af806606bc8e94a2d8cbe00bc1708375213e40ec7aa8543035e13fa50ec40b04da0c3a50cc6bb1e8d011e0778046897312e42e649e18e763d448c349db845a19324e8c0f5062d272e39d90b09393064c1608194938b089468249bd8cca1b624dbc6650df61b624d8c4131e2610fc1679174935b025c18b49a3881e41ba4ccc3b3076e08049208da502dd26263cb8407084a424a4b6c42308c5259e3b7878c8d331bec34c496581ba40324abc6fb0fc9129e253803292a31524886493d89ee28ba49bc74d0c5a1e32493c2c5058e01dc1ed49118a92150484148e38e961bec34d48e18b261212407c4d300aa22e2365c6a90d950d2606e80e101ca356a17bc0dd063608f401d82f70692203c12d48df8eaa059c2e648dd8e72180c7b44043808649ba469c3bf20bd234655086a71549233e29a8a5891971c1c2a4878c91930cdc17947b59e26104c3da48c78f2e10a43c643b99d2a1922181c03f06060ee404948c59ada05f46fe48c39bea05f46b448c184a20baa45ac54107bd228e1288f6c91331e743b946118d02184243bcb2d0dd23312436c73b0e722f62426c0b7019615c21f1c36307c521261018172908f020403f8d88908700c401783771fc920be3cc865090273be40fa81d48f93044c92847bd81de08da263c17302e202dc00d8078802714fc23f84c6801b2124259800d002622aa3d8c65d1de5016602c805b073d1e964c982c28f3f13dc84347858bda18642f34187830e1d8e08581708e8308040b94721824a44e230bc61722e2179236fc5ef0afd16fe34f8b3d16761ab458e8495165e16fc59886cd8f623d922dfc69f167a1b343a885be8d9b1a7c59e86cd163a1ab459d46cd8d3e2cf459d86a7166e1a9425d865d121a2444941859724221cca361c7991ff11a7e3528dcc8d070f4c13a8683070e1dbc83086748d071cbc33a467ba47200cc09783888ccf20f4221461387fe0e32306c11f09a118267b28b308b7f2cdc3538b3a8b7b199c25e869e8b6b150427f45b391321a2a2c4c33f059511d620284748b0f197c779453b89fa1792258c3bd1f4d11d61de905e88b3014c6e744518a2a4342225c7990ec50e86311923487331a1c33f8ece85b30b9c16c815c872b072c83a439381e6017c102853a85df14b423784b084a70bbc17582530dad0dfe22884490ee508fe360909884271b040c1c65f1d55055632f86d8820f17bc22c405590ba2132012c02500aa002436089e281ab1e5c8ac4055804a23ac00789e9018602d4031805501aa272411b820f2246393c7208681210a28ca06ac055004a23ac030805f020e49fa02ac02511d60154520894d001e018c03080d502aa060c1dd909706b628cc39b88df024a162450a41838186031c06a8797001e009402a8a4102aa1e343178107129a25ec39d85f3030636bc4d4418391d60e4c43c415594822534031805f089610944bd873b0cf63eba083c7970046005c8ac814881ab27a401288eb00aa29044a689c907b628744d4835f020e047c43c902d0e6e0352083c8eb016a030c11b806100be353206ac411212e28ca02ac025001209ac4f14025a19a03540aa835d0e820e44004800f018e030c031806100be009487a88c311c63c740a888a7114a22bc6a88def1bfa1ecc40b885d10ce1f8c1ed84111f2e1e5c204878d13c2180431790c30b7e3e1408f85870b0a384c1bf81831c0d00964f480d5001e019402f802502a2))) (q (q (ReplayFast.packedGroup 6 0x1d3423b84cf09810e6e898875e86371acc3e642839d26342a0f2c87f106e083c7cd839b0c6d05e6082875c81c3104c1b18f1b21fe1ecc45388b102f2079407f8f4f105220f43ed8f1307c610fc3f6808106361bdc07082830c0a0852357c54309fd1a763a6861b0f1a252c0fb8d2a8a731dc43b785391f711a2e37086e3173d1a0e37081288cfb1b8c61645458a8a1a2230bc6e718b5184637e90828a5f02fc919861084df1b8416b40b180fe175429780b084cb099413780328c231d547e88a788c17110441b8839102e22a44f645bd986a1a9c618457188260f8a2b2ccc90dc2332a2b0c371130d151e7148e1f1c4e37844488d548a6f197c35f8eaa8a6b136c33a452b801e452a292cf11053a0cec0aa450d86360b5a271c72b0e620942267c62b1bd9132e3708cae85130c9c14444b58bda185a0f4c02d03d105364f7926481f317e40a640af819202ba02bc0f900ad12ce3ce88bc877b18c41de44a3875e227a239c3d1146511c61e1898888df199447144518ea216f220fc53708a10d363cc834c83f701f442341b183f606c2196c6bf0d050c867b1921e85fb103491e425b88064632105c73922d907a600d924a831307a420f41598bf220c20a6c76f1a9d0396086923081b308ac35b40af884e477a053c5f7120d024e2f990fc809f1b5c36e8547122d00fe2f18f5e801b013c41a4007847605347e787b70ffe2044402888b10961ff43f988070d0e0ca429a8257050200fc6dc804d001a132425984b5000e11bc23984711bee3b4c6b6851909ca03940218edd22220bd438686af1d42096c7ff87391e3a0d7c8b5403f82b208ec0a68fcf0f6e201442587ff0d0e0ca429a803f01b237dc4558d6d0a1a3b7404982bf1d59003611d814d0ffe20443fe87f30652095c14080a71da6146407280eb015e0034003917881cb3ab416180e50e2238fc02140a784760534402884b0d0e01340ac87ff102221643fe83290a6a01742378525015e35b475680e713260394190852b014e22ac1058e4a82b31a1c37682810946233435a869c814f01140c48dd71bfa010407f87a2801b1a1c74c8fcf0f6e201442587ff065214d4057800708de37dc7698d6d1c9a0afc6dc8edd01b2029c265800c815f1a1c74c88051096056444784cb1ada0afc76e40a78d3e077405780a70a1a3b5c07c82fd096611bc76985370a260cb42b88e7b09c618446b642fd81f2077434f8009099e35b43e882a7056639ec731823b007e3a643fe87f304be0bf4750832b1fba408c7698edb08de34b40f28dfd0312392a286c0a7015e223442b870d099619f42b08565096612d436285090a1a182c2368ed31ef23b6a2c0c3ef016e02e48459073021a37ca2a9c7290f41114e3cd8f8482532f1c3ec8bb71702114c5de8aeb0aa6082c2c08211025116062298bbd176e2e044208bc9112a1b9c5ce8dab115a1ebc1a086f30e2e156c5c6455388a62ef44208bc90f862e9c44a8dab115e220c45688890e6e154c37886350a661a2c38f8104825325644ad87cf0faa21045e4889508a62ef45db8b810f862e9c6d588a710ba16a42d085810dce2e745c688af110622b4428855b09ae18f401c820f02512bae2298bbd176e2e044208bc9112a36ac45788830c7a1cdc38a900a912b210444a8bc88f8712643e148418f262bac4204fcd88260f2a575cbc70dd23cb45754bb7908217fc5db8bc69f8f0f0c2324a4982a229227e1c1511c2511963cb8464976f3d4c5db4b8d89262e327a6c6bf0d853cee1ec8f3a87970d8c4df417582de0f2c0ba432f8f3a17e4204832f1e993c0e36092829b370a5c14c8706978317dc817445388a61e545e386e71e5a2e72523c493167121064208b9c93b70a6489a48bd8bf2276a44ad1d51e06124c73c8a469127089c6cd48418dce2f1a3eccbc10dd239e457547c38dce2e723d5c893117112de203835322a90a1e1dc85710c91056e2ad8f0680af14f42ba401181a600dc03587b70fb2210403e805703de14cc45e85b9112a00440ad8287096d024e3fe87ff0f86204404986e70f55189631287f69f5f100c2f981ad14413e9e08a83769f4b19748ce4fa181ea08da7cec5cd0216171a7cbc2e904a93e1620283cf070e1cac3b34f7f8b06142c2eb8f7f1ec90a7e212829e88cb11943c6496d8f2e0ff44b6489b86c6226a702c6231c093df63118a0f8b2629c2400c6e7141d05f60be880092a30dc41b7898688cb1e5c232846312a21e2a7b8c06524853dae24084be9a5b14cc2dc84b69a57406c3c6489f84020ce421c42ef913e0bba296c0830a59349e088904e9a2348e4399487d8c6e21f42eb45e18dba0c542a185e099ff00c417582f1066e090266bc3ef033d300e1e8920298030b84200831484f3050413c4bf98282184a527c40b24720e32525c40f03a90ef639d8739077a3f7c5fc873723723442524c75f03021f8c4574a45881642fa381c40b04da234a1deca491a5629143818cfe853f10141b28475077a0a7c231427984f2184a382c42520b11c0e38185f70dc21b9c66c47038f2a1c0c38287390e761b845278a4b1a26300c30d9059086e0ee40674a49948a1cdc69686e11a55291639c87370e761bec38086ff149234bc6008d27148a344430d879520b210dc0678f6b0dce335c2fb86489ed71cdc2b586e719ad34ae0768d2a9ed3022c2a0910a9ec3) (ReplayFast.packedGroup 6 0xf401383d913ed009e06f803d1d7200244f9896f00ca018c013841d0d4e278412b8245a1324412013c003001200f412289f3057a0adc01381ef0dd2481220ec41d13d50916004803d13e6002424c806d8dce277a01ec245007a01b400183d107b20adc12b849500ca018c5128a29128e27843538a1f083b1d2c83c43c18dce27fa122c00307b200f4122849514510e5e3c989a2848b0f0401e806d124a031c05a806500c2017c39d824501be0e5c09d849103260824113857309d21a9479c43978e76251c51283970eb61a9c73c8a1e872f2494030805f114e22c440b883d1f12111408f87e6848b000c122839687830cfc1cbc06300be10720f7c40f219500f600183d1007a01b40f786c1018e02d4032805f072d07be00183d900c2017c1138193023e3bb47748962807b07bc01e806500c2172406380b500be186c360839789d20c1e2498572807b00f400141ef80da07bc51d84930c9507be03280610b92180439d806500c2017c30d874d13d217342bb85791e36082445384ef03250716031805f04e20b1a06fc3d1000501b606f806500be01b44bd81c5132a263c0f7830709d107be4c787390d4a07bc3ad43078ad20e5a0f7c8a710ba3d944bb8491072d07161ec800280db037c2d8806c81bf037c030805f0326047c0e2813b12ed07160e280031f56218c4578f1d07b226520e2c0df00c2017c4bd8193219a047c4ca81c512ee367c09c8932838b04fc29540df93d20194030820901be25ec34686890c0243344ca85770e6e18dc4c288810e1e22a47db40df8006063c10489e901be43344ca40df9e3a229c457885d11061d844bf90c30abd01b6183897a80070714036853100061254473406d83de22744f4800300da0f0450a8f1d116220f44578883124a0714032806300c2017c0cc8ecb1bfa35b473d82090b7218ec06f87fb08810f0644e806d13d207bc001853100ca018c030805f0b92182c44f86010412047c09c8947001e17342a989770e760d747c48fb110361a9444184e90a9a18e21cbc6e712e107be0018fe1145201b609d889e80073f84001806d12c607142c488f8800701b40e2800303de236433389e8860f186c34641ef800622744f4400380da071400181ef0412182c4ad88d883df18c406180b503de08dc72541ef80c2018c00183b1082201b449281ef078242cc4a64003924a01b43668307000607bc4a688ab12f61d74458883d02721d244d48413088107be03280610b92227c300811f0f4d000e18386cd0c6224940e280c3016a0194031806100be22ec11b88db1bce391c7208d590e763c6c1cb8577116214cc0f7883d0006110a183c6cd00da071410483070c16236c39d88ec860f018402f88eb129a04e40c8406d838a14c47f0892500c2017c183811f00da065c1bc800f00ca018c03088f9004a252c476873b0e6e236c47983b11c3a1e1c8a248ed8eba229c42e9119117223b24a5c06500c226242e888db0b262df4476406d824e047c03641e181b60374805406d8c62132444f88f900da252c475406d80c2017c39c8f1d1bfa35b4458883d1386078406d806d0429270e031806100be402c220833f08221f7a183cd9f060d2276030805f13850c1e4928fe10a620714264806100be23e40cc81970412070c6b68db9060e22724e1c227033107160bb80c3016a018402f8ef324fe08dc0e381c5205d078e0f18dfc93830d9c8e5498980ca018c03085532175199e2fc840d205d182e03092008b1304e444f4531924a3f842c486670412018403183b1082243d406180b5131208dc4e08531023e0514305453180c2018c1d88411001214c485989e293832624291806100be49fc2c486671312008c00b81c5029209d482f4989924a3f842c486670412018403183b1082243d402f8197023e256c305c60b1d71199e030805f0ccd1626030805f0b12199e0cc8ef30a4516267f090f5001225bc39d892500c2017c10485890a4649fc08f8667028a468c75c466780c2017c291927f0e76018c0118017029226243ae8dfd1cf622c41cb86668b130824004896f1fc243d4030805f032e047c2c48e8b0272367c75c498980c6017c19f898184ea0b0a2c4c11f1fc243d439d892500c6017c09f8eb906ba3ec47ab86a50b11256e3a790dc92b301940319106924b275c4e084931249252e30d8e0e924b1b9c4e149178e6220c4483c2e907f1238e028906c917b0b8485083f70e5e1dcc3be909e91571ce439d897a820f189c08344658852119244fc05f00c2065a44ac6d70dba0cdc46044e3866a138a448d1bf1ee9223e90d85ab001922360438ed4911717cc0e8815d1f752166207831690af32fc3708cbc90970eb40b388351c0d211e03e80831b2121062ef85410909129e6e484a6900b201431748358e6620c62cd85990065201e60c8c8f0826312a402c7950f151ffe07a844f06b11fb632881f90c911f6e3ca856f251219323ecceb70a86427a3eac0cb09fd1f3e33682df0db10c4e20082e106251f0e20589248f6f02244c040d381a6233a3d9c0b7019615d23d0d1310eb115162a28f408e3f07440ed85f3211500e601c80db02fe01aa003cedf1cc63b5c76580071cf51c463cb84231cb11c36398858f0b223cbc76346fd9eca015426946f78e9e18642b746f385be0952378cf6b0d451ade2c186032029133e370834a87c7)) (q (ReplayFast.packedGroup 6 0x10d406743ad8e620eb42e8414793e6222a09ac147026927fe46d8137032127de00b81da93e701442d7489780a6225a4f6d0a5227527ae6c585490fc927a6118890c826b04d401949e7846a0f0c1ab8460850b17b414249e386e249d23edc7950fb5277e21780c493af442421f49c388420f0c8bf44b587fa12d24d9c2991a5126a62378d73136d26862008ef48a6714cc64849959f1204a2032c23300c91bc605085ff03ad1a5641e8552896727bc378432f845a1a5419784b2931f081c067455f8abe420a1fdc3fb0775262630f8a668c1b15e43064987841e4452465c8cb0f151f6e3ed8788876300241d84985869e0d54067433b81720cec03c82c683ef1e3c0fb834493031d2c37d879092ff18ac0674023804607624bdc409096925de12b8552820f17f40d68a75020e13bc6734971a30e3e2412b896f823e154a461c8c31c89258e3a187db23110f2e209820f1d3e0f2a4afc4f722dd154e86d918b03dd0b16207855281e30b24162804901e201e24adc7c910251c360b688128de317f40a2870d0b5d056639687310de100f62fe81591f1a04ec11386510c9a013428e819f007923ce1ab88f2909717e432540038006212a48bc003122d223e001888e8f6f000c3db488d80062232232c00308c920d600188349063000c41847db80061f6a253c003094d22460018890801b000c006470d80061c32132c00304c914be001852e809f000c027456180061582197c003065d2546001895092b3000c527494d80063da24a5c0031a4d251e0018d109283000c7274933800637fa22cc00308b124960018e14921b000c73b490b8006491a0d7c003035d23e600189b291eb000c7ba48f380064082463c003118d23b600191f88853000c214467b800619ea475c0031e05096e001825a91cf000c86948db800640ca17ec00305f923660018dce84ff000c13f48bd800648b245dc003247122ae00189a08acf000c2b3489f800648ca44ec003239122660018a349117000c81248798006261a400c0031ac91f9e00190f28fa7000c88147a78006422210dc00304351d8600190228e93000c79940cf8006033a019c00300651c3e0018f188d9710bc82c46a38cd6473a346ccc50dce326a344c2b1213d192e001879523e918ee3748b2c8abf3d1c35144b58e9e157a143c5ed0c320a1414387290969185609c90da8c170bcc46483350f1517d6332927c8b9b104c81f45b98dd22c8a2c4c3c91fc115de3cb91328abf000c2128fc6853f1d3c14f455381420c5229dc29908dd14ce87d8ca08a6316d436b44858e521214420905289df100445e4359a4a603ac1ac44e989d20fbc3cf44e989ee1e1c36d44d1823e184a22dc003106214ec0194443880642f2158c00320550a16001861911f61f6c0e2427994d606b490a41c58c3243aa0a4c279004d034e0018f30818f10c4380878a818717c46d740b58df636b2032c3d508c1018e30c8e0c80bf3e7c31e40278006282453582dd1061008e92f81da802f000c0a0923a8013380c0b74003800600241eb8fe10011003e32a86ca8013000c00b802701a6008c0078149079a0024031805f04ea1b04164400f8012000c204800f06a6030c05a8023002e019406382b1038a028c84081db047e222a0e2c0c70006003c2ff845a818f0194001800f06a6009c8a0828480cb000c116800f0012031c032805f0d82124c88d84e881a7125400440618652034a004c00f000600241a989f30dd2242a013c00300c2017c8f5400f8886003c001806300be0f54165400f88861344277800f004e000c05a8023002e15a424a8149038a028c84044d1888613bc001806300be0b1c16582570786002487a84d11d71110e00784e1088512463cb8f28888714c40018409001e110c24885fd113240f2221c003018e02d422185748a631b0487a44ef80be000c1e68063130111763cb846a804b09ec18b400f801e019402f86c109d1003e22e800f0bea000c3ce822d0ca1003e22e800300ca01844f484ef21ea0f541e6800f004a162c2e886010012000c1e1896f1e3622bc441849913be23c44f9452b84ae454a277c45d22c213ba291c797134513be2778003113e42dc01244efa1ea1174001806300be00241618257028a25047fe84d1a2a625ba22ed0f508ba124600180091d160f541e183cd0a4625bc4a0873b1d7e3e644f1911913cd1176031805f0fa60b2a221c79d08123f5a20ec12510f10f062bd8724860f112c39484d0818b100c52e406d8ba613fa001c009000601b435a86c113d501b683b800314d200244f5805f00ca13a40368569078101b602f8065001227ac2748027818e02d4183400380da000c36086bf21e9000e03680c7016a019402f80c509d212542498573000637344004003804e000c53e88f5144a1b0c1e9845d1476257c4c7824586ba3ed2062c06d1b9a43d2036c02700061cdc20e86a70eb622c441e80c50a4601b412282b104e2110c902406d8006002439b86a70eb622c441e80270a460af4221890b056e07bc004806c818b1b040624443924a018402f83431186235a062c737083a124c35386e9018a1b9c48640c58cee031c06282130e0e256220ec009018e02d4032805f13e61b042748495092628942b9875d114e217445c8f6514a228ec30a8e0e81bf104c92d8f12807b075488e81d0804f000c1e380030012) (ReplayFast.packedGroup 6 0x5ae071818901c61e54468874f0f16232c19b833102d6103c187416b948e038c00188d10d4a05ac0c4c4350f2a187c3a7869f0d4a17e442587db07261d84166416b8f2a1d3c3c588cb06620a5c44b833a81fb17e494840e381c609c4523816b01c6234400180fd082214bc672416b81c609c459c874f01c609dc0c492770d3e000c0b582a1049e013415280c90ce20022152c04d0f92234407e874f11961db43b7881283131a7c152416b81c609c459c80e304ee0134001874f054e1f243a7800301c605ac138839102ba3b146eb8e39249e062475042a78d3e0ed4152c48d113d093e87c8aeb243505ae87c921b021649a207ec69f12f5038e00188d10d3e1a940b58435085e038c1d183a9049e03f45148eab24c21cb41f184c911d60474207830f062a0aec0da8d4d07561a9c64840fd91a2093c0b580e307520e9c217843500060e44352811f21da498492e810d03d23a4459c840f061e0c5415d81c301fa11447428e551c7a384475387dd1aed03f66cf828281c705ac212842f086e10d402680030d3e1a9433a92610cc2093c15282ab081e0c3c18a8355013a08dc47c926d01fa07a42648e91054e1f241d782c90fa213747508e631bae39ec7698e4b1c723b5c765823d0646010402d81df01c614b2153c6a50cea1cbc396874f076e047415381c11a961dcc3be8edf0e123242155c24f16710a9612786a50cea1cbc0b5842f086a4984001874f07224974086810b076e2ce4207830f062a0a9c0e18ef31bfa398c71c8e4b1ada00ec536424f8d4a05ac217843524c223442498a3482d7093c02680030e9e1a9433a872f07f60f0c0b5876d0ede0b1c152895b07750a9635286750cc2467c15582a513ae125c59c8a69061d280e39c873714490b1e0b5876f0eda0fec1e1824f009a000c4ad86a5093a124c1fd86750cc21cbc8cf88d10e9e0eec15582a514d2263453a416b8d4a19d4330872f009a000c468874f11961e343c5816b0172032406682971bf60cc431782c7112e01e424981e887f71a9433a824f009a000c468874f24d239f43e4829711961db43b787971025093e35288d10006280c34f874f0cea1cbc92e805107f6042c575824f02d60a943b7830f14532ce4468849314e9280e33a8a0324d1275e46883e28fff013407687390e6e1ab4655400393ae000c2b0c271148d000e4eb8077078e01343a786a509260b2414b82930ac2000c39687ff02be49a42178251167204b40ca811d036a20223ffc69f11d5000e3528077078e0b241498561052e299c34f8eab0e66125c0018fe51ea220c47a287ff0329275e514867111a20f1c3a7869f13ae2e3424683e2945323441f188d11f060f1c3a786a51452057c4f19269052e10bc9308a35858a29d24ebc371149d22de21b88b691a31a943a782991cf2013452388d08acb055481d86ff09fd0a0e2b286e7050524ae46d81da91a3197483c847723611d5601988f91b9111460948bb70d4e2e6c2768bb4809b1d54026845104ea30c2228c75508a2124c5e3804d08a2124c3aa85ef8d1604a2228c451009a33946858a3483332da4564404d809a12540cc452f84ae09c42974199809a17bc3aa8493033213241d586a71922464c141452f8a5e464c2a8452f91a2275c3898a8c859b0b341d382c683331a7c1e3816700ee06648098497091614bc46d45ef809a1a946ad404d88a21d54026854589320f8e1d586ab0d4e32621d5cbc9125634fa0b5c74f07760a5c46540f18c4617bc6c1404d88a21d3c34f804d0f2a416430d83e31eba03c41338b8d126616541d590ba81e3411c7ae86a5145203c485a90ba81e30ea41d780f0809b1d542288b81009a09c453a404d8eaa1d3c3528d0b06423444936804d0eaa1d3c34f86a50cea15140b58a75081e0c5418b834f06aa49840678237085e18ac729878c9a230f0c4f584250f96366c0784d0b891a28a45cec59702d12e063aa869f170209c413b82670ce2129c5ce889e9117123c4454cf38c36193a673c62320fd339667286a723ad33965c786ab1785326664c8cc095d31ba45744b9f8dd62e7a65ec6e515d932862fc8ca099331b8c64c4ca18f3a3dba2b0c69f0ac1234e13a88d299232b6455986e309262afa618c1290dc23c525b4c6e10dd22da2546cad90dca2a325e4c6e10dce33925e3c70316712ef655f86e315b12a7654e8c351f3230ea5dbcb9f025213b45dc47558eaa1a7c352865f21322974755919f175f2e3422c893308f60db444a4a75975e1a9c3568a74975f2b243558ba799821b945954b9d891a2ce25c0c1670d4a19d42a284518d4a197414c8451245e2e025c6c27704ce00ca5c0c69f0d4a1ec48cf827700650446088925c95d71cbc39388f902160eea564cd3f0dca2daa53ec0b9019a15ca53cc65d1f05222e32e849f11150fee085810d07f529d665e86e5164d29a634f86a5058e0b341d3825b049d299e03b83c70599297632f922e94a313741519078949f057c1db82a31477486c0cb4a358d4a467c34f83bf06ca09d433a838b0cc204d494641698eaa05a2519cd6d1bae05fc7254a298d3e1a9444cc48d113115163308544944b33cc5d791931591187e3a784370c3e1e324f6c11f13d9287e2bd8e1a93db27b40624a158bda1dca312c5930c49094e12986da941305ac10349f3809a076a485c58d0e65222e387890a8ba3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c072865b07c61d640d185c111160f6c4528867115a2224422835d0ffa40142bc8ebb001e12b42c18aa518fe05442e1860124261fdc8da8f4702de37e23fec65b07c603943ac88ad1112068c2e0888b108a22944668aa10ffe31d22e0c3e301ca1d644528867240e31dc64384ad0b82170c2bc85830c0231f490987f7236a3d1c0b78e088347039432d83e30eb2229c4568889114a068c44585fd102e225c32a87fd101a16be7c4873f023e15e42d747fd912e196c0d183e3093203943ac88a510ce207c45688891156003c25681511f9a17042e185790b06180437187fd14d6336a455c6e10b29225e32d81a3112e1b8456a4897912e196c46680e507c61d640d1888b20f601664538817114a461c02c8f88912f196c0d186e11a3d1e9618783171e221e920d1c40f0cb60f8c0728759116220f445388170eae222c1ed8129230e3e2412b811f0aa60eac44b84ad0346054455e86e715b1068e2fe88a510ce17042bc91f31bf205c40b981150345225e69086e719a1222e136858490af34745698fcd1885211e5e786e915e121165bd8b7f001e2e0a406ca95001e2a4a401cae3001e2bb23ffd15300b23baa3fecc2d001e30923f0c79519e51f4e3ca8988875b1cac1d645ab8d7626ca0a4c95d0291121e3968486822316ac08846cf8806270214fc797053d07a601781e88c3f1e5430f45e180fe211a271c3eb09c514b62f086d8811f016c4014037806e023a02ec05d0a59121e24386ce835f35d40d743298652233a3d4d1d111d9003e39e800e8e4331b43908aa28243039476e40598082207c1ae805902411a7635a8edc8cf71aec76e465b9cf246ba31bc40121a918ae0728d0117e62b0c1078a488b0b27bc45541598e5205622b0c09b1c85151613690d706d2134225ec317097a0c52268c2c503de12f61a782f289731dec3be898e88871ccc7f285ab251909ce1398051071d10c601784bd09a110a63ca869c873f10cc21887d281a70f4445d80d283131f2c3158428804f17cc89d84430412027431b8601004d04be09d85fd149503960c486a501ca1a9c097428b8dc2303a090c121103e05444df839f04760c9c14587fd0f46196c2c287a886671d2c41a412f825e124c3e68271167104be24983aa81cb000c0728c1503121b8c2498bea81cb06240728493025e1a943e6825722a617ba072c0e5025e06242a2873b0926062434f88eb005e1d5c00184950d4a2ce414181e90eba09c4755840f0ac2229c3968727069e2174329816109720cca072c5450312000c34f83d5044a102403b88eb025a48dc93580e503aa1db42ff846b06a62ce2069c67b005a034a1c5c6e318cd04be0c485450d3e09d43e083d1071604bc4754545831212542a247dd83b2486444645458fc2062424985450fb91f8638481888fbb2ef400187c923262dd23e4c04d0bdd15160c4869f0f823fec2a247c186d20dac43c476182a2149a384c49305051a8666d86e31a6119a63a582848ca747c42d045bda0b242b47ef459599a61b8c69042038cd21f840d282d9019d080610182010f1915864938f11061d0cce09688db02c20cca1f1c73707c5151634f86a504ea0bf213fc27f076d14be3128593236a469a268c5950b8d12a62068c0307f60e340a0894b1f390fee398836b0b8d0ede206906b071e050445d42a5840a08042e442318462033a0c4c69f0d4a0a940c483b7075e1cec1fd92631d561cbc3308a45023e04d47828392876f0a940c480030d3e1a9435686ab18220edc9318eab0e5e19845228f1b023e04d445390e51a0d114617e86750e5e3fea1f1c7390e762fea0c4c2a50a8a0a9435283fb031233941388451067e0d4c25486a718b20a941d7873b20163bac104811f21b60f8a254c2a510ad11462078450859b15f48a6418987f60a9435286ad0d562f0c69f92631d56194c33080fd000630441ae873b1a0e1a7c69b87250eba15ec2be88a71a3e34bc42e85f322ae16a456a811f059a0624473809d08850b3617a82cd1ea63222228c1ef062e027493643fb854e0ede35582a503310ebe0018bdd0d4e2f821c9cca30d4e32921b2c6e515f90d5657986e917c10cee19d8b1d0dc62ca219dc6e50dd6325a198c12915da2e0c1278b7885a709d460142d1891e0da409a42cd9e3622c441e88a5103e1cec2098d6b222a468421f82d3108a084440642a59cf20a9415342c99e2a1f32163c15d1a7232146058b65049e310215dc75d114e217440b87cd04ae1f02155c84309410a9e5d386e10dd22ca2152ca790d5a095c0018f1522a630543728b00854722e45dc429b89a23eaa127c2d11ad5013639d835d1275000e34f86a50e9e000c026865f091e127c44f8733233e1c3a026c003092a01342a2800282d7123c45e404d800601343a7816a831331143558c2082d7197434f86a5091e46c414d888a800701343a7869f0d4a000c32f853b21323aac8cf825704ea09dc0b5802f06e21ccc41a824f022e49dc2178f6d02aa40ec37f84ff0926280c0c4424f8cbe1d3c0b5921b078e057c4f182a3032d05ae32f8bae8007000c13a80e3877e0d94835400382d615840b5825701c6000c468874f0ffe0a14127842f0311093e071874f009a000c14288d10ffe05ac12b87950f16232c19b818906da46643e49276831333943ab86a10eba229c40b8ff50b7a2a7409286ad0951) (ReplayFast.packedGroup 6 0x41647ef87950c3616f406580d8812b35848c3404b80961cec04a86b5235e154437082bb05910256025817f01ca1cec3ac88b1107a229c40b800f012a154408581518bf241647ef85bd082214f482887e0821705743708a8d21be0cc204ad1af009705fc072800f0eae0f6c20782710d3a39e43d2833f0e761d64458883d114e20a44d882f502a23b7473182bf055235b473d803b0476097c3fa87f30f8a1ee46b686e3088a078404a820900d636e45198ef30216012a0a8c40f220200643a6815109321b8433e417f801e05fc0f881a281b314f469587e101b23d2a0f8c93104ea0c74206874d03e20af413f838708ee0fea0f8c931053612cc13a840d004a07bc04e89f1094211dc25441a38dc21b9458c417f82e63bfc3708aa5009a2e0a0b9c4990ff905462c591bf0293127c0b5405986c62dda01cc62d12fd003e02c800f00722ff478e8115914e21747b28bf2807300e46e583e3001e03943ac88b1107a04540a48b51159631dc3758cd1081a348446b820f178234620a4c115007203946e583e3001e1d644528867114e217402c8551029216142bd827501ca0f8c3ac88a510ce207c453885d02a23f342938a47109205fc15e8173095a169408f81a282e72ca460f8cc10c260d0c3b18df4829309d46e59207190e275429384ad18ae10343e0865a822b00e413a80e51b960f8c0078759116220f4452881f114e21744148059081604540b98c77136230dc309811f14ae344c1b3814903e21dfc049417380b2003c01c8dcb01ca0f8c3ac88a5103e09d41b0811588162b0c6368cf51f9a30cc309811f220218aa01cc00f00b204a408a800f025200e43ab83db00b2039439d8759114e205c0b981f521be16120facac3109233d20b9ca470073003c0948059022a039473c83e30eb222c441e88a7102e09c417a800f02521d5c1ed805906ba1c848c38f890082103c34e87a51dba0cfc15f82a9088a35b473d803904761efa08acbf323262a5a007c0e5001e372c1f18759114e217408a81f500b205cc7b2833a84170af40f7400f822a01643ab81f501ca0f6c76e86b502e6082c2d7835507161d7c4568889001e0d921c5c57b0ebe229c42e8b75232e2a62105c0e51dba1ad4138820b06771b845ff420b81ca0cec73182f51dba082c20787a484170afc1548d6d1cf600ec11d825f0fe23f3c146863f0caa1bd4105417397ae2fbc5f8854b17e904560fa811502e6372c1c582a71e36229443386e10dca06645468b53095a1d821c5c173022a3c6c453885d071609d418e82bd03de3c6c453885d0dc23d94738438b881609d4490838e863b24c422841738eae07d407283db1dba1ad408a8f1b114e205c0b982a7063a437c3708a8c863b1d5c1ed85c31e3622b4444880d10921ffa0b9c757071603941ed8edd1e3622c441e82f504e205cc05081ef0aa60cfc15f8763088a23149134173822a1b843e48e2c822b01640fa80e510ae15742638151109205fc15b82c1057a0ab42a8837905ea287418e817102e6439c3a08115005a0324176431d9bd637d46f78d51063a378c06e87f51022133a42bc05903ea1d5c1ed86e1158a212467b41f583ea124c401c6e112291c263748af88d3b1b0476e41f583ea1a74371849315711a760fa80590d3a15742498b391e36229c42e89310f822484522429b84ea1b04498829a8d9f025c067469d83ea3c6c45388170d3a437c8a1469d83ea01642aec6e119ed07d678d88a710ba01640fa8f65098d0a6e3e0880283eb0e2c78d88a50aba207c7e681f51b96229c42e840d0d3a09d4370829b18891a762ae857b03ea3c6c453885d01ca40141ad82750cb746541c6455d80b21c2213ccc350d9e33ea0fac2790af607d42ae86bb0dc21cec15d8a948abb03943708ad5152a0d7480241f58eae0f6c1c580e50cf6054407281f50aba38020facf770cb605cc3a081f5057e488213cc75707b6039433d838b00b2039413c84c78dc22b1213ccf1b114a207c45388170dc23f345d48d07186a0d747c49005023e15e42c1840319f625ac2f9827887171d5c072838b1b960f6c34e438b9d7601645e880e50eb2229c1c588ad111221747b28c6b18de003c627417f9c2e05cc0c384c703ea377c6be817f1cb5212632d84c71eed21163708bd490073fec17e438b8dc2124c1c5455d82e205cc873874110920454016802f022e032406582ed0d2e1c1c2ae47fd8dc20e2a32dcf7702e61d8c0fa8a32898707bc5f4428b88260f8202cc49500b20a2c5ef833b8dc22f82145c05905160cec32d875709660f6c26145af95f21ba45ff44c38dc22ffc25691f31d950cee14580590cb60f8c0728759115a21445fe8499182a488c5f4428b80b2196c1458c1080b3016426184990675130e25984c30ffa195402c85fd0cb60f8c0728759114a229c40b85af115a222437288028b5b2d4c2d68c388fff22245d886e910051ff626180590cb60f8c25988cd01ca1d6445285c10b861ffc56a86e91511170e5748bc28b832d3c3748d1e8987016432d875709660f6c0cc848f09864a4c8f7458595161ba456c41a390ae09d430940598346016462b86e118b101660d1865b07c603943ac85c1081e22c441e88a5114e20a41f182710b0a26c402c86550dc232bc5c78c210e7e12642c18107196901664668b8b1562016465545c1998212643738c968347)) (q (ReplayFast.packedGroup 6 0x4145ba4107804e46f2082d07d1b3e1c8c08f897706f5040e24c80639006009e0a881030252009c08280e5021246cc03182c7020d04260138b38820b05440828103004e04a407291b300c6041e58686e91891018e39d875b114e205c8c388b1107a20a406f8062820b009c0ae40d99e260bec21f40638e761d6c458883d114e20a44f0835d1f6201042098f130a1a10fa02cc5ed00c5009e081873b001e039402c875b114e22c440b883d020a009c4b883650251009e07e800f0206016439d80e50eb6229c458883d10ba20a420780271f1e036466481070252278412b89b116fa30ac1718cd8820f3e3c664810b1172336206cc00f08e61b9c00780270206016439d80e50eb6229c458883d1052103c09489e104ae26c406c8b7d18920b8c69840d99f1e0a0a013c00f0206016406c8107004e337a083c0d900b2040c00786e71a72009e39d80e50eb6229c40b8105116220f4457888310ba20a420781070252278412b89b116fa3d9461b8d131472009a083c73b01ca1d6c458883d114e2174414827b03ea3d944d88c36820b047c09c899481b30164081800f05061cec072875b116220f44578883114e20a4207813b027e125409489e104ae26c406c8cdf19a233ac64b8c2b0ab6041c46e8cd881b3103c0a680e50dce165469c8c492356009c46e8d3080b3040c39d800f01ca016411380d9020631943738c8c80b3040c0078c8d0dce3194069810301ca323400781091f1e31b439d87590dce3194082857d18fa229440f805881b30d5406c90da8213040c63b8103191a1cec07287590dce31941b0849918d9040e0818109051a17fc77e800e82130a340078103093205cc09e81770b621544370815d0e7603943ad88a5103e229c3728109161d05ce146800f01a604f414680e5020612640b982e30bfe1cec3ad88b1107a229c40b8971105215fc0ce85710dc22de20b9c0e50e761d6c458883d114e205c4b88ec10dc207b45dc41099052104c2b8911503be20a439d83630ae20b241ce81090afa068209ec1a3001e0a340b980d3881e24c41b2813d091a034a1b2c48d04f624c424e895882e7068c1468173001e040c14684990e7603943ad88a5103e3bfc02c86e1075501662ff8d050142103c31286210b261234171805906ca1d34311857f071646d405c82511256003416243ab83da31fa1c5c0a1081e188417181ab0aea28bc24e826900950d96311874d0b2618842e58f2302960e742088fe91d9e1c1c19b898c859b31bc45c8c7e851b2ce400784730d160394081800f1f1e0a0c37189e104ae0d94370828d059a336a0c5cc5b1172317a085c27b081e04e41c683690216480c4988f8f0be6339c311916308f2431c0c589f686cb0e848b185ba86ab089c30a433b9eca2d4a199cc351eca30e2164c73b0591040e0a881028663197419942ed86d60da4246849d00650b266b586c911350aee39588c909c61e2a145c493170904ae05c82ec82070aec095810305161b841638330851704ac15d8173881e2f02081c12b0576040c0b9873b01ca1d6c4538817116220f44b8828b058f100c5e042bb825603f459c429b8dc232f2095c10301ca04ac3708bb10a9e2ea2095c12b02061cec0b980e50eb622c441e88a7102e25c40ae828b8e7603943ad88a710521b8437285510b5a2c3c2bd8d6b0d924532095cb39081e1cec0b980e50eb622c441e88a7105209c44d8812b0d15040e08184990d15040e39d80e50eb6229c40b89e104ae1264081828b051b19543d883aa849f160c39f410382e6039424c859f001e05dc081812a847b30b43748b0482571cec072875b114e205c7c4811f115e220c43886e10dc62ce42ca8ce1141a30b40138cdb0b061b1c787410393c21cec3ad88a7102e3e24020835d114a207c414824f082615c46b5839d020608f412f87d702550a2e7c4860d229907d613d89210c2507c64988a45091e127c45d413f827e07861e887c282ff2e343d8404380861dbc201803c808736d42fc82271f1a04ec0ed81d521ce127c24c81930e1e010c4e4926282e703940b98eff0dc2153c63c415185a6003a085c9311d9a29141b4887881b304a408f9028812b123c24f858b021501661ae8058809b1ca42b7404b91b223fa007c04b001e30548dd804b001e2a5c5e98c1501ca1d7c458883d115e220c138804d15fe3022026c20f088a35fc19f84c2801f012c8de804d03e2003a026c04b237a0394025804d081e0bd43ab83db04e239e434e87a5067e3b7473182bf055235b473d803b0476097c3f88fcf051a120c39b87ac809b2114025c04d0096003c0f080951b9609d406c80e50e761d64458883d02ba05fc0a884130dd22a2c1f08b6282ff2b6462489871a7105465868a9b20ca30fa04ac1e1009a012c072873b0eb222c441e88a71052205c0078129230e3e2408f87bb02fe037c0fa809502a107d60ae8c3323262a6a0f0c00f03e2103c17a804d0096039439d8759116220f445388170eae0f6c09491871f12095c020811f1cf21a743d2833f088a10fc104841905ae0bd476e8ea1057e0c2c5199226809b012c6468b17001e07c4007804b191a2a8c072873b0eb2229c40b81290dce3e240268c65023e3a94636417f9516437c5a2410b91764542025c00f02fe012c6e581f104ea0364370815d01ca0b1c3728a8d05162c3a06cc74d0bf2) (ReplayFast.packedGroup 6 0x426c37f877d0ef6033c2e481dd0296016c01d8e691cda068471285d5193d016e7228d6901b6071a01dc3490076358c6bc8d571af635c46bb8d5d00b60c9c31980b08077047c01d82610fea1fcc40887b912ca01bc0c082f7060a3efa030cf7d0bfe106c03086450ef614840c2813e802301140078037091a240c13a849d117610341c680170262426413f82ad04aa0b9460191330ec6004404c81c30376393484d86ff0971004613a8c03008a003c4818037091a127445d840d071a1d8c00b82390262426413f82ad04aa1a9424c823f22021d7c08f913305820af42ff85090cbe106c03086ed0dfe19143be877b0eea14844a380910a9a3ecc2bc85d30a3604d40bd8e5d1cda37ac6af8e67229e00420bdc8ad0f5e0114181871704f104d66cb8db31a9236746c286411b75018628486d70a2604d40bd83031cde39746af81a100c2399a0bdcebd1ad23ac420c8e751b620ca209acdc71b6635246e08dbd0ac6367201bc275008a003c32f823f2132240c01b83ff06ce3d2c30982bd055a0b040288f97012a3d8c22f88d92202426c2b686ff01f71e0c07d4095891e04d201bc045001e197c13a823f0836240c26383d1006e02544f88f6302f61d3436c86d705d6171c06688e082f73d8c4f8874d0e021bfc175903b11c2171a01bc4c707a209d4022800f047e1d5c25989f11ec605c401a8141098100d613a823f09663d8c4f8840d2202426416082ad057a0f4432f8045071a1cc4395889505f6431c01a80370db23db4175878b0172032411b8e52806f10341c6872b0e62225423c86c51c421bfc22982f9224e1df401b832505ae37446af8e611bd6366472e817b1fcd0c9619283231d0100de7398da91d2e359c01b8e5e899b142c66740919fca0242263c045001e0d5613a865f120609fc835847908f60d52261c7810a610ad627f88b50569130614688d909630bac254c7012135077e0ef808905623b0c01943b38e9e10d414b83b289131d3c158873313320a4c3874483881a2f041d5c40d008a17fc02b83aa88a31d2c37d908308a228642fa447d8b6e06b448b873288eb2c4454783cb16a9118e6618c9b09da32da12ac65f04aa0a32230c6e916d911763748b1a84f322c441e88a7105209e46378bf501be2d1a22bd1e915b5114e27f86dc88a3199436c8d730d350fe61f981fd07f110ee5fa8d6b1869106e86790370dad1016205831687f71ba468743e1982e1b8460c40ff8592306202ec03b047603fc02e43cf89c219421e6c5390989098e56e86e9151d080e0d685f30b3213f42f540fb86ce29541fa8203037606cc07d425d84da1342002c25d000a098a1dbcfbb004649540eb40579bba02ca025c031005e11f4244831904da012c02b81ee875709fc1cec66b19fe09ea1c4c07503350dfe18a81cf251d0d863748b66865f1b9c66a43198dba07d436b43119e120e7217dc8d911290bde7728d71099a3b8a168c2d121550bbe26087eb219e033412942c98dd22c0a15ac6ff0f1d094637f8250853f145c3b9429d8e9a1bfc8bb404584ea011213dc4f50db904e6332861106c1011602283cd1eb211d418887c0808b0a7c1e68045080a04e413d8ecd12621d24901906b076e11dc39585c68273376416483cd080a011409c8f5b0e5607360e683fa84e700bc5ce4185830a17220e6c2731ee1071e7308eb31d62106401d82ee82a33abc6fa8e7511861fea09fc5ff0a3a1ecc92b4121826205041c188f90e6501e63db909a808b01141e68121080a12c41c7838905660dac03c846b08c2394c7058195132501e61128046808b0f34090840502720504022807906ae1172090c1210f360f3c3b3876b08a60ad40e684050e560e240e3837f08c504862bb827509663d8c1d58151080a11d484c8171079a0cbc139813f024205f62b683e082a315dc1d583cd065e101413986a50ada12cc3398f63094211d41c7817108ee047c35a829d02fa2ad45548151155505f621d81a1058e35e4709803b02fa395c0e381c308ae37048ff8418853b101413984b3094211dc1d584751ec605c41c789f1065e15b421d83791de6071c0e184571d460b0c14e8f1106320be417b8b211eee2bca17bc1a108320bdc45982fb1a9110666b48eb5099a3ac217bcd7905ee3aa21f0cab519622f8c1ce8fc2875704e44e2439d998a326c2ac8cba8717072c72c436395662a9c2ac8aae86c312bc36e43558e56225217dc4cd1b790b1e1638ad10aae2aea171cf471fde426a164ca5508350b1e2aa855b157d0a3646c903a850b13e4067425189f21b5a0fac33705d5077e36c86db01160ac20e6c405079e1e6c23541a19abe39ac2668e6682e7358c74184cd1d0d05464369128827f12842b68477039904f632a86ef0b6504565668ad715822b3c35484ad0aae203a085c55519dd04267688e7f0d023b82083c4ad0df904163a7828481a723e444f8da480c71d3c0e2402783de0b141958250801f009c0318c152376018c013810517d2003c0698063004e04145f4800f020e2ff47c78bf317a60394094875f20fa367c4588723023e20f44bb8f7a820f009c03180e50e721d640828be909320452082c02700c64a12021cf8f0085040e7fa8bcc80c7009c0728063020646f424c8365023e1d7c45386e110ba16a45fa4103820e0394013806302061b845ea875f116220f4453881717ea))) (q (q (ReplayFast.packedGroup 6 0x3092130c26119a50a1609888b90509009e09886e91172009a144c7310e56197c44a856509fe0334460428599b61bac5ae426d8dce09b213ac5790ebe229c42e827484ff341c67b84ad194909e67b28b4a84eb1684098426d82621ba4304426182621bac19d40db8cbe27c47b1820d0e02036c175828c84bb30b46208c39188a3c2c61042558ebe229c42e85a9050508ee352909901c908360aa909b05d603341ef412182422c143738b0e84172a343708584840f025c01c41f19f763be20f0c2df0a59077e47c883483bb10dc1dd41cf82fa0c3c0758314839b052c17841c7920605f20e1c4370ba1068605b8ee6830f19942af418596a62dac7858b2a830317cc0bd912682fb1c0437f80ce82f7116c0a2c77b03bd04c60988ccb0dd62d1a098c6e90dce2cba090c6eb0dd230b2083cd7d070a371206bc56d1dad02563cb8427252901861f2908d059e13ac81d405b96021bac5f5405789ee17c43cf85e90e5a1dec6a9404b97ca1b9c5fa40459a061b9c66340378916159401ac095056900960128b3d0dce2dca013cb5d0dce2cca00ec0af095d001613a87b1065a001200bc55b020d00462c99150800b004413a8f4b000a0ffc5e0801701ae082c0ae4017802209d47a5800507fe29540bd83672132197c24682ad1f2e005a008c01d000a17fc20680450e9a00dc008870304da09742b08931014207bc1628027006a00b41a7859300720edc0658fd90e0e23fc3c884d9054900460088fbd006f00142068bc100960eac1df8011096600747be80450bfe015c3b9874d0b6209d424990990cbe05ec090849d08360af415682c10262252c74e8239059e0b9403081c30132146428e80392136016c3be8037028a323a01bc45d06862c0c5888b670826394200ec005006e05f4136825d126207bc00e8545057a0bf20bec011006e3ef20bdc27505da0e3201bc40d000a2f040258483077e00da025c0450bfe103402b826d08e6158405081ef00960b1201bc045000a10345e0801109060f4401b41738e9e22da071c0cf007210dc504403782f6117437480e2800b00140b9817d081a00140c0826d21ae1f0c1b480370f260aec1bf403782fa00da0c0c0051fc200448be817d82fa1d3400281810e06435c2398931000a05f420681cc830300141aa417d8cce10340028011008a0cb413a88d3047e0b4c0bd838f0ada1d8c0be8f091dad05ce13a8f4a82e333e468484ad194d051669a8c191896343c45c909d1e2505062a18788822b1b7436b8701095d00d63ca803481af426418e815c800b00441e98ced01ae09b4002909881c72c0c23a8b6681af0f4c008800504ea42648be40b19e4a3f043c54005800a0f4c01bc01119d900d62de90590c36032c8134005857a0adc1df8035081640c450e840505be0b6c04b809d000a0e0c0e181cf037605140988017251e0ac43518187006e02c2002c3bf006a0adc205838d0e5e0af4202809d206225641289101012e15cc1e9836b09661cc450e82db019e01bc39580d705ea0b0415683d1002201141bc8213030213140b8817d034205cc002823b0fe23f3c08a82f7100235340718adc822b201c1448f091c2503ee39387750dad038e08a8ac6806b0adc01a836717f23b1c05882b7006a184c1b382bd0582103452a82ad17f204c41588f97002e29545fc861302620ac411f84792202094484d856d01f500d615b80e3006a0e0c0a28141016100d6071840d056e0e34398872f06d600d40c0c3bf07a208fc20d85c6806b0efc15b840d071a0dac1e88171006905ee6258add191e306469283cb1a79052e1758f6d01920334380814a806b0f4c01a414b900a1e4209fc3830885038e20682b70e560e3402882b7081a1cac1c682ad028a04c411f8255251a27c423c84b081b7007c00e87010dfe0bac22940b1847e117a04acf6d066a10e401887d4804b1bac3748cee8023004413687b10049012e1a782df012a050400b824109ea012a04ac5ff0fba0f12037c6290fed017637f86d6806f1dd43bb87790dae081c142402580220114381800f126209b484c8025091a127445d820b21ad0096169804500221c0c007840b04da00dc012838706d201441b588d921361bfc376828d059e1cac398893105a23d2c08f90990d4a197c109841b0f4a0cfc4c291010b8e0f8c3ac88a7115a21743d7921d00ba16a438b85330dce156c6634025808a0044381800f0cbe09b484c82131262102c15e8383004a287422182df012a431c0e7909b0eea1dca01bc01104da0114381800f21321a9432f8213083624c420587c303c207c452282bd055a0b044f88f630e621cac0128a1d12820b6c84d86ff2202025c2e380cf0ebe0f8c0b881dd114e22c442e883d243a07c42b6800f059e184c84c86a5006e017201dc2c706c500de0f886e7031600dc6a682090602402c01d87151bb501761668653087500ee373818b006e402c1068715063e3a1c7778e6b1dee384c02e8d78806f2adc2a78ab88023372c13a80e304ea011400789032132197c01b848d093a22ec00883ff1e96184c1568f970066043490d83f50f061de414f86d6802301140078903006e123424e88bb04ea126484c86a50cbe08fc20d8379081a09fc8999101071a0af415682c1023e005c098875f04aa08e445782e50fc600442d88f7d22a215e428d80610132401c0e181bb1c9a) (ReplayFast.packedGroup 6 0x7a447c890a806f2ce4008c0270e9e240c32f8011006e127c247889f0e66080c38740378022103c004865f0836426401380630ada0144481874f0722001411d89f11ec6036c190875f114e22bc40b88291106052c904803702e60b3c16d89cd1fea457c8229095008210440ce810102c6024401d876d0046256c90a88e31326431c250846d011e053c1d282c0829f3a1c7418e851bde1334744403b9ec615b43c5878d0dfe18040d08dfb1e7e074c6a6803b0c6a395c6bc814f1c25058e20781630eda204c90a85c882c7103c3c6829d126e00e44c289ac8297103c48185f3224e0604176809d11c607cc721823681b73d8c4f88011004e197c20d800901b6482416d82cf004e0f1c7b1840f00c6197c4819099000a08ec3af8037114e20a40b9915f208a425408f8411033a052c0b1876d11c6008c52584a1042e09443d341638e9e1e2c3c686ff0c5e236c0b1819482e7229c42e817a8297059c1e3874f076a48a41d682a9040e216206dc3c702ee103c17a89030302027402492268023002432f802700c60144481874f000a08ec00885fd044a127c247889f12161ccc2219209029616441678d7305ca036c3af88a710521d3c1688121208a4254208819d0776204c6fd896681b716443a7890b078e40740b981e321163e4c3b783450dfe05f446d83888023009c031823b01b600443af88a710ba0982031c0270cbe1d3c11d836d13f6018c13a8732801317e43ca8f2b0011097601580850979073e0e7875e83970a0c0e58f650b29073e453885d039d07b6453885d007904de09b89f2807b072c17c4009967217e401390991206197c01e874f2202187c201840f047e07b412e8225093e123c1568009113e0eec39981e30fb507b63ca828701b5018e481848f093e227c32f81ed029100f648190990bf20144013822722021e5430f8403081e0f3c01e80db13e23d8c03186f70c324a0438086ff02fa116c0798925078e27fc25182c284c304c4136826084bb1d3c32f849f091e227c24485910e6508f63a783c7203a1df40034225920629740c5420385261bca0f6c2931f2d004652e865f1206188c2c9801106de21e420d89a683c71e1c42086d683c3089423541cb850617bc8c981ca839f0a0c7b285950dce1b8466841cb8dc21b9c55e41698b16123c0b4818b893e123c069415b8bfa006c0a1802280a3009c2388050815f0f0c393872f084a0ecc46540519672009c01ac90312f5009e0138051006a009c481865f091e127c02d840f0316078445e4035804e00d4028c803250d00d611d8027006a02bc3af88a710ba1b9c02840af97ea07b4602405197ca22e45f34043892e122c12d4035806a197c4819099000a17cc0218071015e103c79582131ec627c41bb81810022014404e804911c60bb418b81a721ce03d411b82bd032d02be013805b85ae016a021c5f32132100c4fd81ad040643a4360928c804f009c0ad800f0a46072c021815b001e009c01a84b7015e498417986c113e1072e013815b001e3d4c1a98efb03961c42021c02702b6010c007415b82b6009c481865f081e073c0f08148839f009c0ad818b8b1a103c481806f0316073c0aa418b9206061616f814882f70bdc178415b804e27ec0ad865f081e14b4167873b047605ec3ad88a7116220a442e883d030a1cec3ad86e7114e217417b8d6b0315061616689b105e105ee002802713f6056c32f840f0a5a07844818353047e3bec7b1809d218e0ddc019909b08f63d4c3cb8e190715056e013815b081e17cc4fd865f12064264002823f1cf227c47b1852503020ddc04e88e300220c5418b90e721c60af40f1415b804e010e2f98f52804f2ce401a80050476240c021817b2412009c24a849f091e0a243d8815b05d222f2013c17b04761cec3ad88a710ba009c142417b8086197c4818035000a08ec0bd849f092a123c3d8841b05a60bec0adc73b0eb622c441e88ad10a2229c414881705a2461c0c2823d04ba1b9c17e80df189a31740ad8c6285fb2c7459b815b1661097612e8c6101be2cd212ec25d01be31546399223190509765928b4d24462d8211ec6e70479061639d875b114e205c8c388b1107a22b4428882904ba0bf40c28b3b01be319a0c2c6eb03090bf65b280df19090bee311874d1f1e14ba169c403113a11f20bdc23b0e761d6c453885d0cbe240c002823f13e23d8c0bd8377002209b43ad88a710ba0984098417b8be6100c04981ad11c605ea021c90308121e5c893877322b208fc06d828f084608a410c81b902fa3c5c6ea4037914e217416986e7054500d607e80351942003a01ac5f9000a1d5c84c890319420bec3ca91012412100c6b9803701b6010c24783db006a426c37f87010436194442687d1124a0b0a01bd10108061e5465089030bf2138401b84a90c950bee84c85f90f2a186414384e10c910be614188b90d410bde453885d0dce309c45c8c2285e330ec45c8c3485db17cc2078a4b1ca637cc0d581a7013a05f43e7818085470a8c5d442d185a22e7c57642d78dd21b9c57a42d3972622e45cb42d18dce1ba456f42c78dce2e62144c58b0cbe240c3a691cd11220a22130cf6504c10b0676b927f0075087610e822f038d0a3e21183fd0f2e197c88f828f08cd0aee27b8d531d360b7c0198831210e29c408c8690856f1f4c2b342a586460b5a14fcc231eca)) (q (ReplayFast.packedGroup 6 0x63c0ec85ff1a0a416c13883c7058a07bc871832b057a1274930926304b504ae037817701420bd4913410f84e212f2037c0fd20b602842ff840f1a0a486407b8f27091a141c120849d05ae498c1308831035646d403781d90efe3e8411b810f0256263216bc493014217fc33981ef069e0af41548e790e0e29040034241a0b6486428980f791fe03dc47f84930ae907a60f48c471a861ba45b686e113f635020f4c2ed05e2322c0f48c13082600141208bc483d307a416b42d58eda103c04b89d11be507a60f4841105da00145e282f1191609066a182f70dce0b3c6749045105620a440c883704e225bc7fb41e983d20b543ca876f0eda1d3c3c882ed0f9e350c53986e719d2197c24e909b048213c40f6889f0066129c3998f3f1e3d07a63a78d4305da29cc37f840f0dce0bdc67486450da20b7c24e85ff178223fc246849303d200cc7d98f1f0e650bde1768d430dce483467442f19a8612443738ce885db11846a142d79a821b846a142d38dd22a0a0b7c033113e47ea05ec4250e0a02f448181b4817b0f0c4bd80890052022c05e816f24d21b72166c74d201d0b0684d85cf1f450a7635a89a880a301448668005171e1a94662800301ca426412b915317c101468668cc5000a2e3c14e8c2106be3e0414e8c21219a00140288c59171e331401b839b058212646528d9f0ebe047c34a88b085832cac8668cc5006e0b045f08005171e0a74610805118b21ec465f87370eb6229c4588829107a1264652841d15660f1c166841105a642540ce82d704120c1422242d7a19a00140288b8f198a0a74610835f0e6e3ec408f82c117c21d3c2ff8c5903aa07443b780990f16415491042d385fe2caa166d2590f590b0614e8c21219a00140288c59171e331439d89e1082644943ad89cb023e229c4588209105220f486d80df16550a7602890cd198a27d414e803705722f840078057093232d45be8ca48573100c5e0842f16b6127415c82e905ba057214ec403220243340028b8f198a095c4f08be113be32d42018b5b0492400c0d4819d06da27d465c91e1013609dc3aa4051a19a00145c78cc50f2e1024793805104ae0b0414e42c98f2e08b48ee42c193ea25ea15cc48d04b50ab67c58ff6853b27845f041e5824a079440b885d0559026e1608caf053a026c6288797080e1dcc65786e71926147c75142ad86fa1c8c8cb409b857232bc1568cab059232c435387370eb61ba459088b1107a279413880370932095404d8c9d195230744b785a6859332bc374853716410b060028b868573132c65642ad995e39e414ec6e916410a5e35c844a8497092c7d342938e66093408c84588507306414182c8851342843978eb6850f1b9c5f6428587aa4362141c99707c209562468254816f02e405b843884f70fb4878425d83b609740ec4275906613fa0d0c1a10c8d09be3b7876d1ca607640f987bc81af042c06b400989320022136c55b20910986931803304fa226212ec1f31f41095632f849d0575094e301904884a31e4c796423d95de1ba45e541cf8cbe073a103c6b524e5080e24c803683e31ad432e848d24e107b632f8d52809f14fc02741a3834646ca0f4c48d093a227a0f1c6fb0be907864f5862f1b15077e2fe88e283bb15ec39e8724839f13dc44a410b862234f40858cc483970db421789fc815f1e74382842513d6187c4f380af019d06d621289eb0c3e23cc032419589e2094a0adc09d02b5064615f82b903dd05ce050840f0bfe436c0b981d6830f0b7c162418189ea00ca02bc5ff08061dcc0d6805682f744dc7dd4141929a05020a7c353029d05ce086925c82d3090436c82e90065058e2ff84f7034e17a20a7c40907aa078204fc14f04b5026e20082e11802027c04d80f1010a22743d483f9073e05f427886da829f0ba43d4414d8f2a187c3a7817d0f120b5430e85d082971d3c37d853b05321aec0c3411d8cca16aa083c6e915c902be212874f1b16041c3f283c30e020a5c05783b0820f0f0c14c89db242e37ea080c66b04a103d62a1848681e319ac13d40db89ca2942048c74d01e1010e021845a811f13a449e407785fe09ba031ceb70fb213fa024ca3f1065010e043808b0bd100de0048e79006d00f62088827208900ee2079126806f00242c38b38804f100c5ad40118a9a224a004c009092a001401d8009092e009c3a7823b0022103c3af823f007a1b0433a872d0916097444f9263006e07b201ec009092e122c013803b0022103c11f825d113e1b0447583c700ee19d4931812d02be064439684bd036a3cda01dc011004e2f644fd836d001208ec475802d0352010c36086750e5a095408f811d07523b7201bc1e90be649ec0ef4011967208fc004c02700a200440048037007a103c0a689a3093e123c024874f0076127c0a6848f113e17f42b6874f02d222f48f9802d0cc60a4c11e844312b607740f84049881e2d6c16e88bc807b00dc2078011001201440138005047627c402484bd013a018c250847b08ee1d7c453885d007a237c0e74063806e08ec01380510012004402489f1081e12f404e84a108ee025c863825d0ebe229c42e856d000a449c41883a1242601bc313877b019e0a5c00383c70395012620782f50e9e0db42178b5b23da3f9422f82d9251a027402488cb062e394c07a823702ee407415481068077123c24f8a2b113e) (ReplayFast.packedGroup 6 0x3caa077d299016600140b680ef085a17e43cc90f7030e06dc32681df037a07fc07c814309ce373207cc403022606c407c817483bf100c216900703bd064e03f80831c79050e0c98d4d0285077e466807f00fa02046c485e11ae619146c38d950d0e19fc6c784df1b2506de03d85f90c86258a0c3d0f7080623342fc879900fe01f4040882f0c921fb41158395036e36242f087b71ae636546c386871b1e004c07c85ce82db1e6407780a7045617e42b487ed069a01fc03e808121ee0e540db8f431b1215043db87e71b0103be0778062826715c449a40efa1ee3cec201816d1e9a100c3cc813301de0a5c201899d135601fc03e88cd079a12b46de81bf1c7503be077811f0d7e0c1a0b6c16d00c7018c47e416d8286049407789050dd226e20adc6e11369050e46a86e911ed04ce4e388e9142e26944e6882b10463f346d18978821f049450040efa1462732059d149012329fc04880070dce2842048c92f0dd229fa031c6e912c100c639685910b1a163c018806302b600ca015d1e11e1e0674275828880331254069840f0d1e00ac13980590bfa3e3c06a81ef01de05b4006825d01420c2c32f89b701220bf2006c0ef081e3e3c34785fd0056035405980d304e601643a680050b16050c09981bb0032003416f880881df103c7c7868f0bfa00ac06a80b301a609cc02c874d000a162c0ef86df01de04cc00c800d030e043a077cf8f0bfa1a3c07741ef881e3e3c34785fd0056035405980d304e601640f7830f03be1b7c0188033026603be386921501dd0c3e2078f8f0d1e17f401580d50166034c1398059000a197c8e6811906ee099416f830e83df103c7c7868f0bfa00ac06a80b301a609cc02c874d0b1607bc24d824d11790c0632f915080b3001402c427393f600ae86680d3081e0be40078797209a0432014c02b00520062018c031021f19b4087418b81120bf2087c2df05f9034e24a849f081e09c480f810f1b4a19842c58fa504e6034a087c371021e02140c5410f86de0db4112840f021d0606045818085fb1b6435786dc8033006401942fb8d060ad20fbc1f71206281c4818d050ee2284c138901e841715448c9820a83ef0bec13584930cbe19c40fb42fba45e23aa17ccced000e3ef2158c2b10e9a231c0c48701007108563a8843083f307e410a42f78b163e72026cff500990bc63708d32856302ec06086ff031103c60d480f113760ac43d4877d0db10bb638e82d780061d6a169c73b00df2064454918700de1d6a163c5f91e55031602b80c483e3124c0f8415b881e056a15ac0fb179509ee0fe827a85530ad4282426f8e4e130a10dca5f215107de01b8cec83e71ba43738b2d000e326a0e2c007006d06ce17084b6828305045df415786b61cca0a0c2c7000e050457340958df61d2c137809482831ba45df4129806a04a2082cce30dce34f2077c74d1bd1016651f86a2809b310437386e91852001c585401f8cd2016447d86190f2a17b400f822b03661e142f487290552050410d401f820a0b4c30c87950bda007c2f485e503e61ca43c68d2b07d2285200fc2270c3201348c482d30f2a1e3c0e287290f0a438c0aa800f03d23f7c009800507b607dc16b80ef111a0ce40db81091e42140400f815685af0b4c30c8795009a1e3c0e287290f0a462400283db21c605540078fdf21ce49fc22b41f7819a06b40fb404d8c321e542f6854305ae0ee447d8619111a2434026878485af150c15487290f0a186438087950bda0b5c280864911f611a401788ea85af06dc5e042d3845a0162106c6a70d5601420fac1f504190b3616982cd15290a5e3a2829685a72a443738a94859b001c16942c5998612b469142838b1a42d2121c0530ce905460a88d6884230a0c60341598422090c31e406190e620ac03040958f2e1bec04a80b50e96056215fc00702190a8e249803681f70b1407d82a28537197c75b826904fa28b427e803281f703ec166803681f70b1414d8ba91efa0afa062c00701f63284007836d08560312166c27105a10b1624c82d10932043214dc129000e0a6a15fc6cd17610a8e15f80030ebe229c42e82a2857f2ee45d48b7d16e9056632e89b70bea24446b988c1095e14d42e28158808b011415f800716850afe3748d02825717cc09542bd89b647ca10dc2a904350aee69584350f190aa630c81c5067a15ba137c7970fd106260c482cc821339ec1cc810884c305f43444241a0ae083211bc5d31e6908562a480ce83231fbc10a418f8ba60f7a0b9c793137504ae0d684ee821b09c401b40fd8356166c3cf40fb80ae057207bd2630d7a27c2037c2570475008e3708d22800f001c86d840f0de204340438023091a0992011c1ef081e001c378808721b6043444c849901420bd415f82bd000a05cc0bb9226800f17fc207806f0cbe1dcc01180fb2436001c3ba86d8800f01bc01180fb01fa416c096921901ee1b4c138806f01fa416c01180fb025a486407b81ef213239e415e82a920ba144c00340fb891a12744818265030e00ca011c48d081e17fc05081d903e60d94037890301fa197c24e877313f6416c09582bb004643c40d8802d02361ccc3a7874b0ef21dd407d852513ba13c446d826f1f420f6c3ef412b8a6e01be246806f044e02842ff840f1a0a063c095818d03b209c40c8926304c206a425e418f80de089c2ff80a1081e)))) (q (q (q (ReplayFast.packedGroup 6 0x2464414800b139a015c482403f90e220a4000807f010600dc00280c50dd2289c374800b000200dc438885d00fe020c8468a531efa3d9451e403b916220f40008509007600fc01b808300fe21c48468829102e002412b86eb1232001447e9187139a0e0448089ed120900fe284806f04ae00fa037c037000100fe2848829102e002c0378005007e461c4e689fb12d100fe43888290016002403d8081126a00fc789829b127101be037800510e220a4005807b00fe020401f865f04fa09a44fd883112720f943a7815680df20a44e686e7001627ec4dc403b9052002c3758913000a25244e689fb1349002e00586e90dc2248c37380071409002e53b86e512521b8c0038a0a8013002c01d80090002294c3af800512c2000403f8083000608ec4c8825704e224a48c386eb102a282c43784990149002e00080090eba000400587570e761cdc466806f012a00144ab82fa812b001449a406f80021cdc46687390e76002c037809512fa25a421187cb0df61b844c5409580de000439b88cd0016270c005815b00021cdc4ab88cc80df01fc0408f0104ae000439b80c28077000401d806f13221cec004875c80df0004004806f1f8a2332037c00b00de02541fe8797241d02563d8826700f609dc418865d0d6a02540598d4722f502563d8826700f609dc2458093913a0cc2037c001000a1d5c03782b5057e1ba447e406f8076000415f80930e7602544dc89cd00de20aa04ac009001600043ad80e50d4e025446640a98dd2240201dc00101ce0026005803b00110166438882900fe020c01f80a9139a0162054c871105226944e6803e8013001405488a710ba205c077800112c2264407a89290dca461c53b82570f6200dc0048a271172015c52940f58002461c12b81c481df01ec01a836d1be246042108a770dca24a416e80ef04fa32840d6825b034a19846e481e081df071400040c38f622332054c9b9000a229c41489cd01f6000202cd08d135d00fe03f8083015100ee45388711052002c03f808300b2030c37080050f2e3d4c07781b3007e035401d89cd015103be43880ef149a17c40ba40ef80fe020c84685db0b06288c00c8a3681d7267c24c89a481871b8406186e91245030e03f8001114e21c441480830dd224040618005006e080c062c8fd122627348468905018a2462061c8a710e2205c03f808304ae030c48c908d12261b9c48787970bf6429c8c388fc8187030c373890e8187197c0f68e9b066e12bc059c797018502a64a4908d12a5016600580050dc204a44538829139a016201fc007007d016602c80351369016603d84b48017276405980eb114e20a400589d9000a02a40e5805881d7000400580e780061d7a005c14313b2002c059c6e91211002e000800f000201fc04089fb000e266c0058036815b001447e40ab8c063c3c2c1873d095a46b2054c93f139a266a052d08d144d02464fd899e807f1b9c4cf400b84ae3c02000c091016603bc005803f014a00147f087430f26000452189531d2a286c0f283d911dd00060058173000a0004055800b0f2600047f081731d2a02b408783d90151024e0498900816f24043758972815b244c37589f8815723f43758942815323540b986eb11c90296005800102ba015c052890f0dce24a2052c6e901431bac50540938dd2264201fc001012500be00981088017000405280ad015201ec03f8081000a1d0c3c9800b23c600bc01f91132312392407a80ab03f638d405080b70092243470f80e70d2e145488b85071c62174c2c686330c1e01140a08983146221ec122819081cf07ec03f8081083e0d647188e290c66273c48e834314c1028621b80a081571b4c05840a180f6033c1c8807f010207ec71587a701ce03ac1d483a70a8d024e48486e913b1016637089d2807f002c000802f007e01fc0408e32807f478c3c9874300fe01f46b980b10daa1b4c6c0820511461f9c42085df013218bc6c38d950b8a45146e98d8e805f002c3c98743000200bc05886d32312360466b88a2805f002c02c91e3005e178c01f81ff033e43c4180817a805f01f404091131c9207f421c83c91b41002e3c98001001600bc0c940598f2600be0df81c10ee5002e3c98743010601f40408da70bc202c400591131b02067c6e18894801701f404180811b4e178405090e28003020c03e80810002002c049802f00b2369c2f0911323123924845827b005a046c70c82f280b3478c017800b000201640fd874304a2444c13d827480b300bc049800b03d64622017c0930016000403f807d010200bc0ff82050bc236240f58d80805f002c3a18093000201fc03e808104a202ac2a085030b6a18bc017883300b23d546c48d8d03d60e8c6c040ab8e86020c03e80811b4e17847dd90f1033e00b439987930cbe182a049c17300160004055874323c6479413a82e101260fb40fd409380f60c4c17089a103f6150c04940ab8002020c03e8dbe81430f246db4093834a2612005c40f0f26449a000c40f0f26449c00080f901420e5c07b85370f261d0c03f8083010247943058e2e80031e4c07c8097013a028420782f5014a002c00080ab00f601fc041808102da024c8f28e2f061a0c2c7118e3704be1fd44088113069505d63738a0482db4284170837507ee10cc1304143800a24fa089c6e7022503e63c980f882271b8450240f98382) (ReplayFast.packedGroup 6 0x1d0c0038062817b001c3a1874b03d2124c05e807f0c0609b431d40bd8e86001c1b040af8f2e0a12023c49317c500be39387291aa61e045384017800a1d0c15a8bab0e9a2ecc0a0874b03d21c9c0178eab0d4a1b0400b8b90805f1d0c002823c8057343c010c6e71999004e009874b0f2e1bec3c5844d089208a43a587970df61f1c05a891108c900761438c188027004c2268797005e008410c817d08aa00ac009822d089a00bc010821902fa007201ac2b50dce2e82017c01301d20f5c0248ea3004900763cb80e4802700740248903006a1afc36081e9005e08cc10e822f0ada042c0aa909b03123b6478880131cf61a1c764402f803a1b0435f8049005e08d406b402f803a1afc02486c1006a1e5c0e980d7003e08840e3815521363c4433984790586113c154401d8f2e197c7559099003a00bc159804712da14a403e402f8ed2012401a919f0a4a240c0f482cb06ae0ac40178219038d00be017909a803b00d48cf85250f2e0874117909b003a0b2c1a8844f129a1e3a00ec22f120608740c481550466426432f8eab056606344b680db21860072050c0050555012615f804880af001402b40838eae082c17d4071a30a22e42a84049892203bc0388797000a00dc04180a11672197c08a84850092173c12687330aca16d412583e7039902860638705014210940778797017a02fc05740c7967201c401b8083003a03bc002865f022a159401a8048810700dc0778797084629648e0878b01060574063828f045207e2077cca101ea124401b80ef0e4e01c408a801d08f2159207ac79701de10243b9872b1baa06e414740ef89222ce2075c78d0a921e2a072c78b0f1e4764080826e817b02f446540a981520b4206dd0990cbe3fac175811514fa004c7c38d46818b1cf450f404d809a0502061c0070b8102be0da80ae815b31bc30b8c6f000e02b205bc2bf016d027e201809e816f02b463740b3855e066a056c6e91625028e002849d05a1028605180a106da1d4c35a8299040e120483c40a183e20282052c6e51891028605280a101ce229c42e8817006e095c7fa829f0142039c4538817006e095c7fa80a510ba1b9c19940a99fea0482052c0a30cba123c35a9270814739e40a58a46814300140f88e7905a1026e24e8036800300047e5409580021e8a00ac001002902463a9831b01b6122c33d869f092e227c40580030d66197479e8b8d022e486c93f81970015018e69286e916a9016e02d80631a6a09ac028408387fa108c164406380c6336c375803704e22d72031c49300a1016e03182bf00b502068c3810280b7016c65b80630426016c178406380c6016c03f40638dd202040318b23010603943538b5909261d2c37d82c081070a8c12b8083123627843ad8afb114e1d3c1b6842f102e49dc1c08091150e40740af82468123049424a8b4081071cec39c8737077a2bec5a58b59023a0572040c05b0b720204151807e810301f48c2407f8dd22d7a03ec2670cbe0454249824080f71ba457d406f9fea27845e64063800a2e243738493172d016e135805b0f261d0c0028b89193e018c35f8da30eca2f6c55681e519661b0c122809a80c71d0c4aa8c5280b709ac37384991929015e02484fe80a71e0436b403f99aa1b9c692403ba2a6016a015c78f213617743b9400b9ec2001c13140098dd20ad2000c0010056229c073802b114e000478d803b0012002c4fd80a880772644000802b114e00ec466873b0eb6002c106821309260284494403b800200ac453873b0eb61a940048821001601ec00286fb08de03ec140829509e610443d88277213611e412d4009801226e4000800912d200ac453873b0eb61a9400586a7119a39e44d440098056229c410800b0002002401d873b23421d6c14086a5007e001423789610d4e233201fc0810002002401d8f1305a620aa01dc02b114e00043af8005126a020403f8f0104ae08ec000402b800a002c02989fb1052002403f803f005604cc49c402b807e00ec12b802b105200044e689690e7608ec3ad403f8076095c02b8053005620a400082d70e7200fc4e689a5003226aa01fc00b129208944a7403b80a6002c4fd802b000200ec4148817001201fc01f4059a436076201dc03b05ad015e2cf80530016000403d89fb006e095402c40538056000402b800500c6014c375806f010608ec3af40638002095c11d802b0ebd015e000820304ae001402986e90dd6126450540538056205c00088fd230e0dec1768900807f00fc2b889cd012900fe49c918712d100ee414881700fe020438e83e506f624e2015c005005600fc031402b80a600fc01d887100160004002863702820064095894f0056254a029c00500a600fc01d882900160024000807b00fe020449c857107ca24d41ad874f0cbe080c24f873304d21c3a029c03f000a018a01fc053007e00ec2848829139a167c0754053807e20a44e68001133e1bac0868904807f015c01f8001007600dc40b800b00f6095c33880530702461c08f848f016e01f405180e90bfa100c7d790e9013e160417e407d8002000c339807d1b89015e24c803a807f27ec005403b807600fc4148007000a002c4a189cd012100fe01f806f00ae020e3748a0b04ce09dc041807f10e24234005865f00f6294c27b883122f60c62037c9130dd2289a02bc90f015a020c03f8871211a)) (q (ReplayFast.packedGroup 6 0x7c00791f700920ef43ad88a7102e01bc458883d114a207c41486c5224a049c3748b09008e2c52029c0350042012c0248005003e0ef400786c501f6301463f8b5d13c23c6c8fb8259114e22944588c3b1052207c41e80468097007c02d84c9001e1a94356820d1a5e47dc4d4403f8bf23bf2010c021006a17e48fb8049085100868fb8021007e012c07687aa809700fc01a800f0d4a26a400280fb01da007c008865f0476090c12b807d00a6028201fc049000a03ec01a80b7186a2fd45a3841305a620ac41c80d8804300fc024800523ee00d40078757009602dc3748af7160e2b8420982d3107210fc3898020809747dc01a800f0dce1ba402586a50d5a1a9c2df89a909262c9a025c7ab007f00d439c873b0e1100d63ca801f01ce229c42e8871006a1b2c8b28403200618040ce803f0dd2012c2ec8f910afa33da025c0350d96100c801879522ca180400f80e7114e2174438819d007e1ba467d8f651a2900fe01f8279168100fe8cd85d8806b001407388a710ba007c00b80711206053405c856b1095005e0738017114d00be8318f0d19ed008e3748b40803b196432b84a50029005e01b8257102e02a2008c017000a1d0c00880350022005c3a18005000e08f200bc7351f5a21743a68017003a004400f800511721b345d6401180461b1400e80170f2a007c3a7874b0e9a1cd40178049007e012c4dd849300a6095c11d8759114e22b445288b110522174428881f10ce20f445c805b00ca020460d8c7b18e210747d48f07153e1804008408180f63bac09380470dd22c22032cb5d1876301406f8c7e80a7014c10680c32516205c42e88b90101014e8a987a1108d012e003803e808f35ac06f82a5234100fe017874f006e095c138803a805f005c3ca82c7005e008c00b801f007e482411f89f123ee07d201fc743005e09c4012402f8926005c3a1874d003e345c00e874f005e002c09280070b4a219440e90df01fd00be00b85f70046240c3ca802f0f021bfc380803f008e193a01fc0170bee008c017870112060ada017c0170046007c84d8f35000e1d343a180630046426c27587270db20b3c00b8795000e1d0c3a581e9003a007c3a7802f24a60b9c19a80650f1e180401f8c071a6a2d7c6408d6f187900fe8318873109e00fa017c023213613c44818017005e011e10f8230805f008c84d84eb002e1e5400385f70e86007c3a581e9003a193c300802f007f3ea443b402f90d221c4831807f1a69008e3a78023001f01240074023802e007400f80050e861d3c3a5874d03d2345c0118d45056a306469286550e7e216c7b240238dd2011c3708743000e2dc200ec7430046343c00e86e91691008e00e8131000a007402480170e9e02dc3a1800f0f2a1d2c39a802313760086004875b116220f445388290d8a0084015cbf5168e037c61a402180421d6c452881f114e205c3748ae1160e3e246b591a100820a92011c493072608343568d068013008c0048ae0804727845fa80218dd22bda00ec2bf0e86343c0038020802f005c3a7801d00461cd43ae88a7102e00ac01b8257230e012a015c74f002e01240078023003a1cd43ae88a510ce229c40b80450e961d34017802b19ee341c5fa8cfb049e461c301871904ae0a8c13f402b8056298c374803f0c06001c5a0403f800e2cfa015c55b0dd2001c2498b1e8047005c0248743003a1cd43a78045001e1d340028ba3056a1b9c5c9802f174a180c412828a803b005c011801d00561b9c002874d0d9a2e52015c01d002e1cd43ae88a710ba168401b82572086229a011c01d0e9e005c3a6802b004615ec01b852b17fd00ae00280fa804700ac00b401d802e0074011857d00571cd40bc40238e9e0124007802f0e9a30148f890110df1007639a801700921d74453885d0e9e003c017874d11723d9437480071695005e3a1874b0e9a008c00e802f002e00ac37081e91a76348c2498cc3058a156c35486fc8057005c011801d005e1d0c7e440178e86343c011801d002e00bc3a1874b03d219546a24017802e00ac1ae87430e9a1cd41e08d248057008c00e85d30e861d3c108401d8e861d3c00e8743005600fc023857b002e0d743a1874b03d21d3c3a687350e4e1c940128eab04260af42b6810b13e23bbc29286851d0d011e3a18cec807f1d343a18d250e9a1d0c19740238e861d34011803f00461d0c3a68d170e9e011c5fb8c0d180e2fb430185a110ba21fc4788c18808f008c3a1802b008e008c3a1874b03d2014c02d8cdd0aaa12b437e86a91a69014e3a18017008e180c1ae80230e9a345c3a581e90e6a014c05580bd0caa0b142d140bd8c061adc231886a81571d0c39386c11d5645f2029c743002e011c301835d00461d3468b874b03d21d3c39a80530d82467c24585250e4a168c13786850cf23a32029c7430e9607a43a682e300a61a32023c743020a008e3a180ab0e9a345c00b874b03d21d3c39a84930046329c66180470caa0d7439240238e861d3400b874b03d21d3c39a80bd1a2e1aa40118d1b181a34ec256835d0279008e011855b0dc234341298d32817b351469e8c191a4a34d432a835d0d6d02ae3a1874b03d21d3405e849305c6349469a80511a7a014e25687270c0602ac27580531de102f63a1874d0e9602f40228cf919fa180c2498ca702e20b8c2ad8ef103423bba05ec0bd0e9a) (ReplayFast.packedGroup 6 0x39a004c0c5017a0022007c4d3001d03d626a800e81e7135c00740f18956003a077c55b001d03b6256800e81d3174c2ce40098bce0022073c5e9001103962f5800881c313dc00440df89f6002206dc1a70011036627e800881af189c00440d1835a0022066c599001103262cd8008818f17cc00440c58b26002201ac0cd0069030e06482ba817f1d2c0f140b1856a02c43738007010502f63118008817306ac004400380060fea031c00300c5002e001800a816f000c0f440b3800629ea058c003047902b6001810a804b000c01240ab8006201a054c0031289029600191da8147000c49640a180062a0204dc0031a49024e0018c8e8123000c666408f80062fb2043c0031679020e0018ba08103000c66a407f800631a203ec00319dd01ee0018ce280ef000c5a4407580062dca038c00316cd01be0018b1a80cf000c69e4065800630ba02dc003162101660018c4a80af000c581403780063062015c00316a9008e0018cec802f0be4001c02b0046005c1b68003006e099c13b8a6f0e9e1c3c3388732802f005c00140238006005c00184990045014e8da800880a31634004404d941e0022018c58d0b1e1cb40c580308097179400440498682079a00fc01f001100863b987790e65005e01082710932005a021c5f1001100ee004803b008613ec37f909a8087010c48188eb0ed2010c24a800303d200443b6865f0486240c016859b106a254408c85250afe179c81c877b0211010e024828300961db432f8243009a0514021404da1323fac126877502a9012e02482830eda00b47b1804b0bca051c2f3404b830601243b7865f05061db484c877b0eee1b5c90d829321d1012632f82432132240c0f68e9b049220c43bd8a708077002401d8e790cbe1dbc0258049091e090c3b690991206467c5c6804d027201447a3869880a31d4490d90a8809b240c049404b8cbe090c84c8903091a13dc09c919f035e20c404740498cbe351c8b7403b80121da432f82432132240c249848b0122467c75588eb0d3220c4002825709761374025869320e23794024889d049649fc005803b0599012e41889bd08de111c44e8d7280931ccc12688bb113a0ddc1258a3a808f1aa40074009a19a011c15f9185008e002448180030406099c0b54047808e34d4003807e808f33743738d348083000c6874027823e169a007d0cd001e0144020803704e21ba40134041801e00ae24c8002804f1b9c58e40218406000a007c1f300a1002613b809a8007009c24980270bfe000c007802b00120084008850f008101161b98906808317fc201865f13761274246809f0efa426c0b4851900b100ae015804104ee00da020c49d00570024001800f002201040158003001e021c00481a9035a00445c68fe507e24822015c009000600ac00740418352021c20180f105d20fc47f280328057021c201803701e2123417483ef04b5002600485f300420124001800f0022197c48182bf004e142427b895f01fa3df46a98e9b039e0c6408a83e31e2223ac37f8579047208ec3ac88a7115e217444185a1008a02dc01585e902c6439c87181c701a202644508fb30a9a2494079863d02a204d421e83031cc900ae32f8d5309ee18043148635038e153404c88a0804f000c15f8017806e095c002803b05a1002615f8003001e001400b801100121a9411d89a904ae12bc4218565092608342e19153075e1ab460840098ebe0024458883d114e21744148817000601240028021008a013445c8b570dd20192004c75f116220f4452881f114e20a402480050eae000c01380b7001200ac02386e915ee2b8439d91251ad64684020832300ed009e3af88b1107a229c42e8829102e000c02480050392016c36685a10b521c6c01380fb00ca01ba013c6e9104a2bec58480e11629005e001800f002202e4066870113ba197c0aa909b066a0b940e680570f1617fc24e876f0302486c2cb8733023239340ec40038006005c01382e90806400c0d48a6f06da00440258933006d012e53782b88007005c07388a710ba004401180070cbe240c1ce80030096008c00b8007073a240c07388a7102e095c029835b113e0dec05140538046039c45380170cbe001c001885d00220a42025c09b113e0a42001c39d000a0124481865f0042039c458883d114e20a440b8011008a02b400180fb168e30d47fa8ff705fe0c1412b811f208a33c42228675013610445628209113e40741e380b2800701240568021008a001407388af110622b442888a7102e000c02386e915c23fd47fb8257023e0a8c58f855b0c7a135c48f820900ce2a141e3819a808f1ba458340358dfe0652011c037000a095c07388a7102e0afc0544017857e00840ae875701ce229c01a8023115e220c4568851102e000c8db85511b3e047c0238ff504ae005c3d8804b078e0a8c153855b0c7a08240cd806709ad012e5b7835f01ce229400181990caa4014062857d16a638145ae401781ce229c40b8757009200840ae8035008e3fd40d185511b3e047c00280170bfe008c458883d1052004417f8305208a425422283c70822067410481d503361dbc03a80b10f1641547474047808e1ba40524047961e1b845864035800a0bea011c005057e020a010c7950bf23cac01a80210096014c0388023008e007c00281068047007c010802300a501c600f807a808f))) (q (q (ReplayFast.packedGroup 6 0xdf440a8fed00da011400686e707ba008400f805300460094059802700120104028849f0276002c10780288013103c32f859f02a6004404d921b018a02f4004804b033a06ec06c909504ca4642018c0450042009401180b3023e00c4013c40f004d00c600686e70046009432f8021009e001405880b3041200f402081250062002a027c0df00b900f600686e707ba008400f8051093e00a2018c223042e236c0e389dc804f292c6f981db0172036c0e3809d21361f3c06c8032802704941078308801b01f4010801f00a6008c32f802501ce39e4077856d016e106c0098091001a02040768eee8027008c32f80251d561a9473c80b70042007c073856d00fa014c077800501620d7c2cf8f63006205dc0138209002618f40368881110e017c8c7883f107a105c20a812701e6003c22280dd01e20002018c59f001649740928dda804f008c012865f01ce167c4f88f6300420014058835f015e01148c7840f026e047c0ea84a1218a0a346f980db08f601e4025402180421b9c01280230206103c032910100a601a403680270122003401880810c06013c0ce803d0412083c097800a807b008c32f849f00da1b9c059803d0826023c2478072807b110441d8883092a03bc31c4027800a01a403680250162040c032835f0046197c2cf912b0022002c01382090446085c0e3909b0db22774167894d007a1e42013c00500d2011401280b1020601941af802300f62064030819d004e292a03dc069004a103c00280b1020601941af857d004601147fb811f00f60752034c025000a02c4081806506be0084373879701aa0244895814f0015008603f881b10c601a40208005016200942078f670016008c081806506be2064030819d0106047c13880208107295c020407f804a103c00280b1003601941af8069008215f4011912b06f60df40058257023e008403dc19d00c2217c2d0402180460094010876d029e0112010c65f1e56075416a82170042071c36c40698046009400280b1093e01a40ce89fb00ca0d7c20785fd01aa00c4880807b06fa047c0ea8209005101ee006865f0166205443780f909d6061436e4069801a026c027c0250bfa103c817849500a602b48f3402980da014c011865f0166125424780ad00e602ac02f401980ea03bc038400d805200347528018801b1264014800d0049006600c8024805300a47b984950e8e013c2c5806905ee40d424780cb1fa649e2034c6bf043500a67b98499092a1d1c8a4804f110a22fc358865d042a1dbc3cc821b093e19d409f8029111d013e2c4849901a6009201cc0b70e7a03b42d140218036016400282b50142005c16d82df007200641588021008100e6207910100ce026c01c80c70bfa17fc301804100fa3dfc7ca40398142006c02c8005056a103c8808067059e005c16d809b007201ec020857b0cde054c005811f1496082410b88db02fa426c27580df0c0621f201cc19d212a20b443a9001018e036c06780d701be0174396804a8043011401c80210012031406d804b01be033a010c04506be006c895800b0042067489f8060804300e432f8005081e238c02780cf11b6059452580e32456252c09683770041013e027810100d200ca03dc01705be02840a440738e9e227c3994045818e17fc011806d008a055481d86ff031d01b603f86e7012501162ff802500460b6c167801b00ca02cc00280b10bfa004402285f9018e1db4039841101d601ec020806703ca002c46d806d04ae0c34780819d004e074203dc5ff00461db42fe80110bf2011400280b1004a0b3c00d806500e6104416d80b30dce024403d81e5001609c4036c5fd00221db407588db0f1a031c3b890990b4e047c036831703a207fc4c2406d8bfa00443b680eb11b601b4042406581fe0192039c5fd0022031c2ff8771055a4114415882d1052206443a88371fea10fc2208257067e082418b809700e60244373804080e7426408f876d024a418c00584eb2136071c036c2011391014e03d86e700cd011630080c7003617f42ff87710eda0014008878d082201140418065012201f43748087227e01fc4158839208a10fc167833f22a90116300801b0eda17f400880c30f1200143c685f90bfe031c05986e70162009401180410126016403386ff03ca0d7c00588db042602b42d388b9023e218442f804510aa018404685d50a21011600d877103a21c7c08d81190e66197c00b403b8dd201da00dc103080644040ae801b01a2031c022877300a601b404588e3007501b606380d108060304072877f00e5014e06680d901c9006e08184032202057405980251376014c3be877f02aa426c17490e10035014e201910102ba01b41f982e900a501b61b98053891a127412d401b820a004400d8103080644040ae82e905b2022400286450daa1e443c4843307d61db4399883300a613c4067809903ae076446d811080a701b44718f492436288201dc09f00661dfc029401b8206100c880815d136e0ba437d916f0cca04140088fa3009e11fc00d86b500da11bc3e680c7054200ec3b9401b88fe0574332897509263d1c47a801b02fd041608184990049021604286ce820727ec00b40e78d823aaa060c0d1018e039a05dc86f01f213ac8b7404f819602ec060804e81ff1b9c02c40fd80b61ba402c40fb800a02c207cc0671e1e026a07bc04301c2) (ReplayFast.packedGroup 4 0x52005c0fb0016006c07e400b803a1ba403b806f0026002c1ee80250c62005c05485ff006a003c05b8493017e26dc8b780191e8e0b3c27580e10b4e1ed42be811f00ae29940b38601016a26043b791c50385003e01283dd002e00d400e86e900ee004c00586310cbe19dc0008257022a3fd42e684eb01c2205402b857d10de3c3c2eb802b0c0207dc52d400186be1ba403b8025003a18c400b909909261a9400c918f024e003c015802711723e54430886510ba181c3028851107a21fc079804902b20002007cf6500aa003a00ec0170dd2006c011802500e201dc051805b073a0014058835f00061e5400f8035007e089c03180a7097e169c05f8123024e02dc010801d03b9008600d800501621ba402d8ff51036218c7b24015808e0d7c37480a3068e1c2c38a85b30cb2195c00a80950ff21ee412f806b1fea03d4429881a8007008400580030012001c00d81250012005c03180fd1fee206c4318f67004d000e001802300ed009e05e804c8047001c004402180120084020800700750086005866f0012006c00380fc801f03b4023800e801b1e540088fdf0f1202945dd40098046009400489fb00c9002601080250012031c7a94009801a1b9c00280b106be00c41be881b10c600242d4804080130024104803c80130014058835f0062)) (q (ReplayFast.packedGroup 3 0x180400280110f2a0034058856f0c9e27a4001400f8036197c24680070016007c18c802d01d2004444a400b8002026c020865f1206002c02180e10dba0b3c249848d093a3d9442d80051fda45bc05880b70e7a03b42d1860101ee012c0ce80c9212a00cc174805880170004020849300ce026c3018f6510b602ec01c40018012001c0128491002e006c000829d016d00063748077002e00740058715000a02c400d80250926000c0bb800f004e15f4008839d00b601bc32f80a90cee00041778115171a13ac2cb8161202e2992007c6e9002e0014058801b00b60094249806f00c611442bd8153016e048c093873d01da) (ReplayFast.packedGroup 2 0x866800109320022000c009092203ec00080930002002c1af8005000e01d400b801b073a0044001800d06f6206c431802711720102006c0b3060a0bfc3da849d006e0f1c52e816702dd002e00d8058800b005c00080410136002c00f85f712063d9442d886f001e13ac2788237005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29104 : (runProg 6 (evenMask 217) (s29104,get4 s29104 0) p29104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h84 h98 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29104 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),Z4535,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1535 126),Z5483,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2401,(R Z7255 u28 28),Z2401,Z2401⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3760,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z917,(R Z4724 u120 120),Z917,Z917⟩,⟨(R u65 Z1700 65),Z5630,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,(R (R Z7601 u44 44) u108 108),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z392 1),Z4195,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u54 Z1086 54),(R Z5219 u120 120),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1920,Z5770,Z1920,Z1920⟩,⟨(R u127 Z2866 127),(R (R Z7845 u44 44) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4342,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5348,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2093 57),(R (R Z6897 u44 44) u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3574,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z794,Z4571,Z794,Z794⟩,⟨Z1580,(R Z5529 u120 120),Z1580,Z1580⟩,⟨Z2438,Z7308,Z2438,Z2438⟩⟩,⟨⟨(R u78 Z293 78),Z3840,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z998 84),Z4833,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u98 Z1760 98),Z5665,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2664,(R (R (R Z7648 u28 28) u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨Z443,Z4238,Z443,Z443⟩,⟨(R u7 Z1139 7),Z5249,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1974 u118 118),(R Z5811 u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z621 u14 14),Z4380,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1366 u28 28),Z5371,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R Z6972 u28 28),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),Z4614,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5569 u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2488,(R Z7413 u28 28),Z2488,Z2488⟩⟩,⟨⟨(R u71 Z326 71),Z3919,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1016 84),Z4857,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1814,(R Z5702 u120 120),Z1814,Z1814⟩,⟨(R u114 (R u84 Z2708 84) 114),(R Z7735 u28 28),(R u114 (R u84 Z2708 84) 114),(R u114 (R u84 Z2708 84) 114)⟩⟩,⟨⟨(R u78 Z483 78),Z4266,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1191,Z5269,Z1191,Z1191⟩,⟨(R u71 Z2018 71),Z5864,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u78 Z687 78),Z4422,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1423,Z5408,Z1423,Z1423⟩,⟨(R Z2213 u44 44),(R (R Z7027 u44 44) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3712,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z888 u20 20) u50 50),(R Z4663 u120 120),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1653,Z5601,Z1653,Z1653⟩,⟨(R u121 (R u114 Z2541 114) 121),(R (R Z7518 u44 44) u108 108),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3998,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1058,Z5198,Z1058,Z1058⟩,⟨(R u98 Z1856 98),(R Z5735 u120 120),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z7768 u28 28),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z523,(R Z4303 u120 120),Z523,Z523⟩,⟨(R u57 Z1245 57),Z5293,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2053,(R Z6808 u28 28),Z2053,Z2053⟩,Z3115⟩,⟨⟨(R u7 Z710 7),Z4474,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5451 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2334,Z7176,Z2334,Z2334⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3521,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,(R Z4542 u120 120),Z758,Z758⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5490,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2406,(R (R Z7274 u44 44) u108 108),Z2406,Z2406⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3789,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z938 u20 20),Z4779,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u98 Z1739 98),(R Z5644 u120 120),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2633,(R (R Z7627 u44 44) u108 108),Z2633,Z2633⟩⟩,⟨⟨(R u1 Z405 1),Z4203,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u54 Z1095 54),Z5227,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1924,Z5781,Z1924,Z1924⟩,(R u54 Z2879 54)⟩,⟨⟨Z577,Z4354,Z577,Z577⟩,⟨(R Z1337 u122 122),Z5355,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u57 Z2102 57),Z6920,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u78 Z798 78),Z4582,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u127 Z1589 127),Z5535,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2443 127),Z7332,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 Z308 7),Z3860,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1003 84),Z4839,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1770,Z5672,Z1770,Z1770⟩,⟨Z2672,(R (R Z7678 u44 44) u108 108),Z2672,Z2672⟩⟩,⟨⟨(R Z461 u14 14),(R Z4243 u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u7 Z1148 7),Z5254,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),Z5819,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u78 Z631 78),Z4386,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1373,(R Z5379 u120 120),Z1373,Z1373⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R Z6978 u44 44) u108 108),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,Z3325⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3649,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u65 Z843 65),Z4632,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1635,(R Z5581 u120 120),Z1635,Z1635⟩,⟨(R Z2501 u108 108),(R Z7448 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u71 Z330 71),Z3943,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1020 84),Z4871,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1818,Z5713,Z1818,Z1818⟩,⟨(R u54 Z2726 54),(R Z7749 u28 28),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z490,Z4275,Z490,Z490⟩,⟨(R Z1203 u20 20),Z5275,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2023 71),(R (R Z6727 u44 44) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u78 Z692 78),Z4434,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u84 Z1429 84),Z5413,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2237 u108 108),(R Z7043 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3378⟩⟩,⟨⟨⟨Z156,Z3718,Z156,Z156⟩,⟨(R u114 Z897 114),(R Z4698 u120 120),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1657,Z5606,Z1657,Z1657⟩,⟨(R u121 Z2548 121),(R (R Z7553 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4011,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1067,Z5203,Z1067,Z1067⟩,⟨(R Z1869 u108 108),Z5745,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R (R Z7792 u44 44) u108 108),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z535,Z4315,Z535,Z535⟩,⟨(R u121 Z1270 121),Z5303,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2067,(R (R Z6835 u44 44) u108 108),Z2067,Z2067⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨(R u7 Z719 7),Z4486,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1476,Z5460,Z1476,Z1476⟩,⟨(R Z2345 u125 125),(R (R Z7198 u44 44) u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z778,Z4547,Z778,Z778⟩,⟨Z1553,(R Z5500 u120 120),Z1553,Z1553⟩,⟨(R Z2426 u63 63),(R (R Z7279 u44 44) u108 108),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R Z269 u14 14),Z3824,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z943,Z4788,Z943,Z943⟩,⟨(R u98 Z1749 98),Z5653,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2655,Z7634,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z422 65),Z4212,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1125 u118 118),Z5233,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1946 u34 34) u46 46),Z5791,(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,Z2888⟩,⟨⟨Z593,(R Z4359 u120 120),Z593,Z593⟩,⟨Z1341,Z5361,Z1341,Z1341⟩,⟨(R u121 Z2119 121),Z6926,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3611,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z802,Z4595,Z802,Z802⟩,⟨(R u127 Z1594 127),Z5546,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2454,Z7338,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z317 7),Z3864,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1007 84),Z4844,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1787,Z5678,Z1787,Z1787⟩,⟨(R u114 Z2694 114),(R (R Z7714 u44 44) u108 108),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u78 Z472 78),Z4248,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u71 Z1165 71),Z5259,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1993 7),(R Z5832 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2963 121)⟩,⟨⟨Z651,Z4402,Z651,Z651⟩,⟨Z1388,(R Z5387 u120 120),Z1388,Z1388⟩,⟨Z2189,Z6987,Z2189,Z2189⟩,Z3337⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3656,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u65 Z854 65),(R Z4638 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1642,Z5589,Z1642,Z1642⟩,⟨(R Z2506 u108 108),(R (R Z7457 u44 44) u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨Z334,Z3967,Z334,Z334⟩,⟨Z1032,(R Z4886 u120 120),Z1032,Z1032⟩,⟨Z1837,Z5721,Z1837,Z1837⟩,⟨Z2758,(R Z7753 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z503,Z4282,Z503,Z503⟩,⟨(R u84 Z1213 84),Z5281,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2036,(R (R Z6760 u44 44) u108 108),Z2036,Z2036⟩,(R u121 Z3058 121)⟩,⟨⟨(R u78 Z699 78),Z4450,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u84 Z1434 84),Z5434,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2241,(R (R Z7091 u44 44) u108 108),Z2241,Z2241⟩,Z3386⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3735,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u114 (R u84 Z903 84) 114),Z4703,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R u1 Z1674 1),Z5617,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u114 (R u98 Z2596 98) 114),Z7567,(R u114 (R u98 Z2596 98) 114),(R u114 (R u98 Z2596 98) 114)⟩⟩,⟨⟨(R u71 Z366 71),Z4022,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1074,Z5208,Z1074,Z1074⟩,⟨Z1900,Z5754,Z1900,Z1900⟩,⟨Z2831,(R (R Z7827 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z543,Z4326,Z543,Z543⟩,⟨(R u121 Z1277 121),Z5308,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2079 u120 120),(R (R Z6852 u44 44) u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u7 Z725 7),Z4498,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1490,Z5468,Z1490,Z1490⟩,⟨(R u126 Z2382 126),Z7227,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z787 78),Z4558,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1558,(R Z5506 u120 120),Z1558,Z1558⟩,⟨(R u127 Z2430 127),(R (R Z7289 u44 44) u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u78 Z288 78),Z3833,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z952 84),(R Z4810 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u114 (R u98 Z1755 98) 114),(R Z5660 u120 120),(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨Z2660,Z7641,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z430 65),Z4223,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1129,(R Z5244 u120 120),Z1129,Z1129⟩,⟨(R u98 Z1957 98),Z5798,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z597 u108 108),Z4370,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1362 u28 28),Z5366,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2126 121),(R (R Z6955 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,Z4608,Z811,Z811⟩,⟨Z1600,(R Z5556 u120 120),Z1600,Z1600⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R (R Z7358 u28 28) u44 44) u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z3881,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1012 84),Z4850,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1796,(R Z5690 u120 120),Z1796,Z1796⟩,⟨(R u84 Z2701 84),(R (R Z7727 u44 44) u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u78 Z478 78),Z4259,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u71 Z1172 71),Z5264,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),(R Z5847 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u78 Z682 78),(R Z4411 u120 120),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1392,(R Z5394 u120 120),Z1392,Z1392⟩,⟨Z2207,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2207,Z2207⟩,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3696,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z881,Z4654,Z881,Z881⟩,⟨Z1649,(R Z5595 u120 120),Z1649,Z1649⟩,⟨(R u57 Z2522 57),(R (R Z7483 u44 44) u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z338 7),Z3986,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1051,(R Z4898 u120 120),Z1051,Z1051⟩,⟨(R u98 Z1845 98),Z5728,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7762 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z515,Z4297,Z515,Z515⟩,⟨(R Z1232 u120 120),Z5287,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2044,(R Z6783 u28 28),Z2044,Z2044⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u78 Z703 78),(R Z4459 u120 120),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u84 Z1440 84),Z5445,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7154 u44 44) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3422⟩⟩,⟨⟨⟨Z189,Z3756,Z189,Z189⟩,⟨Z907,(R Z4712 u120 120),Z907,Z907⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5622 u120 120),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2616,(R Z7592 u28 28),Z2616,Z2616⟩⟩,⟨⟨(R u71 Z370 71),Z4042,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1079,Z5213,Z1079,Z1079⟩,⟨Z1909,Z5759,Z1909,Z1909⟩,⟨(R Z2850 u63 63),(R (R Z7837 u44 44) u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z547,Z4331,Z547,Z547⟩,⟨Z1288,(R Z5337 u120 120),Z1288,Z1288⟩,⟨Z2083,(R (R Z6874 u44 44) u108 108),Z2083,Z2083⟩,(R u127 Z3244 127)⟩,⟨⟨(R u71 Z740 71),Z4515,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1498 u125 125),Z5473,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7250 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),Z4536,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5484,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2402,(R Z7256 u28 28),Z2402,Z2402⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3762,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z928,Z4768,Z928,Z928⟩,⟨(R u65 Z1701 65),Z5633,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2626,(R (R Z7614 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z398 1),Z4196,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1088,Z5220,Z1088,Z1088⟩,⟨Z1921,(R Z5771 u120 120),Z1921,Z1921⟩,⟨(R u127 Z2868 127),(R (R Z7849 u44 44) u108 108),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4343,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1317,(R Z5349 u120 120),Z1317,Z1317⟩,⟨(R u57 Z2095 57),Z6905,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u78 Z795 78),Z4575,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u127 Z1583 127),Z5532,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2439 127),Z7314,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨Z296,Z3854,Z296,Z296⟩,⟨(R u84 Z999 84),Z4834,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1765,Z5667,Z1765,Z1765⟩,⟨Z2665,(R Z7650 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z450,Z4239,Z450,Z450⟩,⟨(R u7 Z1141 7),Z5250,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,Z5812,Z1977,Z1977⟩,(R u57 Z2947 57)⟩,⟨⟨(R u78 Z626 78),Z4382,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1368,Z5373,Z1368,Z1368⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6973,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z825 1),Z4623,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5577,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2489,(R (R Z7419 u44 44) u108 108),Z2489,Z2489⟩⟩,⟨⟨(R u71 Z327 71),Z3927,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1017 84),Z4864,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1815,Z5703,Z1815,Z1815⟩,⟨(R u84 Z2712 84),(R Z7736 u28 28),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u78 Z484 78),Z4271,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1197,Z5270,Z1197,Z1197⟩,⟨(R u71 Z2019 71),(R Z5866 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u78 Z689 78),Z4426,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u84 Z1425 84),(R Z5409 u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2214 u44 44),(R (R Z7031 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3713,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z890 u20 20) u50 50),Z4666,(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨Z1654,Z5603,Z1654,Z1654⟩,⟨(R u121 (R u114 Z2542 114) 121),(R (R (R Z7527 u28 28) u44 44) u108 108),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4002,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1060,Z5199,Z1060,Z1060⟩,⟨(R u98 Z1857 98),Z5736,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z7778 u44 44) u108 108),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z525,Z4306,Z525,Z525⟩,⟨(R u57 Z1248 57),Z5294,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2054,(R (R Z6814 u44 44) u108 108),Z2054,Z2054⟩,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨(R u7 Z713 7),Z4478,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5452,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2336,Z7181,Z2336,Z2336⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3524,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z768,(R Z4543 u120 120),Z768,Z768⟩,⟨(R u126 Z1544 126),(R Z5491 u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2408,Z7275,Z2408,Z2408⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3800,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z940 u20 20),Z4780,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u114 (R u98 Z1741 98) 114),Z5645,(R u114 (R u98 Z1741 98) 114),(R u114 (R u98 Z1741 98) 114)⟩,⟨Z2634,(R (R Z7628 u44 44) u108 108),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z415 65),Z4206,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1105,Z5228,Z1105,Z1105⟩,⟨(R u54 Z1927 54),(R Z5783 u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u54 Z2882 54)⟩,⟨⟨Z578,Z4355,Z578,Z578⟩,⟨(R Z1338 u122 122),Z5358,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2112 121),Z6921,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u78 Z799 78),Z4584,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1590,Z5538,Z1590,Z1590⟩,⟨(R u127 Z2444 127),(R Z7333 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z309 7),Z3861,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1004 84),Z4840,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1771,Z5675,Z1771,Z1771⟩,⟨Z2674,(R (R Z7683 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨(R Z462 u14 14),(R Z4244 u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u71 Z1158 71),(R Z5255 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1987 7),(R Z5820 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u78 Z632 78),Z4387,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1379,Z5380,Z1379,Z1379⟩,⟨(R u98 Z2171 98),Z6980,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z845 65),Z4634,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1637,(R Z5584 u120 120),Z1637,Z1637⟩,⟨(R Z2502 u108 108),(R (R (R Z7449 u28 28) u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u71 Z331 71),Z3947,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1021 84),Z4872,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1824,(R Z5714 u120 120),Z1824,Z1824⟩,⟨Z2735,(R (R (R Z7750 u28 28) u44 44) u108 108),Z2735,Z2735⟩⟩,⟨⟨Z493,Z4276,Z493,Z493⟩,⟨(R Z1205 u20 20),Z5277,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2024,(R Z6738 u28 28),Z2024,Z2024⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u78 Z693 78),Z4438,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1430,(R Z5415 u120 120),Z1430,Z1430⟩,⟨(R Z2238 u108 108),(R (R Z7049 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3382⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3719,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u114 Z899 114),(R Z4699 u120 120),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1658,Z5612,Z1658,Z1658⟩,⟨(R u121 Z2550 121),(R (R Z7557 u44 44) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4014,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1070,Z5204,Z1070,Z1070⟩,⟨Z1871,(R Z5747 u120 120),Z1871,Z1871⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z7793 u44 44) u108 108),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z538,Z4316,Z538,Z538⟩,⟨(R u121 Z1271 121),(R Z5304 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2071,(R Z6841 u28 28),Z2071,Z2071⟩,(R (R Z3123 u108 108) u122 122)⟩,⟨⟨(R u7 Z720 7),Z4494,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1484,(R Z5461 u120 120),Z1484,Z1484⟩,⟨(R Z2346 u125 125),(R (R Z7211 u44 44) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z779 u14 14),Z4548,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1554,Z5501,Z1554,Z1554⟩,⟨(R Z2427 u63 63),(R (R Z7283 u44 44) u108 108),(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z270,Z3825,Z270,Z270⟩,⟨(R u84 Z945 84),Z4790,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u114 (R u98 Z1750 98) 114),Z5654,(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨Z2656,Z7636,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z424 65),Z4215,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1126 u118 118),Z5237,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u98 Z1951 98),Z5792,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u54 Z2891 54)⟩,⟨⟨(R Z594 u108 108),(R Z4360 u120 120),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1352,Z5363,Z1352,Z1352⟩,⟨(R u121 Z2121 121),Z6930,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z803,Z4602,Z803,Z803⟩,⟨(R u127 Z1595 127),Z5547,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2463,(R (R Z7339 u44 44) u108 108),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z318 71),Z3866,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1008 84),(R Z4846 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1788,Z5680,Z1788,Z1788⟩,⟨(R u114 Z2695 114),(R (R Z7719 u44 44) u108 108),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u78 Z473 78),Z4254,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u71 Z1167 71),Z5260,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1995 7),Z5833,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u78 Z679 78),Z4403,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1389,Z5388,Z1389,Z1389⟩,⟨Z2200,(R (R Z6988 u44 44) u108 108),Z2200,Z2200⟩,Z3339⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3658,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u65 Z856 65),(R Z4639 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1643,Z5590,Z1643,Z1643⟩,⟨Z2507,(R (R Z7470 u44 44) u108 108),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z335 7),Z3982,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1038,Z4894,Z1038,Z1038⟩,⟨(R (R Z1839 u34 34) u44 44),(R Z5722 u120 120),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨Z2761,(R (R (R Z7755 u28 28) u44 44) u108 108),Z2761,Z2761⟩⟩,⟨⟨Z509,Z4283,Z509,Z509⟩,⟨(R u84 Z1219 84),(R Z5282 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2038,Z6761,Z2038,Z2038⟩,(R u121 Z3059 121)⟩,⟨⟨(R u78 Z700 78),Z4455,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u84 Z1435 84),Z5439,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2295,(R (R Z7103 u44 44) u108 108),Z2295,Z2295⟩,Z3388⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3737,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z904 84),Z4704,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1675 1),Z5618,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u114 (R u98 Z2602 98) 114),(R (R Z7574 u44 44) u108 108),(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩⟩,⟨⟨(R u71 Z367 71),Z4030,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1075,Z5210,Z1075,Z1075⟩,⟨Z1902,Z5756,Z1902,Z1902⟩,⟨Z2832,(R (R Z7828 u44 44) u108 108),Z2832,Z2832⟩⟩,⟨⟨Z544,Z4327,Z544,Z544⟩,⟨(R u121 Z1279 121),(R Z5310 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2080 u120 120),(R (R Z6865 u44 44) u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z733 71),(R Z4502 u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1495 u125 125),Z5469,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z7234 u44 44) u108 108),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u78 Z788 78),Z4559,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1564,Z5513,Z1564,Z1564⟩,⟨(R u127 Z2433 127),Z7290,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨Z289,Z3835,Z289,Z289⟩,⟨Z958,Z4822,Z958,Z958⟩,⟨(R u98 Z1756 98),Z5661,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2661,Z7642,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z431 65),Z4224,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1132 7),Z5245,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u98 Z1961 98),Z5800,(R u98 Z1961 98),(R u98 Z1961 98)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z598 u108 108),Z4371,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1363 u28 28),Z5368,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2128 121),Z6959,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),(R Z4610 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1606,(R Z5563 u120 120),Z1606,Z1606⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7379 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z3895,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1013 84),Z4852,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1799,Z5691,Z1799,Z1799⟩,⟨(R u84 Z2702 84),(R (R Z7728 u44 44) u108 108),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u78 Z479 78),Z4260,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u71 Z1174 71),(R Z5265 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),Z5848,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u78 Z683 78),(R Z4412 u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1393,Z5395,Z1393,Z1393⟩,⟨Z2209,(R (R Z7005 u44 44) u108 108),Z2209,Z2209⟩,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3707,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z885 u20 20),Z4655,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1650,Z5598,Z1650,Z1650⟩,⟨(R u57 Z2524 57),(R (R Z7484 u44 44) u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3990,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1053,Z4899,Z1053,Z1053⟩,⟨(R u98 Z1847 98),(R Z5729 u120 120),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R (R Z7763 u28 28) u44 44) u108 108),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z518,Z4299,Z518,Z518⟩,⟨Z1235,Z5288,Z1235,Z1235⟩,⟨Z2047,Z6788,Z2047,Z2047⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u78 Z704 78),Z4462,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1443,Z5446,Z1443,Z1443⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7163 u44 44) u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3425⟩⟩,⟨⟨⟨Z194,Z3757,Z194,Z194⟩,⟨(R u114 Z908 114),Z4716,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5627,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2617,(R (R (R Z7593 u28 28) u44 44) u108 108),Z2617,Z2617⟩⟩,⟨⟨Z386,Z4044,Z386,Z386⟩,⟨(R u54 Z1080 54),Z5214,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1911,(R Z5765 u120 120),Z1911,Z1911⟩,⟨(R u127 Z2862 127),(R (R Z7838 u44 44) u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z548,Z4334,Z548,Z548⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5343,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2086 57),(R (R Z6878 u44 44) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u127 Z3245 127)⟩,⟨⟨(R u71 Z742 71),Z4518,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1499 u125 125),Z5476,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2391 126),(R Z7252 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3506,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),Z4539,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1539 126),(R Z5485 u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2403,(R (R Z7261 u44 44) u108 108),Z2403,Z2403⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3763,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z932,Z4774,Z932,Z932⟩,⟨(R u65 Z1703 65),(R Z5635 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2629,(R (R Z7619 u44 44) u108 108),Z2629,Z2629⟩⟩,⟨⟨(R u1 Z401 1),Z4199,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u54 Z1089 54),Z5224,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1922,Z5772,Z1922,Z1922⟩,⟨(R u127 Z2869 127),(R (R Z7851 u44 44) u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z573,Z4350,Z573,Z573⟩,⟨Z1326,Z5353,Z1326,Z1326⟩,⟨(R u57 Z2097 57),(R (R Z6913 u44 44) u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3579,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u78 Z796 78),(R Z4578 u120 120),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u127 Z1586 127),Z5533,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2440,(R (R Z7316 u44 44) u108 108),Z2440,Z2440⟩⟩,⟨⟨(R u7 Z302 7),Z3858,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1001 84),(R Z4835 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1767,(R Z5669 u120 120),Z1767,Z1767⟩,⟨Z2666,(R (R Z7669 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨Z456,Z4240,Z456,Z456⟩,⟨(R u7 Z1143 7),Z5251,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),(R Z5814 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u78 Z628 78),Z4383,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1369,Z5374,Z1369,Z1369⟩,⟨(R (R (R Z2160 u34 34) u44 44) u58 58),Z6975,(R (R (R Z2160 u34 34) u44 44) u58 58),(R (R (R Z2160 u34 34) u44 44) u58 58)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z827 1),Z4630,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5578 u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2495,(R (R Z7440 u44 44) u108 108),Z2495,Z2495⟩⟩,⟨⟨(R u71 Z328 71),Z3935,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1018 84),(R Z4865 u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1816,(R Z5705 u120 120),Z1816,Z1816⟩,⟨Z2719,(R (R (R Z7737 u28 28) u44 44) u108 108),Z2719,Z2719⟩⟩,⟨⟨(R u78 Z485 78),Z4272,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1198,Z5273,Z1198,Z1198⟩,⟨(R u71 Z2021 71),(R Z5869 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u78 Z690 78),Z4430,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1426,Z5410,Z1426,Z1426⟩,⟨Z2226,(R (R Z7032 u44 44) u108 108),Z2226,Z2226⟩,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3715,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z891 84),Z4695,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1655,Z5604,Z1655,Z1655⟩,⟨(R u121 Z2544 121),(R (R Z7535 u44 44) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4007,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1062,Z5200,Z1062,Z1062⟩,⟨(R u98 Z1860 98),Z5743,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z7787 u44 44) u108 108),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z526,Z4308,Z526,Z526⟩,⟨(R u121 Z1265 121),(R Z5295 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2055,Z6818,Z2055,Z2055⟩,(R Z3119 u122 122)⟩,⟨⟨(R u7 Z714 7),Z4480,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5454,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2342 u125 125),(R (R Z7184 u44 44) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3545,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z775,(R Z4544 u120 120),Z775,Z775⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5492,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2423,Z7276,Z2423,Z2423⟩⟩,⟨⟨Z247,Z3821,Z247,Z247⟩,⟨(R Z941 u20 20),(R Z4781 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u114 (R u98 Z1744 98) 114),(R Z5647 u120 120),(R u114 (R u98 Z1744 98) 114),(R u114 (R u98 Z1744 98) 114)⟩,⟨Z2635,Z7630,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z418 65),Z4210,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1108,Z5231,Z1108,Z1108⟩,⟨Z1928,Z5784,Z1928,Z1928⟩,Z2884⟩,⟨⟨Z583,Z4356,Z583,Z583⟩,⟨(R Z1339 u122 122),Z5359,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2115 121),(R Z6922 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u78 Z800 78),Z4590,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1591,(R Z5539 u120 120),Z1591,Z1591⟩,⟨(R u127 Z2446 127),Z7334,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z310 7),Z3862,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1005 84),Z4841,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1773,Z5676,Z1773,Z1773⟩,⟨Z2683,(R (R (R Z7693 u28 28) u44 44) u108 108),Z2683,Z2683⟩⟩,⟨⟨(R u78 Z467 78),Z4245,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u71 Z1161 71),Z5256,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1990 7),Z5828,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u78 Z635 78),Z4390,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1381,Z5382,Z1381,Z1381⟩,⟨(R u98 Z2180 98),Z6981,(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3333⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3653,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u65 Z847 65),Z4635,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1638,Z5587,Z1638,Z1638⟩,⟨(R Z2503 u108 108),(R Z7450 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u71 Z332 71),Z3955,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1022 84),Z4874,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1825,Z5715,Z1825,Z1825⟩,⟨Z2738,(R Z7751 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z496,Z4278,Z496,Z496⟩,⟨(R Z1207 u20 20),Z5278,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2030,(R (R Z6744 u44 44) u108 108),Z2030,Z2030⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u78 Z695 78),Z4442,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u84 Z1431 84),Z5423,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2239 u108 108),(R Z7072 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3384⟩⟩,⟨⟨⟨Z163,Z3722,Z163,Z163⟩,⟨(R u84 Z901 84),(R Z4700 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1659,Z5613,Z1659,Z1659⟩,⟨(R u121 Z2551 121),(R (R Z7561 u44 44) u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4018,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1072,(R Z5205 u120 120),Z1072,Z1072⟩,⟨Z1879,Z5748,Z1879,Z1879⟩,⟨Z2825,(R (R Z7819 u44 44) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z540,Z4318,Z540,Z540⟩,⟨(R u121 Z1274 121),Z5305,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2077 u120 120),(R (R (R Z6844 u28 28) u44 44) u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z722 7),Z4495,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1485,Z5462,Z1485,Z1485⟩,⟨(R u126 Z2377 126),Z7220,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z780 u14 14),Z4554,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1555,(R Z5503 u120 120),Z1555,Z1555⟩,⟨Z2428,(R (R Z7287 u44 44) u108 108),Z2428,Z2428⟩⟩,⟨⟨(R Z272 u14 14),Z3829,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u84 Z947 84),(R Z4796 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u114 (R u98 Z1752 98) 114),Z5655,(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨Z2658,Z7637,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z427 65),Z4216,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1127 u118 118),Z5239,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1954,(R Z5793 u120 120),Z1954,Z1954⟩,(R u54 Z2894 54)⟩,⟨⟨(R Z595 u108 108),Z4362,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1355,Z5364,Z1355,Z1355⟩,⟨(R u121 Z2123 121),Z6931,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨Z804,Z4603,Z804,Z804⟩,⟨(R u127 Z1597 127),(R Z5548 u120 120),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7340,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z3868,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1009 84),Z4847,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1790,(R Z5684 u120 120),Z1790,Z1790⟩,⟨(R u114 (R u84 Z2696 84) 114),(R (R Z7723 u44 44) u108 108),(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨Z476,Z4255,Z476,Z476⟩,⟨(R u71 Z1169 71),Z5261,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1996 7),(R Z5835 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3018⟩,⟨⟨(R u78 Z680 78),Z4407,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1390,Z5392,Z1390,Z1390⟩,⟨Z2202,(R Z6992 u28 28),Z2202,Z2202⟩,Z3341⟩⟩,⟨⟨⟨Z88,Z3675,Z88,Z88⟩,⟨Z859,Z4642,Z859,Z859⟩,⟨Z1644,Z5591,Z1644,Z1644⟩,⟨(R u57 Z2518 57),(R (R Z7475 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z336 7),Z3983,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1044,(R Z4895 u120 120),Z1044,Z1044⟩,⟨(R Z1843 u44 44),Z5723,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2764,(R Z7757 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z512,Z4284,Z512,Z512⟩,⟨(R u84 Z1220 84),Z5283,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2041,Z6767,Z2041,Z2041⟩,(R u121 Z3060 121)⟩,⟨⟨(R u78 Z701 78),Z4456,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u84 Z1437 84),(R Z5440 u120 120),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2310,(R (R Z7124 u44 44) u108 108),Z2310,Z2310⟩,Z3415⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3739,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u114 (R u84 Z905 84) 114),(R Z4710 u120 120),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R u1 Z1678 1),Z5620,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R Z7584 u44 44) u108 108),(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4038 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1076,Z5211,Z1076,Z1076⟩,⟨Z1903,Z5757,Z1903,Z1903⟩,⟨Z2838,(R (R Z7829 u44 44) u108 108),Z2838,Z2838⟩⟩,⟨⟨Z545,Z4328,Z545,Z545⟩,⟨(R u121 Z1280 121),(R Z5324 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2081 u120 120),Z6866,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u127 Z3242 127)⟩,⟨⟨(R u71 Z736 71),(R Z4504 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1496 u125 125),(R Z5470 u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2386 126),(R (R Z7244 u44 44) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z790,Z4562,Z790,Z790⟩,⟨(R Z1577 u63 63),Z5523,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2435 127),Z7292,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u78 Z290 78),Z3837,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z969,(R Z4823 u120 120),Z969,Z969⟩,⟨(R u114 (R u98 Z1757 98) 114),Z5663,(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨Z2662,(R Z7643 u28 28),Z2662,Z2662⟩⟩,⟨⟨Z436,Z4227,Z436,Z436⟩,⟨(R u7 Z1135 7),Z5247,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u98 Z1963 98),Z5807,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u57 Z2941 57)⟩,⟨⟨Z599,Z4375,Z599,Z599⟩,⟨(R Z1364 u28 28),Z5369,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2131,(R (R Z6967 u44 44) u108 108),Z2131,Z2131⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z817 1),(R Z4611 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1614,Z5564,Z1614,Z1614⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7384 u44 44) u108 108),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z3907,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1014 84),Z4855,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1805,Z5698,Z1805,Z1805⟩,⟨(R u114 Z2706 114),(R (R Z7729 u44 44) u108 108),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z480,Z4262,Z480,Z480⟩,⟨(R u71 Z1175 71),Z5266,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),(R Z5850 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u78 Z684 78),Z4414,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1421,Z5399,Z1421,Z1421⟩,⟨(R Z2210 u44 44),(R (R Z7018 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3708,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z886 u20 20) u50 50),Z4658,(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨Z1651,Z5599,Z1651,Z1651⟩,⟨(R u121 (R u114 Z2535 114) 121),(R (R Z7497 u44 44) u108 108),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3994,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1054,(R Z4901 u120 120),Z1054,Z1054⟩,⟨(R u98 Z1848 98),Z5730,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2770 u118 118) u125 125),(R (R (R Z7764 u28 28) u44 44) u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z519,Z4300,Z519,Z519⟩,⟨(R u57 Z1239 57),(R Z5289 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2048,(R (R Z6789 u44 44) u108 108),Z2048,Z2048⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z705,Z4464,Z705,Z705⟩,⟨Z1447,Z5449,Z1447,Z1447⟩,⟨Z2323,(R (R Z7167 u44 44) u108 108),Z2323,Z2323⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3758,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u114 Z909 114),(R Z4722 u120 120),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5628,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2619,(R Z7594 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z387,Z4191,Z387,Z387⟩,⟨Z1082,Z5217,Z1082,Z1082⟩,⟨Z1914,Z5766,Z1914,Z1914⟩,⟨Z2864,(R (R Z7843 u44 44) u108 108),Z2864,Z2864⟩⟩,⟨⟨Z551,Z4335,Z551,Z551⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5344,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2089 57),(R (R Z6879 u44 44) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 Z3246 127)⟩,⟨⟨(R u71 Z745 71),Z4526,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1530 126),Z5477,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3519,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z754,Z4540,Z754,Z754⟩,⟨(R u126 Z1541 126),Z5486,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2405,Z7263,Z2405,Z2405⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3764,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z935,Z4776,Z935,Z935⟩,⟨(R u65 Z1704 65),Z5643,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R (R Z7623 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u1 Z402 1),Z4200,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u54 Z1092 54),Z5225,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1923,(R Z5780 u120 120),Z1923,Z1923⟩,(R Z2874 u120 120)⟩,⟨⟨Z575,Z4351,Z575,Z575⟩,⟨(R Z1336 u122 122),Z5354,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u57 Z2099 57),Z6919,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u78 Z797 78),(R Z4579 u120 120),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u127 Z1588 127),Z5534,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2441 127),Z7320,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3859,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1002 84),Z4838,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1768,Z5670,Z1768,Z1768⟩,⟨Z2671,(R (R Z7674 u44 44) u108 108),Z2671,Z2671⟩⟩,⟨⟨Z460,(R Z4242 u120 120),Z460,Z460⟩,⟨(R u7 Z1146 7),Z5253,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z5818,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u78 Z629 78),Z4384,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1372,Z5378,Z1372,Z1372⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z6976,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z840 65),Z4631,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1633,Z5579,Z1633,Z1633⟩,⟨Z2500,(R Z7446 u28 28),Z2500,Z2500⟩⟩,⟨⟨(R u71 Z329 71),Z3939,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1019 84),Z4866,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1817,Z5710,Z1817,Z1817⟩,⟨(R u54 Z2725 54),(R Z7740 u28 28),(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨Z486,Z4274,Z486,Z486⟩,⟨Z1202,(R Z5274 u120 120),Z1202,Z1202⟩,⟨(R u71 Z2022 71),Z6719,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u78 Z691 78),Z4431,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u84 Z1428 84),(R Z5412 u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2236 u108 108),(R (R Z7033 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3376⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨(R u114 (R u84 Z894 84) 114),Z4696,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1656,(R Z5605 u120 120),Z1656,Z1656⟩,⟨(R u121 Z2547 121),(R (R Z7548 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4010,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1064,Z5201,Z1064,Z1064⟩,⟨Z1863,(R Z5744 u120 120),Z1863,Z1863⟩,⟨(R u62 (R u54 Z2786 54) 62),(R (R Z7791 u44 44) u108 108),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z529,Z4314,Z529,Z529⟩,⟨(R u121 Z1268 121),Z5296,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2058,(R (R Z6825 u44 44) u108 108),Z2058,Z2058⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u7 Z716 7),Z4482,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1475,Z5456,Z1475,Z1475⟩,⟨(R Z2344 u125 125),(R Z7192 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z777,Z4546,Z777,Z777⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5499,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2425 u63 63),Z7277,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R Z268 u14 14),Z3823,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z942 u20 20),Z4782,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u114 (R u98 Z1746 98) 114),(R Z5650 u120 120),(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,⟨Z2651,(R Z7633 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z421 65),Z4211,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1124 u118 118),(R Z5232 u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u54 Z1934 54),(R Z5786 u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2885⟩,⟨⟨Z584,(R Z4358 u120 120),Z584,Z584⟩,⟨(R Z1340 u122 122),(R Z5360 u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 Z2117 121),Z6925,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3610,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z801,Z4594,Z801,Z801⟩,⟨(R u127 Z1592 127),Z5540,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2449,Z7337,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z314 7),Z3863,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1006 84),Z4842,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1779,(R Z5677 u120 120),Z1779,Z1779⟩,⟨(R Z2691 u20 20),(R (R Z7701 u44 44) u108 108),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨Z469,Z4247,Z469,Z469⟩,⟨(R u71 Z1163 71),Z5258,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1992 7),(R Z5829 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z644,Z4391,Z644,Z644⟩,⟨Z1384,Z5385,Z1384,Z1384⟩,⟨(R (R Z2185 u108 108) u122 122),Z6983,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z849 65),Z4636,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1640,Z5588,Z1640,Z1640⟩,⟨Z2504,(R Z7451 u28 28),Z2504,Z2504⟩⟩,⟨⟨(R u71 Z333 71),(R Z3963 u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1023,Z4881,Z1023,Z1023⟩,⟨Z1828,Z5717,Z1828,Z1828⟩,⟨Z2757,(R Z7752 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z499,Z4279,Z499,Z499⟩,⟨(R u84 Z1209 84),Z5280,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2035,(R Z6754 u28 28),Z2035,Z2035⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u78 Z696 78),Z4443,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1433,(R Z5428 u120 120),Z1433,Z1433⟩,⟨(R Z2240 u108 108),(R (R Z7078 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3385⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3733,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z902 84),Z4702,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1672 1),(R Z5614 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 (R u98 Z2589 98) 114),(R (R Z7563 u44 44) u108 108),(R u114 (R u98 Z2589 98) 114),(R u114 (R u98 Z2589 98) 114)⟩⟩,⟨⟨(R u71 Z365 71),Z4019,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1073,Z5206,Z1073,Z1073⟩,⟨Z1899,(R Z5750 u120 120),Z1899,Z1899⟩,⟨Z2826,(R (R Z7823 u44 44) u108 108),Z2826,Z2826⟩⟩,⟨⟨Z541,Z4322,Z541,Z541⟩,⟨(R u121 Z1276 121),(R Z5307 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2078,(R Z6845 u28 28),Z2078,Z2078⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z723 7),Z4496,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1487,Z5464,Z1487,Z1487⟩,⟨(R u126 Z2380 126),(R (R Z7223 u44 44) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u78 Z785 78),Z4555,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1556,Z5504,Z1556,Z1556⟩,⟨Z2429,(R (R Z7288 u44 44) u108 108),Z2429,Z2429⟩⟩,⟨⟨(R u78 Z287 78),Z3830,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z948 84),Z4809,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u114 (R u98 Z1754 98) 114),Z5659,(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨Z2659,(R (R Z7639 u44 44) u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u65 Z428 65),Z4218,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1128 u118 118),Z5243,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u98 Z1955 98),Z5794,(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R Z2903 u64 64)⟩,⟨⟨(R Z596 u108 108),Z4364,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1358,Z5365,Z1358,Z1358⟩,⟨(R u121 Z2125 121),(R (R Z6942 u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z809,Z4607,Z809,Z809⟩,⟨(R u127 Z1598 127),Z5555,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7347,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z3875,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1011 84),Z4849,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1791,Z5685,Z1791,Z1791⟩,⟨Z2700,Z7726,Z2700,Z2700⟩⟩,⟨⟨(R u78 Z477 78),Z4258,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u71 Z1171 71),Z5263,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),(R Z5844 u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u78 Z681 78),(R Z4410 u120 120),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1391,Z5393,Z1391,Z1391⟩,⟨Z2204,(R Z6995 u28 28),Z2204,Z2204⟩,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3691,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z864,Z4644,Z864,Z864⟩,⟨Z1646,Z5594,Z1646,Z1646⟩,⟨(R u57 Z2521 57),(R (R Z7479 u44 44) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z337 7),Z3984,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1046,Z4896,Z1046,Z1046⟩,⟨(R (R Z1844 u34 34) u44 44),Z5727,(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R (R Z2766 u118 118) u125 125),(R (R (R Z7759 u28 28) u44 44) u108 108),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z514,Z4294,Z514,Z514⟩,⟨(R u84 Z1225 84),Z5285,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2042,(R (R Z6775 u44 44) u108 108),Z2042,Z2042⟩,Z3071⟩,⟨⟨(R u78 Z702 78),(R Z4458 u120 120),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u84 Z1438 84),Z5444,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z7133 u28 28) u44 44) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3417⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3754,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u114 (R u84 Z906 84) 114),(R Z4711 u120 120),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5621,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2613,(R Z7590 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z369 71),(R Z4039 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1077,Z5212,Z1077,Z1077⟩,⟨Z1905,(R Z5758 u120 120),Z1905,Z1905⟩,⟨Z2848,(R (R Z7833 u44 44) u108 108),Z2848,Z2848⟩⟩,⟨⟨Z546,Z4330,Z546,Z546⟩,⟨Z1282,Z5327,Z1282,Z1282⟩,⟨(R Z2082 u120 120),(R (R Z6870 u44 44) u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u127 Z3243 127)⟩,⟨⟨(R u71 Z739 71),Z4506,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1497 u125 125),Z5471,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2388 126),(R Z7248 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z791,Z4570,Z791,Z791⟩,⟨(R Z1579 u63 63),Z5528,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2437 127),Z7295,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨Z292,Z3839,Z292,Z292⟩,⟨(R u84 Z997 84),Z4830,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u114 (R u98 Z1758 98) 114),Z5664,(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨Z2663,(R Z7646 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z440,Z4235,Z440,Z440⟩,⟨(R u7 Z1137 7),Z5248,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u98 Z1968 98),(R Z5808 u120 120),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z620 u14 14),Z4379,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1365 u28 28),(R Z5370 u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2136,Z6971,Z2136,Z2136⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z821 1),(R Z4612 u120 120),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5568,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2482,(R (R Z7407 u44 44) u108 108),Z2482,Z2482⟩⟩,⟨⟨(R u71 Z325 71),Z3915,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1015 84),(R Z4856 u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1813,(R Z5699 u120 120),Z1813,Z1813⟩,⟨(R u114 (R u84 Z2707 84) 114),(R Z7734 u28 28),(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨Z482,Z4263,Z482,Z482⟩,⟨Z1182,Z5268,Z1182,Z1182⟩,⟨(R u71 Z2016 71),(R Z5863 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u78 Z686 78),Z4416,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u84 Z1422 84),(R Z5400 u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2212 u44 44),(R (R Z7023 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3357⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3710,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z4662 u120 120),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1652,Z5600,Z1652,Z1652⟩,⟨(R u121 (R u114 Z2538 114) 121),(R (R Z7508 u44 44) u108 108),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3996,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1056,Z5197,Z1056,Z1056⟩,⟨Z1850,Z5734,Z1850,Z1850⟩,⟨(R Z2771 u125 125),(R (R (R Z7765 u28 28) u44 44) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z522,(R Z4302 u120 120),Z522,Z522⟩,⟨(R u57 Z1242 57),Z5290,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2050,(R (R Z6802 u44 44) u108 108),Z2050,Z2050⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z707 7),Z4470,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1461,Z5450,Z1461,Z1461⟩,⟨Z2332,(R (R Z7168 u44 44) u108 108),Z2332,Z2332⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3759,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u114 Z910 114),(R Z4723 u120 120),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u65 Z1698 65),(R Z5629 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2620,(R Z7596 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u1 Z389 1),Z4192,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u54 Z1083 54),Z5218,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1919,Z5769,Z1919,Z1919⟩,⟨(R u127 Z2865 127),(R (R Z7844 u44 44) u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z557,Z4338,Z557,Z557⟩,⟨(R (R Z1312 u28 28) u58 58),Z5347,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2091 57),Z6882,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u127 Z3247 127)⟩,⟨⟨(R u71 Z746 71),Z4534,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1533 126),(R Z5478 u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z7254 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3501⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29104 ok29104)
