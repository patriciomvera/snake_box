import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s42754 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 7305658338692754096160) (lf 57349)) (node (lf 10846928735012479320070) (lf 7822320290746845429784) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 9150611980239078457396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941351) (lf 1103472078725873686) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9887580933094851559428) (lf 98959536390155) (lf 891817192172601406) (lf 9887580933094851559428)) (node (lf 7449468967) (lf 1008906378532012060) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 8265006138411358617658) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 7010429355525432049672) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256777044238889312262) (lf 1008908577555300363) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076653869361651826838) (lf 7822230229749414133804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 8486484164185122619456) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260675) (lf 7674737322161552801800) (lf 3260675) (lf 3260675))) (node (node (lf 1564827) (lf 864774695634042904) (lf 1564827) (lf 1564827)) (node (lf 17114325179) (lf 9150620983040286703660) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862875) (lf 9150566962934502342742) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178801) (lf 828750302298767380) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597573) (lf 3424615) (lf 936836690403262496) (lf 1597573)) (node (lf 11879620745) (lf 8265105198911463276568) (lf 11879620745) (lf 11879620745)) (node (lf 5436416071) (lf 7822284278442500816950) (lf 5436416071) (lf 5436416071)) (node (lf 16040681643) (lf 1103503965234642976) (lf 16040681643) (lf 16040681643))) (node (node (lf 2214731785) (lf 810742494416699403) (lf 7674737351848366751806) (lf 2214731785)) (node (lf 3959857203) (lf 954868679756480540) (lf 3959857203) (lf 3959857203)) (node (lf 1843409) (lf 8412670162993851039802) (lf 1843409) (lf 1843409)) (node (lf 17114783927) (lf 6051225685288554807304) (lf 17114783927) (lf 17114783927))) (node (node (lf 1677910037) (lf 1144019866924613643) (lf 1677910037) (lf 1677910037)) (node (lf 12953526425) (lf 9371765739143089799212) (lf 12953526425) (lf 12953526425)) (node (lf 6510256201) (lf 8412670170690432434248) (lf 6510256201) (lf 6510256201)) (node (lf 3326221) (lf 7231790286609372577804) (lf 3326221) (lf 3326221))) (node (node (lf 10625756967207516209168) (lf 7895981166252251250712) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 7121298999747529801888) (lf 7822257255745224917044) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123710025113761) (lf 8486529214475047567450) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359035) (lf 7305766418486741418004) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 101166076461092) (lf 10000343173)) (node (lf 1417261) (lf 9150620972045170425880) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 7896161326730020814902) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114718439) (lf 1103489672657010736) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403111059) (lf 837768490630152203) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 963886874261880860) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134467) (lf 8486511182484352008250) (lf 14430134467) (lf 14430134467)) (node (lf 2007261) (lf 828752500516749320) (lf 2007261) (lf 2007261))) (node (node (lf 101715094446217) (lf 1035944469373550603) (lf 101715094446217) (lf 101715094446217)) (node (lf 102816351084699) (lf 9371810775139363586092) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909905947) (lf 8486511190180933402696) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293463) (lf 6272586616372495335436) (lf 3293463) (lf 3293463))) (node (node (lf 15235063971) (lf 8486313005409049673752) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 9371810779537410097204) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 1103458883646619656) (lf 15504007363) (lf 15504007363)) (node (lf 3260741) (lf 7010528442413815775254) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9739988966106397196292) (lf 83564762955787) (lf 855775195645329446) (lf 9739988966106397196292)) (node (lf 103915460059277) (lf 864790088797028380) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027415749) (lf 9150566945342316298294) (lf 14027415749) (lf 14027415749)) (node (lf 2023669) (lf 134703462809670) (lf 2023669) (lf 2023669))) (node (node (lf 117108257235091) (lf 864791188308672523) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 1117012562409111580) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 9371846814931498893376) (lf 1761367) (lf 1761367)) (node (lf 1153061708313116862) (lf 7453277314084833198088) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 120409073868947) (lf 1026943867054456843) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956091) (lf 8265105209906579554348) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305045) (lf 8412697198885266473044) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 7305676342096147333132) (lf 3195173) (lf 3195173))) (node (node (lf 12148056227) (lf 7896044216647034552344) (lf 12148056227) (lf 12148056227)) (node (lf 15369543875) (lf 8043744285419708792884) (lf 15369543875) (lf 15369543875)) (node (lf 134155788124324) (lf 1103475376589717516) (lf 134155788124324) (lf 134155788124324)) (node (lf 3375445) (lf 7305631313796454940698) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548869) (lf 3277151) (lf 855785095008075808) (lf 548869)) (node (lf 12282290339) (lf 8412616101106624823320) (lf 12282290339) (lf 12282290339)) (node (lf 127008023060679) (lf 9372062981116543303732) (lf 127008023060679) (lf 127008023060679)) (node (lf 1071983720075411622) (lf 1103489670912180246) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 139275) (lf 105557411463179) (lf 936856486981271620) (lf 139275)) (node (lf 35737416605713) (lf 1144014369366392860) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989319) (lf 9371810782835944980538) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 666607518621007880) (lf 8523800679) (lf 8523800679))) (node (node (lf 118207768879251) (lf 1144016568389681163) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107974297) (lf 8412526040109193527340) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553853078) (lf 8486511185782886891584) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3547567) (lf 936823496263729160) (lf 3547567) (lf 3547567))) (node (node (lf 1827007) (lf 981868287690506264) (lf 1827007) (lf 1827007)) (node (lf 35738356162593) (lf 7084369478396991160372) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612375) (lf 9150593984532266614870) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309873) (lf 6272631656766815633428) (lf 3309873) (lf 3309873)))) (node (node (node (lf 106663500726404) (lf 3309929) (lf 828753601907441700) (lf 106663500726404)) (node (lf 96768164659336) (lf 9371909843336049639448) (lf 96768164659336) (lf 96768164659336)) (node (lf 4899528713) (lf 8412580088802280210486) (lf 4899528713) (lf 4899528713)) (node (lf 15973564586) (lf 1103486373316771876) (lf 15973564586) (lf 15973564586))) (node (node (lf 5436088337) (lf 900814488306286599) (lf 936853183077679166) (lf 5436088337)) (node (lf 3691405331) (lf 1026926274868150300) (lf 3691405331) (lf 3691405331)) (node (lf 6107603027) (lf 8043744288718243676218) (lf 6107603027) (lf 6107603027)) (node (lf 9372063017957162926262) (lf 828747002958528520) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 18143619751945) (lf 963880277192015883) (lf 18143619751945) (lf 18143619751945)) (node (lf 9150449853405433594008) (lf 8043618180232095678508) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 5704851481) (lf 8043744296414825070664) (lf 5704851481) (lf 5704851481)) (node (lf 3260687) (lf 8191020978444014092300) (lf 3260687) (lf 3260687))) (node (node (lf 15100813465) (lf 8486276976612030644248) (lf 15100813465) (lf 15100813465)) (node (lf 9445602264933327044768) (lf 8412553066105004310580) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1013431976714698912) (lf 9371981937213971415130) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522875) (lf 7305604289999667413014) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 936838889426518052) (lf 11074117765)) (node (lf 24741897609229) (lf 819749693805658140) (lf 24741897609229) (lf 24741897609229)) (node (lf 114362699792580) (lf 8486457137089800208438) (lf 114362699792580) (lf 114362699792580)) (node (lf 17248690353) (lf 134703463465030) (lf 17248690353) (lf 17248690353))) (node (node (lf 7748434236364146507923) (lf 954862082686615563) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347742228) (lf 1035944469373550620) (lf 169328347742228) (lf 169328347742228)) (node (lf 1744981) (lf 9150611983537613340730) (lf 1744981) (lf 1744981)) (node (lf 2089087) (lf 828753600028393480) (lf 2089087) (lf 2089087))) (node (node (lf 828746454143238280) (lf 1008923970718318603) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 846779546229620890) (lf 8265042159511796252716) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1558297154224209946) (lf 9150611991234194735176) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244315) (lf 8781343810401557757964) (lf 3244315) (lf 3244315))) (node (node (lf 12013887651) (lf 7084369463003828371480) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 8265042163909842763828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1103469878763061256) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 7305703369191469744150) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205143287027277830) (lf 819738698689216523) (lf 8781650069469870669862) (lf 9740205143287027277830)) (node (lf 792728653582860428) (lf 981883680853491740) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13624713357) (lf 9150593966940080570422) (lf 13624713357) (lf 13624713357)) (node (lf 2023651) (lf 134705073422430) (lf 2023651) (lf 2023651))) (node (node (lf 117110136316053) (lf 981884780365135883) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437512784544503578646) (lf 1117015860944044060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7986733143) (lf 8412670166292385923136) (lf 7986733143) (lf 7986733143)) (node (lf 17249067233) (lf 936849886690279432) (lf 17249067233) (lf 17249067233))) (node (node (lf 15944730714125) (lf 1144037459110920203) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148527) (lf 9371909854331165917228) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 8486511196778003169364) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 7453376395475658784780) (lf 3211559) (lf 3211559))) (node (node (lf 12148121765) (lf 8486340027006813945880) (lf 12148121765) (lf 12148121765)) (node (lf 13490495621) (lf 9150548929844295155764) (lf 13490495621) (lf 13490495621)) (node (lf 61029942616103) (lf 1103496267310956556) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539285) (lf 7453223280784909303834) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286731) (lf 3490145) (lf 7674701306558673305632) (lf 286731)) (node (lf 126456052375714) (lf 7896161310237346398232) (lf 126456052375714) (lf 126456052375714)) (node (lf 1035945575462789314) (lf 7896044233139708969014) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66527500755045) (lf 1103473178505953306) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 385035) (lf 119852807454727) (lf 108864000032838) (lf 385035)) (node (lf 1369129474381430800) (lf 963872580610506780) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 53331750412361) (lf 8265042167208377647162) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798647) (lf 6272568599774962565128) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 981890277923356683) (lf 12282159251) (lf 12282159251)) (node (lf 12416639129) (lf 7084369473998944649260) (lf 12416639129) (lf 12416639129)) (node (lf 8120885333) (lf 9150611986836148224064) (lf 8120885333) (lf 8120885333)) (node (lf 3227913) (lf 5682263784414951669772) (lf 3227913) (lf 3227913))) (node (node (lf 53328528777241) (lf 1116976278524887064) (lf 53328528777241) (lf 53328528777241)) (node (lf 175926222913568) (lf 8043600170231632674868) (lf 175926222913568) (lf 175926222913568)) (node (lf 1144037465621479638) (lf 9371972927815693402198) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3473717) (lf 6494019607249497178132) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 7305676355290286866468) (lf 4630585349)) (node (lf 1400875) (lf 9371927857734559154200) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 7822320307239519846454) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291535) (lf 134702523793446) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1812111379) (lf 963864884028997643) (lf 936856481612562500) (lf 1812111379)) (node (lf 12148170899) (lf 954873077803057180) (lf 12148170899) (lf 12148170899)) (node (lf 5839151123) (lf 9150548933142830039098) (lf 5839151123) (lf 5839151123)) (node (lf 140754200477940) (lf 693629116385280008) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 88520954929301) (lf 1035937872303685643) (lf 88520954929301) (lf 88520954929301)) (node (lf 1414164371814629418) (lf 7379562415175108132908) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120967193) (lf 9150548940839411433544) (lf 8120967193) (lf 8120967193)) (node (lf 3195157) (lf 6051207673089068548108) (lf 3195157) (lf 3195157))) (node (node (lf 1335331) (lf 6862999526919656341528) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 7379562419573154644020) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214430625952) (lf 9371972933313251541088) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3408193) (lf 6493992586751244533782) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 882806693175001126) (lf 13221798021)) (node (lf 3288703013) (lf 954857684640038940) (lf 3288703013) (lf 3288703013)) (node (lf 114362699792520) (lf 8265105215404137693238) (lf 114362699792520) (lf 114362699792520)) (node (lf 140753461969072) (lf 134706147819630) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 29139004497941) (lf 1008905279020367883) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 1008923970718318620) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330785941) (lf 9372062984415078187066) (lf 121510330785941) (lf 121510330785941)) (node (lf 1720444884563640414) (lf 6494019600652427411464) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 50031738724379) (lf 1144031961552699403) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 9371846803936382615596) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867210) (lf 9372062992111659581512) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3440925) (lf 6272640659568023879692) (lf 3440925) (lf 3440925))) (node (node (lf 29140078338083) (lf 8264961083723387158552) (lf 29140078338083) (lf 29140078338083)) (node (lf 11953868501719538221060) (lf 9371846808334429126708) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7047258149) (lf 134702523547656) (lf 7047258149) (lf 7047258149)) (node (lf 3162443) (lf 7305766419586253045782) (lf 3162443) (lf 3162443)))) (node (node (node (lf 109961364447364) (lf 900803493189845003) (lf 101166479114282) (lf 109961364447364)) (node (lf 3288719403) (lf 1116991671687872540) (lf 3288719403) (lf 3288719403)) (node (lf 120960239354052) (lf 9371972910223507357750) (lf 120960239354052) (lf 120960239354052)) (node (lf 1859763) (lf 6272523563778688778248) (lf 1859763) (lf 1859763))) (node (node (lf 954862087250813074) (lf 1116992771199516683) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101717107957927) (lf 1144039658134208540) (lf 101717107957927) (lf 101717107957927)) (node (lf 47834326425623) (lf 8043744292016778559552) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018049) (lf 7231979435594699227144) (lf 17249018049) (lf 17249018049))) (node (node (lf 1279039888305635340) (lf 1144039658134208523) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691405495) (lf 9371927868729675431980) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825498701903) (lf 9150611997831264501844) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326247) (lf 1071933684510949388) (lf 3326247) (lf 3326247))) (node (node (lf 15369412773) (lf 7822284261949826400280) (lf 15369412773) (lf 15369412773)) (node (lf 15369674949) (lf 8486484157588052852788) (lf 15369674949) (lf 15369674949)) (node (lf 108203214782563847118798918) (lf 1103473178103300116) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227993) (lf 7674638252865355120666) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 548899) (lf 3391845) (lf 882793494874718240) (lf 548899)) (node (lf 12416589991) (lf 8486457120597125791768) (lf 12416589991) (lf 12416589991)) (node (lf 44535120453701) (lf 8486340043499488362550) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621353597059760200) (lf 1103473178908606496) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1140957193) (lf 125351036682251) (lf 130854232637544) (lf 1140957193)) (node (lf 12953460909) (lf 1035930175722176540) (lf 12953460909) (lf 12953460909)) (node (lf 12396644407632502259728) (lf 9371846811632964010042) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130775) (lf 7453160220494521352200) (lf 16712130775) (lf 16712130775))) (node (node (lf 963870386017198226) (lf 1026926274868150283) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 106115288703129) (lf 8043600165833586163756) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510272537) (lf 9372062987713613070400) (lf 6510272537) (lf 6510272537)) (node (lf 3178765) (lf 6272559594774731063308) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293657) (lf 6862963498122637312024) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557105825) (lf 9150404814656219037748) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332689952801) (lf 8412724223781565628506) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 855785094202769428) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3391859) (lf 7305703376888051138596) (lf 2483200005)) (node (lf 11611234467) (lf 9371954879332323426328) (lf 11611234467) (lf 11611234467)) (node (lf 7047094345) (lf 8412616117599299239990) (lf 7047094345) (lf 7047094345)) (node (lf 13503584176538181550126) (lf 134701315325990) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10134659219) (lf 1035922479140667403) (lf 999907975907491910) (lf 10134659219)) (node (lf 12550824099) (lf 1026930672914726940) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 8486484160886587736122) (lf 14698586323) (lf 14698586323)) (node (lf 140754200461496) (lf 7674566185375712411656) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 101715631349911) (lf 1008922871206674439) (lf 101715631349911) (lf 101715631349911)) (node (lf 105016045559979) (lf 8265006130714777223212) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691900401952093700120) (lf 8486484168583169130568) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3162391) (lf 7674521151578461880332) (lf 3162391) (lf 3162391))) (node (node (lf 3422904355) (lf 7896017195049270280216) (lf 3422904355) (lf 3422904355)) (node (lf 13624713411) (lf 8265006135112823734324) (lf 13624713411) (lf 13624713411)) (node (lf 1876195) (lf 9150621013826612281444) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 828753600967917590) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3408255) (lf 999900283486847014) (lf 319495)) (node (lf 97318390292645) (lf 1116987273641295900) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175256455500754599946) (lf 9371909859828724056118) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974899) (lf 134702925938750) (lf 974899) (lf 974899))) (node (node (lf 46732801187861) (lf 1116991671687872523) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 1144031961552699420) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364884) (lf 8265042170506912530496) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14093884494345342271550) (lf 7674611221371986198536) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10404369013426299748362) (lf 1035947767908483083) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 864795044787683500) (lf 8412670155297269645356) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 999919527894007962) (lf 8486466160781729382484) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211553) (lf 747674510937079820) (lf 3211553) (lf 3211553))) (node (node (lf 55528894275589) (lf 9371765728147973521432) (lf 55528894275589) (lf 55528894275589)) (node (lf 13490495683) (lf 8412670159695316156468) (lf 13490495683) (lf 13490495683)) (node (lf 125909316706469) (lf 1103496267042521096) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211601) (lf 8781541974282720559126) (lf 3211601) (lf 3211601)))) (node (node (node (lf 614411) (lf 1035911484024225803) (lf 7674728336952530599984) (lf 614411)) (node (lf 3154468903) (lf 900819985864507420) (lf 3154468903) (lf 3154468903)) (node (lf 120960239304844) (lf 7379562422871689527354) (lf 120960239304844) (lf 120960239304844)) (node (lf 2007269) (lf 5682263782215928414216) (lf 2007269) (lf 2007269))) (node (node (lf 1237015) (lf 954865381221548043) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 6715425585324827770924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 9150548936441364922432) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 855758702970912776) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 774702701744455704) (lf 1319063) (lf 1319063)) (node (lf 140200686117047) (lf 9371954890327439704108) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825364418639) (lf 9372062998708729348180) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260715) (lf 675621314945531924) (lf 3260715) (lf 3260715))) (node (node (lf 8412526040113556504708) (lf 8412580072309605793816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 8486511179185817124916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526599) (lf 1103486372243030036) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359067) (lf 8191210137324945391642) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90117) (lf 3162463) (lf 747685506053357600) (lf 90117)) (node (lf 10847144907794593103878) (lf 7896107267041817853976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 9371972909123995729972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 1103473178237517846) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887652990688889487364) (lf 100059182235655) (lf 936853188446388286) (lf 9887652990688889487364)) (node (lf 7449600047) (lf 1026920777309929500) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 8412580091001303466042) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 7305577260705321746440) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777044238822162438) (lf 1026922976333217803) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653868811560468630) (lf 7896017206044386557996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 9150566950839874437184) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293443) (lf 891787499989942280) (lf 3293443) (lf 3293443))) (node (node (lf 1826971) (lf 900803493189877784) (lf 1826971) (lf 1826971)) (node (lf 17114325175) (lf 9371981911925203976236) (lf 17114325175) (lf 17114325175)) (node (lf 140202833862871) (lf 9371927891819419615318) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211569) (lf 7674566191972782178324) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3457383) (lf 999887085186564128) (lf 1335443)) (node (lf 12416491657) (lf 8412679151501408124952) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874311) (lf 7896071254737473241142) (lf 57729796874311) (lf 57729796874311)) (node (lf 15235375275) (lf 134700912672800) (lf 15235375275) (lf 15235375275))) (node (node (lf 3288473609) (lf 819749693805658123) (lf 8191246185913173721150) (lf 3288473609)) (node (lf 3557187603) (lf 963875879145439260) (lf 3557187603) (lf 3557187603)) (node (lf 15101206729) (lf 8486457139288823463994) (lf 15101206729) (lf 15101206729)) (node (lf 16577781975) (lf 6125012661583527231496) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619768329) (lf 954873077803057159) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711688377) (lf 7084387488397454164012) (lf 16711688377) (lf 16711688377)) (node (lf 8120967253) (lf 8486457146985404858440) (lf 8120967253) (lf 8120967253)) (node (lf 3162383) (lf 7305577262904345001996) (lf 3162383) (lf 3162383))) (node (node (lf 10625756967207516176400) (lf 8043555118842196099096) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 9445602264933595545776) (lf 7896044232040197341236) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123709890896033) (lf 9150612001129799385178) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391803) (lf 855765300040679444) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 7453340379872779288612) (lf 11074084997)) (node (lf 26941055131685) (lf 9371981900930087698456) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 8043735279319965663286) (lf 110514274869385) (lf 110514274869385)) (node (lf 17248936145) (lf 134701986414640) (lf 17248936145) (lf 17248936145))) (node (node (lf 12013723795) (lf 864790088797028363) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856932) (lf 981901273039798300) (lf 169328347856932) (lf 169328347856932)) (node (lf 14430134419) (lf 9150593969139103825978) (lf 14430134419) (lf 14430134419)) (node (lf 2007229) (lf 7453223270889304653832) (lf 2007229) (lf 2007229))) (node (node (lf 101715631349897) (lf 1117009263874179083) (lf 101715631349897) (lf 101715631349897)) (node (lf 855787295844221098) (lf 7822320301741961707564) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232909840411) (lf 9150593976835685220424) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 828747003226963980) (lf 3326231) (lf 3326231))) (node (node (lf 11476983971) (lf 9150395792063801491480) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 7822320306140008218676) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 1103463281693196296) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 7453250300183650320406) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760533807327459983364) (lf 774702701744422923) (lf 8191246172719034187814) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 900818886352863260) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832771275) (lf 9371927874227233570870) (lf 14832771275) (lf 14832771275)) (node (lf 2007267) (lf 1103512763877933126) (lf 2007267) (lf 2007267))) (node (node (lf 117110136283283) (lf 900819985864507403) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 1144034160575987740) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151175) (lf 7896161332227578953792) (lf 5839151175) (lf 5839151175)) (node (lf 1148553160883421374) (lf 855785093397463048) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 119859250946194) (lf 1035951066443415563) (lf 119859250946194) (lf 119859250946194)) (node (lf 35738356211759) (lf 8412679162496524402732) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843421) (lf 9150566961834990714964) (lf 1843421) (lf 1843421)) (node (lf 3227941) (lf 765688909446594572) (lf 3227941) (lf 3227941))) (node (node (lf 15369281699) (lf 8043618169236979400728) (lf 15369281699) (lf 15369281699)) (node (lf 125908377182403) (lf 8265105214304626065460) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 134702523580428) (lf 1892455) (lf 1892455)) (node (lf 3391829) (lf 720660609754202138) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 936849888300892192) (lf 155655)) (node (lf 15503515811) (lf 8486403077401597247512) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044291) (lf 7084387493895012302902) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108012517094375590) (lf 1103490770423824406) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 139271) (lf 109955994845191) (lf 107764488405060) (lf 139271)) (node (lf 11215908654132681342992) (lf 864793387331960860) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731143) (lf 7822320309438543102010) (lf 7449731143) (lf 7449731143)) (node (lf 8523800663) (lf 5682272789415183171592) (lf 8523800663) (lf 8523800663))) (node (node (lf 12282175639) (lf 900825483422728203) (lf 12282175639) (lf 12282175639)) (node (lf 12953526455) (lf 9150395803058917769260) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 9150593972437638709312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3383707) (lf 999873891047030792) (lf 3383707) (lf 3383707))) (node (node (lf 999903581619568790) (lf 1008889885857382424) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 175926223028272) (lf 7379517383576880857140) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070935) (lf 9371954913417183887446) (lf 14967070935) (lf 14967070935)) (node (lf 3375413) (lf 6493992585651732906004) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3342697) (lf 747687705076613156) (lf 872488965)) (node (lf 101166211170440) (lf 8265123213309972791320) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259986953) (lf 8486367065097252634678) (lf 57729259986953) (lf 57729259986953)) (node (lf 15168258218) (lf 1103489671851704356) (lf 15168258218) (lf 15168258218))) (node (node (lf 5436219409) (lf 900814488306286603) (lf 999903577860980798) (lf 5436219409)) (node (lf 12282405043) (lf 1035933474257109020) (lf 12282405043) (lf 12282405043)) (node (lf 5704933443) (lf 8265105217603160948794) (lf 5704933443) (lf 5704933443)) (node (lf 2039929) (lf 7010456377123196321800) (lf 2039929) (lf 2039929))) (node (node (lf 2214797333) (lf 1008916274136809479) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 8264979109117012951084) (lf 1531963) (lf 1531963)) (node (lf 8120868889) (lf 8265105225299742343240) (lf 8120868889) (lf 8120868889)) (node (lf 3293455) (lf 666609717644263436) (lf 3293455) (lf 3293455))) (node (node (lf 15101075617) (lf 9150359763266782461976) (lf 15101075617) (lf 15101075617)) (node (lf 9445602263833815416992) (lf 8486340042399976734772) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1153045214564941984) (lf 9372063002007264231514) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326271) (lf 693636812966674454) (lf 3326271) (lf 3326271)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 828755801064947750) (lf 13221601413)) (node (lf 3020251173) (lf 837764092583575580) (lf 3020251173) (lf 3020251173)) (node (lf 936859236700815496) (lf 9150539923744552026166) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17181819088) (lf 134704134553680) (lf 17181819088) (lf 17181819088))) (node (node (lf 1220629) (lf 963869282075574283) (lf 1220629) (lf 1220629)) (node (lf 103915996995749) (lf 1117009263874179100) (lf 103915996995749) (lf 103915996995749)) (node (lf 5704933397) (lf 9371972912422530613306) (lf 5704933397) (lf 5704933397)) (node (lf 69826975227999) (lf 7305658325498614562824) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 828750302635278472) (lf 1026938369496236043) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 855786745484361882) (lf 8412616112101741101100) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1558295504352788506) (lf 9371972920119112007752) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277083) (lf 828750301761896460) (lf 3277083) (lf 3277083))) (node (node (lf 15235113123) (lf 7379517368183718068248) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 8412616116499787612212) (lf 1613893) (lf 1613893)) (node (lf 7047258211) (lf 1103472077786349576) (lf 7047258211) (lf 7047258211)) (node (lf 3260743) (lf 7453277321781414592534) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10268778629) (lf 837753097467133963) (lf 7674638261661448142890) (lf 10268778629)) (node (lf 846773498580123788) (lf 1008905279020367900) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14832771269) (lf 9371954895824997842998) (lf 14832771269) (lf 14832771269)) (node (lf 2023635) (lf 134706147213416) (lf 2023635) (lf 2023635))) (node (node (lf 117110136283269) (lf 1008906378532012043) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512780695877238806) (lf 1144037459110920220) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376054807) (lf 8486457142587358347328) (lf 6376054807) (lf 6376054807)) (node (lf 17249067201) (lf 999900281473581064) (lf 17249067201) (lf 17249067201))) (node (node (lf 18143888187405) (lf 1035953265466703883) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705591) (lf 8265123224305089069100) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034767) (lf 9150593983432754987092) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227943) (lf 891789699013197836) (lf 3227943) (lf 3227943))) (node (node (lf 11611185285) (lf 9150422813661565763608) (lf 11611185285) (lf 11611185285)) (node (lf 125908377215173) (lf 9371909858729212428340) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273252903) (lf 134699570495500) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408215) (lf 7674584209669826576410) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548875) (lf 3514795) (lf 8191210140623480274976) (lf 548875)) (node (lf 11879637157) (lf 8043735262827291246616) (lf 11879637157) (lf 11879637157)) (node (lf 126458200129735) (lf 8043618185729653817398) (lf 126458200129735) (lf 126458200129735)) (node (lf 57731273498697) (lf 134702523695130) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 647179) (lf 119852807454731) (lf 1071965575314260038) (lf 647179)) (node (lf 1369129474381414416) (lf 981886979388424220) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 12396644407632502259728) (lf 8412616119798322495546) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986667575) (lf 6493929528659879837704) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 1008911876090232839) (lf 14429642899) (lf 14429642899)) (node (lf 16711622839) (lf 7379517379178834346028) (lf 16711622839) (lf 16711622839)) (node (lf 5839167513) (lf 9371972915721065496640) (lf 5839167513) (lf 5839167513)) (node (lf 3260681) (lf 5903624713299868942348) (lf 3260681) (lf 3260681))) (node (node (lf 35736342732817) (lf 1143997876691763224) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691421881) (lf 8264961099116549947444) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843297) (lf 9150621006130030886998) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 828755799856988180) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409392645) (lf 3342703) (lf 7453250307880231714852) (lf 1409392645)) (node (lf 10994466657705893576714) (lf 8412724187497681911832) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7047028805) (lf 7896107283534492270646) (lf 7047028805) (lf 7047028805)) (node (lf 69826438291503) (lf 1103489671985922086) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5570207763) (lf 981879282806915083) (lf 999906876395864132) (lf 5570207763)) (node (lf 12550856883) (lf 963880277192015900) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 9371909862027747311674) (lf 6107586627) (lf 6107586627)) (node (lf 1153058410315284664) (lf 828750301493461000) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84122774184073) (lf 1117002666804314123) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414164371814629402) (lf 7822284272944942678060) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8120770585) (lf 9371909869724328706120) (lf 8120770585) (lf 8120770585)) (node (lf 3227925) (lf 6493929530858903093260) (lf 3227925) (lf 3227925))) (node (node (lf 2617548835) (lf 7084360455804573614104) (lf 2617548835) (lf 2617548835)) (node (lf 5570617411) (lf 7822284277342989189172) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 9150621011627589025888) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 828752501456273430) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 891813892429758502) (lf 7231862348606289805445)) (node (lf 3288702989) (lf 963864884028997660) (lf 3288702989) (lf 3288702989)) (node (lf 114362699776136) (lf 8412679167994082541622) (lf 114362699776136) (lf 114362699776136)) (node (lf 17181573296) (lf 1103489673596534846) (lf 17181573296) (lf 17181573296))) (node (node (lf 46731190542357) (lf 1026919677798285323) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973625493) (lf 1026938369496236060) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 7822320312737077985344) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563640382) (lf 828755799051681800) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 50031738707987) (lf 1008926169741606919) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559221) (lf 7896161321232462676012) (lf 12953559221) (lf 12953559221)) (node (lf 999920078253867162) (lf 8043744303011894837332) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3490077) (lf 828753600296828940) (lf 3490077) (lf 3490077))) (node (node (lf 55528894275619) (lf 8412535036313332006936) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953940559313576148996) (lf 7896161325630509187124) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731139018789) (lf 1103486371437723656) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195211) (lf 8191210135125922136086) (lf 3195211) (lf 3195211)))) (node (node (node (lf 106507) (lf 981868287690473483) (lf 7674701312056231444522) (lf 106507)) (node (lf 3288719399) (lf 1144013269854748700) (lf 3288719399) (lf 3288719399)) (node (lf 114362766885004) (lf 9150620988537844842550) (lf 114362766885004) (lf 114362766885004)) (node (lf 1728691) (lf 6493884492663606050824) (lf 1728691) (lf 1728691))) (node (node (lf 7822230218758660702340) (lf 1144014369366392843) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802505339063) (lf 1117019159478976540) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232641372183) (lf 8265105220901695832128) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105569) (lf 7305766411889671651336) (lf 2105569) (lf 2105569))) (node (node (lf 1279038238836817932) (lf 1117019159478976523) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575611) (lf 8412724198492798189612) (lf 12953575611) (lf 12953575611)) (node (lf 52232909938767) (lf 9371972926716181774420) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162411) (lf 5903633724897170210836) (lf 3162411) (lf 3162411))) (node (node (lf 15369281669) (lf 7896071238244798824472) (lf 15369281669) (lf 15369281669)) (node (lf 14295801989) (lf 9150566944242804670516) (lf 14295801989) (lf 14295801989)) (node (lf 108203214782563847118798886) (lf 1103475377126588436) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277145) (lf 855785094605422618) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 7674737335355692335136) (lf 77978150488493595035746308)) (node (lf 11879637129) (lf 9150539907251877609496) (lf 11879637129) (lf 11879637129)) (node (lf 4899528773) (lf 9150422830154240180278) (lf 4899528773) (lf 4899528773)) (node (lf 1621361843598295112) (lf 134702523744288) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 2214731789) (lf 126450682527755) (lf 7305793463174249873470) (lf 2214731789)) (node (lf 1581233) (lf 1116994970222805020) (lf 1581233) (lf 1581233)) (node (lf 1513262256791027728) (lf 7896161328929044070458) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16712130743) (lf 7674521149379438624776) (lf 16712130743) (lf 16712130743))) (node (node (lf 1253401) (lf 1035933474257109003) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 8264961094718503436332) (lf 12416622745) (lf 12416622745)) (node (lf 8120885321) (lf 7896161336625625464904) (lf 8120885321) (lf 8120885321)) (node (lf 3195149) (lf 6493920523659648335884) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293649) (lf 7084324427007554584600) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115288670369) (lf 9371765743541136310324) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510223393) (lf 8486511200076538052698) (lf 6510223393) (lf 6510223393)) (node (lf 3424567) (lf 882806691967041556) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3424627) (lf 7453277329477995986980) (lf 4630683653)) (node (lf 12550774955) (lf 8486529178191163850776) (lf 12550774955) (lf 12550774955)) (node (lf 5436416009) (lf 8486403093894271664182) (lf 5436416009) (lf 5436416009)) (node (lf 1958119) (lf 1103512761730449446) (lf 1958119) (lf 1958119))) (node (node (lf 10403094675) (lf 1116987273641295883) (lf 8781650087062056714310) (lf 10403094675)) (node (lf 12550824083) (lf 1035937872303685660) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 9150566947541339553850) (lf 14295916739) (lf 14295916739)) (node (lf 2105589) (lf 720650714149552136) (lf 2105589) (lf 2105589))) (node (node (lf 101715094462601) (lf 1008922871206674443) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916399648939) (lf 8412580083304722071596) (lf 103916399648939) (lf 103916399648939)) (node (lf 12691900407449786056728) (lf 9150566955237920948296) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3211543) (lf 8191029985643268849676) (lf 3211543) (lf 3211543))) (node (node (lf 11208532131) (lf 8043591147639215128600) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 8412580087702768582708) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 9371981942711529554020) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 7305658333195195957270) (lf 3178821) (lf 3178821)))) (node (node (node (lf 581639) (lf 3441023) (lf 101166210678822) (lf 581639)) (node (lf 103915728511147) (lf 1144008871808172060) (lf 103915728511147) (lf 103915728511147)) (node (lf 1663171) (lf 8265123229802647207990) (lf 1663171) (lf 1663171)) (node (lf 811059) (lf 1103490773510832196) (lf 811059) (lf 811059))) (node (node (lf 46732801122309) (lf 1144013269854748683) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002839869819446395028) (lf 1008926169741606940) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 8412616123096857378880) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1153061708850118878) (lf 8191120055436793167880) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 12550627475) (lf 1117012562409111563) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 9150539918246993887276) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 9150548947436481200212) (lf 15101305051) (lf 15101305051)) (node (lf 3244321) (lf 8781397853597086302220) (lf 3244321) (lf 3244321))) (node (node (lf 10773132750418740527108) (lf 7084387477402337886232) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111478853827) (lf 8486457135990288580660) (lf 117111478853827) (lf 117111478853827)) (node (lf 134155788370116) (lf 1103503963624030216) (lf 134155788370116) (lf 134155788370116)) (node (lf 3244369) (lf 936831192845123606) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1155085) (lf 1116976278524854283) (lf 7674755358550294872112) (lf 1155085)) (node (lf 4228243499) (lf 954863182198259740) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 7822284280641524072506) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 5903624711100845686792) (lf 2007253) (lf 2007253))) (node (node (lf 47832447000599) (lf 963872580610506763) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 6862999537914772619308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 9371909865326282195008) (lf 135804653068487) (lf 135804653068487)) (node (lf 3187075) (lf 7305793433487435923464) (lf 3187075) (lf 3187075))) (node (node (lf 1564833) (lf 810731499300290584) (lf 1564833) (lf 1564833)) (node (lf 17114341567) (lf 8486529189186280128556) (lf 17114341567) (lf 17114341567)) (node (lf 12913153249393756520526) (lf 8265123247394833252438) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3309867) (lf 6272586620770541846548) (lf 3309867) (lf 3309867))) (node (node (lf 1368103) (lf 8486367048604578218008) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 9150593965840568942644) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 1103489670777962516) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391835) (lf 855768598575562778) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3211615) (lf 7453277327278972731424) (lf 155653)) (node (lf 10847144912193109417990) (lf 8043681219631762702360) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 118210990497987) (lf 9150620987438333214772) (lf 118210990497987) (lf 118210990497987)) (node (lf 1108016365720846534) (lf 134702523662358) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11610988677) (lf 100059182235659) (lf 104465953521726) (lf 11610988677)) (node (lf 1450033) (lf 1035927976698888220) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 8486367067296275890234) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 7453151213295266594824) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893331) (lf 1035930175722176523) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719541) (lf 8043591158634331406380) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951382) (lf 9371927879724791709760) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3318163) (lf 8781541966586139164680) (lf 3318163) (lf 3318163))) (node (node (lf 1564823) (lf 954846689523630104) (lf 1564823) (lf 1564823)) (node (lf 1144019871287689398) (lf 9372062976718496792620) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15101321431) (lf 8412724221582542372950) (lf 15101321431) (lf 15101321431)) (node (lf 3244337) (lf 8191075026037589147668) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3539303) (lf 1071944679627227168) (lf 1597587)) (node (lf 12416589961) (lf 8486466127796380549144) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453641) (lf 8043645207327418089526) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973761226) (lf 1103473179177041956) (lf 15973761226) (lf 15973761226))) (node (node (lf 5435957257) (lf 837764092583575563) (lf 891817186803892286) (lf 5435957257)) (node (lf 3959873587) (lf 981890277923356700) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 9150539925943575281722) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 6272586614173472079880) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214797335) (lf 954873077803057163) (lf 2214797335) (lf 2214797335)) (node (lf 136902151184537) (lf 7379535393577343860780) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510256153) (lf 9150539933640156676168) (lf 6510256153) (lf 6510256153)) (node (lf 3211535) (lf 7453151215494289850380) (lf 3211535) (lf 3211535))) (node (node (lf 87046201075363972785569808) (lf 8264916047727113371672) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 9445602264933595545760) (lf 8043618184630142189620) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345375905) (lf 9371972930014716657754) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440955) (lf 891794097059708948) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 7674701308757696561188) (lf 13221568645)) (node (lf 26941055131661) (lf 9372062965723380514840) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614601) (lf 8265096208204882935862) (lf 114912455614601) (lf 114912455614601)) (node (lf 17248936113) (lf 134702926594110) (lf 17248936113) (lf 17248936113))) (node (node (lf 14161207443) (lf 900818886352863239) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856916) (lf 1008922871206674460) (lf 169328347856916) (lf 169328347856916)) (node (lf 14698569923) (lf 9371954898024021098554) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 7674584199774221926408) (lf 1810621) (lf 1810621))) (node (node (lf 720660063086346376) (lf 1144030862041055243) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 855787295844221082) (lf 7896107278036934131756) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1558297154224275530) (lf 9371954905720602493000) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162395) (lf 7305604284502109274124) (lf 3162395) (lf 3162395))) (node (node (lf 12013854883) (lf 9371756720948718764056) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 7896107282434980642868) (lf 14161633475) (lf 14161633475)) (node (lf 1859779) (lf 1103464381204840456) (lf 1859779) (lf 1859779)) (node (lf 3162439) (lf 7674611229068567592982) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205138888510980100) (lf 810731499300257799) (lf 936839988938145830) (lf 9740205138888510980100)) (node (lf 103915728511117) (lf 954862082686615580) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027415693) (lf 8412724203990356328502) (lf 14027415693) (lf 14027415693)) (node (lf 2007251) (lf 134703731245130) (lf 2007251) (lf 2007251))) (node (node (lf 99516071190661) (lf 954863182198259719) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437260579116744491030) (lf 1026943867054456860) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5839151127) (lf 8043735284817523802176) (lf 5839151127) (lf 5839151127)) (node (lf 17249067257) (lf 882806691161735176) (lf 17249067257) (lf 17249067257))) (node (node (lf 18143888236565) (lf 1117015860944044039) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956087) (lf 8486466138791496826924) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810645) (lf 9371927890719907987540) (lf 1810645) (lf 1810645)) (node (lf 3309861) (lf 7010555458514021908492) (lf 3309861) (lf 3309861))) (node (node (lf 99517413499043) (lf 8264979098121896673304) (lf 99517413499043) (lf 99517413499043)) (node (lf 14295834821) (lf 8412679166894570913844) (lf 14295834821) (lf 14295834821)) (node (lf 61029942616163) (lf 1103489670241091596) (lf 61029942616163) (lf 61029942616163)) (node (lf 3424597) (lf 6493992588950267789338) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286727) (lf 3342687) (lf 999900283084193824) (lf 286727)) (node (lf 15503646887) (lf 9150485864056349065240) (lf 15503646887) (lf 15503646887)) (node (lf 117661167575234) (lf 7379535399074901999670) (lf 117661167575234) (lf 117661167575234)) (node (lf 1108016365720617126) (lf 1103503964563554326) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 385041) (lf 116553869918219) (lf 936857586492899398) (lf 385041)) (node (lf 1369121227842879504) (lf 900822184887795740) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7449862223) (lf 7896107285733515526202) (lf 7449862223) (lf 7449862223)) (node (lf 8523800631) (lf 5903633718300100444168) (lf 8523800631) (lf 8523800631))) (node (node (lf 14429659287) (lf 954868679756480523) (lf 14429659287) (lf 14429659287)) (node (lf 106115288719513) (lf 9371756731943835041836) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510272597) (lf 9371954901322555981888) (lf 6510272597) (lf 6510272597)) (node (lf 3178761) (lf 1071931485487693832) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 1026904284635299864) (lf 1318945) (lf 1318945)) (node (lf 175926223028256) (lf 7822239241346715402292) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114587355) (lf 8486529212276024311894) (lf 17114587355) (lf 17114587355)) (node (lf 3391797) (lf 828752501322055700) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3244399) (lf 6494019616045590200356) (lf 1409359877)) (node (lf 101166882275464) (lf 8412697165899917639704) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436416069) (lf 9150449851752004452406) (lf 5436416069) (lf 5436416069)) (node (lf 827437) (lf 1103503965503078436) (lf 827437) (lf 827437))) (node (node (lf 1204243) (lf 954857684640038919) (lf 7674737355146901635140) (lf 1204243)) (node (lf 12550840499) (lf 1116998268757737500) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 8412679170193105797178) (lf 6107619411) (lf 6107619411)) (node (lf 8121147497) (lf 7305604282303086018568) (lf 8121147497) (lf 8121147497))) (node (node (lf 1677893641) (lf 1026930672914726919) (lf 1677893641) (lf 1677893641)) (node (lf 34638576050203) (lf 9150422824656682041388) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120967241) (lf 8412679177889687191624) (lf 8120967241) (lf 8120967241)) (node (lf 3326223) (lf 8781316788803793485836) (lf 3326223) (lf 3326223))) (node (node (lf 123708011454617) (lf 9371720692151699734552) (lf 123708011454617) (lf 123708011454617)) (node (lf 4765294659) (lf 9150422829054728552500) (lf 4765294659) (lf 4765294659)) (node (lf 9445746397716005126304) (lf 8486529217773582450784) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3350935) (lf 828750302432985110) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3539321) (lf 828759099599880230) (lf 11074183301)) (node (lf 3020251149) (lf 864785690750451740) (lf 3020251149) (lf 3020251149)) (node (lf 936859236700815496) (lf 9371900852629469298742) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17181819056) (lf 134705074077790) (lf 17181819056) (lf 17181819056))) (node (node (lf 29139004465171) (lf 981883680853491723) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996995733) (lf 1144030862041055260) (lf 103915996995733) (lf 103915996995733)) (node (lf 5704818709) (lf 9150620990736868098106) (lf 5704818709) (lf 5704818709)) (node (lf 69826975096895) (lf 747672311913824264) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 828750302635262088) (lf 1035945568885194763) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953559227) (lf 8486403088396713525292) (lf 12953559227) (lf 12953559227)) (node (lf 12765570287405265141786) (lf 9150620998433449492552) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375389) (lf 6272631652368769122316) (lf 3375389) (lf 3375389))) (node (node (lf 8338730055520019054755) (lf 7822239225953552613400) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 8486403092794760036404) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778806341) (lf 1103473177297993736) (lf 6778806341) (lf 6778806341)) (node (lf 3293511) (lf 7674638250666331865110) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13490004101) (lf 864774695634010123) (lf 936849888971980842) (lf 13490004101)) (node (lf 846771849111306380) (lf 1026919677798285340) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027366541) (lf 8486529194683838267446) (lf 14027366541) (lf 14027366541)) (node (lf 2023603) (lf 5460866824533992112136) (lf 2023603) (lf 2023603))) (node (node (lf 810731505810817156) (lf 1026920777309929483) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512784544503480342) (lf 1035953265466703900) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5839052823) (lf 9150539929242110165056) (lf 5839052823) (lf 5839052823)) (node (lf 2105593) (lf 101164197412872) (lf 2105593) (lf 2105593))) (node (node (lf 10477894764999764770828) (lf 1117018059967332359) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823216672815) (lf 8412697176895033917484) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701915) (lf 9371954912317672259668) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 8781541968785162420236) (lf 3260711) (lf 3260711))) (node (node (lf 15369347237) (lf 9371783742546483036184) (lf 15369347237) (lf 15369347237)) (node (lf 117111478853765) (lf 8265123228703135580212) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029808365607) (lf 1103469879568367636) (lf 61029808365607) (lf 61029808365607)) (node (lf 3178841) (lf 828753601236353050) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 286739) (lf 3539297) (lf 855771897110446112) (lf 286739)) (node (lf 12416508069) (lf 8265096191712208519192) (lf 12416508069) (lf 12416508069)) (node (lf 126458200121538) (lf 8264979114614571089974) (lf 126458200121538) (lf 126458200121538)) (node (lf 66527500755017) (lf 1103486372645683226) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 647215) (lf 123151744991243) (lf 114361558171728) (lf 647215)) (node (lf 12953460909) (lf 1008908577555300380) (lf 12953460909) (lf 12953460909)) (node (lf 1513254010252492816) (lf 8486403096093294919738) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17114800375) (lf 828744803935240200) (lf 17114800375) (lf 17114800375))) (node (node (lf 118209782145171) (lf 1008911876090232843) (lf 118209782145171) (lf 118209782145171)) (node (lf 136901614297241) (lf 7822239236948668891180) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510272585) (lf 9150620994035402981440) (lf 6510272585) (lf 6510272585)) (node (lf 3293449) (lf 6051198665889813790732) (lf 3293449) (lf 3293449))) (node (node (lf 53328528777233) (lf 6641602569237720039448) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115557171377) (lf 8412535051706494795828) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510338129) (lf 9371981935014948159574) (lf 6510338129) (lf 6510338129)) (node (lf 3522869) (lf 7453250299084138692628) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 7674611236765148987428) (lf 2483134469)) (node (lf 10994520702000933650442) (lf 8486511163792654336024) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 4899512329) (lf 8043681236124437119030) (lf 4899512329) (lf 4899512329)) (node (lf 1648378493358686254) (lf 1103490771497566246) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1812127763) (lf 1008900880973791243) (lf 909835983359918150) (lf 1812127763)) (node (lf 12282388643) (lf 981894675969933340) (lf 12282388643) (lf 12282388643)) (node (lf 6107586579) (lf 8265123232001670463546) (lf 6107586579) (lf 6107586579)) (node (lf 1153058410315284664) (lf 7231844327605877866504) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715094462613) (lf 1144024264971190283) (lf 101715094462613) (lf 101715094462613)) (node (lf 1414164371814563866) (lf 7896071249239915102252) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12691792315561036808216) (lf 8265123239698251857992) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3277077) (lf 828744804203675660) (lf 3277077) (lf 3277077))) (node (node (lf 2885984291) (lf 7379508360984463310872) (lf 2885984291) (lf 2885984291)) (node (lf 6644392003) (lf 7896071253637961613364) (lf 6644392003) (lf 6644392003)) (node (lf 6913040483) (lf 9371981940512506298464) (lf 6913040483) (lf 6913040483)) (node (lf 3506497) (lf 7453223278585886048278) (lf 3506497) (lf 3506497)))) (node (node (node (lf 73735) (lf 3359103) (lf 909828290939273254) (lf 73735)) (node (lf 3020201997) (lf 981879282806915100) (lf 3020201997) (lf 3020201997)) (node (lf 1663051) (lf 8486466144289054965814) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 1103496270666399806) (lf 974947) (lf 974947))) (node (node (lf 46732801155093) (lf 1035926877187244043) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 1035945568885194780) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330671253) (lf 7896107289032050409536) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884563509310) (lf 7010528434717234380808) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10404224881745549475850) (lf 1008926169741606923) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 12953559213) (lf 8043735273822407524396) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253801626) (lf 8265105231896812109908) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522845) (lf 7305658327697637818380) (lf 3522845) (lf 3522845))) (node (node (lf 29140078338053) (lf 8486322012608304431128) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115941660810297348) (lf 8043735278220454035508) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1103489669972656136) (lf 6778560549) (lf 6778560549)) (node (lf 3244363) (lf 855766399552307222) (lf 3244363) (lf 3244363)))) (node (node (node (lf 221195) (lf 1008889885857349643) (lf 8191291210914331230250) (lf 221195)) (node (lf 4228259887) (lf 837769590141796380) (lf 4228259887) (lf 4228259887)) (node (lf 120960239353996) (lf 9371981917422762115126) (lf 120960239353996) (lf 120960239353996)) (node (lf 1108019663920054450) (lf 828739306377019400) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 954862087049461892) (lf 864793387331960843) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107859607) (lf 1144040757645852700) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 8412679173491640680512) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2105537) (lf 7674701293364533772296) (lf 2105537) (lf 2105537))) (node (node (lf 1279039888305586188) (lf 1144040757645852683) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 140200686117051) (lf 8486511174787770613804) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825364451415) (lf 9150621005030519259220) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 828744804740546580) (lf 3195179) (lf 3195179))) (node (node (lf 99517413499013) (lf 8043645190834743672856) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369543813) (lf 9371927873127721943092) (lf 15369543813) (lf 15369543813)) (node (lf 108203214755541699262988326) (lf 1103478675661520916) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293529) (lf 891813891624452122) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 891800694129475616) (lf 1204357)) (node (lf 12416508041) (lf 9371900836136794882072) (lf 12416508041) (lf 12416508041)) (node (lf 57729259987013) (lf 9371783759039157452854) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040878283) (lf 1103486373048336416) (lf 16040878283) (lf 16040878283))) (node (node (lf 3288473613) (lf 136347495137291) (lf 7674728344649111994430) (lf 3288473613)) (node (lf 1466419) (lf 1144016568389681180) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 8043735281518988918842) (lf 15101206729) (lf 15101206729)) (node (lf 17114783975) (lf 675614717875765256) (lf 17114783975) (lf 17114783975))) (node (node (lf 18143619768341) (lf 1116998268757737479) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622837) (lf 8486322023603420708908) (lf 16711622837) (lf 16711622837)) (node (lf 5839069209) (lf 8043735289215570313288) (lf 5839069209) (lf 5839069209)) (node (lf 3244301) (lf 828743704692031500) (lf 3244301) (lf 3244301))) (node (node (lf 10625612834976674545680) (lf 7379472332187444281368) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 141300197695665) (lf 7084387492795500675124) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457250336) (lf 9150593986731289870426) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473719) (lf 936849887495585812) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630814725) (lf 3506547) (lf 7674638258362913259556) (lf 4630814725)) (node (lf 12550758563) (lf 9150611964845915668504) (lf 12550758563) (lf 12550758563)) (node (lf 57729796874249) (lf 9150485880549023481910) (lf 57729796874249) (lf 57729796874249)) (node (lf 2089199) (lf 1103489672254357546) (lf 2089199) (lf 2089199))) (node (node (lf 12013707411) (lf 1144008871808172043) (lf 1071978764487688286) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 1117002666804314140) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14295916691) (lf 9371927876426256826426) (lf 14295916691) (lf 14295916691)) (node (lf 2105565) (lf 6272631650169745866760) (lf 2105565) (lf 2105565))) (node (node (lf 88520954912905) (lf 1026937269984591879) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399648923) (lf 8486367059599694495788) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691900407449651839000) (lf 9371927884122838220872) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3227927) (lf 6051225687487578062860) (lf 3227927) (lf 3227927))) (node (node (lf 11476967587) (lf 8264952076524132401176) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 8486367063997741006900) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 9372063007504822370404) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 747680008495218710) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 3506559) (lf 1071957877524906022) (lf 1122313)) (node (lf 97318390292621) (lf 819754091852234780) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794251) (lf 8412697182392592056374) (lf 1794251) (lf 1794251)) (node (lf 679987) (lf 134703328591940) (lf 679987) (lf 679987))) (node (node (lf 83418980732527781374738436) (lf 837769590141796359) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857884217955877012) (lf 1026940568519524380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 8486403099391829803072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153061708850118846) (lf 7010555456314998652936) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14698111123) (lf 1144034160575987723) (lf 14698111123) (lf 14698111123)) (node (lf 35738356244535) (lf 9371900847131911159852) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853205) (lf 9371909876321398472788) (lf 14832853205) (lf 14832853205)) (node (lf 3277089) (lf 828755799320117260) (lf 3277089) (lf 3277089))) (node (node (lf 10773348923200854310916) (lf 7379535382582227583000) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907571876035) (lf 9150539922645040398388) (lf 125907571876035) (lf 125907571876035)) (node (lf 134155788370084) (lf 134699302060040) (lf 134155788370084) (lf 134155788370084)) (node (lf 3260753) (lf 6272613645666841002010) (lf 3260753) (lf 3260753)))) (node (node (node (lf 24740957921293) (lf 1143997876691730443) (lf 8191291214212866113584) (lf 24740957921293)) (node (lf 7449468971) (lf 963870381587218460) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 7896071256936496496698) (lf 5436465223) (lf 5436465223)) (node (lf 2007221) (lf 6272559592575707807752) (lf 2007221) (lf 2007221))) (node (node (lf 10256632912558071889926) (lf 981886979388424203) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651925142) (lf 7084360466799689891884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 8265123235300205346880) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195139) (lf 7674728314962298044424) (lf 3195139) (lf 3195139))) (node (node (lf 1826977) (lf 819738698689249304) (lf 1826977) (lf 1826977)) (node (lf 12819325111) (lf 9150611975841031946284) (lf 12819325111) (lf 12819325111)) (node (lf 12913288357932668993614) (lf 8412697199984778100822) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3326251) (lf 828747003763834900) (lf 3326251) (lf 3326251))) (node (node (lf 56628540137507) (lf 9150449835259330035736) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687899719) (lf 9371954894725486215220) (lf 56630687899719) (lf 56630687899719)) (node (lf 127008828350631) (lf 1103490770289606676) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440987) (lf 891797395594592282) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286725) (lf 3244383) (lf 7674638256163890004000) (lf 286725)) (node (lf 88859811120685952352403462) (lf 8265042148516679974936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007083520195) (lf 9371981916323250487348) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720846502) (lf 1103486372377247766) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11543879812) (lf 102258473926667) (lf 891820490707484740) (lf 11543879812)) (node (lf 35737416622125) (lf 1116992771199516700) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731147) (lf 9150449853951027707962) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 8191020976244990836744) (lf 8121147447) (lf 8121147447))) (node (node (lf 100615582834835) (lf 1116994970222805003) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639157) (lf 8264952087519248678956) (lf 12416639157) (lf 12416639157)) (node (lf 1108003719927611542) (lf 8412724209487914467392) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3449251) (lf 909801898499457032) (lf 3449251) (lf 3449251))) (node (node (lf 1826967) (lf 963853888912588824) (lf 1826967) (lf 1826967)) (node (lf 1581121) (lf 6863008549512073887796) (lf 1581121) (lf 1581121)) (node (lf 17114603743) (lf 8486511197877514797142) (lf 17114603743) (lf 17114603743)) (node (lf 3260721) (lf 720657311219318804) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597603) (lf 3228009) (lf 6494001601647080685604) (lf 1597603)) (node (lf 101166882275492) (lf 9150548914451132366872) (lf 101166882275492) (lf 101166882275492)) (node (lf 7047028807) (lf 8265006136212335362102) (lf 7047028807) (lf 7047028807)) (node (lf 15973761194) (lf 134702523777060) (lf 15973761194) (lf 15973761194))) (node (node (lf 3288604689) (lf 864785690750451723) (lf 8191291221909447508030) (lf 3288604689)) (node (lf 3691405347) (lf 1008911876090232860) (lf 3691405347) (lf 3691405347)) (node (lf 5839167571) (lf 9371900854828492554298) (lf 5839167571) (lf 5839167571)) (node (lf 16577650871) (lf 6493947543058389352456) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910025) (lf 963880277192015879) (lf 1677910025) (lf 1677910025)) (node (lf 16711622809) (lf 7822257251347178405932) (lf 16711622809) (lf 16711622809)) (node (lf 8120868937) (lf 9371900862525073948744) (lf 8120868937) (lf 8120868937)) (node (lf 3244303) (lf 7674512144379207122956) (lf 3244303) (lf 3244303))) (node (node (lf 12953329817) (lf 8412490000317058220056) (lf 12953329817) (lf 12953329817)) (node (lf 9445602264933595480224) (lf 8264979113515059462196) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153045214564942032) (lf 9150621008329054142554) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506491) (lf 6272586621870053474326) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 891802893152731172) (lf 10000375941)) (node (lf 3288703019) (lf 810742494416699420) (lf 3288703019) (lf 3288703019)) (node (lf 114912455598217) (lf 8412670160794827784246) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040730801) (lf 134703329247300) (lf 16040730801) (lf 16040730801))) (node (node (lf 12013756563) (lf 900818886352863243) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 1026937269984591900) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569875) (lf 8486529196882861523002) (lf 14698569875) (lf 14698569875)) (node (lf 140753864720572) (lf 6494001586253917896712) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 828750302635278484) (lf 981902372551442443) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 855787295844155546) (lf 8043681230626878980140) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1558297154224275482) (lf 8486529204579442917448) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195163) (lf 7453178237092054122508) (lf 3195163) (lf 3195163))) (node (node (lf 15235080355) (lf 6863008534118911098904) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 8043681235024925491252) (lf 15235375299) (lf 15235375299)) (node (lf 1859747) (lf 1103466580228128776) (lf 1859747) (lf 1859747)) (node (lf 3211591) (lf 8191120063133374562326) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205143286557491204) (lf 810731499300257803) (lf 999890383721447462) (lf 9740205143286557491204)) (node (lf 846773498580123812) (lf 963869282075574300) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14832722117) (lf 8486511180285328752694) (lf 14832722117) (lf 14832722117)) (node (lf 2007219) (lf 134704133898320) (lf 2007219) (lf 2007219))) (node (node (lf 117108257235077) (lf 954863182198259723) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544503578662) (lf 1035951066443415580) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376054855) (lf 8265096213702441074752) (lf 6376054855) (lf 6376054855)) (node (lf 2105599) (lf 891813890416492552) (lf 2105599) (lf 2105599))) (node (node (lf 18143888236557) (lf 1117015860944044043) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956079) (lf 9150548925446248644652) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826911) (lf 8412724220483030745172) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 7674638245168773726220) (lf 3162407) (lf 3162407))) (node (node (lf 125905692565667) (lf 8412553050711841521688) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369576645) (lf 8486466143189543338036) (lf 15369576645) (lf 15369576645)) (node (lf 61029942616135) (lf 1103490769752735756) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490133) (lf 828752501724708890) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 101165808025632) (lf 155659)) (node (lf 127005875298467) (lf 9371846792941266337816) (lf 127005875298467) (lf 127005875298467)) (node (lf 126457260597442) (lf 7822257256844736544822) (lf 126457260597442) (lf 126457260597442)) (node (lf 9076870067985174806694) (lf 134700241584150) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647185) (lf 117653515763723) (lf 999907981276201030) (lf 647185)) (node (lf 11215908654132681342992) (lf 954865381221548060) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712209) (lf 8043681238323460374586) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 6051207670890045292552) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782161559) (lf 963875879145439243) (lf 118209782161559) (lf 118209782161559)) (node (lf 136902151184567) (lf 6863008545114027376684) (lf 136902151184567) (lf 136902151184567)) (node (lf 5839167561) (lf 8486529200181396406336) (lf 5839167561) (lf 5839167561)) (node (lf 3211529) (lf 5534689831825006821388) (lf 3211529) (lf 3211529))) (node (node (lf 35736342732825) (lf 1035911484024258584) (lf 35736342732825) (lf 35736342732825)) (node (lf 1441187619047604256) (lf 7896026217641687826484) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17114587351) (lf 9150611998930776129622) (lf 17114587351) (lf 17114587351)) (node (lf 3424565) (lf 828753600833699860) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 7010528450110397169700) (lf 2483101701)) (node (lf 101166882259080) (lf 9150566928849641881624) (lf 101166882259080) (lf 101166882259080)) (node (lf 57729796874309) (lf 9371810780636921724982) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 134701181108260) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 954857684640038923) (lf 891820485338775620) (lf 1543675923)) (node (lf 12148170915) (lf 1144019866924613660) (lf 12148170915) (lf 12148170915)) (node (lf 5839151171) (lf 8486466146488078221370) (lf 5839151171) (lf 5839151171)) (node (lf 206716307161192) (lf 7674539163777948139528) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 2214797321) (lf 1026930672914726923) (lf 2214797321) (lf 2214797321)) (node (lf 32439015923739) (lf 9371783753541599313964) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510157849) (lf 8486466154184659615816) (lf 6510157849) (lf 6510157849)) (node (lf 3178773) (lf 5682272791614206427148) (lf 3178773) (lf 3178773))) (node (node (lf 123158188531864) (lf 6715425574329711493144) (lf 123158188531864) (lf 123158188531864)) (node (lf 5033730115) (lf 9371783757939645825076) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564843680) (lf 9150612004428334268512) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375425) (lf 720658410730946582) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 855785095410728998) (lf 13221666949)) (node (lf 26941055082509) (lf 900814488306286620) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514207752328) (lf 8043744286519220420662) (lf 110514207752328) (lf 110514207752328)) (node (lf 15973613744) (lf 16443179112) (lf 15973613744) (lf 15973613744))) (node (node (lf 46732801122323) (lf 1008905279020367879) (lf 46732801122323) (lf 46732801122323)) (node (lf 99517816152213) (lf 981902372551442460) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531270608053633044) (lf 9371981919621785370682) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826438225983) (lf 8781397851398063046664) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 1117010363385823243) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 9150485875051465343020) (lf 12685107381) (lf 12685107381)) (node (lf 122610245001371) (lf 9371981927318366765128) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 7010501415318493364236) (lf 3391773) (lf 3391773))) (node (node (lf 1351717) (lf 8043600154838469885976) (lf 1351717) (lf 1351717)) (node (lf 11953940565910847266882) (lf 9150485879449511854132) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 6778806309) (lf 1103478674856214536) (lf 6778806309) (lf 6778806309)) (node (lf 3342663) (lf 936849887629803542) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13490135177) (lf 900803493189844999) (lf 999900283755282474) (lf 13490135177)) (node (lf 846773498580074636) (lf 1035926877187244060) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832771213) (lf 9150611981338590085174) (lf 14832771213) (lf 14832771213)) (node (lf 1859795) (lf 6051162634893771505672) (lf 1859795) (lf 1859795))) (node (node (lf 954846693886673028) (lf 1035927976698888203) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015777091763) (lf 1117018059967332380) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232641470487) (lf 9371900858127027437632) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249018081) (lf 1071957875511640072) (lf 17249018081) (lf 17249018081))) (node (node (lf 1279039888305635348) (lf 1117018059967332363) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11732696719070832541742) (lf 9150566939844758159404) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 69825498701911) (lf 8486529211176512684116) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309863) (lf 909804097522712588) (lf 3309863) (lf 3309863))) (node (node (lf 12148056197) (lf 7379562404179991855128) (lf 12148056197) (lf 12148056197)) (node (lf 125907571875973) (lf 8412697181293080428596) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 1103472078591655956) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211609) (lf 7010510430214329516058) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 548883) (lf 3375461) (lf 7305793446681575456800) (lf 548883)) (node (lf 11208532105) (lf 8412670144302153367576) (lf 11208532105) (lf 11208532105)) (node (lf 1646665) (lf 8412553067204515938358) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 1103472079396962336) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9961593105863934033926) (lf 125351036682247) (lf 122058139566174) (lf 9961593105863934033926)) (node (lf 1450157) (lf 1026922976333217820) (lf 1450157) (lf 1450157)) (node (lf 1513262256791076880) (lf 9150485882748046737466) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16712130791) (lf 7010438362724686807048) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429905047) (lf 1026926274868150279) (lf 14429905047) (lf 14429905047)) (node (lf 12953526453) (lf 7896026213243641315372) (lf 12953526453) (lf 12953526453)) (node (lf 8120967255) (lf 9371981922920320254016) (lf 8120967255) (lf 8120967255)) (node (lf 3326217) (lf 6124985642184786214924) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293661) (lf 6715389545532692463640) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557171361) (lf 8486322028001467220020) (lf 106115557171361) (lf 106115557171361)) (node (lf 6510338081) (lf 9372062999808240975958) (lf 6510338081) (lf 6510338081)) (node (lf 3359031) (lf 828759098391920660) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 7010555471708161441828) (lf 4630618117)) (node (lf 102815948431523) (lf 9150593950447406153752) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259970569) (lf 8265042165009354391606) (lf 57729259970569) (lf 57729259970569)) (node (lf 1648386740299874350) (lf 1103503965637296166) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 5570224147) (lf 1026915279751708679) (lf 936857581124190278) (lf 5570224147)) (node (lf 12282388627) (lf 1008916274136809500) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 8412697184591615311930) (lf 14430150867) (lf 14430150867)) (node (lf 136905708437688) (lf 7305631303900850290696) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88520954929289) (lf 981901273039798283) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414162721943142426) (lf 8043645201829859950636) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12691900407449786155032) (lf 8412697192288196706376) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 3326229) (lf 7010438364923710062604) (lf 3326229) (lf 3326229))) (node (node (lf 2886000675) (lf 7822230218754297856024) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 8043645206227906461748) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 9372063005305799114848) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 7674584207470803320854) (lf 3522881) (lf 3522881)))) (node (node (node (lf 188423) (lf 3383707) (lf 936849888703545382) (lf 188423)) (node (lf 11068262641749675245580) (lf 1008900880973791260) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1486230763019452426) (lf 9150548930943806783542) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 974931) (lf 1103503967247908926) (lf 974931) (lf 974931))) (node (node (lf 29139004465157) (lf 1116991671687872519) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759972) (lf 1117010363385823260) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364932) (lf 8043681241621995257920) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1720444884026638398) (lf 7453250292487068925960) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10404368996933625331722) (lf 1026940568519524363) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12685058221) (lf 8265096202707324796972) (lf 12685058221) (lf 12685058221)) (node (lf 990912328639266970) (lf 8412679184486756958292) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178785) (lf 7453232280287582666764) (lf 3178785) (lf 3178785))) (node (node (lf 55528894341157) (lf 9150404799263056248856) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940565910847266820) (lf 8265096207105371308084) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 13134550210374361710628) (lf 1103490769484300296) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3178833) (lf 891795196571336726) (lf 3178833) (lf 3178833)))) (node (node (node (lf 352267) (lf 1026904284635267083) (lf 7674701315354766327856) (lf 352267)) (node (lf 7449485359) (lf 864791188308672540) (lf 7449485359) (lf 7449485359)) (node (lf 120959836651660) (lf 9372062982216054931510) (lf 120959836651660) (lf 120959836651660)) (node (lf 2040053) (lf 5534689829625983565832) (lf 2040053) (lf 2040053))) (node (node (lf 954862087250813060) (lf 900822184887795723) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135802102669479) (lf 1144050653250650140) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976631495) (lf 8486466149786613104704) (lf 122609976631495) (lf 122609976631495)) (node (lf 17248821441) (lf 8191210127429340741640) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319067) (lf 1144050653250650123) (lf 1319067) (lf 1319067)) (node (lf 12953575607) (lf 9150593961442522431532) (lf 12953575607) (lf 12953575607)) (node (lf 69825364451407) (lf 9371981933915436531796) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244331) (lf 7010438369321756573716) (lf 3244331) (lf 3244331))) (node (node (lf 125905692565637) (lf 8265006119719660945432) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 8412724202890844700724) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563297027211302) (lf 134702523645972) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342681) (lf 7305766421785276301338) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335429) (lf 3408231) (lf 909815092638990368) (lf 1335429)) (node (lf 12416589989) (lf 8043744270026546003992) (lf 12416589989) (lf 12416589989)) (node (lf 40136939708425) (lf 7379562420672666271798) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040878251) (lf 1103489671583268896) (lf 16040878251) (lf 16040878251))) (node (node (lf 5435957261) (lf 139646432673803) (lf 882809987549134910) (lf 5435957261)) (node (lf 3691421747) (lf 900825483422728220) (lf 3691421747) (lf 3691421747)) (node (lf 1712329) (lf 8265096210403906191418) (lf 1712329) (lf 1712329)) (node (lf 17114783959) (lf 5903651732698609958920) (lf 17114783959) (lf 17114783959))) (node (node (lf 13745439023113) (lf 1116998268757737483) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614280857) (lf 9150404810258172526636) (lf 136901614280857) (lf 136901614280857)) (node (lf 8120885273) (lf 8265096218100487585864) (lf 8120885273) (lf 8120885273)) (node (lf 3260685) (lf 7010429357724455305228) (lf 3260685) (lf 3260685))) (node (node (lf 10625756950164750401552) (lf 7822194189957278826520) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 141300197630113) (lf 7379535397975390371892) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025212113) (lf 9371954915616207143002) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522871) (lf 101165002719252) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9463472261) (lf 3539315) (lf 855785095276511268) (lf 9463472261)) (node (lf 102266125508770) (lf 9371972893730832941080) (lf 102266125508770) (lf 102266125508770)) (node (lf 7047028745) (lf 9371846809433940754486) (lf 7047028745) (lf 7047028745)) (node (lf 17114718439) (lf 1103486374122078256) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 819754091852234763) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 1144024264971190300) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 8412724206189379584058) (lf 14698602707) (lf 14698602707)) (node (lf 2105533) (lf 6493992579054663139336) (lf 2105533) (lf 2105533))) (node (node (lf 101715631349909) (lf 1026937269984591883) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916399583387) (lf 9150449846254446313516) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 8412724213885960978504) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 6125012663782550487052) (lf 3277079) (lf 3277079))) (node (node (lf 12013838499) (lf 8412526029114077249560) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 9150449850652492824628) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 9372063008604333998182) (lf 1892579) (lf 1892579)) (node (lf 3227973) (lf 6494019608349008805910) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 7305766428382346068006) (lf 40133852274697)) (node (lf 103915460059301) (lf 837768490630152220) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504387) (lf 8486484158687564480566) (lf 14698504387) (lf 14698504387)) (node (lf 1666396739890462770) (lf 1103496271203270726) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 99516071190675) (lf 837769590141796363) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 1035947767908483100) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269653250196) (lf 9150485886046581620800) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153061708849987774) (lf 7305703361494888349704) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 14698373275) (lf 1026943867054456839) (lf 14698373275) (lf 14698373275)) (node (lf 35738356244527) (lf 8043744281021662281772) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810651) (lf 8265123246295321624660) (lf 1810651) (lf 1810651)) (node (lf 3293473) (lf 7010528436916257636364) (lf 3293473) (lf 3293473))) (node (node (lf 11611185315) (lf 7822257240352062128152) (lf 11611185315) (lf 11611185315)) (node (lf 14295802051) (lf 9371900851529957670964) (lf 14295802051) (lf 14295802051)) (node (lf 1099004218327990436) (lf 1103472078054785036) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342673) (lf 828750302701420570) (lf 3342673) (lf 3342673)))) (node (node (node (lf 80999653353768227677749252) (lf 94560953008139) (lf 999895881279586352) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 981884780365135900) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 8043645209526441345082) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 828743704423596040) (lf 2023543) (lf 2023543))) (node (node (lf 10256777027746147745798) (lf 1008908577555300359) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076626847213796245654) (lf 7379508371979579588652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 8412697187890150195264) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227907) (lf 882780300735184904) (lf 3227907) (lf 3227907))) (node (node (lf 1269911) (lf 837753097467166744) (lf 1269911) (lf 1269911)) (node (lf 140200551866551) (lf 9371972904725949218860) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025195735) (lf 8486484176279750525014) (lf 123710025195735) (lf 123710025195735)) (node (lf 3457325) (lf 7305604288900155785236) (lf 3457325) (lf 3457325))) (node (node (lf 56628540203047) (lf 9371810764144247308312) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 8486529193584326639668) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941383) (lf 134700107366420) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490139) (lf 828753601639006240) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p42754 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dec91c8234a48f12fc2ab52458c7a480e37386e08e97480c3a543a98d7a1b141d143a187521afc1d05243893e11c23a2c84f0e8947f6039809d049e00d403f476f803647f43b750e38812141a3bac77504691ca602290e28407016410140978e52025a8dbc05905c646da38cc7190105490653a836515151cd64178734a47f0e240ce523d8946194a8bfc7c50e191c8e04b917f0e4548ee90281a2a473001c03051b7a36e025a3e3c7c70fa721443e9523780aa025c391884f0e1a0194003919aa373025c8dc80fea46b123c32952338862124a918c4a10ca548be03a922ea3570b8c8d5522f816a0b8c8ef522d8056020a396c72d012d0dbe367836ea457025c391884f0e1a0192914c055024603fa913c59921e1489638887daa4471c8c04b519ba336080a41cc8531072197a90fc055243d4886050806980aa01a290fc02f00c1487602a91b0a4370e2414852198b3212628d5c055237e202c3b78201002a001c8d551bf80aa1c543a091bea36f46dc10252178e7a1d22392c01b012e1c9437e521590161dea909c18505f51efe42087be8f9f1eb43e747198e32025a878c097093243c439152118e221c72907c0b501f9483625685690a8d482e2b48db0a4130d841c5520790b21e8e42987a2a40b1cf43ad5203905e1de28d6c7df0f5a1c82131c263235948060d685b0a3ff211c3d951fd90161c0a8fdc6810d5d459642c87fb90a61fea3d0d1650f41211e42488468e571cac04b47e390a61f8a8fcc11d058947de15082c4a3eb0ccc8f9c38b22df45bc3d051f1894219428f7c68b0ade1b528f6c2a1058547ae14d83a6a3d30a6c1d151e7854a0dac199485590ae21548c347318e62214438751e585420ccc3d0885710861aba8eec2a123b9478e1198775812e1c943ba4773909e1dca3b5c8410ed547863ad871190821c428efc057012e46e408151dd8586454c19951db90ae1e828ecc2c323af460c35747838eea1e0c14651178082445a8ead1850d5d474e05386fa8e37214438d470b8e16215436a51d1a1a6205a8e0c2770df51da603b8059036e47041198769239f21443ba51b7a36e1daa8e6c05923811c66391884f0e31472e04e824f0519472601f80868e4f1c9c04b51c7812e100439387c990821f228e2c76f10161f328e1c705051947060db82028df7025c39186fb0f020a328dfc061000a03f28dec71b0f0721443c151bba372025a3c4c789012d1cf6420873ca3731cf48dbc8410e4d1e26394911301f91c163828788a36b213c39c51b380ae00bc0508123236301848cbc097232e1c328d3c82f0e951d9e8d38766a35f213c3b3474790a21d1a3e2c84f0f891c964288724a35b0124043473f8e7e20bc3b651ab81fa01848d4c739234f213c38651a58eb2468e4288730a3431114280519f85360eaa8cec7050edd466e3b780970e0a1caa8ccc28b012e1e048cbc84f0e4546560238086a1ab1a0486a51938dce18fc36e479f8cf60f942b284d68e131c243cf5153a2a61e828c8c1c5038e19d28c7c29b22c71bd432947f9a2c61c2c3d087f9231b0ccc32e8546a317043c17f518982a205ba8c3c6810da944fe89f87a0a30b0b148c1c8450f1b214c3c6517d8cfa45f2383c8470e0e1ecc1c55181850a0e2a8bfc6fb0fae12528bec2ab05b145ee37691798d3644f28bbc0cb05890c3e34d86770de20c3c35a46b38cee1bb435951758cee1bb435851738cba0b128b8d10f005145be38587aea2db1ed41c6516b8952151a8b4c68d0da9459e0cc838ca2cb1c2c8b1c7af071945861c682e922bf1ebc3cbc8570f2d457633b83270d69456e33b82ad063e0b628acc1970719455e25685468f1f1e3c1c687070f65455642a915390ae1e2a8a8c29f0589453e0378450a29b19ec15680e905b1452e2af86c6a29303ec174483b9076197a3f2c8490fc9451e3fc88570e99451634a86dca2871ffc40987a6a283215c3fc513f90ae210a89ec6770d6144ee383879b05d144e62a3865f0ffa212441d51378ea244d6424878ea267157c22e84708bb719e42ed51318d1a0d94173425f837a097c11f512f86ea0d12896c17b074544ae05e80eca25319f418b835305ad449e0989125817203b235cc6ef0d71446e88d8f09084e3c02891c28d0ece213c3c0512186a20d2288fc6eb223b0d54363511b887210847815119881e1a8c2065117827a01c288ac7cb222720bc39f5111869e0ab416b510f837e070433a45038d46103c281510d8d2a1a642c8510b8d621a5c34c8414a213158c23a51078cd219bc28251058de21ae235bc6970d6d440e6db869f1b11440623d8496a1ff15b42ce480388fe125c2be87d7109e200a87ec13121f702e407750f98ac611e287bcb3f06a2321a87ac6770d7143ce33b86950d6943c642787d6a1df037c0f280288a13142433585028b4716942d186c6a1db19f40f885e0a1d7141428186a321d31104873c3b7081d4396222840ea1c7111c03850e1888a103286fc1c3047d20664298818a1bb199486dc5630d8d4366339866b0622083417f50d78c06432286ac6af0da6210c869c85710a9434633586650dde0c5435a50cf897612f401450cd8cb20b0a865c2a506ba0cc2864c1c30421431e2b490c5895a1512861d0c30a2e146c66c50c399aa14b467950c1a18230cc2968c50a183145c28d8c36a17f33e4685851519bd) (q (ReplayFast.packedGroup 6 0x1d403992f8a6071afc32553018dea192a97fc56d0a914b9e03a8079094a12e497352fd80de114a97dc65d066d4be60b9889aa33f1bd48cf52f78dea1b1a962c6e725894bd616288d4a5e716f42dd8028a5e312e42a852cd80ea01dc1a8835725994b86250864aa58b4b144b18587258a258c9708561128218f436d869f0d2a25342888972a5c34b844008755258a258c03a8073113605c40c685aaa5df0d4436352e78a962562970d2c512c64b9c970866b25db18f436d52e9a3fe0e32970d2c512c64b7497392e112b24ba42a952eb8942169a974c18124894b9e03a80790ace16042c18959129a12b42a652e58f4e235444d875325c703640b952e1a58a258c96e807500f24b042a4854b1282159c25284ad129a1a7c28085a721d2135a96ec07500f2156c2b089592582250296cc63d0db94b462b28940a58b4b64962807500f2157c2b2863d12b2226c4a086dd258220043aa87a9258e4b4448d52d9a58a01d403c807711364b7448292d912d618b445c863d0db61b742b3835b066a1e9c3a987ff258e152448d8959223e11743318624a5b34b7496c8904a5bf476c3a652d9a58a01d403c80770b7218f431286db25b21b7296ed2c525ba25ac33c86c70b7218f431383390db94b7631688b90c7a0d4411d86c70cc6189a96dc23b0c4d4b662b3835b08ba0cd44ac87a725af1ffc2a452d58b721772969c2a123b60cda968c07500ee0d6c19a837512094b3e11d8342a59b241446a92cb85420cda964c29507454b1e03a807325854b1634f894d0d2a145c4b952c3832e05c2960c4a90a951f3602c87cd0f924674393801104054afe03c84870fa14af63628470a577157c2ab4f67814a02640518f66a57316fc31252b7806e1c622d7d17f00c516a62d786bd0b514ad617180fca56712fc2ad857f0aa14ac61db84fd0819470e8e18740a55f13ac081520f8b8e483a2ffc025017a02fc20a85f90bfe19d2956c3c3078219d23bac07704f60cb43ba52ab8ac611c28dfc42b0bd6019c3b3c76704050e7e17191bf0e7e08021ccc39f07321b1a954c4b709ad4a9e2548544a54b0aac16b4395872a1b1a951c69f0dd2160c36f52a1a422020294fc04d01720b4c94ec13501d94a6e32286c6a533457c1c552978b72176a94ac63d0c51192632486c6a5270264948c02b00c14a3e2b286c68e03067c3ae8700a51b03bc07b80bd05ad4a2e25b879ea513166c2495287875a0ffa942c7ad0ee14a0e0cf80810e361d62940d1e507f149fe13985e90c6949f62dc862aa4f71ccc38e527980d2489424951e1a3c2067a90dc7110e661cf490d8062a4ef0a841984f6f8aca13627b4cf690bd63dba93ac2c30f1a1ec41c552738b36067a938c0ff22261c02937c43f00d149b635f8652a4d709cc2f49123a246080a934d1b50e5d499e01181f8a4cb133406e5263814e1e0a930c0ff242e055a92fc62b0b72171c0fc525d876e1052887d10f03f1496e3888064a4b319f433b8328a4af1c0c3c5477b8fa21dea92ac69f0db5494e1a48384a4a302fc3cf524f893e194a919c02301860b640fc478384e21e0a917c71100c148b6384865ea4470edc1fc521b81ba143c07f52198f6e0e328f2c3bd077619d28e2c061235249328cdc481092943ce37290f2a2171ba434f85830db543be17390bf8f2e1e2a42bc271048606d43c1c7830465214e37690f48603048c92642f985f219b41804851a38a100238cc0730e31213e02c919a90931a1c8f245038a061412420c0e521dd20fe0529232907b11fc90c483b84ea486a41ac27f245d20ce33b910a9063430c85f482f80e648b23b4c2790ed1019602a806480c30154030406780aa019a031c05500c5055603a815484030164100408380e6020a119c0770465055e03a815682b301d40ac440380b6100a200c05b080101fe039807e88af01e422b43ff80b60ffa103c059040d081602c82048207015c08140ff80ae03fa080c057020102060398080846b01dc11a445980f21162358c6770d61209e424883a90432124410479b90921e6a3a7c8530e9d1bfe42086fe9027210441347f190821fc23b1c8410ec51cce42087328fa3213c91146f9909e1be23dcc84f0fa11ede3dc87b68f531ee43d447958f721e523aac7b90ea9204640988108fff204c3ff47e790261f9a3a9c8130ea5208e41a8822903720d440d470390ae1c0a40ec85710391eb63d6883290571eb4415480d8f5a20323fbc7ad0fed1f7e3d687de8f871eb43e1480b901620c2414c80b10511d964058764901320bc40447f3905e1fca3aec82f0eb91bf642886fc8f7b21443de476190a21d8232fc83f0cbd20de41e865e8e0720dc32f401b8e06006a380c70100351bfe37f801a8dfb1bf400d46f98df2006a926c0b501fb015c07e524b8d2e44f28adc34f22b545361a7914c8d7319dc35c46b78cee1ada882c6772209177633c85dc85b719f416d42dd8cfa0b7226cc67b09b1178633c85e08bbf19e42ef44df8cf6137a26dc67b09b5135e33d84d689bb19ec26e42d98cfa0b6216fc67d05bd0b5e33e82d68d6b19dc35a52498d2e45d2888c67d222148e61df840ca41f1714014477f8f2220d43bf46b18d321ac2147c275014e0a3a902d1bf240a06728dfc05905c6483a147c389051d1dee3eb84968e73028c02a832d04ea483c39c884f0e1a015403b91bf1016) (ReplayFast.packedGroup 6 0x1b1a9eac63f27a71a7436d53d1896e4f3e3538674a79b1bdc88e53cb882a113a9e4c6a70a094e4e350837927254f1e12f927ca78b117423b53c38b6e176a9e0c6a70a014efe15880e305b94ef62b6854487bb0f741f78028a7770c6c0378148a7730d941c647678ece01929dbc5670b394ed6037822ea7670d6c8c9c69d23254ec625b85830d3e14129d7c1ad07554eb6037814aa7571f9c41b53a98536194a9d3c62f0da54e9631d864ca7473e047be81671e394e8614f80d10589438e35190e2a73f0dac86a4f658492090c7b2539d908a4e6e3c691ec9e9f3d3c1229036a2931a4c8a453998cf61b1a9cbc7950fd14e5607c82e8a7271bac36f53918ace151a9c7c6ed27014e2e152868727154e3689d885aa7170ccc89d87a4a64b19f499253898b0616aa9c3c56d0a8d4e160158063242220ba9c1c687054a0b1485f82e8a2c31a1c152835d22c14e0634c86b4a6ff209c42d537d8d8a0eaa9bdc63d0ca11bc634c86f10d694de634f86dea6ef1e3412a82c8839307240e586748df301640d986f8a6eb02d48dc537380f212143e8537184fe1c9a0edc1b303b54dbe07282dea6db13e41e08414a6d7028c052903ca6d3049c08053678d121b4a9b2c25926c706f411f432f865e20e29b0c04300e14d7e379864ca6bb36e49adc62d17014d6635185c10c0d215642a8842a6af130427d83c30ce94d5620280288b5f16bc1ff5351824e3c3a7ecd1650a8d0bb67eb8fd90bd23eea172c2e50cb20bb299ac54308b11df63d6877ca643013407952e78c06084296ec6ef0d8d4b469128494a4cb00ec9324731886a13343988062a59b02bc05a8f108e631cc406e52178f620e328dcc057237105560aa921701fd4b160288028a3771ba436d497584e206d4121823292e7122c2f3840092c746ec0804959a26a1eca4a6c37105660d0a4a0c31f05b124c640e881691df0c8c88248d583d20b5a18cc0e906320b6245cc5610d8d226e2b084d690f31a6c35940f7897e154a078c0f7003a03c22a7c54f0ea601cc44d807502e206343ff893110f2258c96e933090f31d4c03a8073113605cc06587ff258a25d403c887925fe25049a589588a9f22e44a0854f12e623bc4b186ed11a9246e2dc890587ce176a46ac54f12e61ac4286894c90f3226c2a7897300ea01cc963817302e2246c06580d901a64b4446a88790cda0c7c99048ef8f4e226c2a78973258a25d403a80730dde4b34400875502e6032c06c80d311aa21e418f915b0d6a241434d91e711dd4b3649892dd21bb4cd4998496b86b647ba45cc7a71172258c2b292e6917324c42a789730dde15849a8896b0c5a22e496690dd0f3d4b9e9a892e712d54d4649883eb09ae4bd633785daa5cf18b445c935926a14b9625c879ea5a3153c4b992c70322246c43c86f1064a1ad2498c54f12e61bb449850d1877e103a498d0d1019624c4962897500ea01e403992e712c64b9496889410aba226c4ac92ff10021d540b952e792624b9c972d2e50a9e25cc33b86c6a5cf15849688940a5cb4b9449886c525ea19ac26b92e712814bd62a7913d12e54b9686880cb0a9e25cc33b935511724b944a084d526ae1bbc36392cd06a20d5c3d2890525ea23529abd2e51282434426a93551172153c4b9867712c64d5c3639359a59a0d543d3889b12361d4c96353578a9e1bb44b952e5a6aa22e49728930a6ab24c49aa83f126ad4d4e0f692d4a5cb4b949a953578c5a25aa868c93121a24d564a092e726a74b449a8c54f12e64d3e33b86ed0d8d4d360e792d4a69344f433485dca5cf1afc2a78973227a1a64287894ca5cb01d403992cd06ae4b92968c5210ac6258a868c56526962564962897509b212dc973894d0ffe15d442e92c512ea1a2c335854f12e6145428e896310f21bbc86886b511de0c9448d83650da9153e2a7934912824b4426c934d096e24c428d894ca5a34d24968534d8a9e4d244a083e509bd4d2e2ae84b909b14d2603a807900e6148c288852712c62534498856326624d1c0c6889b12b205c48a392c0a68f1174959454d8aea15329a2c4b909b94d0e1b08334a68318bc368450b8d4e142a99fc6a705f94cf637a829b0c994cee14d83a0a67312dc26d53378dee169a99ac6f309464cce0be85a6a6631bcc997c4a30b614cb614f932b86ca0ba2994c561264f12dc26c532586a61b1a991c2ab05b54c861a982d8a63b159c8c3531987e2177a97cc5c70051153e065807500e6153c97c530d8f4a4bd689a91f68a9f153c4ac80cb00ea01e43a8874d226a45042a5865d261a4bd298ac6a7021e0bf2986c74d23b601d403b854f12b201e48a0854b0cba0cdc48292c1128219ec986896325ba0d3c9825311847644822a7c54f097212fc4a0851112994c1637986c68a9f4c344b1855b0196153c98852d3894216b22a7c55b258a25d4340807500ee159c2bf894d262a216436a854f120a0d8448d86f726321b1c1a9930511aa4b4c3a653198cf614444a0454fa58a25d42b38681262a216436a835b0da218bc2ad807500e6226c0b98751226a4c6498d854f263a0d0c990823b11714c86316896b263f16e4312531d867e18a298dc45d0aad4c6614e82ad25e94c5e1ad8344a62b1d3c98253138abe4c4622e8550a61f1a9c0878504a61b148c4a085170a5a25349458930a61716e4984c3eb0bb54c1e2de8028a60b))) (q (ReplayFast.packedGroup 6 0x45cc26755858a1a363aac1c6a30c095606224804508a155fe90c885ea96f52dc36f557d98860d946b2557b8d021a3463455798a222b42abbc2b306fa0d0aabac6810d1236e2ab9d1212ae306041a1556f810a09aaab6c88725c623e2ab5d2e325be52e28a3d147258155a60bc8508aacf1a7c33a5565a3ee0b1414f8c16aac7065c0c78a32aac3054455c425b84b61942aa8c5652aa15376a6e8aa8aabf557469f85331465557629685311411556e32b86d4aab315bc6be555786160be2aaac0bb01d9554e0bb85aaa9a31b94a68555187e2135aaa7c15125955536012802101e5552e32e854aaa9306341c652dd8cee4b72aa3c66f0c0955162608028aa870a5c13755418d1a0d94369553f89421bcca8a553da2a649daa9dc5630de64baaa9cc36123f644fc93b5537a2864b028c1d1f7230647ea1e3c3c70772176aa77d4ef10b554d62618028aa67043c2845257853e495c8a855318cde19a4280552fa2a254b68aa86d2aa570f9c9e155298796176aa93c165071954963c79150aa47065c0ba552181b20b22a8fc6990a0154761be82fcaa371a5c30255198ada15bc6a9551781b203544c954cd8a4a5332a8ac2970ca1544e28b852d1a35544625493bcaa0f0364a83550f80520aeca86c4c30ce9515ea2b84ceaa170d6c42a498181b203544c055098ada2152a83c1972a0b4544a81c959072154062b69408a9ff02ac39154fd872247fc35754fb8d7a194a8a3d14725c553e6965915323d953de3478826a9eb0d8466454f386aa4bdaa78c3f503ef07dc2ef54ef908e47eaa76c299290953ae14b924e92c7015c4b154e981aa03644c554e786c24772a72c1ed0bc1538e29085231579538629085231a91537e0f685dca9bb06444fc54dba26e0b22a6cc19702dd535e3238606a9ab06644bd54d380de0512a68c6950dbd533e29085230a1a34c2a66c5210a1a280aa65c5171421532614b8652a98f481c36954c58d021a1c5cd54c38a42148c5e753f58a4614944e15233814a4fd27b2c0b92465002605280089e9f3d947a7537180b24dc21cfc27f073d51860589460a8b700d4a2d50af885242ba9e2c55f27894f4633d93d083b700bc0ed54c1813e02029c4c6e92711055605a81548a9b12b42a6523d8de648f2a5fc0a9107920ee053883aa8cb00cca32431986a60c62a5ec36522d120be04c882ea25f0d3489754af8dd652baa56c2ad29594f5637793808de31b9c9ea4325864a1bc28a2c6e5228952ee48194b980ea01dc96554b78cda0d0aa5ac07500f2129425c854b12a952ce34586d0a96319ac89e54af86f24fbaa56c34f068552ae05c801d004a52a6a1483f8a94f048ca1654a58ce60bfaa51d1a900c55286121828ea93f162407b549d8dd21b7aa4dc04d01e9526606c89b50a4e270aa4bc9851306149c4c854958ac21362a1ec68f0d0a1a2c6df511ba87a446aa49cbcb1a42036455c543d885250f2a48c1b304fe0802a47c041017204cc077548d8972154aa45c67523ca52262e18028a90f0edc20654858dea1942a41c03d085e174c1e954818b8a116c312547f83760842a3ec23b04cd51ee13a80ab21e151e612e94778096021aa3ac5130a32147c6b554378b6a1844a1b86aea7ef17bc9fb5473814e46e2a38c7d308ad51be27980fea8db087c2ee546b886e396aa34c55f08e9519e917875aa8cb05ac04d8080a8c71a9c1815461806605a406e545f8e661d2293dc033013649eaa2ec66f09b93c06780842f1e0550cea198eff08323c22a19c4232865516e12780828b5b1bcc2d6480d8af620343a1439d873a0e52a2cc1b30401515e3f487950591421ea2b8ee7086a421aa2bc42908363b92a2ac42708663beaa29c42908764232857c435087e42ba8e6c2792399514611890ca90ab21548fd544f9dce1084774544d849e1beaa25cf0308363bfaa24c32101d9511e09281a2a88b1a1c8eb9150a88709141278ebca8830924768543f85a21b1aa1ec43b087e42daa1dc69928731bbc89e54378e06210aa1ac7cb0f92444c393800f01fd50ce20e8efca86316dc2ee542f8cde19a4283542d84fe46aaa15c6f527ad18363c682c88c1318343348608a85315949935427805646c2a12c4292121422620f9088a8471924116527b82d649eaa10c6e70d8d507e34086d0a83b1174312541b86c2461a22cc3b108b150663c682c2a4f7020493d80dca82f504477354158f1e47daa09c55f264950462128431210d503e1938852a4eb0a7c93a540d896e141aa05c6950dca44f285ec1251d2942ee08e8e94a0d341a409181291ee941a67c0811f1f59040e103873f0205418e85d906720c6179c83450bba17a42e42f490baa17b17ac2f790bca8130d948b49407871650163db885ea807073c1428228a8030c9c87940098e261f2c21283ff0012018a9ffd15f07194ff61d6841b07fd4fee569851715c94fe60d993f78502080a9fac49324b61f6a01fc03f00e14fce010802727e3433c26d47d58f7e1f529f7c6a10db90dbe141836ea7db02d408153eb80ae1caa9f4c3c70ce9498605a8165023a49829f3c3f7009a177a9d8c6e9271205e49d853e5a7ba1e9a9f1c14f066525361a6894ca7c34f849f1898d01aa2b1a9f1c0d101b2285a9f0c9bf14da034c5ec53df93aa18444e95139854a054489c53dd8ffe151a9edc54727b3451c0b853d7869a) (q (ReplayFast.packedGroup 6 0x1aa433a572998f60dac610572786ca5c961b08c1aae47313465390cb19dd5c861b08331240e1b5ab8fcd030ada342ab8ec79b10b55c6e05e80bf0ce95b5e34096d6aa7b47b41b0953cae330a8414f8c14a73b4e748fd40c38186141a7f8d077065a3fc2b8bc6831b29591635791fb2c8953bea77941eae2b28c42948d3cae27287428e8d26ae235c4467656fdadfa1444b7e852b13e55bf6671851f13e15beeb7e96fb0a52144c698571199f2144c4fe570f936e14cc5e1570dae1a149c295899cae1b2d0c299899eae17149c2998a10ae135c245a2853313415c2628d851f13395c1eb8385110a562682b83cb530a3e267ab82ccd30a36338ab81d7030a4e144469457039aa6146c68e57018582133ab7fc6a30c0d5bf66ad8a1b0a3a3492b7dca0d0a1e289ab7cc507030e1402b7bccd5183e03ec4f756f58cd6135ab79c6ef22f15bc63448d92addf082417f56ed876e1042b75c317233d5ba637b9324adcf159ca5e56e58d4a181ab71d6ab05ad5b861b2838aadbf12a42538cf0adbb160c37856db90b65502b6cc4a10dee0a6c32856d78d161a3462b56d5a80a1b4ab69c3652afe5502b68c69728713f663458575095a3f6436855978ace565aaf4c4a92bd15b3e25484ad1ab55b363168b6e8e17159c38556cb94665b2628f8d84ad8b145cb6256c78a62285ab62c53114455b0eace96c18a2e355ab5fc6a30cea52262e09488a4870f9492156638b86598ab5ec5111b155aee2ba8b60a62f15d498b56b98a3e28e2b5bc3df09b95ad62549317908a210c3fd90d3262e151ab59d28b17615ac618591e8ad5f127c8c751e98dea47a2b56c5170a462d4a50fc5170a62287ab55c1e103de00a2b54c29f0d1a209ab53c321233d11262048448acc31a9cb3056a18dce5a82b52c1890de15a8e8a0916aa38302ac8e056a18c7e56b2b4fc52b0a222882b4ec68d0d26362a9cbd397099d59beb37878aad3712b42ba8546a7574eac2675699812e20242bd56978d1612b42ba8fd90da95a5614f80d505895a4e2da8838ad23195c2a3568f863a1acab46c3270d655a2ea5e9689a2aa4fa2b43c56d0ade287ab10c56d2c415a1618a86b4ad07459cb40c959058959fe18e90f2acfb4ab420a567b808e03cab35d66b1a361464500566dacda34ac2898a06acf314bc69256778a522f22062c0c502310f262608405079159d62608674ace7053c9c3567188aa4b02b37d1410a8d59b62878529144159ae28a852f142159a61ee85daaccf1a24697566587961782b31c20b0c155986188918aacbf0c3498a565d8812560ab2dc5470ace1b7ab2cc6a50812182ab2bc1990721518e0879462a70f12a49c3565583e61782b28d6512a25594e29185270a56281ab28c5250a52350ab27cd6d0a5a349ab26cd6d0a622872b25cc690a4230f2b24c29f0d0e0b9ab23c17921d558f6b1e8ce6ac8b1a0c60356439b3a12a46b554c3a9862f3c5fd852117b9530eb2194c30a5a2f0ab21cbc90a4e2f5ab1ec52d19a558ee6228527186d544e51b8a0d0a42286aa67d63d299e544cb1d5641ac560d0ab1ed6432c8258f2b21cd551ad6146c68f56418a22149c695563f881a1822b1ecd430a1e3622b1dcd5b0a2a3492b1cc6810d0e1a0c63a56378a2e2f12b1ad635136a14645e256358a5e14544dc5633ac662fd42b48beaac6715bc2b68be0ac6314c428b852d140558beb17851f0a6634aab17ca070a362882b16d62d214e166c809562d8b2e1654808562b85720aec014512fa25e5892b14c3750749589e2568c50ac4b1bac1ba86dea30b46148fd5173a2e6151ab11c6a5041a16dc3035177894a19748bb56218ade33c2a03d4070da552ce2ba94b2ac3f15d4a0f561d881a182ab0dc3eb278545de8bb84dcac331ec41c85617a3921132b0ac25127d1522e34e948aac2700a415c948aaa3f12dca8f55ab8dca56aab08c19102dd583e1f885daaab315b4aac560d86ca47bab05c0d1031e5492b04c56d2979581e35285c30ce958162ba856d1b11580e33d85652855580615993d0a9fb065ca7e55ff8aea3612afec671068557ee28d8d84abf3032c8a855f78b7a078c2ee55f58972157426b55f38b7a079c2ee55f18d4619d2af7c04708f145b63a9916cabdb032c9a555eb832e4ee298bd187029e4c5aaf4c4ad16a51c1e38386aeabcf18bcaf2c2850ca1578e159834aabc30d9493a5547aa8e1402aefc4a71b01577614b923cabb701441fc55d9832e5492aebc52318c95756379864aaba7034c4e255d18cc2198c30252eb8ac64baaae7c4f31e51573625185a8ab9715bc368481d903a210aae4c69124ad571e14f86910e0557162918bf8a60f17842ee83f5260d46061ad9180ab8733a4ae0c62d166556fe1428652ab7b149caddc523156d56e69f48251071556de34c9174ab6b088488d55b381aa260aad8c6a308121402ad7c197031e26f2ad6c49f0c9556ae34a86daab53075c58b55898d065622ad3c2850c9d56960d685aaab47075c9f4c29f05850f161e293e8ab431bb4325559fa8621824109864eab3b14442918d84ab37148c6d8559984321932acbc18d0b5956561a682b306e20d12ac5c29f2b15564e24686faab230a14133552586ca5492ac7c7550f6e065c1a891210686053c1ad92c3071e01ec142826aab1b1a1467d558b839e0b0a897c66d225d562630886aeab0f) (ReplayFast.packedGroup 6 0x13c06f8028b0b703fc175537fa6fe1b52c2cc6730cda1412c2ad855134a148c4cf585796b62ddc29289aab0ab14c42958b568e8f15ec0ab87471009614e65f836b18c961462b28478b09f176c230975ab09b16fc303584b8d8a1362c24c1a7308f0ddc1d0583986a660e2c22caa711de2a9cc24884321a621143c68ae90d02611c5729845152a0d34c2586d306b61bd414d92d5074607c41858a6b2b162a02c25c62f26796116c238ae5154e6124422878d25aa073c0f89844b08f611c553512d86aa0a6c37a8317225a5baac23c29b0dea611c57486813092210c869864d0c5e1b4c1ad984b0c5a295ac25c29b0dea0d54c1b83a306162a040bb939f152a08ec1a3584795d2611c572861130862b9ac23cae90d02612442190d3108a1e3437a829b25aa19340e781f10c5e29ac36991ed05860d6cc238a94b093610c57386f5053623bc57491fb0c2a493c55b5847869a0a7c1d1830b150161168f68a6ab0871bd414d93a4b0830d341a38177074d60fe1d1983d82f60eaac1dc30522f960e618292a4b06f0d5414c86f5074d60d615292c306ba1d348ed8332b0670144baf4eaf814602ac75750bf8d1a42fac18c5431fd960be2f785e921214e36346938d22d160b627d84f7039148ae02a922aaf5b00b405881650142055cbd68062b05713acbbe53fd89124ff2c14c47d09da4ff2c13c48307620ffac12c4412561608e0588156b04308fc0e586248e6300b4398581f875a106cc0ec4cd07a1606e2dc8626b03318f43265807b00e1ec2c0bc63d0c4d52362ae948cb02b16fc96d58138d164e348f758118c5e6022c07d15523ed6036a02976ca7c70a949f1580b8c4e08c49654851891606cc428580988aa1892c03c7a3300160160a8920cb00703648a8580185420ccabffc56509ad5ff6190814a823f047c08e8ebaaff70a8438157f98aba1b1abfbc6e727dd5fd6152835d05cd5fce37a82990c994b3e1a892ceafe34b6c11d95fcafdf0d5c155830905b11dbe0d9876f2921002623e8008afdb0474bbe56298dd658a2b75c3532dd5490e2b29242afd71bb4927547d86a251f2a2dc09d28b542ee2ad90baaf030d3cbc053b18ac24ec2a4cc69b0dde5a1290dc12124351e2602b8788a86b034ca4c53f780ae50d2428c5ef10a24fda2d7c4310062018a002c123001210948899229002e00142d7537580ea4dd2b0cc04322e1540ea8191f6a6ef094c9bb9618afd30a5c0f4822eafcf15842d857e5808201c246ac35711a95a96b529192afc7176cafb83dcafc303648fb57df86ae1b1abeed1892fb744dc8fb57d981965252bebd2e90d5d5f5637486c6afa71ba445c5629869a58a2b40d6812ed95f46037810f02915f3e2b69168af9b0454a1757cb822a103c28357c9822a0bfabe3c2fd042a0c0abe2d74f2eb90bce1798674af87041c17f57c1844a446abdfc10f261e19cc99f57bd8cd619b406457bb87ea5952bdcc6a5041a58721f1c5bb07c6176abdbc3f72ca95ed610c8302af670be410985dd2f6319c433482fcaf5f08240e657ad8e8e1c3ab78c6812de15eae29385111a6518063008674af5312a426757a78ace16aabd2c361138d5e8e353810f0a0d5e861db974eaf3f1a94305579d821a052ab1dd63b2c955e6e02780f2acf35814b3c8d9caee35dc468c571786ca2e1ab3ac6a72ce950f6a1e9716aa5b0d84a9691ecae0b5c14288852719a942ee2bf80f6a0d341a475990bb1cfd5e668d280dcaf2f18ec31357958cb21b52a86c6a32a195e4e86f9788af23060c0c48344af1f1afc3264b0f86ca0d84587578d86c20cca9e7d74f279d5e2e1ae8b9aaf131824b7f9238a79f12fc9e7563fadfe58fabc3c5b9286218ec9b28626af0b0d6c86a578380a2176aa60c03729815e0615682d8aebf0ee401447ab8f5632442938c9e8f57148cbaf46378c6e1eb43d5577f81fe003c3e8577d815e03fabbdc52313bd589eb138c5aac7758ec29697628f1f1e3c1615779830e0512bbbc7a310721504199577586b64cfab78d43d2de15dce08b82fea65b1a34996577199a20d7463b576f8a12533abb6c36107195dae4ac91ecaed316e431581bd2eb55d9e15593cead9f30942b68c26abbf5b3caef8d62aecb02d4a3950bfa7d242fc9965763986230dc2918c3caec31a94ba78674ad0f5c9cb43563186c23032b17d6312c5d5d7e2968c8aaebb1a9ca86575b847e18aabaccb490a462d0ababc2af056200a2ba7c2b52e9d5d565a78b770a422d6aba9c18702955d465bc8b710ad22da2ba7c2b700515d36ba68a010a62347aba6c52b0a46281aba5c6d10dae1a2466683611a295a1e643836b1859420e841859b2011484e90982feacf315bc6c05651aa325a1aa89d6512a2659e46b5571186c21b549038334adfb5bf4b88574987ba5d1e35384c3056e19d283fd07f21560e2481157378da65d1c36857358ace53bab27d7372e6a593aba3d54106c230542b68c12ae8b1b5c9b38da70ada36caba1c6a723155d0665391ed17bd5cfe08782f8ae7b19cc17d54c786c2531c19a573b86c20d94608564bac96312ab9cc523181d58f6b1e8cdf19da1484685563dac7a149c2918cd8ae6f35446bc85211b6d5cd629385231a895c96aa097250da55cce1b08330ae630d744f656879aaa15d46af566bad0e28ac2ba8a20a99b5334b35572f94625cb62b48a28ae57)))) (q (q (ReplayFast.packedGroup 6 0x189aad5c2312b21519e375835506f24b22a24d2bb288f060c2a85443846e4482a20c0cb264d4f1ebe28028a7331a7c2c786dea53f089c114806f06514a4634e86410c0d401e05280a1200d496e25b97a2a3fb19ecbfc5145ab5606248a247d58ada507a1e9c3af08ae1f541e9439d896e4c9c26b804f073947ce25b930ea17b4ca42b09081809e135a81cc36b054a0cc27d4c23b03060d1a12fc5bf2f2d094e7d4825304bd40c63c2828ca04f0c1c9524fe589424aaa7e4c63b25713ea60b5825e9dc342042f5904e9dbf09fc1024ec78cd65cf2755c6a32cc6617c0144e8b9a2e32141b58c2a9d0f13b4bf64e8381521cb23acd0cb06ba47ca38fc30b041a089a37cc56d21a64504b4886d0872b159426f4393a80a4ee2147c32321e9097e7a581651e85094e0b48fde834b00bc031407f8ac219ec9e698931d0e06940d0807f0df2094a0d0c12f217901fe12f81a50ac21bdc741828f3126164c33d8387006a01fc124811b009e1b1c1ca8353069a03b4011823f025e3b4a03fc09b034201fa12fc1a51d0e0a3cc4983870b260e4c12f818d0ac21bdc2d598950df33a0c0d2811b009e1bdc2b0867b05a603b4011986f1fca4f5c9e386c6872704bc0928e9284bf097c129c12f04a5097e04d91fd03431c7c3ae81a084a7049474741a5831a026cc49828f1d063a1c1c38593034a1d6c3ac871b1fca409c7d4867b0ac21bdc2d587570e22060c37c829b009e4c949e682532ffa25e492f825f1d7e10a481c425f848a510c214903084a7158433d93cd0dee4c94363818d0136624c1478e831d0e0e1c2c981a50eb61d6438d8fe5204e3ea42d587570e224f5c0c186f90536013c74583930642437c04d897904be094c7554e8b829603b4011823e9d0b008c07646f9a7ae0a6c01a807f048247f40398fc91d163a147538ee11dbe437c05a83b10df23b1a7e4ce9308523f227d4c5610dee06342d58fa90b0a521a902c0b501fd409e1478fa91d0e0634c4997fd13053f962b086f7031a11842d84fa98ac23dfe0c693309d573ec481b8fe5240a409a745c03500c13a1e2b086f7031a061c2d54e85806a47f4a20807e9d073a0c095809b31260a3c74184c90b260e1cc4c8e85031a1bdc0d2875b0e6651842b085ab1efe061c7454e858b260e1c04d8e8300660a3c094946703493a0e0c686f70ac216c437b809b31260a3c0c697791d0a3a0c01583870b26068492d875a9d074ca40c68e87030e4a7c73b81251d0611044c14e878ac216aa742c18d0dee3dfc9948417290e026cc49828f070e164c0d087590e363a147d48e829d0b0e1c04d828f0b26624c994818d2ef23aac0d087590fa64a447428187253d3a16743846109123a141d89334a5230e1c04d828f0b264a4294fce77024a13b44c3529183421d6438d8fa980560202755c417290e3aaa7bfc5611d593a8e122827105150a3e2b086f731420a3cc4981671d4606342d583870b26060c7bf83931f5260949488ea8a53b072411f529182ce10a47fa4fa98306059c75498a7087e3eac015809b28ce511a7bfc5610dee4e62756c1830b553a8e0c6933b0ac21bdc0c685ab051e105c0b5816731263a8c994948703063aae7bf84291cf13a8e0c184d3009e1bdc0c6867b0ac26284147989302ce0e541d38353070e0f7ca2484170b2602b405c80bd1d5a3a8c0928eaa9d5b4464c3090e89d57026c75181a30eb61c4439e80ff09da4a447564ea39d1610a47d44ea189da14d23afc441290d0a3ec5085610dee0634c5285ab009e059c04d9893070e164c2648183264a3a841478441030e1d7ca23875b0e221fc4c54853509da3ab23afc3871d42059c04d875f1d153a860b3811b01da02e4c53428f81360e1c2c9828f0ebf628cc54439d81724a72147c6f70ac2026cc498167031a62942d5867b27ae060c9e686c7070e164c755835b03461d7c382828f073a0e847538245049e3a9475090df253e3a8c745955706420b8c4e5439d8cf60e72147c28f073b0e74754428f851e3a9a755ceab07263aa2c54c02b00c5629e09781251d1562960c6809b312605ac0b386f7070e15842c985ab030639e4015812f00c6628e389875d03455de637b85612ef216aac50c18d0dee5f9ac4fc2a50665627603b80751e81626e2ec986eb13302bcc4c523b804e009491d5899823a05ac0199799034548ee15e91e481fb48ec07e589782ce00d404058938ac21bdc0c69893064216ac14d989583120e82c49c7290b611c863e18720b1232b9c4c781991555623e55f8ab70ada2ad2c46c6ef0b6149ce0549272a24b010489253f9808203ca427cdad1ade148c6dc482b877e10523e6c5e927f21dc4415861888031f3420080130032213aac9c2712b25622ec458199032e261ac45c9f303222a8a4c9c9931a1a27fc0c88aae9327264c575818f1471264e0cc819713254a262109288b113015c02c82eab10f0d5414a8266b10b18442fa58838e52194a37fc73d0dfe12bcbbe5881864247a2c3fc45d257561f62ad85810aa561ee09a987981720462c3bc10f029561d60d49330b0e71614282587188f61252c37c05103f161b633885dc877b0c6c1de586baeae00a406f82d8abab128caea5869896e6192c33c34f05b9619620496f8b0c71a941069212b0c316fc33a585f8b82102c305585d83e24b521dec1f12bee43b42ee82db077a) (q (ReplayFast.packedGroup 6 0x4952151c3612daa5db2066c2a3019a0b12c2dc361300e5db2756cddd1d5a399a908d211105d50662b39312a2ff1aec3294ead884a3982721c17b267d284e40c94190cb6175a4c7c68723ae4fa24c3c7c50fd92536b528a348b1f45fcc1343798476253206bce430cf6035c75698a50a6614c41bc80d115624ccc56243798cf619f45e1933317ad035e72189870cf619f42c78677131e035c4db93f530b5035e721858f130e263c06c98a501ae19ec33e867927c262b450a852d1402619450c8379315e284c33086650b16045c28258af8cf6287450a856d1cd239040c498af1c46065c4f8437981b21aec33d939906b60de44f8915923fe56224c7c67b0cfa19e49f08677130a2644a4b897b099a132cc32898f0b6a1a0c3579437108a0b0440c85d681af390c4c3867d0cf619e49f0867701ae132c75698b901b22644a4b897d0d0e0a7cc329437131d62e6756867d0cee4fd44bd985b937a4ccca1a4ead8cee19f429580d501a629c206bce43130e19ec33e858f0cce1b0cc528ead01ae26dc5c681210a6204ac5eb8e0f1c4605ec0bf92a3068a39645ef836b17413ab6c52867b130a0484298812b158a19ec53d86670d86383c711817f02f64a8c1a28e59159a0dac54740d79c86629433d867d0cf24f842c7867701a2273475683293172035c500852d142a377421d84a11ccd035e2c78e430cfa19ec33c93e1314a034406b80cd3172105c14f86870cf63774033870d236a1abc8ec8843039e075c3cb899f30b60a540fd8228b17319ec36186bb044a088c71781d7133e09bc927803e9d5b163c72749878cf619f44c38ead0a562b040688bd2b08b611457558619a3e036455b57ab82a22f1abcbc7c50f7548ce23f9232aef316d4ae356a78cf219dc33e8c0101b22bba2d7c0a50b5d3ab633b867d2f2d390e36086c31c865a9cc3a8eacad4f06b4b534ead9c8662e4c308e430d82199c36186bb2ef20d140d48eacaef319dc33e979730c2198435d977925b25eaabbcc67b2e0a6184c5e83111c8a0d84bbc58bd8cf65c142c7973b1cb15eae33b867b1b2e5eac6ae58619c861b0435d81a9031216aabcbcbe90cee19ecc304e438b1e5e5c72158938d0e5f5a721c67b0cee533c06586c31c825a9c711963d0cc21994c49810d1c8614141c481891cb15e5e2c7811b082e01bc6ee802d00ce1c348da979702f25df4707579780de163c71180cb028a04340c38e690b2e5e5ac5dc67d0cee19eca6186792eaa075ca70cd7129c236bac4ac5273179617e6b580d915d138cec4a8d249c2734fca708d208b1f617c0e18e13317638ccc5f867d0cee19eca6180cb0cf219843618665021a390428281472d4e159c2c783112c7a593ca4997630ba25a2ac49c10d312639041128146b17f19e433d85270c2e62f62968d66b177384cc2f98b98d821aecc5ac1a93161384ec2f81c31c6619ec709974d315b1284c5658b394022f0c0688ab0b15b1b0435d964b8b4e05f42d84e138cf219ec2938e129c6719dc33d98ad084e10cc71998b32a2538cec598e329ca701149114e338196198433b867b0cca624c03598b5316e62ecc5c8505028e3824188821d2c9638cc17181891ca562ee0a18e46b17304ec72358b78cf219ec91158b58cc21994283813b1c9162ce36086bb094216142d358b18b0a16aac56c6770cf619f46928bcf312b036455e4e138a66185c50b41c3b0be6254c328e2b0d82198433386c30d7619dc33e866503864cccb7c8e41315a06c47098505022e06140bf9399315e0d1407b83291c36393472289932e4e5c7a709ce410cc2199c33b867d09fa060c0c48303315e0ca47028e311c8a384c090839eb15f1b0c35d91eab15b390433086652df2101406586670d861aecc5784fd030606240648303315962be72086610cca5be420286c30d76141408b8185022662b601498a5099a61bc22091eb315d61be03696c787d2114a720c6610cca05f40bc850483876194715986f038662b2715c6791c564ccc2958523314618445194e2b8cf219ec99985f70c225b1c6b345f79ad214c450c41c3837608241fd81fb0cf21aec33b867b0cfa38ac5ee8d71189635d450d829f0b6a1a44090812d05d61e749998823038617dc2e9862f1b9611143254e2b899a4ccc0e1c1bb0386082433c86bb0cee19ec33e8e2b0882110c32982970432615c6e88e27025a38f64e181d7147938ae36186770cf638f471598af0536099c720824330ad62be33b867d0652391ac56d8650cc2199c35d86650422045c282818931574cfcc53c219249d629633b867b0cfa2f7450d80d11595628e291852b1469628656580d514e16196330866530c95f4618897d0b1330d949c658938cc2199408698930a096256c2f86610cca62540868504b12b61bc03780cb09fa624e0be8144b0df199433096f8b0bf19dc33d867d30be2fa4c30cd5b01b22b5ac2fc67d30be149cc308bc501b22acac30d85f0a56148cc30986f26662882c37c1a92f2d618629186c126625e5ac2fc6790d7619ec6ab86170c22346c6ac981f893e5ff631d864aa6671b0435d84a326664cc2bfcc52b1445261e33d867d1372261c06c8a10af8b00ecc0f57978cf619f45688be301b23552bbcc67b0cfa2e8c54880d919355cbeb35972f14715cf63528302ad2316fc3134317862e47a2897c17d02ee44bab31c5bf0c82) (ReplayFast.packedGroup 6 0x51fc01181b122523a4446a82d705b6021c36280cb01de046c086806f029608bc0c6817d02ee06a4142864701ee3b0413d4ec5ad0e5dc2760cec11d8a3b5eb438ed706c2638c1b297389daf5ca42918ed5984e0dac6404ec59d8a1ec440f8391185e344c7458d190d0e3b4e2da98849d833b0476287b1071e3b466778d0d0a463462762c74f0c5a3694665918915e13b067608ec310b21d3c3168cff155246246414ec3ae8a58e43694ec1871e1ebc31690d32aea5cda13dce7f1d5e2c3c1c78ee30f5e63e48698f5f2a8209ea757cb851d4b2de42918b5c9d23180c39c98a721a139f6308939e9ce3049c096812f1ee5200e1df97570cfa045cbb393cf267e5d7427b8309060a4bac0d7816303150fbe2ee85db07de51fc10a8eae8eeb180c415928b21a11b361a8957282ab39f476c8ed51d2239c47528edb013e05a42ca880302aa2a9c36682a284f709ec9b48775014a026479c477580aa4e1479d8f2f1e721dd479b427b8e761d0c88991cf0fbe1c4c119808d012a09ec0d2849520890cb6196824904863cca196cf31048a3ec211ac27b0e76444c8e78713046a0694c54832d1e791c6602a87191f823e9c7e28fc71f7e09d403a847f0e451c6605180a51f99070e30187391056138486883bf0e32061c0be84f709f6127c92782190436052c22983e91d4e4b9c01191912f36070a38cc7390c06434438c924e9d7f148c5dc852301b22a9a74acced155a03645df4e7f96662ce42918b3e9ceb6154c2b482faa2e287238cc6030e7220ac10c8719022e616499f471984361ce430190d10c8e114c10c821310561874973801f00460714234871901ea3a6a38cc4e1082e03cc0e1871926da13fc33a47198e323e7478e8e7f1f1a3e4c7ba80a50492049c9c247198e323d74836906f1da600cc2ca92328e3320bc7748ee31d823a5473a8eeb04f600e402b8249013e11fc38c482f805a04b4033870d0e1e46d438d977d1e6a3ecc124882e838737dc0e18e4e9d5f045c753d74f267d3a6e08681489d333a6474d8a5101aa291a74dc0d101a62c0274cc99f12f203644ca4e93822e4f22747c6e727311ce63018739082a25d61e1862a8e73180cc5586bf0c8a190c315866f0ce219a41e181c7081e08441708117267e5f1c10e826720ea3a3c749907b12ea40cc7da9043207614140c181270e723fa24bac41709c200bc0328fcb0e1a1dcc8da8e9912ea4da47e14e99a00a05f48834e939dae3a6474d8ec29d1f105c1e186690ce219bc27080791d1e3a9c74980571d363b4476c8ed508f602ac13a850528f6477c0be81830b3602d474f4e9b89c206d47578e9b27da1cec8e789751dba09ec75ec32d04693abe0c191069d273a4c7484ea7805e3a9c052847b25a20192753cea701463d9c83c9007232a012c0bb98dc9d4f00bc0328ea710ae3abc13d90769d4f1c54382870d236a3a9c83590731f8a05f40c1883b27da3f72757c02f00ca1c343b981b51d5e215c11a81831fe13a3e20b8e8f26d63afc75e8fb7206a411481e85050306049c39c8fea9d7b01e423d8ebc9d7f3afc8168275205d3afe138827b206d3af602a87229d1f01e475f8ebd1d1e3b14138805720fb11eca7f50758796114a757c05500ca215c386907d20ee09ec9b94ea780f241ac83a90730146121413a922a9d373a9c75788569d273a4cc7f8e9aa0f7028c052907a8eeb11fc3ba58ff8156215ac55c6030c5619c41e181c7081e084408b98aa9f970284032870d0ee646d4c7f8fcb12ea3f0ac7fc123020163f6053885692e70eb44b958fb89da0402944c47d251163e604c9384b1ef011c07a5471a8e21f62c7ac04f01e963ce14092369cc706cc1cf4e3b814a10ec24c922500c538d671a85e90bd6398a71ace3b0bce38d28d6d1ad092962de02598b6b1e33ab4211843d1bad63be1dc83f8b09b18ecc2658eda3724fdcc75c01707fd63a60d485a8af4b06a42d555d3af4a2722a8bd5172ba629cac73c297039e51f2c72c9970c5a274ac71c36106ca3052c6bc62d166163462e98d20ac630d94b1857c1989a329c1ae8cee9fdf32cc62c835d19f50a3e376913d051e128433598e2851f1bb414786ed0cee639436386530c9618ec87a913d04321a6434d867f0cda5f04c6b862f050a159ca05818931ce156c0c1979131d263446a78c3f19322afc69e835d02a23fbc7fd58e999c2335463c8a9f19ae05447ec58e78dda19dcc7286c7227a157c88658e58dda44f40be866b0d8a6234c71d10d31c3060cc3f58d18da26384c68885eb1c33034a048c78b1bf2f248fb8c90accf1a2cb3356858d365a12c6ec0c900514c9699280f0b1b75aac16d58d98c5a2c4abe0c6ed0c9618ecc6b86532f8243d2c6bc41309f644f2c6ac197231157c625b95f0b1a71af423a58d18f6e4822c67c3eb25510e4e1c994bcb19b0a5c0fc58cb8dce56b27c5c249048a3e2ac64c2970c99631e8a1854ab18b0a6c91e4ff386d63fca7f7cff70bd63fbab40c2a12d013c162f58f049ce70acc8904e6fb18a39bc1218e72b18b09141248ebeb18708a4a188210b1833c542e98f20b17f059c0cf58bd8d7a1ac2c5cc3552591181634e863f0b7e1812c57c6bf2991096e35f863d04b6605ac52c20d052e089c1148311007e09bc35f93a4a8bb15941f8945d263161960c0834883ef0fdc0fb56d586ae07a413352558b12))) (q (ReplayFast.packedGroup 6 0x46c403a8f1102fe06043b942f585021d9a032c3bf011a3c5c86891190bc611847908031086e019438691af239a3c642df86210c0d023e0478b751e5a15cc7948489090a3c8c79282f5082e18ec86842f596ea3cb404785731e52122479182f50e1a18e40344573811a3c5c0c3818902fa3c3c2b98f1e96eb023c04a808d1e2e1234794818703121dce7378f1e840b02540468f170bd612241028f29030e0624787874585c63c7a17ad1af236a02540468f1705ea178c8e68203040a3c6400a87451e1e0b8c78f817b03123c4c79c8f288e8b061c794848506c7188479242f5a36a1dcc047808d1e2e0d8c78f82f51e52061c0be8f0f0ae7529c789436382f606140c081891e263c3c9668f2924521214270882b1e490bd60478095011a3c5c2428f251cde05fc78886211e3206dc75e408d9dba18e479d808d014e028c145cf131e6639b2046cf731e3a087410a8e6d1e2a01545ba8f5f0e2a3ca438285731e3e09d49b98f25011a3c3c0bc8f13071252847b38f190c423cb2046cf1d043a15cc78f82751cda2dd438a87051ebe3ca4388805505ea085478a8f730e8a46d40468f3d1e5a3c4c0bb8363259a0a2ca3782431e46435c78c45739ee646d417a818503023dd478792cd1e46023407f8f2d1d824b9a1b1c17902ee05ec7458f0f1e224b3478f836306ba03fc03a81590ae61c9a7bac1850302062478792cd28de3ca27b9c70d16ea3b727b3c27705212dd67958f3b014649ba17acb7505e93cc60308067014a10dc2158f271e4243a479142f59e2a0bd479d4e8b82f205dc787924d1e210bd67988e6d005e0b8405180610e1a46d41808f1d05ea3c3c8e28f3d1d163c42180c17b030a060478983011e1d3d7e0c4817d1e7a3c4a7a7c6391cda3ccc78981251e1e3c740bf821d044a088c7888f171e363c5403a805904fe0e240538251233118e69a8812f02f23c4a046c63902f63c4c04681231dbb3cc473646399e6239b431c80751e2205dc78981231e7918e67368f1f05063b740918f1d1e26086410a817d1e363cac78a8f29014600bc24686cf27d648ac405842b086e10f431c8f231e423c9c2f190e89dbb39b478f82831e7a3c4c0bb817d1e223ca42468f4f005e3c541098edd01463c6a7a7c17d1e52123414180572362028c79dcf3b1e35023679881891e5212340c08f111cda02840468f3686030c047884f3d9cda028478f8f3b1e3620ec3c28b750e22487c78a4f3b84323c7276ec0751dba4872046ce6d011a0a0c13b8f1f1e3605ec0c2818103123c4c78792cd1e52048c1098f15005e018438691b51e7313ac9144f3789d64dd2760cf370c063b047914f3789c2009c20a84ed1e453b760178edc9e6b11ec1d784569e67081c798c21d1e39081e1038f169db70ebca41420782f63c7c0bc827f02fa05dc7878f2905c64b349578741233a516476d410380ae0b8c081872723be1dac00a82068207003c00881029e5f1f7c9444eeb88fe489a771c01f004e072cc16976108293b7678e82151e291db63b69113020203fc17192cd03023c7a76dce7d1e293b663ed87d70e7a5dfa76bd2ad21c13b4e1df90e09d8747949624ec18312573a759c0a500c93abe78d8ea7844a3c723bec27d04661df431a4e8b82ee3c4a73fc10b05f91d9e2f4876731e539f61118f1c8ecf000c00887669cdf3c3c9a891aa9a274a141014b75842a3c724bad30d30011dd635086e706fe4b6239cd51303875d34b2985330a5a28520aac60302aa1054415897482ab1ce40aa818902f656dcae681c28e73180c8688975081d070e20281c30e72130c3ba820900511dd624f986e8e7305540c48e93038513fe36986812e89070e31e81c287df14ac2988d6684a70a5cb6a41c5ab12207476941c3893e05540c092e7038a070c0e386030c56008c00f947f030a05ec3298219052e0a6c10d838522221dd407a80871d360fbc12993a287df41a4178c9851316148c4c841c38d7e1bd492941558c061ce41df90d1105656dc747861d07de070c35d86bd0d7e1bd437986450c86055408b936d09fe464497341558c06187441590d1077e3a9c0aa82f12eba082410e96c7005113dea7a8d10846b33a41b08ca082ab180c753821504ce20ac1df862f25ce007c0d8821d2c82055411a818b029e13dc597c32d165e18b45a04b739d16333c1ae8c74968331c4689835d19952cbe3168b0f8e3230a41b58c828e330d941b08c1689f73a2c1b28361183113deb1684f70e3255ec27d47198c5a36c227dc6d310b2216c3d1884709f6479c65f8cc32b12330227dcc6518d2562463344f796362cac5bc8b7716e639f45ba432d865a2c44591836b16810cb65878b2106ba2cba11ac4f709f646420aac267105613848688417031a05f40bb80f7251606bc08d813f010e055473f8eaf1dae55fc7614155846a05547b3871900d21c348da977d01fe02d47bd4235865a39bc7a78f67046a5df407f8f8b259927fe4ff88029d4f180c41590d1077e3acc2218ea728fe099c76049ffae6227fa760d1c908f13a9e0368ea69d67180c41590d1077e3a44b638ea69d2351fc11741c38c061ce4868882b2516070a401d5d313b109ee75981271f59070e30187391056070c13d801f04220c1c08b82ab267d09ee3018739077e43444158e8f0c3a0fbc0e194ad09c256dc20b862f07f607ecbab880325ce) (q (ReplayFast.packedGroup 6 0x436a45cc6f311713b7e0f595429dbb0d74760c18f31250f76bf195f725e60f74b2a4ebda7d24554aa04eb382160acca8e4eaf8c766052755c3f309b53a9e35e84789d170d4cc1c804d307539be155830901ca0b6a4ffc2ab06124c52205c4b7264e496c26b80e701c2102cba7948a92c7258c4ff86831b3639bc8c94e7d84620cc2737c68713fe316c1c189629cdb35f43168b5e93ff258c4ff867f0dd2161c36d49638d0a1a0c34386810cfe367c6c18c631b52258c518810f041a436418885072e860be4205974f00d605ec0a54e3b8d7e1b14c5a4b7585560c24ba149ff8d061a0431e863b1b51258e34086831b521a1c631820d0d0a360c33f85330a5634f46b28409096e42f4a0681151d5520f61ab81e9204d20ee012802101d920d606980d514d5200e4018ac301a22f52401c0d301aa29a23bfd4750efe14ac2988d548bef628c2fb477fa8ea1dfc6c44789893a43e23bfd4750a4a356a1d2c6c507491dce3b98a371436143451347738ee65a7c50a47738a46532a13dc66b0ce60bf20d0c1a104f51dc625b95508edb157c3b3425784ae1dfc16147678cfa5f7a3b2c3e507291d2e97a84da8e8b0c6cbf44741895a4c5a31cc73301b9180617484eb22d117ee81c91e7046615f63a581568ae718b45bc4491847618aa201c45d0c5507d60fa80eb05b9100635e808708ed0bee338866905f50e7e17c817f2bc50d8e0f694308603200c4ff836506d6276a17ac35330750a461569866851716642be42078a2e148c6714201806210c475940138eca1c52003c47d024a10842768007002663b2003c125084213b400341a396ea03fa081c2e3040103f62fd8600812f1b6c3348624811b165423f8e3a80cb02840978062800f4fdc1ff4003811a3c5c0038f270516000c0818e6d1e663c4c0328f29030e06240c18f0f1e3e3c44966827f05c601d404b8789092203f204bc0651e52061c78781031cda3ccc0928f1280cb040c7368003082e001c7938065023601c40228f21085e3caa032c0071e4e040c7368f331e26166423f828b011a3c5c02c80651e1e06140bf8f1f1e2209fc03a80970eba0c040d14065800e3c9c23f8003082e0a2c0328f23011a3c5c10381811e3e09fc17182f50bc6104c86884e11e4a01e44b14207820639b40468f17040e09cc75742079e22001c793847f05163cda081c003000e10ec7934003800e3c9c145800308fe3ca408185731cd9040e0468f17000e3c9c001847f1e52062478f81871e1e0b8c0be8f1303064b34145859b024a03f618080fc8007001c793828b040e3c4c0018f1f030a06040c48f0f259a3ca409284eb01fe1d0c3ef883c8007001c793828b0522000c7368103040e3c4c0468f1700b209fc04b875d05ea3c3c0c38f290b320c047a781a286030e2475742f5811a3c5c0038f270516040c13f91b68207001c793828b011a3c5c03a80911e2205fc0c081831e1e3c7c79484eb0205000e1038f13000e3c9c145808d1e2e0bd403a8003001e3c440bf81811e1e3c7c09194a325690bd61038f13000e3c9c1458291011a3c5c2b992371e5209fc78f877300d21c5c3ef94be840f001c793828b0522023478b820702ee05ec7368f111e3e01d413f923685170294054828a8523178c0328f23000e3c9c0468f1705ea39b47998f130602110c7958f210bd2166c7968291000e3c9c0468f1700b20d8c878808d1e2e09e43108f1886c7001c7938f25075e51c4249430180ca3c8c003840f21a20edc23942f585ea023478b827f03fe3c7c3b98b7506010bd631c8f2b05ea000c3b3429180ee01e41b18f1880cb0a44032420588324a1a032c0071e4e019478781791e26061c79485990b52081421084e7140e04346954291800e3c9c0328f0f02fe3c4403a808d1e2e01640bc8f130152061478f827f030e3ca420b8eea840b019478781851e3e001c793847d1e9d01960038f2708fa023478b84ed00ca3c4c103817702f639b47888f1f014a20d2032c0071e4e02a40328f2f0e850196092808d1e2e63ec7ba8744800f019478d80071d4e39b2032cf2b000e39b47998f13011a3c5c13980a700ca105c22284471e463c842f583ad0802081424487711e521f3c0c3840309da3c3a047c2e3292101960038e6d1e663c4c053808d1e2e09cc79580591cfa3c5403281b3011e1ca403898c10bc200844978a0905221e143c0876b0fa2080c10285e321ca3c8a148cf13014e023478b82730522063c55c408f811a3c5c0038e6d1e5639f478a81b3050a089c7998f13014e09cc02c811b02763c3c047878510763c7c0c081891e223ca403a84eb0e4e1db4102848504063c8c79285e321a1023e0468f1704e61cf43b5820104060b8c2f185eb1e3e3c8c0c08413259a138407f40659e56001c7368065011e50c487484271e45023e02284271e46521c1db94a880cb3cac2198f20800f3cac0468f1700ca0284789817902ee05ec7878f111e3e0b8c31c8e8b073e1d048898007233a1c4c79885e31dbd0196047808d1e2e019479185eb0856100413f8f1f0ee63dd45bad1a900d1019631c80648ee705ec0c28f1302463c3a032c0651e4a01e404782f5811a3c5c2b98f29087e01a43868711236a4dc478f818503023c3c27592cd01fd01960468f17011e019420b84411e4200c417a8f2d0ece09cc3238f1a8ecf18e40468f1700b2) (ReplayFast.packedGroup 6 0x161436286bf0b56169ca4f835706a20d5436182412e964c5c078966d02f205ec2849859220e5d9ca1d84a32e8a0544a1a8f7d0d4e59d4181820d081d3df61948f7caecf276c295943b21ed4c5e98b835506a20d5ca4f85852e961b1435f85ab031a0904bb397452ee243dc5df8e9523121d4489a97e0aee3149c63c8bb12a3b054406c951caecf161435f86c52ebb128c2d3574b8d8a1afc2d3943b2e96340aba6c6b11a0559be0a8966eae97149c2518cd6ae8b2ab42938a9eacdf59bc8fb53e582a212a49f2989eae7f05447d95739810a0fa43c4573181b23292b85d6fb07265c065c38a7501b2303ab7dcbaf153a036465356f197362a2406c8c4ca483566c92041eb83be07ac014559bab362abc1b58a76ad8f5b1ca6589b0adab119431246038c06128c20756c781a2034c5d056b7896e226a8b9c16f0ea21d3489a914122e55a7e25b90eb11355a360c697a68e03029c38052e9831e4ba2380c331036a1c02b36c6c50d7e554ab34d6693142034c0688bdcacd3286c4c880d91385594ebc58baeac8f2e748f38b88ac53032cbe8560781a220baae6d1352b99518e8c89462a40f506c903944cabe30a1413455d386c2573ebca978cab9b3a548fb8bbea85b0284a1655cb86ba627aacdc36106ba2a22abfc1972ed955ee7c3811f1f5d55ce33882b72cd155be344954d832e0a8aaa3c6bf29d555163629470aa5f1234406551dafb64692a89c62f1f8953d61e594e4a99b329c2918cd0a997532c54780d512fd532e06c80d113bd52fe2b380f92719401e1ae82a5200e52f2a3dc0d928f5527e2c5903ca8e312fc2c49471293d52be31794ad850a1932a54c29f06ca4cb4a04838d22620b14a53d7ed014e09cc8e154a5a81a4c9a281c4bf01ee05fc28142ef85de0e12a51d80f283552860b2976ca91743a4a17547b832e5a025a0d59b1ae52c3e5878b40a8eb1afc35852dfa9b24b7ca2654718d3e05fc2825467a17615fcaa952558c7a4952a26c3613001511e6508cbf0a46332239fd89f0662481439f91cca87f0daca974fa79f4e155aa1ec0c702c550de1b591eea8671a1c3408c58a84f5b5c3498c76a82f59e46d5540d81c2039c01451df8ac2477a081c27f0205001e0548006a7fb1a2cae54ea38cf657c204ec09d1d453ea61a88fa8a7ef026cc4b4459890611628dbc6f7236d3c9e37a8f2690f30c5443c420588fa08129f6c3270d6d4b6637392d883eb0d5c0fa53d78aca5ada892c13322494f561859466a52316fc94841c18382626a9e7c09931514e8e090982aa73f139c9fe538582ca608a9c0c30d30914dd636496f0a6d71aac9b552f18aba4bc29b9c073313942f625b90bca6e3507cba5521b815e486a8e0c48123814db634194369ecb00747b2536b8d0250f2872d0e52df54cbe2b1932ea6ab0ad4b0353518dda56b2406c80d2ef93a46748822ca2e301348b85335813662fa98bc32727a94c1e0d383a0a5d70504bf250ad813a51324b9c41d12e53c0633594a49df73bec21494329df73bec21a8f009df742b421d8efaa11b505c84652e78ac21bbc2d352d381d24c9a966c35d24554b263cf866b22e94b163cd82e6a56b15bc92952af864258a21a0c3412ade58aa943c63f295d49be07d926ea50b114c92e8450a4df0dac1529812a4a7065c1c9524d81ce0fb426d5237841e0732919c29d107148ae1529148a44f0f6c26b521f8d461024aa3521d8ac64bba8f1c3270d71477e25b907b113546de2b095a4917319ec45c51b18de6158c96951ab82a20d847d951a986aa1bd496451a581b205ba8cccdab02a22bda8c6c07300aa0264a13518b861261ac072917c8dc733bc06c8aae8b1b16348c585550aa2060433586e2a3171af404b515f8c824ae28aac35523d244a60bd919ea1e31174a2484c701de013c02393c4a1cb439428d970aa1cb439428f852b1a354396500851114053556a66966d1a3e285428e8d54a1b701dc8f150d786220c1c078507b8b4e591c2d550798d325a3283bc0fb05d541d60fd9130a0e708f40e642c785420b1a836c151031e0d748c492df313d134633b866b09a250fc35a506b82a2627a822d15f05cd410e1ad989e9cfb0d6c73e503d897e4c4a81dc7e32e0220e281bc597071940d658b917b16cd1c8601b83d10e420202817c5b30caa4e9c313502d880619bcc3f5007a71a216442f878d0f461edc8fb976d24c25e32802c31527013fc61b091ee9fd735446a285171a653fa6907862a800b11f40024fdd825649ca7e6c12b24c93f2e09497ac9f8f034406a8aa09f8b1bb4c644fc38b6a1a3c32f4fc189721174a244fbf86f63a3a7dbc3e70bc13ed69e493c1022a4d527d9d1871f6321647d6c7a30ff646327d3d44702c53e76027954d07f13dee956840c9eeb007c01180ee9ee7008c013930707f13d9e02792809ebf012c9404f4f8dee4f5a79ec63d295d261e244859709ce0ffc4c385349e770d741b58ce09e7304ac93991a524c91cc605887309e6f121499a4f3384125d0a798c0bf2a893c861888f209e5f1364796c673097612f4c6d4f2b86a23ca611d95729e4f0d548fe4f258d7a4ea2791c67d2eae19d2790c6a3041a462cb9f810f0ce63c7e0c485049e3b5cec611426d8c5611a41364f1bacf236da78cc027047d3c5e22e92949e2b16440c491929e2708ec1a8826c9e2315949a74f0f8de6))))) (q (q (q (ReplayFast.packedGroup 6 0x2fd45ef815127ca627c2b387a30b561ec4aa4432f8d0e0d742c9907b0f46432cc4f880314ca29a429384a914c60cbc2d985cb120a29b2401c68702a2059440182a3072654bc8b0471981964ca471d96688c07036c641836706ba0a9435f86c506a2180c9c4943b293e13841ab87191efe0b143c5878d21a61e5c8ed87b12196627ca5c91990d1a5a04b9294bd265a4824246827d024a5d927bfcc0917e629c40a891e70f4e1ea43a9885f2a2e5a34a5e471981b6320c1b3949f0d7e1b149c4943b09c20d5c120870111061c647bf98b1031a56642b3975ca0f71b1435f87b110b20e34b46941a9eff0d745398bf502a2627c3d387531efd220e343835d31261abc0c68845108616ac3d190d30ace627ca0d8a7302a22fd238cc24109c2320c06d83670e021c64343835d054a1afc362938906ae220c29986171f3241eca0d85670b560634bb691610f621ecc856c7a30f361cfc173507b98060d8c6034f99854a216442d87a30f360b9c39f82e8910709042708c8301b60d9c380949f06ae298c5e3906d1c7626d238cc3570c2218549a98bca8e030d741529383058a1e2c3c6879723b61ec4b24989f071a0e2c13980b5024a029c8e180fe86cf1afc3628367096e5adc2c2907a86cf320c06d86bf0d8a0d441ab943b06aa180c9c483671106527c38087191c7603c2441ccd1175a54948a8818d0f1616ac86996e68e3350ec1ab835106ce1afc36283550c064e241c28f991c760ca2380c68706ca594cbe08cbd053e12a48a891d50f161e4c38187e70b66172c2679529161d0d9e1a88c830d7e1b149c4943b01b613841ab824101964ca4b7d83650d1a0ed41b386d310b2216c42f878d0f361edc1c6818d0b564cc42b394a928690d9e35f862f06ce159ca569408876b2eb4b988a9a86cf0d4436286bf0b4e0d5c25194352f4a532a06dd43b0c06320ca4f835706a20d5406d836701964ca4b80436799060d5c301835106aa527ca1d80db170e306c35f86c52712307434085850b5606341da83670da618bcc644367a93e0d44301835506ae320ca1d80db18261afc3629389183a2e1c60d85850e0215dc2d5818d0b4e0d9c1c887b10f661e3442382c923f6073c2e887190bc250c42ee90e92a610d9e1a88c1b183a0d9c42691fb094658c430a861718320d8c38c436786a230741ab8b8714ea1d543ca817505920d4446e836711be42b2380c5ab031a0ed4380941e876b217c1da92188e0316ac0c685a70c5e1c043d894ad07211c06317878d0ff60b1432e854508aa4ae4312849d2902103ca9843b590b2216c3c687e3108e0b1416491fb0cba073c2e887190bc250c41e58c19099e185460798cf1819036e35f86c527124be41b096f10ace0ed406d94a3150e31840a8955b2899036e1b083b50b26032c99480da876b2e4452e973f1731036e06d80d92f2a312c0b2920681b70a841b08a7f110a220c5438a7b0d02506c29584a9019e036c42c885b10be209c3c687a30ff61edc16185452eda48241da8700ade31afc36285a70b560634b7880cb26525dfcbca8a8714f6149c2518a78af2b0364621978b82a2616abbfc0cb26521b1435f85a717322e3429384a317155bc61b09681172229745cc815123121a043a690d32282476c3698333268618bc32e82310a96115431453898d3e4e2297ccc6315122e6cb788151054247dc3c587932282476c3a98333259605bc118818d031e16ac18085670a8e152425484552f8242f499496b701c218ac1ef92f8a713160c36f817b27115bc606593292de1581e06593292c0d573e40087ff0f522174ae7555b8f4e1ea43ff885f2ab6151abb8c18d07253dde74081271eed39de0928e76ae8f05446b180d917e547fe1c691ff23f559b65668527157d57c611895f0ab330d84b40838d0f621ebc3a790d3230e545e5f9918914e120bea8b882f159a03445ef54359742149c5cf5127804a008407a4fb3a5e64c5a7bec1150191390eb7d82c88c07390c35386c50d7e161408b85a70b564f24c2c850902f6130418186032b31390e36286bf0b0a045c2d598591c85320e1aa83511efa3ecc89394350d7e1b0c3628357293e50ec99480cb2d6e4ec485e824119060b143c5879523b62134b3697712e8e2ab2bb8c2c50f2a21343c987530f1645048fd8aaf1a0a46240a8818d0b56159c2a3865723a959b664491fb21ed50d614e829f05424f446054c8386aa0d447be943b048250d487b966d1906185cbb3d28b18f150d61aa8351293e3df49d8932901961b0c1ab943b1f66449cb5b90bd23ee1e2c8ed94352ece5d1e6818d1902a26004b439317ae8e4f4407693172e9d5d9e7be93b12652032c1aa8351293e50ec7d99127286a47dc3ca884d0f16476cb3695dd2ecd3dfe7bf9188aecf5d2c29986170c2a27e467f8d0f1e4205445879800ae97335c66d81512b124b2c66e97458462097ab36d12729bd50d61aa8aad286a537c55454358c2e4a2c54f5127a24e3df27f9c40f285d3ece1ab835514c2527c5db8351173a054435f86c31efa50ec5df93b117825adc99490bd224e3ecc07680bb2e8e0ca41c28ff317113ece9d88bc1217a477c2b38fb306d62e2492d97a127a1449e99490bd06ae1b1435f9435224e12842d854358cd212dcc395317876e496a7bed43b06aa3df42c286c50d7e169c67684a319a614cc71d89f09efb) (q (ReplayFast.packedGroup 6 0x4c5dc80db038a2fb45eb84a902a245048ed92c10a8e572c22a85671726076c422874f02e601ec23b41db87ba4c3ca9984c303b50f7635594c283b710245fc958907ba2fda0e2cbed17ae12a40a8811b0d560f2c26787e10fd245043aa92c10a8e05cc22a856700f611d40e281db02c6530c29398f9088e39e20edc4c3021243aa0e2d8f5098602e487540dba7060254a4f835700262fb40a8835517720d7c08d81b509c21b143618241099212dc99380e109ae039c06d81c50326076c3cc87b1108a0e2c36e931717261a1c15282e70d5e09cc9308535051a1c143fa46dda5e652245fb958917f1076e3d187fb313e0ccc5c9865d27224c3a0e2d16d2311036e1ad835d10ca2e4a009d49f06ae004c06d928b0a5a2f1a06dd49f06ae004c04a8bd480270d7c9c18095293e0d5c1aa81b50d7e036c0cb8013032b148c5d940138d7e0d541a88357036a02549c1835f293e036c2cb8197032a054408d86c50d86090425b932701c2135c0b1881506b621945c4836b17821a7c91d940d22e246440e28507073a44947f38fed1d5214b40ed80130349071636184b70d3e0d541ab835f0d8a4c9c26b835b10ca0d4491d940d0d7e1b7c36e8b89293e03840b183fb030e57cc5dd81c50c7e2ef20e2c6870c2207141718faa90cb039c25b86a724b64c5c1db867128c6503240ac4b70d8a0d7c26b932701ce0d541ab938302a21b0cb9f8bc10d3e205428383b7281a46444328b892e9e5982432d38302a21a1cc4f87a5108e1abc94592f8902b03e4087938b1711036e8c487550ea620543da852301b62ecc29696b281b755fc1c6839106b60d7406d856710c9036e06d91f326f22e6a06dcb8d0f0e036a432c285246a16721afd383012a527c1ab8355036a0d4435f906d1362219443389bb137a26cc0a8819729b21d343aa8753228220543da957f071a0e444e2835b06be1a7c36f85670a921674296907ca0db0d5c04a835120da14c45d3506da7060254a4f835706aa06d435f853117722fb40c7906d02a246245c9874d0ea61a9c8a091db0f6a0e34bb6835b17fa1b7c2b385470a92197422a833704624a529c4c63d0c95493625b9327255249341ed9317281a5d3c0e39742a70702541ab8a6b0a5a148c531928b14c94be61ab83551762185c30a8bbb06c62ef2930c6170c2a2fdc1b18bf88dfb05ec9cc41b58bf602541ab86fd0d5606d4a615219a87a060498a41b5a4c20d5c04a86fd0bf606d490c8531136d49861ab80950dfa17ec0da92190d564fd290ccbd7106a26f20dad62903692f565f6852317a9036e5ef836101b65cfa0dac5fb012a0d5c37e81b5240f2e4c2918b8c9d7f5d3c01485c727a11bf606586c5264e02541aa86fd036a032c3558fc71d7e30844f897d12c79466622a823124f93afe1aa86fd012a0d5c75f46fdaa8e1bf283dc36123fd320e575852315992a2e36195f3278616dcba448038c2e1854572836315cd1bf636280cb10064c9c37e81b50d560254a4f963b021e2a2cc3085271abe2b140a8907b1906220a83dc6c501964c9c04a86fd0d560d6c1b08e8f2c9d320e0c68311028d2a2e35580950d8a032c993949f0dfa148c2968ab11a3a065c0a8985b2c9e1d863b08883b00e0e32401c0cb0d56025436293270e711e1e35386de8ec30d6c7474733839e629238cca8d01a2277237ec6c506a20d5c04a81b501964c9cb8087ab0e322e84be894ca836b02541ab8351036a1bf438cc523152a03645d346fd8d8a0d440da80cb0dfa4c9c54746fd8d8a0d441ab81b501961bf499396c68dfb1b141aa835106ae06d437e82e101960254a4f86bf264e327c64e81970f560434a69817b27325c2c2b696fa8dfb032c5458b9d01b24c9c63d41b5812a527c1aa81b505c2032c355835706a21b1435f93272c7a1bf475f8ce719ca2ecc298815113e21c64768873310920d6c9cc473386aa5a94675861119d20a5c03781ed2be6630a38cd7290c051bf655385231541180e2b6973e8bf71b14a20425b8c7a096c1b3c4610c4906d61ae82a50d0e032c04a84e106ae1b1412093270bf61e8c865989f06ce0a94343835d0bf61e8cc4f80b121961e34355812b02ca0bc40da82e90f361ecc1c580a704e20a343c287870e661d740cf852314ca037401c93e8836b0594095818d016201dc3c680cb00ae03e4bf69261028a1cec8d1876100de4994a6193e9007206d40ee86fd01ba173c259903a8bf70d7415286870f321ec417382e9071a529c1c54367871a45843d98121240a1e6c39d82e7239e0cbe13c81b70465036e5eb856d17a90256a4f84e106ae1b1435f82410b26320ca1d938901b60d9c1ae860301964ca438c832f110641ec3c687a327d2432cc4f81b50162200c8cc90070e8e02542fd519986ba41ec3d1989f01621e349f490cb036a00e434382a5240e48641c991992eed486636286bf031a04ac2d580dd0ace1cbc9c691b52fd9481e1ae907b0f1a4fa43d190cb036a1a1c36286bf0952133481d9199031a16ac2b398fd28114666343835d0546624c1c9848d0bca1df27bfc6c50d7e169c2d885672ee1220e27086bf0d8a4e2406593290e320cbc343835d054a220c571966d159a12a426684a30b620634c49838d0f1e1ec40e7903b0ba216cc2ee8af09107138435f86c52712032c994832f1c76581a197c35d0d8a1afc441832f14e6) (ReplayFast.packedGroup 6 0x538c56546dd8d8a1b0c356c4b726aa0d7a205c52f24922af20edc6bf06aa0d441ab8095002606d40ed840b0d5a297c52e897b06ba06641c687af21a65f3cb528a728d5b1afc1aa8351012a004c0ed840b0d8a06d4a3a8a9b150e2644150835d0a4a5a0ca208aca88171a8c89e8ae883b7025400981db27da2ba20edc11b0d7e0d541a88013036a178c27093ed15362a1c1ae96a515ee1a347cc97ce836b1ac45564013812a0d540ed86ad002614b4553401383b614b400940db896e1b72009c6ad03b6036c00981b5012a527c1ab835106aa33f40a8840b0c2a185c68483631a0d102e20b82a10d561b1436187010fc258f429989f70816309c34391d48fc314cc35589f70d3e105cb1e84b7264e135c070816321ce141c1ce91251fea10a47544701a306343236ec4d721ce496a356c1db0026036c15081b5012a527c35f91f70f1645048ed87e10a5a1ab48c191d50cae19fc34186dc8d5b527c0da801301b6076c3f0852d23ee1e2c8ed94b90f1a1ec4869824109c21c0404a86c50c2a185c29385330d5a219cb52880329465a04a26836124121b4c0c9815124ee09c424689530df5219e6d68d6918ce28d4af9835e900731ac51c8f211b691b764b181510666151c1ad85670dbe1b746da47e183b602543f0852d0a4e2b123f0c013036a036c0ed824109c21c0415080950d8a1b0c3f088031502460c8ea8aeb0d0614cc573840b13151f8629681db8026036c0da949f09c20d5c36286c30482076c3f0870112262e34945886690cb12dc987818910c9219e25b91f70f1a1ec453c8ba122ce219c4c14ba186b612dc298932709ae21944c14b8d896e47dc3c687b10f261d4c36286c322b263541ad928b186a14c499384d710ca2812489c013036a036c3f091f70f261d4c0ed949f122663545c64913836a004c0ed87e1293e148c06d86bf1562244c9a98ac6971b1afc29191f70f1a1ec43c988111586065c8ac957f2a060d6c6b2828515171a7c36f85670b3a123c9364913a3ee1e343d88795109a1e4c3a9958912264564abf98d506b63a3c6b24913b03e2b223f0c1db0026036c0da949f06aa1f848fb85230f161e548ed884d12264a2c6728aa119d20544ac492cb2e8a33aa489d1f70f2a21343c591db2e962a7a433d25b06be135c1db9355081d1fd603798768fc3527c1aa81db0026036c15081b506ae1b1436191f70f16476c3f084b7319e2a7c66b81510a620ccc4f7932701c2039c97984d7262e307c12d8f3a8fc3148c67291f70f261d4c3c591db2282148c550815123124b2c8cc83698b2e15220edc01301b60a840da8095293e0d54362824103b61f8466c8cfd154e244cc67815119ce12a43fa8c2723ee54743c587932282476c3a987e72582151c1998173099e12141b4809b256d1fd61aa949f012a33f436298cf19ce12a406d8013036a2a2c6848683054247dc3c587030b66537a3f0c1db012a004c06d81b5293e138436282410fc21fd40a88d35319e357c29587011456316c0878a8b29be539440ad48b315d1fd600981b501b647dc3c987e703b60254a4f86c5156e2b6cc678ac5095253d426747e18fc2004c0da80db23ee1e2c8ed82a106660d6cae581db012a527c3628d3518b6633c6af852b2be628acab987e9821e0c4499f47e1802606d406d91f70f16476c150833306b65134965914103b6025435f891b0462351434f86df0ace152422a927c83b7004c06d82a1036a0254a4f83550d7e076c6838ae51a7e36640a891f70f1645048ed83332b9651341ad8c651b621a9c36f85670a8e12a49458d6683b7004c06d81b5012a1afc8fb8795109a56240ed94eb1a81076e00981b501b647dc3c591db012a527c35f81db0dba0544c0f8d348dbb5d1496541dbb03e2ada06dc0db012a0d44aa38c9103b6185430b8cc106c632fa0edc351012a036c20b86dd03b632fa399c17504ea1956a2d91bd2395076e0ed84b7012a036c1a88013036a0d5c36286c3264e135c1e583f307be1954b8c93171d7e16fc20797cc8cab0d4416291d50f22195434386831036175c60a873319811b760ed84b700260d4404a80db036a0d5c36286c3264e135c1fb85b904b64c5c66297192309076e04a83512a8e1eaa06dc351002606d435586bf01b6076c2918a8f032e14c44ef86dd181e5764a8294cd050a606236ec1db06a2036c04a8523151e1eac35586bf0dba328c3f09353288d1f86341861129fa0a1492746dd821e0d4406d80950f56436487141db81b60d441aa852318f5036e1a8835501b6076a1afc4b7264e496ca0683b709ad076e296976681b70d4406d852d25162a3206dc2970d8a4c9c1a883570a6214b40ed80e1096e135c0278197002606d436180db22b21ec43d9874f0f1a211c0ba9151058a0b2403d8659039e1abc13485d106be30347d98c9286bf12dcc6783db2aca50348f98ee324b5076e94589dc81b70d6c25b86c509ae4c9c1a88013036a0d5c361886501b605d403d81c50d3e4a2c0e4d63119310716070835706a21b0c91d9171281a072413440db8ea244d44239151058a0b246068659319e1abc2e89564802702541ab835100262e9c2918ba10a5a4a2c5cf401386be4e0c04a949f06ae1aac0da83510d8a09040098bed02a2036c0e281db0e9a05cc03d94c3093e11e20edc2410d8a0d441ab949f012a06d41aa938306be))) (q (ReplayFast.packedGroup 6 0x1f9624094fe8fc33e2c00142f3ae9e0bca3e3c17d0dbd1e1e88a92048edf00b4050812900c11bf6270962f1a86146450646f980ee01cc7b0445988b21f1cc1345fb8ac612840e5456b8dce60621dac23b30350e3eb178a271a6214bc6c442c789ce13ac7e841db8cda19c430341cb88ea51dc23841c58472171cbd741b58d7e0a5c9184095897a03b201ed5510cde4c62009c35706a21b14361824109c2025400981db071e06d4a3a803d15d22a6c57982a1038a2b2c99380cb23ee1e2c3c6879723b61ec40e581990336264437c8a870d220d74ae582e92fea0e2c90281ff2385072e06591f70f1a1ec43c9881115d21afca819681071a0a1457b835b15150716a3a8013007a025457486bf0a4253ac55e403d812a004ca4f9475036a0e3c1ab8351007a330c36286c3038a35ac0e580cb0fc1072e6ce81510ad647dc63487930ea646240c786f9146d07166ce81510d7e132406c97e10ad61e2c3c98c692282476c3a986a70bf500f6009949f28ea00f40e295471a75071629081c4807b00f40e2801328ea0d440a895470a42325a01ec38f038a036426481b5032e004ca4f947506a21afc8d287510e9a1d4c89a87e522821ed48a8838d06b6072c8b593870ace00f460d8787299900f601e82c683975f8465d41c5836a065c009949f28ea0e3c1a881c51ac632940a881cb07691b76344856d0da90ed61a8949f002651d450d81b5194a0ed41889219071e1afcc2d8fdf0dfa35e21dac40b189507160da8013293e51d41c781db06ae0d4436281c50dba1dbc94583b48edf0a8406881cb2d060d7463043b5832e0ed40a88c61264e0d740659414876b12dc0cb932701964b7c2b58c7713ae30f434f80e109ae058c873850702f244941da46dd838a06d4009949f28ea0e3c0ed83570d8a1b0c36e876f102a28bca208802902b072c2978d3a8edf1b0c362835703b61b74353932725520fb4076971b022a205236ec3110db907161a894750026254c1a89475002612dc1c783570d8a1b0c99384d7038a0a7c4328c1a838b1b1499380cb096e135c1a89475002606d40cb838f06ae1b0c37c82c518361e4caec95050ea6334414281750d3e01ec0e246f9896e4c9c43284d68dbb493406d44b5a08a0e320e5c0d1100506d6009809506aa1afc0da86b11a1506d60da949f06aa1afc009974c836b4d4ca3a801306aa1b7467684b70d8a135c009947506aa34440ed8d150dba33b49458cdf0c2612dc35f8351036a090487b8151071e0f2c1f983df096a0a5c32890e908c218a431281cb0cd200a40898506896b34542da82a1123a247c317863d1a321a242b693710df2216442d88170f4620e47d688210bae479c25a84b30be607643b746dd8d7e1ac436e497b82a25474bf085972d461e2a36ec4c9071e004c04a949f06ae0d5435f824121ee2ab40a884cf30020d6c4bd86a70db925ee1aa8013048243dc1c78aad02a213241ab84cf30020d6c04a949f06a21afcb438ed10d3e1b7636e916b2b9a1ff2433c197101f054420544ff901e13fcb3b8bd6901f26d44de8521136d1fe60a895ca871f51d41c74701976e29840a88b9c89ff14bc2928bc2876b3f842148e9e871f076c00983570d7e527c04a8355177e0d445d68a7117f6065c5f98151076a2fcc5fd87011f5a1ec44078859071e1674142848f0ca218bc31e84ff18111c061ad83611d1e30221dac35706aa02542b386bf0026527c5f98bfb0ada302434f86df06b629c45df8197242e0d5c1a88bad14e205443d187fb06660cd432e82310a96115494a41db80260254a4f835728ea0ed45fd8bf303b6159c2b686f11811076e1ab801328ea0d441da8bad03b6527c5f9815106aa2efc04a8bfb032e1fe45d68bbf06b60d848c98c088dbb159cb8f86df1a31133e3d387530ffe46942cb916a876b0d54009947504820ed487b81db293e340c0a880951a16133c68c863b2d224ae411884552596450c97f44cf86aa004ca3a8241076a43dc0ed949f1a06054435186bf23260d6cc0087a70c821b6c95c856708aa4b5a1dac095002651d40ed86a306a21b141da84cf096e1c0466181970dba306caec91512a0a33443c9828510ce1d4c4f58175264e01ec0e284d68dbb0d44a3a80130e02025466184cf0dba254e4f5852f2516325a489c5bf1d45219e3c687b12766459a380c4cf076a0254009949f28ea076c1aa8701032e244cb4088669227076c1aa949f012a004ca3a83b5099e1c04401d7db31a91c066ce81510ad631a436e87008ad745448a995ca899f0ed404a8013293e51d40ed83511006244a01ec4a922d64b0426785210ad6175401e83d29227244c6618ca50a4a27aa489c6a31225200e1da80950026527ca3a81db0d460d444898cc3197632940cb89530f620e3440194cd1e425c9a4a9c4a90f1a1f8c16484cf079617549e18cc89007065c40149138d7e47dc3c587930f1a45048ed87530f6217ec0a88d9d032e55fc433cdab23ee1e343d88803a7660e322fdd801289a53641ad8db71b3a590cb2d43b5812a004ca4f947503b60d5c1a886c5019603643f081970bf60ed4ba3985b11064ecc6bc47e1a64e35aa380d1f702a21e2c3c991db0ea651348c496a51325102e1ae87a12b95076e009949f0d7e076c3588ae083b7004c04a86bf03b6102c8bc8ae888171afcc0f92490026076c20589910dba) (q (ReplayFast.packedGroup 6 0x7260e4835d2c6230fa307c60f257149161bd92d884b7502c12d4f1583064e4a37ed2d9248a19b40c1834484b7096c6a48f152499096e12d86fd0c5a3c549f78b490a2e51d45a253ef8c7a5b629b6c355123946263168b4c8dfb1bf48c44f1588c6096a401c35b31011bf6a82867b0ac24ec4bea8f152c51096e12d8d490dfa200c3168351169d1bf612d8d490dce541464b94e31a861bf45e782a10c5a2d3c48e858d157a004c69d8d310de212b4c028d4d0ffa16d4a7b46fdadce096e373950504b61bf466d891d0c5a0d4459846fd84b64fbc401835126da18b44ce8a4f1e2a2d2437e943516991bf60cb863d0dce1844341958929fa212c426828510221edc3289159091e0d6c37e536d90064fbc5048f15231351d48904f158d8a1606373858090071b9c48e95048b03161cbd2425b8dce541412d8cdb0c5a2474598801329ca20c212dd6b30dce5414b78858129c61d8440191892c861634373891d0026159431e8e792902503412d95b30de33c54378425bab124db4422884d094a1e8c3db84dd04b619a496c835b22b260040a88d34ac871b9c55b891d0026145c55951898dce324448e80130a2e3232401c6e7123a004cb214581ad6654143738bcb0b021d861ac891c8b03324c37395051572160469f81972242004c3b091fd0196200c69b4761aa0a4d2c69b81510ec11606a8286e71572324c2b093b11a5a160469b8151095a5c0406591f70f161e4c8a087530a8e5a348c45701aa0a19ec2b097d5292a137c337825aade34fbc37395052de22674a72891d00260e3ab78c62d14115aceb7894e32e025414b59862d16921594969851716895c06b7894e32a0a15949699120ade354149f78a092d665b96316899cad671b9cb7253efaa0a4fbcb598d49249a1b9cb51c3511239594e142856aa7df5a8c37396b319be325cb788bcf282a0d6cb29863d27dd5bc6b5996e79a92493437395052dcb15943b356b3a9c65acca4e862d0a622d22b59c11b29c61ba29ecd3d90a955a8e08d96a32aa55ab63168b44ad472ae431694e5149d5a46152878d0f464e84bd58332ad0f0c84c5c5677895a5de2b36d0cf09b1554e55e89830a622ada374cd492aba34fa2c0c5610dd212e4c3e85812aa5596e0648eab0051594e64b8cdf06ba30f2b21d637179158ce5e789b50a3e2f12b14cd492c0f282428f8d2c9a5334ec502851f1a514ffe1ae819927fe48aaaffc78d0ba20b0aafec071045557ce86c822aab67350428b8d2ea3d75664ad9512f86ea0d34375912f23d557367ba82dca24334fc28b8d2c8db718f437392db047619c4334912103061b6aacdc18d02e94ade33e92b6ab33036406989b4aae70ab418d88d4aacb45ec619458d8c7a11742c64f178c7a1174c108f168c1f48e430751bb8c7a16048dd92450cd60604c3e5415831e0344a0a5549aa925f8455b555b88ba1552aa4cb490eda2f22a82d40b2a09551e3ca8fc2aa6b45ec61c55338f56325aa98c62d15fd54be33882af2a5308fcc0b54a78c5a293aa42cd49249b18b45a7511fa49a324a231c2990c7a540ca42911f08c60deca538624aa2f11547e452ed8d3e4bb2a82d4e3299e51d634f86e70c7a51d474755038c7a1b9c33094ffa8ea4b62a7ac6e70ece18f437394a908c6192aa72c4a10dce18f4a8a54e38ac61284373964aa6db0a849b654d9908a5622a66c20d2521532e1528687104d52a631e86e7012e18940c494a78cd24b62a4ec2970ad5522e35093ef28eb062436d54638b721174315823d28b65eec768545b82be61faa23c189262550f611d95fd09210fde1fb93e709b950e618d9110a86b464c19c825ea867483c33a541f832e281a9fad34b2e094ede06f96e2a37716048dd46fda76e49121c7c6fd071d4fb631e933ca7a7281c2c08a0ea76763dc01490cf27330f7cbff525181da49440785391841e5b929c5c3ad07a14e0e37a891ca6f3048c75453558cf65f4a9a2c55b26094cc62ae9344a6331af43285317a87219aca4a52f988fa0ffa7e9c29f0d1a0d94aa0885910b65b4c3c6879b23f20ba27c5cf8b1fa54b7e33982d88b4f15842d352d7a83a19bc98952b7869e3c3a94ec56126614a5611e8348863303a418c86731edd4a3e94e862aa4c318b4596524d8c5a2c92920c2a505422e4a3a5c3f10e9548ee0c78f86a46b18bc75e521981f642fa8e5c6ed2691471e33d971b09a645c20ddc5bd037617728e1c3831d1d46f6b568b610a222d5a8d2c18927a60e128c2c6bb0c9945b656d8ad10aea2baa8b5c6bb0c952986b198a6117d9454e35d86c10b4d450e35d86c30755449637a864ca1ef368c2b68daea1b30114038507da85250c41fc506dae0a33e42878cec9e8f01cc03c8f46a08b36bc6c7850d1ae140960a896969feb0d441a14fe78d4e141ca178fe18ce61dfa7d9c68528653eae2b084de9f33433c26e477facea4f1a3b9c77f0ee53e2e27584ed2145122e02d848b238d3d862568ce487ab133401d83d49da3131c7684ee3a1c61304a9a4ed1898a00a2754d025203a17bc8014ea38dd2527474fc17b0b5539e62e382390c4d068e09381a297ab0d4411d826a9787441cb7f4bbd89d648125d0d2412b362a725c6c6c5151760f41d44a6197fa15d45f14993abfe36c24a9c5c50b8e503248ec67b251d219629385231691205e84c982f20b520565f5851117bd) (ReplayFast.packedGroup 6 0xdac34698030f161e54869879723b60b9c8f381fb029e42ec2a98d310ace129c7e186d91a9a18bc30743538dea0d4a719c2a50d1a054425491e70f4a1e9c41387ff0b6a38cc9604f7f8d1a5f3c2b684a910b24dfc3fd85b52a2238cea8b8d4c956312a49cb91f68a0705bc64b8c3d04b6354466f85031a862af40cb9253081615bc2b6814f1a6234ec403c4bf30fd200e1b597cf0ada21641c994092d161e8c0cd88572195140e0b78cdf187a096c6a88503179e200c33d856109423dfc98248039c665d8ca92473f89423dfa281c16f1a921bcc1a9c62d2c522d3a18bc31702f65baa0b7c73f0dea201c0b783531562140c4019161225a46da7f5c62d1fd546de8db86f50c5a4db45a351b786d61bd4301862d26da2d228b0c36b1a7e1ba430183191a6e2f2cb59934b0f1657e2401cc93192214c44ee8319173e18b45928f2706aa323c4018d298ada0a7cbe788552bfe2162281cab10e7e201c0b783530dea140c98d86f51a5244b679396b326961e2c065862d22a23faea098afe9a531bd48b0836b0d0e34a42b386d510b218b47f58b47225a5a42694d1b723be34a298dc36b263a158498d94672c0d4c76a828d372d2e5cfc69690ad8ace477a281c5031925335e14d923095631cfc1a98ab91562554c1909155294d2ac633d85610c5a4f3452745038ac219ec37a862d223a2c921a9c16f100e1cfc37a83531562140c70994cf054a0dac3438cd71a3e180c68e931d0f32211442c82e905ce56248b486d301f207ec9ac8d2299af0a941b586870a46335c69a90ad0f32211442c82e905ce56248b486d301f207ec6a093598ace18bc88393592c7d42b63c6862d2a91335e254815123ce1e9442394cb0b9647ea281c3531562335c152836b0d0e42b48b08d1d0ab64c743cc884510b21804173958922d21b4c68d81fb1a46159c31793590a054c763d192b3a3ce40e48e6c14f046240b28b0c36b2e8942b62958511215a1e347f598030ab65ba4b1850ad86d62164b9891689fd71e8c8f381510ed2281266bcd210a561da45044ab1991654cc295876913b90d4e55895bb0a561da4a4b416f8e7e096c6a5816f06a531e63168b5082df19ec37a862d16a2159488e407f82de01fc0b9435384b6593c12d8d270a561da4507431786a60c5a403c73f1872201c61b853113960c848aa98d8900f1cfc40385610cf630e431693cd1625201eb1d95610ed306b4b92473f84b63cec959931d0d0e3fac3b48c790e7e336c66c90c30a6212dc4f7862d16621594a1497ff07be4b4c065940d176239e4317943e8e7f1a1c66b90ad0e7e063c0cb8a07100e159cb9f86d51a6a21649a5878d019603a4c6f48078e7e065c1528687100e479c3d287a90f461e6c42f970b0c0234aa403c14f02a2523469a473f854a1a1c1c691ff0726458440384b50f62184427585310e7d42b61528687156e5d1c29885170b2e215436a938d0c222164856885a99af2ae469f819727a531e663c8a8d1922494c28b856d0ace3234647855d0a060f7cafa4769a63a1a1c12d8f3b0de61584ba682a50ed22a7ca9d85672e7e1b549c68cd710b2519c9fa878d2dee032c074915117611da615285610de6164c3439705239a201c0c685ab0ace215436a861110b2216c3d1879b20720b9c3168768a39b0a942c986872e8e06342d5856710aa1b54a04938d0c22216442d80a7024a1e8c3cd819f20720b9c8e6875aae8f0a9434391ff07260a8c8b084b50c22159c31780f909d607ec55d8bc315655c16bb193d388165b64a824feb84b6326455f8ce127a635147f58197096e102c0a7815130fe34f29e9cce1157e5d8c2c9838d08161ec40a781512e8e1e3469e8d33291a4d2c28f93d3019603a48a88bd0a63b096c61f8c39181a29e460f8681263a30dc86081970a6218b415189cb162618bca1494811cf2503298ed31d2ec65db298ec7af21a65cc4a0d52b384b63cec95997492e0a1eac39c94cf2c7a384c08d84e12eba56ec0cb97650f521e8c42f931caecb40e4c4f8231029e05448168d34ab7756ec558570584b63cecba697652ece5dc4b82953b268e159cb9f8cd6aee3164cbb18807854a1a1c1c691ff07260a8c8b0840b096a1ec4308848d09d605443d1857b2072201c8e6c76b23995d9e6908cdb0a2234b4bb182a50d0e47fc1c982a322c212d42f485670c5e03e40fd8bc31a8d5d965588ab9153e14ac288975d2ec70634b92c6f32e495d761528687071a47fc8b084b50f62184439fc7a30e7d5d363798c792e960634b92574bae620e4aba4d2b30d0e096c64c8d4b1a4e2afc670964f0a2234ccba395cb0f4a211c3cd95892fea353c0fd86a330995d1e0a78151217634f2959c25b1e7630fc6068a7918625d8c28892b3186a5d16b9f97318ace54eab93c2470326436ab92c4a10ac616c2b8fc231310d4c7698e970b854a1a1c3cc884510b25fd417495890da607ec07c94f71a815c062b391b0ad670dac86991db2d6645a2b78c0fb30255ace2b396b3313d5b9e07d857527195b661c9840b0ace5ace0a7948ca637157425c931aa3bb0dac0a885d123b94c6e8db81832635590e2b093cca75f1bdc9d75631a9864d1c5e252b3ac7630cc2ad90bb0afe4acc281817f077e1422b14c5630ecd5586618852b13955416ab08d36a9ef18bc5e1543587f20ee48844f3b8392307c0e48f3b18f1)))) (q (q (ReplayFast.packedGroup 6 0xdcc1d35641ac824d2abdcc58523bd5ece01f8228af5f11b4bff57ad896e15949cc94a4af571e2c3cb9130af4f118432757a19da2057495d579f8a36149c6ab52318de648c2bcdc6f30b555e562998527142d4fd6a4486069cff1b9c9fa4383870639faa6fd71b01dd4bce01492f32ce93b0e261974887771a9c33c85b925aa4a5c9e394df2bee5dfcc198ec307760acc9475785a8625dfeafb81f300513f9e8678fe6aeef02fcbcd4fe7a81a52521d4c3a926a60ea4bbb8fe687430ddc1d05777abee1bcc33c92310ac65eec14d974725aa4c140f8821f06b204441be97b2ae9b01bc188822ea78f009400e95f70cf216e49e34fe78752246c7f356bdae9a148cb5e5771974e0d845dc5767ad923422b61c3eb2d855d96085837d05f15d7664d8517193d5d366b685171ab955e6abc8ac4ae931a9cbe556c9b122063c0cb8a34ad870f8cb644fe7ad863f9cb1753fb8cf24bcc76185daa5eb0fc497a95509fcf4fec1d495f72f763f9c08a974780524bccba2c3e10bb55b0e35583a92d86533cb82c3e307e25b263a585db0b7a5032b61c3a927f6043c7f3c6792c2e176c1f083f52bee103c7f356178b763fcaa51c6bd03954feea5193fb0751528e1d493c3286201441f0974f00a216dc33c81e30efd4fee9e185b707c25ee29fac6a10706161c36f536d8ac243729abd36d2ff2355a50cd3571ab2147c50c53578a56144451251b7894646ae8a7925d25f90ea6a6583a8992b127c2b2924307ca53ac55dc82b2c2e11e21d4c3a9109f1b9c31e948a87532aec1d4884f0c2a34fc64a91ab14664a2cb6451ab95760ea442786151a7e5bdc64a4149821605221d4cabb075246ac2988a3ea3572aec1d4884f0c2a352c64a93f50a2e36426a3c29728f90ea61d48abb2d8a325425b83a915761e7caae43a9a8260ea464a82b31a8e213c30a8abb0a2e5bdc69643a9875246ac64a884f0c2a2aec28b93fb195a34b40cb8361236e180c5f28d7d2bda5a028d5cc95109e185455d941327ea47cc64980db1572159c2ae91ab1a6d0ea664a884f0c2a2aec1d48cdb27ea145c67a4c9595764d5c64a8d850a22359a9abcabb192a5b0a956d20f0efd3256427861515761aac1f78e13192a496e5198523142d351e33d93f523e6496c9ab840e909f2aec42794131b5a14c451d85171b1a4fd42968d46909f2aeca0986ab109d2aee9568abb0c22504ca51970514695cfe415844ca9474ab455d86112826528c2fb570b8a6227eab82c5f70a3e4a2c6c354a38a62145c9458a24a55b504c55d92ad29461844b858d870a225c12b85c5170a465bdc6ac57059ad25bde24f96e987ca4bf2a51c3110d4e3aca956cabb0c22504c64a92ad1b6a504c30885171b294ab61d48abb062201bc64a861128265ba4b7b8d870a2235a48db8bf919822b9c95691ab294657b46cd52ad8ace15d49568d9aadef1844a0985170a4632bc6ac8361236e2f9c1508ad52dd7065c2e8878eadd3342428b8cf6a36f03a48db83db27e54ab6a468d2382fe05dc0a54c9580de0c44c3b817b02fa5efa55dd4130c22185c6a08d4f157614c45054abba826184430b8d4115760acc28b85231a5e348c353867b24b64ab42074abba826185c3088d41192a185c30894130752337428b8d2f0a46348c06d91f30aba159c55d91ab1a715ae6142923c9feb08ec1ad8ff4ad63156c36343a9875259661a683712d610ea61bb83a907430c2c14d81ab0741555e1f6806d08990ea61bb96b3267a1bd4185829b31720ea41d0965902fa05e4aab97b104f6082486f81552eb64f0423084d70d561dcab59c29b27015a4630a8dba9327264c6cc5687b04218a2b2cc6f524da0e8ab20c4b90aba3e9c05d85568b4f1bcc2d3563f8cf612e433a56318cf6433cbb0560787da114c02084deabff1af423855f9ad82359aaf3c04704dd462e1a7918aa72f03ac9cb55bf8aca56ec26c84d707be5032addc5650976433ca0683f309bd17062e185c0aac3060c2ab45c18cde1704a0684d8aaa72a442ba8a929ebf11c47af8474aa9334b42888d20a5c31bcc9705081a1021362a99c6f32b7e0e2aa82c52b0a4e26d2a65d53b02fa5c92a53c6bd0c99525e0c2814aa8cf519c6c585311451519e28b96b8a87f127c3275413841a1a94c2653f5862201bc8f9817d30ed4f4e05d8162a79b0d6cb4353bb8aea506a98dc5d123d946de188806f236e39bc98d802901be4eea9cbc0e300514db628f8511142d4d6615b97c292b347b44ac9208a63b083cbcf531b80de39bc8db8107005149361069658a36f08240f0822a9cdf07bc73748418812496a184c35705565fbc184884105ad45861a897f0a25b5504af396e09fd7065c55c44c189825afa7e1c0bb01dd100622d84009f630dccb204f7f86424eba719c62f2f09183e13b91d286a718bc0e78ebc80ff096c0b78d511a9230f464b8503157a01fc6a183530c1e1b661b597cf0ada05447d8435382de096c6a88d49187a325c2818abd00fe350c6928353179e0dac1528f7f1a76096c6a8836b1a4a143469884bf30061e2c869941922d10d4e1b582a51efe34ec37a82bf1fd61bd43b6407f84b635446a48c9706a62af403f860f9a763c9c926407f86d605448f387a70ea601fcb4b8d3080ff4ca4b5b80cb00fd0d4e55e8d25249a38cc69d855b06aa1bd436386630cc219941a98bcf054a) (q (ReplayFast.packedGroup 6 0x57d42c893d303155b8e16797ef25bd42be2cf82d70ce61e7a84eca37032e27f2359d8792bea16c69e9990a8b3f42bc2cf44198832427a2d1c423083a42722cfc8530b3e0ab4bc0990d322a5094bc885b121c9167ebf486b30b3e0b6433685a30bfb1bbc35a45a38b3e0b7c16c81ef2eae0784c8a97db21c9167ec8a859f03e262742f0459fb22a5094a2588530d6619f4c8c85a30b3d16c633e85fc8b3f646418b8503322a5094359867d323616c42cf90e50bfb616488385092dc6543420745b18de619f42d8908d081e17f4206591bb22a3dd487d82cf3221646618b8efd0a05645e2b192dcb22b1acc2b0867d2609507ea0f89ee8d671acc85797e88d67214c3598738af27097c2df8fc90c765e4abedc0250b8a03bc16c97810cda5d6c1df97daaabb28f4aae8a328d671acc0f781e1282210061ef84011239644e4fa856d13ed117e012855d08be3e9ac86c17f030a0d124fdd6c913f51ace16b866d321a1acc39c5911847e097cc87c2110455643616b82df22220abc9cb86710cda19cc33e845b251d642e2c896f4b21318b451e53e5a7ca35c2691c2ad1a460d12905d20b1b49641e097900eb20b116c315590387b6101422756798a5628e2a0bc40707865caa78dd6791e36505c2b48d96b2032dbc3168da2aaf7265c4bc8999134a268c36c89aca8ab58e435750afa6c201c402082de951717143379749241d192637a8a8a8bfb19f4117804d059e078426085fd0459068e05a81a28b6319242d84f79876e4462783c5431e0d3bfeabd812902463de277eceff087e10cc21c8efca11b42bca2a908ca8a76404a29841f08624282c80d09d1de2109484d50b18b7e1306a8684c100513bfe77f8435085a3c2277fceff087642c2c7dd70d16b614a44d558f9804a0fe2c79c147007d60fe37a983e823f047c74e56e78ce612ec9cb82dcac5f0dac15296e6a8a73bcc20c8ef4871f514c1c75411aeae5042a29d62f28a54b7e96f84dab093159423b509388b66122782c1271f713b3e76785e90bd6424a767d0530bce4172765cf051d96179c76758eda41e189aa6fc04f29bd512e02783f89e0b17a47824249a0523d4c124904aa84b009401080eea51b4a3416f508da15e512a844d4251dd93b968468ee521123ba2a29d4530a5e14545135453946e14746c4544fa8a6513aa08d39705b14f965778cc918de4f946d1515b8196456a772d41108323b9287dc2d705b2013487d589db13a0b7a40ec81d0d5d63a625098df8b0e16b2c6ec5330a36288ac6dcd4b0a6628fac6ac25b17a125364a68a38b17f62fc298852b19cd5286a2694a123ed4bf625192fcabaf575c62358cf839e5172c64c4b72ffd630e8ca9744a87307c4a1c579f8a5a146c6c35549af3e5522c36c35d2b960594c4955e589425792b6fc3e31fcd3d86b6f8f60877b0ef40f8986c8e8b01bc3a258c1857208de11b86ccb17f27c429189f68bbf26dc29189bc83cf079c2ef58b5846240e27e3c191167126064c08fc713e15dc6bb88bfcb16306348d858ab8cda5f6c2029756b1534f848a858a78dce4bbaaccc6e70ca147aeacc91eb14c5629612d8d26ab5f07c47db556393f218b44cd54d5ab5e5352a6ec357117126364c6956329ba341ac51c4110782135a9efc3a927bd61863399860a76f0ab49db56178b6e585a0b7c6ab02dd509e3429426851711fc145528981524a22002c0a100095dde2699776a723170c9c85745894243e2a1ec35128794f5e2c298e8a4ab1b9c92a4d4b84b6352a2ddc5bb2e893d1e03a8f46a1e312ec9eb46018d16180237fc0b70dfd0d062af90f0867b0cf41a04ed980ae3b623f2c2770fc9486e016921a9ee7007c7b94731825a1cc27e0c55f1f814c9635f9324aeab2194baa58a1841608aa4c6caa9131a066457254d5a9aa29aac4fc67b0ac25d6637992ee90cb5d64432852d16ad55e6abc85230a2e2b02c4ec04f2519626ec4d852b0a4e27bac4dc9f10a66334ac4bc0851dbd61be299986eb0ab615444d58858a4e14cc50e586f8a3627cac34c6ab24b6619e3168e74b0c30abc9cb8eab2ead615e2d887729ec33d84671584986365d5cc24585587da0f6c9cb90cf29294cbe105932ead97017411556c5ad8a5b2ac24d86b00465b8ac1ec6bf04cd4ede18d834f276e5e02997c2370399480637b9200835b1bdc0d6932eb0770a9419b5815b02a148c29889ccb05f14445f14f7f86aa0a547bf582d8976226ac15ca3f13a60d944fc582387d61782b7ac385035e062a303c6090c0e1d7cb7a522789b2489ca0655598c2213ea4c9d559132560865fb852317b160660af8b730aaa19ccbc84b7382be155a27dc4fb16e557e608697910a115676ace95f8af871a0cbe1581593a214ac622580f8752603a2fbc5f70c22496ac09cd730a5628fab23c7012c8d603e633861118c92aee24f928b0aca0f9455d9242b00f35dc2918db4ab8b57145ed525b87de496abfcc06f06425fc614d8e909823305428b8c10afdf0fb41ed9756afc71a8cc3456f9896e5be2bedc6732df13136635852318995f560c481850a115f4e1ae97c10a463312be8ccab0a3e279294ec1ab2539573615795cc9f630d347d85533894654ca9dac32127695f363168a48af970d5c12981e9052e43241378229044e0c6c01f57c38d0a1a1c62a57bf8212585a8b1c6790de60a6c1a691630b46) (ReplayFast.packedGroup 6 0x61a4841d8671b5e420c6d1856d1b7943b695b806d06360d3c156990d063a43b416981e103de087ca53864f0e723e6486784610c4a1714907815b2cb543b61a78291213a4efc07598ed047a52049cb509d80da0c7418d8738a10726346378dbd07263442834d20f2c7d3bfe98c84708c1327f47b28aac8597127c1f29850842b01b431d8215080e0b2a227ceff1a21101e10f943e859718ec10a806d04be08f4148906905964e5c2038609043a113a834c63b042a5754036831b0b7e597418e8772842b01b418e831b069e19f431d8fc90b7e5e2410c94a7260a097c11e82150e720a441a793bf01d65b9cbaf84d6a013217c9b34f67aeda0a8c3d8862f0f465144c0d4eff8c5a2cfa74dc6310df53a262b3862f25ad1aa61568f2a880b0ab41a7867d01c603ac9079791068608f486793970cea1014354441988ba60621a1d86506850ef6abe8ce4859b0b3c08c85111d890b2e1ed9396838f48e495c411fa13a2642082ceff023e3a22036c06d0d8a04140e3806f06ae127c98181cb059618841de82d5059a4a121dec06d020a4c0c0e3806f045605548a742cd80de3a6a165c06d020a071c0378357069e43ec0f098a0820b071c1de806d038e0414362835708320b2c8e4806b094243e4c7781ca859701b420c81c7020a1ae496290090d520c5c1a783850a060d5c59784a106ae0d3c33e859f28a60b3415881ef05963fba166c67d059a3d9a804c06d038e38ec0824ee18a1e2b2a082c85300da0d3c1ab841920123b840e386c50cfa5e4c2cf82b103c207bc1658fef010e11dc22d8029020a051c0be976e85630b6c33882af0562348c014806b3221402603682d525aa1064036835729c13cbe31697548b3f434420780270b3d13463168b6888a305740644419838e03a4228806c838f0c5c03683570d8a1afca1c81c708323b84268849f249e0fa41ec81cb2eae0b6cb558221093e11741a783570d8a437494281af022641a49f2928c89a301b435f90f509a2071c770841900da0d5c79784a1201247240229434a013071c7708f2f094201b41a7835709a21064a3b910907720fe400f81ef32213cbe26887389e3b3c7451f4ee183e2177433882da89a301b40e384518d8a3cba20cd43900da0d5c36286bf0832127c92784792392098c043801f321d1066876885308a250e418b806d069e0e141ab85030e722cbc2508fe521a21062228c1c700da1b1426f41c780da0b5496a806d09a20d5c35f957328720c5c1a783850d8a437459781c70e52110c329821b210a06bc8418ee12ece40220e3c06d287255cc16a822b321e08bc86481c7255211440aa9302aae7214c036943905aa134402795732b0757dc038990ea84b5094a25557389a2013c03884d1062e01b41a7850305aa50e4c87822f2be6009c86481c7081e446c954c6470c4d1acebf2990e89a301b42688f7505aa1784a1c8317069e0d5c359990f2392127c36284788d6750941c28853165e140c20797e520bd134603682d50bc250e41a786c5062e03ac35990dd09a25adc2818071321e009c208908c8d6701b41a783170d8a4aa4359543980da55cc036943906ae0d3c7ba90faaae70d5c1a7863b04be43ecbc79365055e0b6aa1cc06d0d7e1b141a78357258a5f8c2df863b04be5ff486f8606a58b01b41a783572f254a06394964aa0bf417c9624fef9fde4a02962d09b08523bc2268c6bf09a2226a82fc43508363bca7f7c3f90cd2348a202c4050a113c7631689ac87870f0c31245a38bd2179c82f44198832168c84d842f21411066852841921513c662e28d239e326412239ccc51a1a0d74635411982323fba0d0c68d0da64b1442d41199e3a0dacb9d8c7c80db046495b806d023255cc0d093b71a460edcbc0919508e650e48a6940f093e5386baa862d1c27384cc4a94e0aab3353c6a886111a95348e08c92b7023201b48a695591a4601bca0794ceaaf716d42eb555980da046415695f8834301b40d09092a6df0d94b1e4d239a461d160bd94968233046403687450342424c7e497caa51f5e4c607c63b2ba9167e2e2975a85bf19f4b5842cfaf825ca41b08365181d06860f7936e823301b408c81ef03c2424cbad85c530d5046616b86710cda19cc03682df01ca19f4849928e80db01b433e8f0e80db214c03681f103d20b3c08c8e75321218b492d411982320ab4167806d03de5e047e181e906920c5cbc8990d0b3e06bc0d082210ee61424222864f0ca61884a5154fb8c5a2e129f2c62d2af50466a7d806d03d20c5c1c2859f03e20b3c0f78b2f023242143b98e750bee62ac16c80ef01765bd42c585670c5a4f92a7dc06d03d2078487dc23f04bd3d960c8818f1a15046687d8f6531560462946c30129f501b6167859f05ae5734c4e806d251916c6c3c85b0a07f174481f54fb870a06bca7d406d80da19c4336822f04560844aac968f0ee5556620495830c8e1132a0bca3d215f18b44d542cf8b3e42bc0f081ef059e433cc2a42cfa15e07bc0f0859f0cfa214ca0b8221059e0b640719559321a4e5c86783db09ae1af4a5386532f221114284972aaab3167c857831703c207bc429941704420b3c16c97db2516167aa7dc98d20114b7e58795591d890b3e33982cf25be136422394faa82f5b8c16c867d272e433c1ed9903282e113ab95d20f0c765caabedc0e302320e140d7939707b6))) (q (q (ReplayFast.packedGroup 6 0x4c8c3558f75047e113473786690c4e2a0c115919508f24a043b9444d8d7e113476a861d15063b76362919508e93b5635593031d83127c872444d9eea08fcbad862710561134541c49f2fca2a0a226c44d284a493c10d9284889b630c2268d549cdf0aac909444d889a086c3294d23855e409c18e9323055644443558e6f01d2037c597920f16ea08240e68c17093e31b625094ce982f1b14981862103952dd69078d2300512cbe73782ab0cfa2dd410492ac9507191c11749658d56533a359c1810312154a16dc63d05b31b9ca7f42af85a603dc4ec82af01ee18f418e91112a5e0b6c16c80eb01c663b486f98cb2bf90b667ba863d31961aca157c0f7063a2014157914d01d23cb4a97984b05b12016a3a80f6855f03dc31e831d0d5619f45419111100a007c15798cb299e3fbc4b24805863a2a0c88880f70c7a201416d80e501be08fcc764a8385a603dc4ecc6e70c7a4d8cc0b866929fd25960439744900b19c4a9447a1b09645f239fc01d017e0454ba48fb50dfb062499f41db8332076a1e2c3df078a021cc24457b8b6a17ca281d5cb239a432a200d75d0a22148c655431d863a0b4618380f70dce18f448e856505a2136433594fe863b0c7418380f70c7a1aac18d98cb0e710c7618380f70c7a1aac18d910b2baa4392178c62d2e0d0b4e1a780f707021bf2129c21f0ad508561a780eb08024e5a0edc18f14ad03dec2e8253062e03dc10a81db00da0c7418d830129ba577428182ce84a70c5c10a8b2f01ef076c33e80f706ae3c3a07bc25300da0c7407b8dbd00da0c74a7d40f780da0c7412980f718de08ce3168b1e81ef0b4c178806d042a094c0ed831d0e7e03dc52c862d15dd03de152868d0b26063c1c6840b07260a8c25a87b10f66053c0a88567091a0a043d1879b207248ac0db857b100a473c119862d1b46363c2ad80f68e7f498466442d380da0c6c18e941704a7076c379962903b60bc410a806d06364a3c12982d318e2276463a8a8925d25622169c2d31e3a1cfc3d0862d14b51e860c78edd0816184428f814f02a2365485d8da88e7f636c9b6981285a727b46678ccb153a18447604253842a076c18b928f2c720bc4036831b063a0b4c39f98e50f42094c0c797cc84a747fc151861704a51e866368a83031e47fc151861504a51cfe0ed82f10cfa113e39f8f0e85a70b4c4e38c1714ea30640c7861123fd0b4e379844f05a61e840c6818f15321844b8088548f4347fc1c9851f0a5618442b38ca323be32ba169ca97031e0b4cb69444f933218b44f342f183b60854036831b063a0c5c17889fd089e5374aee8ced0a0714a4281444f85e20c5c036831d089d0bc618b81db00da0c6c17894dd2bba626a178c31700da0c6c10a81db063a558c299850305bb158c86e42d38a66094e31795d50a05076e036831d062e085418d81db1d8a0c04298847283b7076c1298231048201b418e8317042a0bc41698db7198631a44b28d0b12ce1a3486587590f4a1ea43d1879b10be1ec4bfa91692a820e34140848d23a50b4e17881db04a608c40368317042a0c6c16e82d3198a28e4635868721f10b4e18b806d063608540ed825304620bc416e82390d021e8476a851f21f260541698c50a1f3432c15287a50f461e6c3d882e921db04941c64ed58d0228cc4e890cb054a1e943d488470f36217cac497f505d2461caa08601146a07ec07c85670c5e2f0c51047a1842a01b418d831d062e279428f85330a5632ac281928b193d0b766838d0d1902309c4fb86810a3e0a9481c8cf30f4a1ea4423879b10be562417482e7230e1b4c16e80f903f6159ca7b42f180da0c7410a82f103b6094c1188317063643b43d090f91daa275c29785190a4a140c62b928b18953b563468ed5219543e64f5852f0a3214942818cb1251632923d0ccd1148a31dc0cc87a1219543b66168d19190e1a3481c87a910be5f3c36a86d31d12340a178c1db04a601b418e8317042a0c6c1784ed58f521e8c42f87b1206e1b52178c2970a6214b42918503093e193c317863b0c4258e492198bf05e22874aa689de88e711ccc718ed4a13b2cb44d593ff16cd420e51e8c6f19924ffc6c74f658c761ba62df965c8c1318b45bb42ddae1634220edc2dd093e076c202c55f08ba072a0edc06d063a076c16e8abb080a0c5c18d9082880b076c036831b05ba2aecc3442dd842a01b418d831d080a0b722d8cf650c12066457442dd862e08541c2806d06360c7416e8ec503b6167c28186e926b6184c39c838f2852429421492eb1df10b7610a806d06360c7416e840588ba590439c42dd862e0854036831d0a060c6c202853327c9076e10a806d06360c5c12f8fc90c7616fcbc995ad21be1174b2e86bf03b64d8c2d882dc842b1aa410a46e99b5e31bc6de8d1115de368c322c56d24a50856c2e8214880b1ba4299955c85a712dc9cc8291a72e50a210ac405069e0ab41a182150c42159448e864303950856036909d042a0a4410f8405069e0ab41a18621093e528c9274215a56e01b418e90f9062e0b4c84e8405069e0ab41a18621042a432418d867d093e43b4322914b210543e6036831b30d143b611486532392634a84ed2b721391016c2e8404880f1584b254405a1da01b420390ed052243e410a806d069e0ab4c86831d080943e6876831700da0c7418d834f2baa127c32586bd0832) (ReplayFast.packedGroup 6 0x4ebea0e93130c5e5cd29ccc4a1260218bc0d5970129dd4e4e0cb91fea6b315bc5674c178de64e9460b8fc90c7616fc1099788a4cf013493380eca65f11549de53258e1e019a839c2b920e54c8e86987970c014c66629851718c94c1e422884d0f1a1e8c3db94a0a5d3145c68352cd802622e2962c2b323014ae6a9c95ab24114ab60098358a55360bc5eb41ef83de4ca2951d13f2b114a7e29687e4a52747dc8f680cb0b9e5fec2529494a3034b3c8c0947ca51f036416485d52b0d4a362df9760a49b16fc926528184625cca930c7990f1a17449f4525197262e2c5cb8f650a2e2e3a91bc5b3301148b614d93b4a4270c2c8aa5211864245528e7d5052e1d1c7e14d871e8dc318ecbf9437b8dee53b41bd86e10b4260da8e6c6ab2ab2185cb4847f586221fd2839c5c720e5117e25c845ea357158cc7450938b86424a8d2c01d2f413b0e0128ec28f43170c3d0517d89c2509a8a7c6c5264945362e29904a21f12ec9cc510b86ca5f4a303d6ff0c0d442625b8f1ea1f701b494f46ff80ae1bfa64ad28b192943e6036910ea13b011c9d94b8d8d7a2e32775c0a91dd5424e15c932ea1070e1cb64506d8b6e5efa78acf152b29409e02392509fdf105c8364fb596f214c44d64fa986424c1a798c23b1f5252da581cb070a2e2c0a797c67b2c8539bebe787d519370d6c3179160982f128cbfe4b758d563cba597c6f72b4918fe2b080db0c7d2b061049072951732ac2968c8c95072f8c5d18bb52afe299a4ffc51b16c1235646a8ce293b3528456248d5909a1edc42287a30f1a35745e98ac12942326a41ecca717be3594aa78acc901f1a8496c4805861646a2226c44d0a2e14b4699444d889a35123d0c2b5246d167e25b93272102167a31fd329217a12dc2cfc83b2e9203b22c1c589272513ee18693ae889b146c6c5440b8c7a606a1c1caff0a5a2c1a16bc2d70a5a58da18dd21125250c1e08c8f3b07fa13ea16bcbe30a362f22061c69f0186559a16ac6a32a1d0b4e291967885a36214693852b141d0abe37b96b0842b156c2a941f59b2e2b5c65886d918ad07c611c826c83df0aac9e885c7272d0396b9f92bc81bf037c072802883d3330c652850d19610796298977a83c314ac4f24107820e5f420e6c1f506ae0b5c0f294108293065c20541078a62145c4f040f7895a5a4a071cdaf15de065c68840c995d22b2c2868ad680db032403682ad01c60c1cc3140e3820e03da036c0e300da0322083d6a5019103ae91692cc81c7032418380f7062e464c373863f23490326064917b019259fc07b40c98192038c1a7902703de078415680eb060e45f441e821513fe3f0c22640eb81c60c1c06492b7107a0d3c81381e122fa085415740e385a603260f480f70192038c183883d13fe167c54140c981c619f406480eb05aa3c3c15740eb8192038c0f480f7107a0aac81380eb01be03945ba920f0412073460b84a1055d03ae07192d503d203dc81386c5019220f415790dd284a630a064c0e303d203dc183883d264607840f780c921ca041c10b814881c707a407b883d15760c1c0f880e301d603a45ba81e11cdd07c60f480f7060e4c8c0f081ef165d07a616881f103d20d5c46a82970ce22a2c13741f1909e07c2158c6a1070507c640281f1052318f4c6541f183e2538ca6741f183e20b4407489d9056107c618b829105a207c4a7187a10c5a0c6a0f8c1f12b5e5eecac1431b9e622cfa168c30705a21b9ca7597ca85a3094c33e8fb50dce0b442af95450d8d0b4618b8291060e0c6c96a82d11f6a160cc33880e8b074a8c2c1817b23613ed6168831b29c61dca7c4d0d9045113de27b8dbc9eeb184c6d94f31963e42745bb480f9a2226344074f2d803e084278ecd710a4a36ba407cda315de33244078c6e8f431e846884edd8c7a5662691c73f13f92a2e31e86e72daa19423d0d0831b5d1cfe4f5835d13ad0a46148883d29ea03da1e2c0291e6202e42824291b0ba0a4218ec7e11f110a4618e829100db5a94a09806c85ff127c0e542af8ee6533c24f91aa85230c741e281e105225e0410a8291063a5e041a783c503de078415782ab0cfa1cfc3bf82ff1516483c109849f0176193c30f83488e7f1aac14892b71a461dca148cd23078a07bc0f082af05560c7433e87a10efe1714148859f83de07842cf82d50e7e03ba2cfc67d03de0aac0f0877f0cde03242cf93c1030e50ba3d0c3c503de0784157831d1dba433c5ba80e30f413b7669183c5055e1aac18e90e50cfa032416a8f0f0ee5032624f81ef03c20aac8be926d04262dd40888f0101920be276ac6470c490bfe0f781e1055619f4353877f05fe171408a96aa8e7f45f433e82ab0efe171439f4d23878a07bc0f082af063a348c15789ff078a07bc18e86ab1daa0d3c9db92b721265d9410994cf093e493c1ec95fe9dab07bc0f08edd1daa041e5ba810726b25ef40c082f89dbb07bc0f0821702923b5606f8b749a4703a4597d0cf0f4127fe15589ff021e2cbc06f84c301930604064444d86fa0d121e2c2af05560c7433e93231a4611343538a8301d6038c1e28ebe95070aac8889027264619f47ba823f1daa2a0c7ba86a70d8a3b7430e877f29be57ba76ac6272606127c2cf8117285d113669182af204e1afc18e91112646113407580e3192a2dd4737c2092bf9113669182af204e1b1435f831d2222)) (q (ReplayFast.packedGroup 6 0x58e435788451086213486987b7032a03346269445131e1b8c0e783bd9e264604042962a819b0e0cb1c86af1096204442190d3108a1e343a789ff019a17549c98523032e4b1ca7e8365077a43fc472929f0fa9175642190d30a462b0cb048a7a819b1abc42687b710861e5c86988450fc61e342ea80cd14ba4a3c622893b1ad2550499694bd2dc24ee4b0586330c6215d4a394a5d9886600c6af45d58d5e21145408adb15ce2b144c785b50952175481d49ff93fe29742b687d51936215252ecb8719cd06561c18eaf2c7208ec0ca8bfd17ea2f045ef8a73180e12a4ac785b5246506563db823b229a0d44757819509962054ac798972c55205652e960914d1132e12088cf11a22e4c5fc95412dc24ee41eec6330c62474a0cac19517710b3e20282cd07ba132cb5e83831f661abc42687b71606205416791592af120567d984732e3221548ea965101b245b2265c81507063ecc357884d0f6e2a0c28b92a887bb0e0c20282cd065a0f742658c4d0d0e511435796fb0dc621341ae884919061edca9344cb80260e0c8fd884d0f6e2c0c26582cf206e2152167c523059d132e8fd884d0f6e21143c686812e32475416181cf0b9e4ae441c84cb193d2c0e8fd88450f1a0e0c4ff8b030a462e1e6139803154d2c0e1678ce71a5230821eec383059a1014a6286af108a1e8c60983dd17fa2fd45d78a7310ce2e6a1eec383059a1014a6286af108a1e8c609884d0f6e210c869832d04825cdc1ee8f65240e442cae294bd2dc20e343198631014e165c46788d10df525965d08a5d2f9e29a2166c32d09221174b2083830d56101422e8fc92c721abc42687b7108a1e8c1968491293e25949df82cd170e2c0c9e088550cde50625c3c6ab059a2e1c5d78bc10a062e6a5c3ca8310aa14442b78bd692cb1014a4f896496072c0c62694450a065bea581cd0d19de143467d48d5aa823a24a5e440591aa4db419683830de624740098b212c72158c1a1815d09421abc2028383164258e4357884321a621143d186f3123a004c0ae8563068617240b78b032a7e18bc5c38b8f0a36316608c8cb320d62b625c7c51b18b12e1eb0f811921a92c0eb1c86af109a1edc42190d3108a1e8c3c684a10de60e0c5818b87225a146c6c14b87a52631fa581cb031849101642687b71086434c42287a32c72101460980f7170e44b43fc8bae970f2e6c5c393bb171d23561968b212c720cb42b186f3068653ac46a4c13ac8e2f02590c4a10de618eca8a434386a208ec97786670685235659083830d5e17240b785270a362352590c32d0b92004c78786671e5205bc379838309420cb40098f0f052e194431786af108a1e8c3c683850a4e0b3c86a8e551c7e5c8cc7f97409607318c60994a114fd27fe6728c2530062a92202c84d0f6e210c8698bf5172244b45db415d89421bcc2b1845d1f7e44cc23a804b04c240b40ae8fe8865b0cb4202862d0522172412d94750a5a27fa202d4e3065b3ed458184050aca0cb43168b0d16422dd6a2280cb0eca46f2196c4050aca0e0c7da8b030d5e21343db88450ff61e34421862d065a2dd491683e5248645dc22a9245131e0a7c2e78702a48b2c6c9de8b18a45b0e0c357884d0f6e2dd442193b5288a263c14f80cb0b9e49125bacaf927ca291a196c4b92626159c42a945b065910167da922d16ea0e0c7da8b030d5e21343db88450f1a18b4202939927fe4f94c018b332bd62d5a9ffca4d14ae295452393ef86ca34a29f2cafd2bd62c1a202c49f08092dd67da8b0316e94f162b392d69f6b1a0434393fe96072c0c9b686f3160612847da97fd0d5e18b44228843161a2c845c1878d22a20a7c2da80cb248b1c0c856c4a51edd3ed61c184a10de647ec421884d21a61edc31692e10c5e3ed485694ee9f6b49147da8b12a48b146c59a912d162d2c0e581922d8d5e21143c6862d16ba296c58698031641480622e85fa9f6b44b45984b03a78a4b821c1c3830c2e172458186f50532493c0b783731f6308ecc204cd78522096a581c3830c2e17242318b030dea580c0b7981f15752c0eb578b7488c71bdc66b438380da0e0c33d8b030aca53ca1c1cb031f6a118c14c8383107b08ec5ea914d010a3ec21c1cea506aa1bd47df8383189a1a1c1c186af108a1e3441e8c4d3006320a41ec7a30f1a5d0441e81cf2e3d3efe2af845d22961994a244fb596060e0c2318bdf1d4a148c5fe4ea5835660dc0c491b081ef297c52e8a6914de299c15280f696073a945818fbf1f6a491431e866b0cd2189498084612ffd3ed62b2838327fe18b47da898f288a073c065922d237b4c9c2264fbf9d4a128437a840696073efc8de92450d3e18b458151bd87064f927dfc38327de4f92752d201070618b47528fbf23794ffe3168b20a7cb18b458652018ac6128490093e50c5a3a64a2289970a562c529f2c62d132a14ac58053c58c5e5cc4a7753c188064ebc11c8ed0a77f02141f493c4a76f1f54c0893bc89231174248943d0cde511a1c1c06d07054e6658d852316290e0e1c19399276e1bd41aa891d05324e648fd88450f4653ac9df898f039e621ca3e823120721eaa9dfc6ab2c75310e621852318b54ede37a8355123a1aaca7594c2870718b49cc91fb108a1e3434096af07064ed44c7829f22a2173c41c80cb094a3dbc43253b5963614b458953b388ba59021c1d6af0705) (ReplayFast.packedGroup 6 0x1f9487f40f79eb217bc7b540cda14a17bc83040978aca56ec913401b8036185c2e48cd7012e006c066863b0b7e3f2475792e1283a03dc24f8f650c9e0a140ca82bb059e0b343168b790a2e2da2167ca6128122ff428b8bea857718b458d8517162d06561c180cd0c763f2404b8eaf25c203dc7b2862d166a145c59c40f7870616fca0e801b0c2e5e240fd98d731b21a1ca9880f718f20a7c1b29131096a1e640cb878d2b462d2207bcabf156a4fbc55b40cd812e006c30883830b92033407b849f032a0aec16794cb065a36d429185171aee4a2c6ca432d859a0a142e892350c9d0b3e6038a6f17e2532c3228bf88577127ca658c670a4614c462496e927bd065624f855f08ba12440e540f78706006c04b80cd0c22185c5e68d4f18760d9407b8d391a520b346a0816f850a48c207bc49123110336308862d167a01261a8823b1a8e3ca48a68048812f025c066801b0c2e17240b783830522127c0ca80f70c7616fc12f8c0f1eca193ca0e8231050a0aec3ac82cd198a145c65942cd8ba2578215dc62d05760b34686851719f50b368ee8cf10a2e33f215dc297164503de1c1801b0c2e17240b78291032a025c06686110d564b7c07b82bb29960b341678da910ce36d2167c29f0c224774b758d9a859b333c65c8d2919810aee308845d24860a3415d85030f4a44d498d42bb9946148c660428d82ba480207bc2910c22321468b91dd1a0211749218ceb0c5a148c59e95dd1a11033600d86170b9205bc30880f70199065604b801b01ee185c2e4816f07062e84308849f032a532c146863b04be3d943278231050a0aec3ac8a9d2aa6502215dcaaf308a34a4552428d95ea2b7c54c8aab10062b9a0cac61108ba3f249218ac90a22148c56a934715cd03de30b85c902de0a441c186110c2e17240b780f7093e065422e828d29960aec31d8f650c9e0a1460882cd032e0e442e8976a859b31ac2398c5b204a314215dc6ab25be31d460c8c5f0c06603a146cc2b181e3d946138517184506563088fc9248631243168523163a577463340f7950a303c7b28a810a2e29f204bc01b0c2e17240b782910706006c30b86110b9205bc06680970c2e17240b780f70c22127ca658195051a18ec12f86e90c9e08c453082850eb250245d7428d8d564b7c6038bf11756180c5fc419597822e745dc86d9176d03de308845d1f92490c5ed85112b8a4d1c5f340cd972e303c928409794de3d946078a670a2e29aa024c2bb03d5006e19680490dce006c1a883811e61006e024858d0dce18f4196824129c651d437897c3019a025c35788450f1a1e8c0ca80f7053e45444c780cb03b2074c00d986d0802145c3b28a8a80371abc4218797311221143d1828d0b9e20e405984ad09662a44447801b21965fd490a832e851b2a4c86595cb2fea0cbc058857c81ef163437897c30c7a1b9c04b86af108603dca7e8285051a430207bca7514fa29fc54284ad01ed06561c194e328ea1b9ca7590c2812f5f0c1c19719012e1abc8ea884510861e8c0ca82cd30da32d4655967719810b3656d8ae72cee2b420cacc1518ce589c07bc5b52ff5025e6408c27154e33f46848cf302a216d4256883722721ffc2b3854b08aa025a066c38300921634a7194750de25f0c37380cd032a1abc422884d01ee1edc0cb8391050a0b5c146c49f26f506565c48701173a1a1c28b86af176a211474787a3208503365f68b9314d62ee45d3868702a21abc89f95ca80930cb41c18405059a033433d8565032a0a3475796390d5e210c42690d30f6e0cf41ad8049059e4564383828528fa073c4c78a7f15121b7454242cf865a101416680cd0706065414680490cf6159419e835b1d5e58e435788450f1a0d1c1678c2e868f215486a96210ada5b3c3178aa5274239e4bd6991280930e0c33d8565067a0d6c75796390d5e21143c6823b229a0d442658707050a51f45ea81cf0092263c164962b18d6316c0658741264e314219ec23b229a0d448b092cf068e4a6c19e44cb984e0b3ec73898e851b0e0c1968405059a06540668565051a0b3c26586e3032e17543439445131e0a7cc4986af0196173c1ae8845107232f43d19327095a31622eac19718c6307428b815111061754bee46e38aca2dd454444cb9a0a30bc5578c89288a0544065851710924c9c08c42cf98d611cc5758cc5059e367a146c38304821a048fd88451086212c426874f0f1a1e8c86988110f6e0a3426597370c5e39e437194a12726065c96394fd06ca1b3c2ce88dd253d1b8e5d088550a2e14c42b68acf2f5a2622265d1fb1086434c42286810aca0e0c26586e3288a263c14f80cb0b9e42b441c46e3a3f621143fd96cf184a302c42a980523061756a20811889972e8455297cf14ed0a368fd884d0f6e21143c6838308e65c6442a90d505861234265838b071a029c13b8857051a54e43c0890111fe1f42265cc81184e2a9c67e82cf82a221220cad4c50d5e210c42690d30f6e065411d8eaf229a0b3c5fe8bc114e6065cac783912c560a140428bd4859f08ec8a683510f6e0b3c26588152726065cac7835b07220d1c142833c89972edc7378b88859f132c5dc4195a98a1abc42687b71086434c42287a3182606541678bf5175e29cc3fc8b9a859f2594abf9717272506565f68473172629ac8358ba6819b0b341c18405065a0b3c11d8eaf229a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a5c1f383f1160534c60368c049a5f18b46dc4d2da7c2006cb344d2b9d8a006c5874d298d221a2463b4d1b950e03646254d1789520364a2b4d058a2614344de49958622006a3f0c62d13290c763f0831c9a03007c7424cd58752006a428c3fb19aa086c1108ecf2082416c428909899ab3bbc2f38eec999f14fc2c84cbda6a62aba65cc0292e9e5bba3a3c0b10a861d1a31bca5d16150dbe141848d06de1b3c31b4cb384a20e42646c67925e53216501921699071a34173971d22d130ce14f83652d052f16c068ff094071f8c3c6928e924f249c5e2492981a20644bee4927925233544938d2d0dea30cc14d86532bee2aac1a6983f06420c8c5018d310a62458c6954c33924e4d4c6964929925234cc31e89291a6645146194929924e34b4494862f168a30ce4938d2d252e0fc497094ce968b4c7cad08ab388c24a5a494c9291d7a30cc6419667124e34b45a28d3107522acc35788450f1a0b2406580d90e96346a5a2c9291d7a5592494c1cf124e4b546964927990634bc49489270b92096c6999667190a32346598cb51a621bb45a281d72a5a52bc4ac4b45968a249c4948c831a5e172412d8d332cce32146468cb3196a34c48bd8fc5186618bcaa0885f18fe2aca65ac3610c2241eca9c862d21aa215438380a72b2532ce6428c8d0542320c2e4825b1a66599c6978cd5196634c403f86110d5e4e743168845039e2d1418587a306aa47a473e9886996718b45a28ca386464552642cc830b92096c69996671a5e321469886110c5a2d1411d8d47039e476414e86cc990b172412d8d33190a33548bd86ed18660d946518b4503ae3af4a5792749947351c64dc3531f89323e1ad8856990b32146988c89864619dc1a6864985361924a154c85803618b41bc8b44978b01b45e24c838c763f2491c8c832b3e11849e14c83838e16fc696941300fe4b6cb5641c78b7e071ca8d4c7f8f6e1e543d494a098eb2f448f68c9898c71e343fd82c323da19746488c8f277a326262cc6af23f6316262fcd5119be0d8464b4c598d06353a626c38f26121dca621d77f0bb930be33486712f6a5ec2064d57901911146b15834a822304442284c25a6ca1932603c0a5014240425cec11b3122420c0c88d089327301c4c98d90954f04940938eba8c132e7420e84371d6d0a360de806d03f108ce6178b1f0466518c3044233985e0a34634845d046631bc54c927d154e008c6128ab4846708cc617c28d18d21244a4f8c570a1a4ecc6254c25897212fc625850d18ad307632d9281205d206e42f8ff08f3f16e411d94f1229a58ac366479183ae01b45cc46098c5a31ba1a3c7711b5e18243c880130aca12dc840806d28520d1c076479180da2fec25b97ff079650a43b88daf0aca4204945867b0046038405e8a3718262ba463493a10f22206c3cf81cf03ae30745bb479fa16236cc3cf957a983b50a40708565096e42049458013146e304c634806d17f62ba49d0878b23b602ec05e87712ffe52ac01184e10cf642c440a93112e36330c13698b52205304e25b85652102443c945974f1826244c7614c13896e1594840910f1d7d304642288430ff6434c9db4c0b88f620fa244d1b50f8a13cc24498eb28dd301e4c9920a97e305ec0be94d097b739c45ed812102563a325edce711cee39ea163c2c71f152f06c458a2097573dec8464b9da02e10ac75a412d9eee04b40908e9697371bbcb144b97803a63e25c7c62d13192e1e8eb82c883575abc0d54b759c7a26aa5b4c6bd26f906ae1bb830b267606ac5934b3d804600740fc4b27a2f60e3a591c3a921a909e61ad91a883ef36f427b90251991079e0f381f7113506de0db827921b516f62b6935883cf16f40f341f78cde07dc86748ff8d4e23fa581cd4d0a1e35d257ac49d0ac6592a322c2b70c892bae2b0835e95831a6c2fe4a91abee19e42dc8a9115812b46afb97bb2e8d2b06afb92d5278e5da4c199296956b157c22e8fa6955f57dc14d96590dea2aac329437f8d424b64205837f047d2aae2dc984e954f187c310975a953b4d0498f46ad8d5a036a54cc5b928392a4615980509517063c56840518bb61774028877e9513352c2b68d36950b2bc45428c0287eb0f841fa974e950b03646b94a83aebe11d253ec23b259e563c1ad8a7590be47ba196c3610ada0cb40a895ce8ffb0a843458151095a3f64c02862f0ffa200441387a90b66602a537d13702e9299e6ba80d915e529765ad80d914b11a96352825f21be61323f0c0030fc2093c7c849ff86ee045c17c496594b203444d5490182a22fca47fc2b72f91142e08b817d04f6142a472c83b21e123765bb89ab03222962433d3750da9071615a81c490af0acc9674849829e157caad4837a472521c23b48158b8a3fca401c2b306fe4b3a0e2c1df03891fe6c7093128f3f3dd46a14781809a07e2380c2b51e651bc6340958c8dc70acc560464589863df2301d79f2b65177e945856501b5014e035808501ce0fcc02940958f3e02543b245d58dce4e222bed22500d107c62e381f0899707e40de925e8793116c1ec85c507910b4e169964c880b12fc9d74401a902189c11e802883cb177c295853117ad07860f281e1193d0e0e3168b26868f1594c6493272f5a254c0ef81f081cb4724072432d82a24e1a167c6f506aa3efa00dc06d00350b361e585d68577054497f41958722) (q (ReplayFast.packedGroup 6 0x38f42228ec9006214e40988187030a3ffc82c8ec70b2e019438787130f7a1fcc1eb801b0a7914e6764803100323ee4780814b02fa05dc82c8fed09d6481439d87430f7a1fdc29c83d69c7b443c22c90511a5e63246df84172ffe132400c9053075a38f47dc8f0109da38fc82c84890f761fb41e7c3cf0a73006c29c4e3f82fa4eb271ec019026237fe7ff8df9930e12526dfc40d20a6106c6dcc9271b5313b42738fb9092b061c82c4459a21e34bc07080e70aca13241f284d308c20fc482a8495027a04cc7ff845921d2446432193f488b31afc82984590a7f109c82d44599f72414c27683b10032261c493845920b25e8c283853f0cda4434bc8807e9b4f105c2b284c91c6200c4032870d0e1e46d43de938b07a2414c00b83af2cfa48a482a860709d6188482c96630b2134be24f85652fca125635f8e31284500666978fff00321252090c06d1b65006600c90570242128c6978fff02365f946d341218032415c08d87291a5e3ffc0908f8f008201b46d48db381e203b405f84d69b531b140d78d7782f647a2090cd2f02423ffa00cc0191a5e3ffc08d8d77007e01b48138da79f1e04860908d9382f23ee26bbcd2f1ffe12560bc8d768033125400c8d779e0a3b2200cc4951f720064828811b008a01c403681211f1e35d61f280f0892b34bc124c1791ffd080604f91ad0101010e21d8ec88033006401bc42f20b500667a980191d92027c6978fff1a9a4b4410040199ea60064021804120523e3c82d85d3006e09243df84cd07ad09266978fff0e3a5304041c1690fb100667a98037013e416c24a82212052174c00c905d23361f6c3df881307ae14ac30d4019a0b612547a982212052174c01b80830ec61efca418edb003241540ee86210491020e01b809f0e3a0954041449580da3d4c6978fff209a089c24a87d982ee3fb224ac09f1a5e3ffc08d87d9092a353623f8d3982fa41623ecc037013e1f6c3ec87bf0e3653040418169048209147c7904b01e20a3426485c907ad34be6978d3902563e3a69cc12f1d92046c02080b900da03b2699c06d01e1001627680049a633f2c7f64d2f824a3ee268ac06d01e933363899220996711ec82a4c738b2a4162602c1671fd92e7621c905a970310fc82d4b0383063fb2579cdff0d8d2ad6af094af1d79299e0368bd894830ea442a49fba3d662ca205cb9d13f50dee25285572bbd090ebf0878b2282476c9609199259508fe25480d924ad06b6121837b1b6606b45208dbe835b36cc579840b1aea090c0d68d15047e33340368c0514ce200c63998032a0e1e4c142875317aa01eca914a418486102c6ba8af3047e33340d68d15047612446d3856d24a631cc159958f26222004b39440b84860dec11f8ccd04860d440d6840b1b7e34545798db3047612446d3856d24a655dc639486785663caa205c67b048608fc6668565314d090e0368c05170206b468a8af30486299c205877da6ee05d4375c7510ea644d43da8cb30591102e57981ad1a2a065cbb18db284872e0497a8d2e847f06b468a824318e60d740368c0515e608fc6d981970292102c1c6423f86f608fa121c24306b608fc0368c05035a3454579837b1b66065c1c6888308171ec40a8878d1b4e47dc065934b14cd090e121880f1b7d08fe5c08d2f048636fc1958ad1004608fc2054243848634c236bc4b9156916ce2b8877c899f15b40a88fac848706b468a86eb048647b4a9e878d0f621b5c2d98db2848706b468a8361048649dc3d187b10dae36cc3d2913523ee0afc267856114cd090e0e786eb0462090c5c082bf099e1b14ac886eb835a34541b0838b0f621e348fb82bf099e159453346d7835a3454abf8af2899f06b468a8361180a2bcc63f885f099e47dcb40878b0f1a065c8ed87b11b6649dc90485b3848e0dec5c044cf8196299c9938d9310ce15d49a58da686f706b468a837b06b616cca728dbf06ca133a2d9d53f06f606b468a8ccd06c218f46df437b86f60624a9d437b8de654fcaee837b1aea19ec2b092ef0b661d9c60245b3999a2bcc31785b30f1647dc06593291b26104c9a594951b4e129425e815102c660047fb87a709ce4f722d9d0d323b660040a781511b4e523425c987d0ace1b5c6df437babba353457984c900da301406c837b199a16cc33c8e451bf2449c07881412896103c82f45b386a23c3a267c85718e50dee26497e10f16476cc00814f02a2369c85d8b031b2506b61bd8ccd06e606b414c86f506f63ec4666437b9a66369c69c8c73054a2bcc0a88d771aea12a41bd8dbf0d1a0dac8f387a50f4e1ea441387ff10be16cc9608455274e18921bdcaf3099e06b431e837a899f35dc6ba8d331b4e05440d68d3918e636cc29286d9148236fc03686eb180a133c9e698009aef34cc6d381ad06aa34e46398f2f1b661b646df86eb123934ce16781ad970234bc97a81ac94df03449d0819114dd06b69ad8db91aea16e40d68db3120a14846a641ad970234bc0d68d331b2506b63b481ad1b4e19e40368c050dee2bcc52080d10ac61dc47a78d75199a12a4bee968d2cdd06b69a386790ab63d3c666806d180a34e46398d931aee29040d693b3160535de57993a10f161e5c915836b237636fa69cc06d15e659646668c051a720d546bb8da70dea24746ba8a6709525474b3785970ace54ec6d94d77859e34e665e935c9a67) (ReplayFast.packedGroup 6 0x6401180ad01723ee40158f53232a11b482b836d181603fc3a187df08a63b2403895bf07f20d8c207445388da415c0028593014a10ec224436d8032105c2218ec9014a0db2015c0b91f7202ec7f683b70032114c20b844308823b2482d9057279e00ac3868167236a3ffc5de8d3888a702e47dc80bb1fda02b400285930032302c07f873d22261d6c38993351ffe445c7648b81279d0a2e002859300320a2a224c4691966124a149c099003247849e740438086415a015c02b003210f40044069833e13b41ff875680134f3c04c92a0800b002400280691d9201bc699422d80de1dca034c05d00d20a4c011801d2d9601b4116929731990a4e00296cb00da526a090c0b900da63da080c6472099030e764801900cd01a60348009088e11040908ec920a63ee427680c280d3415c080859b1ffe01a469c410180d241640be8009052604021ffc7c5236a0ffc00b80fe8203415c7ff806920b20404828804f0012105c76484531ea65d4c2244453815200641b6c46920aa11ec93c4069a0ae16542b3810120a2013c004800500320db47ff90fd1f7213ac22980691d92110c09e8509144101a620b801900d1114e00c91b5177a1f62034c0a50e1a01a21b6c009000a0db4699818d2759112600280191f8630144c5436d82024144090c0050172001a080d0570012105c0028019024241642ca847f08923ffc0808fb9291e3b24145c5af0e2e1f7c41f4101815211fc2ca801909d6114c14581011fda2ef43a187df0925040600c849303021f6c76c904f0e7a0db40804453815220243ee849288931f64090905920ae05e47dc84eb0b2a0f2c0048417000a00645de874322261fdc389853b0b5e3b2409e8a2120b6112494b85f68243048417cc17d1ffd04861e58009000a04847dc948f08a5048600481211d920a4e03780051a65048607c818d000a01740a58d3281bf1e1c10240a3a83e260a004c00501be002482881211d9210d417c825b2c9e384c0188739299e032c00c806d00ce530c3868715236a1c14149963b08b2028a149c4e1003261dc08781770a71028eb1e829b209a18b4051829288b30a7cbd5915085f3001400480df0e72533c2f085db2caa57dc338866920da4fea090c00501be1ce4a67800902660484b0b85da82430be4002800901be1ce409991171ffe04842b3806d2986533c12d964f08b25d0cb1d807f053e320c1b2963d069a467a22cc005008201b405e80f485f300240ced051026310cc82d41218e72533c8289059220e61642cb97430bb6384c00d8d43079a35aa06fd38f000a503c6aa40c3803211b42308f530b1e4152004c009009e001468a40098242414c00280191c62008c01280bf017202ec5cb8fb91fda04c427088ff240a1cec3a1873d22261c6c3ef875b2c2e142406185070ace1a64b1d87392c9e037ca6180091d92445c7ff928920ae11b47a993f702ce026cb45819c80131c4c00c842900124f3c82b81a588da3d4a098c0b91f72048482984ed0a7e249a090c04f000a38c49118007017a439c2db950d2e361a5ca67400780da63d2002c0cb0032132417c90570242001482980071f722e740988ec9014a11641db87cb140e03a40a58bc9156e063460585350fda1fcc8da8713240a4f3c0d294db02d9302e270840c8f970be43e5905688b304c476482f920ae04840029053173a132482887cb003216bc38b87df0e261fcc29a8c0b09c21162098c2f920ae04845ce91170262415c7ff859b20b6214c6a183a900364a5c69f413185f2415c090800520a62e7488b8fff0b36010403880e109a60edc82d81310442214c6a183a900364b5469f41319c62089c88c9618800f0be482b8b9d05f2415c090800520a6061c82c85950032281c09981311d92001c91c4131a0aa41649788d3502fe60c2003c2f920ae10ec00290530242132400c84e109fa41642ca8a070a6a04c43f98ccd1ffd001617c90571b7e36e425b84e105f2415c21083fb02423ee428485070ace1a9c34f80051d92445c02080711ffe03a42cd80071792351461b836d053e320a002c019001200148898fff240a1f626dfc7cb1b72138417c9057084204842648019140e14d409987f300123b226dcc2f920ae10840908db88a7314e47dc4da7a40a3ee2090c12105f25ba23e5c59b0b2a34e47ff412185f215941f296070241116691c905487af55842c842f99c620f5c88782f920a611641f2804f09a60fc4874875f2232247400990f904561ca407082270c8e4fd222cd10f1c624144bff95f50cd619cc25b86b51ef63b5c20a8ec92a561f2c0c3818520b23b1c22c47cb8cd61ad425b86730cde3ee478087cb1b4e3ffa3e5c17d02f6416422cc6df079f3c6c00d899285f3132400c84591ffe1f2c828841b075a261c82c81890306061c17c8fed1f7202d427680ff0e761d0c3de87f7079d1f2e22c8fff09920064230905507621f2c6978ec9085237e2697c1330e51163e214858e8f97118482a84591ffe13247dc853f09da0ec400c8987304e41643e59113030614e69028fec88b3006422c846d07ca134c23083f11ea6415429c911702623b247dc842909da163e2c793ce8a7300643948ec90852096c0bb817d02f2283ca46905921d659aa22cc01920a205f40bb817920b23fb47dc84eb0f0e4e7a1ebcd2f09920064887845920a26324bff8dbf082e))) (q (ReplayFast.packedGroup 6 0x3240bc81651ffd027e0028f8f016200643f787ed234646d493293a302ca09247dc408d80123d4c0419059000a3e3c82984e708ca11a482b9051040a5e5cbe24083800a3e3c0218fed0106059417c408380123d4c234905105f200147c780431fda02c479c808320ad010e02180091ea6027c82b859508fe00147c7846920a210b404684930fb61cf49d1817f1f71023604f90570152023204fc00908ca3d4a046c1771ffd00260048fff011a416458180091ffe023482c80051f1e05ac00b8083830e037a004c4550106002469c4083800a3e3c00c809f077e048482884cd010643840bc84e11f7205dc7f6946124d24812090c3bf000a3e3c71884610886011400b923921a250a40b492231fda5e142db8023018e130204fc08308c2414404f8d92818305fc7f6409fa0a600147c78d39274644549cf4083800a3e3c0418016811b00147c780330032026c0b585972505002682a80051f1e3b2401680190012023482b4081800a3e3c0bc817f1a623ffa004cec9000a3e3c016801908ca11847a99051086a00240b581690fb23ffa021c18320b1005e82b809f000a3e3c01980190086414421684cd29821c8438e80170c71010e82b80051f1e00cc021905508f62e7410040438102415c0028f8f0066010c060905908fe0802060c0810086415c002817d1ffe166c1498ec9008a110c0388121028d020682b80051f1e00cc829842108fa0802021c4172472138486883b9000a3e3c00c80431fda04f4230846708d2011482b8f5300e200cc0b4809f264e02041fc871d2f0a1cf40848da68087105c91c84e121a20ee4002846108ce11a47a981631f72010c0609327008a5e141fc4163800a3e3c00c977d0e7605dc38d94651ffd04f62308042824313f491c40f5800a3e3cbf6873b0e365192077c0050ede3e3a06fc0051f1e037c76480a10e62118482840df831a00140a38fb91f1e02c400c872920a2499439791b51d0e481482984e11da502f6053923e809b01141fc923104424b52003c007076e0134221840c809b415c026923920aa3b2405280051f1e00b42c98019220248bc3ed404da0ae3b2405280051f1e00b400c841700c61c3438991b50eba164c0028f8f005641642d493a31b2500ae0028f8f003205f40c18fff1fda05940cf4007800a3e3c828905700563ee405780071ffe16a479c803182ca2c0a003c02b1f7200147c79051099a00640be81a920b213ac5084005800a00c47dc8007005705e40c385a8800f00ac82980311f7202e400380051c6202f406f840d22325adc27c948f0099037e0159053000e00141e0889b08a5030e33685fc817b128c002404da2e208aa018c02b20a6001c82880050032013401280bb1fda037c05e8ec9006203bc82b80c30e1a46d4902849d181503be05e8ec9009a02ec7f6802b20a6001c82880191c620a2c2d784810e1a41748da85ff09c2481205ec04d000a001c05f889b1a6601bc0159053017a009400e80231c62103c858840c81bf001c0ce404d800e414409880f90056414c00380051c6201347f680df01de3b24020806d01da03d42b096b709ae19ac339806f1ef503be7ff800720a200142c9801900ba02b40a587130eba4cd47a98047232a03bc076910f30c2073206fcd39009a3fb40028593003213ac5de874322261fdc38985350992037c764813d1a65037e0039051000a00642d793cf20ae3d4c2d291952c5263da026c1770306416427580f90056414c0039051000a164c00c8fff0b52037c764814b015a1c4c3f98535099201341a0816281bf010422289272d6e3452026c0f101de013488840ad80620192015c00720a200142c98019083600ac26480ad1f7213b475087ed236a12249028b0320b102b60158007099241441d6841b003205e46ff402b80563d4c05681211f7102b6002800720a2106c1fd801909da02b4493849d20ae112c06f8d331fda04f40c185a8815b03e41fd8459000900ae003905108360fec002802b20ae127429c800720a2106c00c948f1d924f3c38687c5273e1252015c00720a2106c002859308fa027c14584931d921f6ca4787c930523ee2003c0050ac6006400390530056415c2368f53015a41541ff8ec91b52163a1ffc3ff000e414c0159057000a111c69785399f7213b449384598b0a14221ffc007063714fc82940ad8056118482b402b800e414c00c847d084200ac18d87db0fae1c44056905508d23d4c9e78ec9291e3ee427683fe8637001c829842108fa00142c9845906363b2222cc00720a600ac699813d25123ffa229c06d224d0c6e0528492815b10843e48da9304d00ae0159053084236a41f2892680571324829842108fa00142c9801909c214d43f687f10f8a1f6cc13802b20a90266ab485a8805711a47a9809f0925001e0278005076e0264764844300e2302c0039057173a4f5c493400781323b2422183b7009e01c4099802b000e001487085852d3d02660568f530056013c00c8e3100ba026482b875f21d21a8c00384d32aa20c6c12090f9045502660568f53003210ec9e787170fbe1c4c3ae8099000a164c249847f20b2060c7f693351a9a3ffa056c01908da415c0568ec9014a10ec2be8452815b11b482b83b7009e00ac0149195000a38c42218071222e001c0f5988d2e0a134c2078b9d29125d84849807e80570edc02780050b26) (q (ReplayFast.packedGroup 6 0x18c38691b52ef900ae015905720b610e4005803108860edc6058005124e00cc994804c806700dc0199058806f002c0188443076e00247ff804500e204dc7dc8c0b124e01b40159057000a3e3c00c859527462f243a194290fee347c29d80d92b7900ce00482f8806300ac82b800720aa00147c7905100760ebc21684cd07a21eec3dc8f348057002c22280091ffe0014718802b0ebe43a40228729026e50a491196172bee13040be9858805700247ff8d93000a3e3c82884cd000e41541d7803b00123ffc82d843307a21eec8da93a31a71002e0048fff02f2002a00bc0090491002e7dc905309da00147c7800720aa0064bbe87430f9e14fcc134009802e00ac00590570b32159c0c680090b522e7449540098016005c82b85990152001c82a848500f21dec00b80091ea600c4828804b0056002c2b380051c6200cc7dc803700ba010c82e827704fa4134a3c904a80bb005c82b90530842001c82a83b10f92005c82b805d25f1010e1db90e7081a1a8c2fc84f91e4619d4749811320fa58ac0df82bc806f005c00590570b3202a400390550fb64402019c0051f1e005c00590570b3202a40039055090a125c3ed873d274500c601580170016415c2cc800720aa12140028f8f00320ebc01b806d00760f2c05484930fb61f743df875d07a2067c06c92ab179100ae005801720ae1664054800720aa12140028f8f082e00ac828803b075e124c3ed87bf303900ae0159053002e00247a9800b20ae16641b6402b882e001c82a83b10016005c82b85990152121424987db00ba1f2497c40178056001c82a801720a2002c2428079000a3e3c0468ec900663fb4018800720aa01e400b905100161214015808d1d9200147c784cd075e006420b8445130e414a018c17f006100ce05881650a863f34a2f93848057005c828800b0ace001c82a80051f1e00cc270802b1d92010c02e9053081a104c1e0803127e61adc266817f1fda15642a197031ac50176273800a80871114032402b801600ac02e804280cb139c829405d882e00147c793a300ca3ee2021c01700ba010a032c00720aa05fcc18808080873b24828800b031a00147c78019029a165c2668435140e3eac500403380663ee4032904d0c8e4174141804280cb09d4021c185209d00ce0039055002e41441d780051f1e002c24297ed0e761f4c003845720a900ae889871301dd005e00b8fb9001600ac07a81a480571384279802a802f005c0039055001612140028f8f0b2e00cc0bf87471fd900ce27084e700571d7c8294017800a3e3c0b581a4801706340039055000a3e3c82c800b090611ec82990570056005c764802d00ca1c348da803320a2110495883b71f72302cbf64033831a416400390550016120c829847b20ae00ac0028f8f002e3b2401680650e1e1ef426683af07a1005e0c69059000e4154005848320a611ec82b8005088a005c8288187006300147c784cd031a00647dc8147015e00fc93d8f528057001420b8b811d92067400bc0170e51002e82c818d00162e04764802b20ae00240218f528057002c5c08ec9082e41640c6800500560484828402b8262002e019905d0106413c82c80051f1e002c764802d01420194389875d013600ac0c18f530b363fb482b81650e6211b4828400b80664174041904f20b206340039055000a3e3c04f800b006209d482682210306061c8148fed028e02c40b280690e52416c82885d3075e3f341ea87c30e6d01a60028f8f20b200cc82e809f03063fb40b280b1030e3ee40c6801920ae00242cd8f391ea601a482880c120a5002e82c818d000a3e3c02b800b00b63ee482980bd00123d4c0609051099a02b205ec05b20a6015c7dc84fd000a3e3cc128445081a41449f984cd1245027e05480a7013d00c682c803320ba020c82780051f1e00c4003905500f21f443ab8019017a49cc04fd04d0c8e415a04dc0051f1e00640b58009017a0402019c083209e41640c6800720aa01e40028f8f003218bc141809f20a2037c7a98033013605ac0048163027a3b243948147304a414c02d83b109164afc4288757017a413209ec0550279058e0028f8f01be3d4c0b5809b013e4144041904f05064164003905500f2105c0b18ec900aa10a4393905324364ac47dc4163882e037c7a98009000a027c8289059031a04860228071028e609418d40df813e414482c818d01be058c76480430241058e21d812081bf020c8278283000e415403c80051f1e037c7648055005a028409ed19700c9037e04f90510106413c1419059031a0014060905300b6037c090c46d20ad037e003905500f202a42cd8e830fbe1122060c443256263ca04fc0051f1e133404f805700163ee409880ad800e41541d780051f1e00ec00c83d10f821cd406e81650181027e098800720aa01e4041904f0506023476480051f1e13341e5809f0152026c05390571ea6413482d80ad0f761f144b99053088a088423790290bc2137cc6840ad800e41541d780051f1e133401d83d0813f001c82a807905060ebc0028f8f099a00ec39387bf07a1023602a84350142465c056408383124162021c005082e10b4210803f20a2414c00bd2b1028d00260028f8f02d6005a003c08d00123d4c041905900863fb40028f8f00321194234839520ae41442168595099a027c29a853d09c213ac35580071f72) (ReplayFast.packedGroup 6 0x83e06d917b19860ea40368ba72c36608c66081cf0d062e1a102c0cb0eca036a0fcc91b01b707e406d87ab198507e606d800b1922503c29489e4839b562c96a40db81b6330c64881cd13ca1474adb8caa839b036ca078cc281b7324428d8cab0ee2324465f81cd1986006c0fc89e50f56146cadf856519560ad406d810f23e6083c0c4973c84030714adf41f9992207342998cc2839b32fc8bd81cc83cb32fc0e6c1cd11de3204376806d174e3054a058cc508e60e140f28b2b03ae2ad20f2d40b198a01b45d386ed1f8a53ac31d8c91152a3304309960b210a0c9c4f241cd8036330a0d2d17b198506762ad92dc81ef03dc7b841699bba398420f8e5c829b407480c841f1d7502be9bb8174808702bc58f403b80da00ca01bcdb30cde4f9a019c19d006626fc0808169008500ce0198037029900ce02180330076270a0cec1a5033a270a0d2d2c90349071e31d81c6834b07340d289bc839b159408084a1137e00cc4e192e702fa62320d2c1692c69067601992f5137d05360a6819d0aca13fa0cec03313861bb433b86c700261f820b4c14d136a05a4adb89c282d300cc29689bf020226f20a6d5b7138600cc4df810126160792021c9b71a0a26e201bc0332876270a019c7e10066010c4e2403382c626cc01b803310aa47fc0a68567031a26ec2b691b1137900ce3088032829b058c35589b3006e0534744885482c7484c00d4033806627020afd659003505364e189b3006e43520a3c56101e105165178d630a5234ea09ec06d179d04c6bc185dc8243346c5cc41138d12501a080c6f30942194c14b81130ac619e41cc85b90de61284363806d0bb65eec32583e103960d640bd81770201044e2dc86790ac61bcc36384a1236248c403682970bb65eec325829b07c206240c181cb06b20406310845081eb054412140ef984a606a06fcb2d170a0d8459f40c19d9e205a05ed63b26de593a054c55f01521afc20c40b1832e2cca054c0a902be40b2057c79118dd02b63618667069102a622e855f01521b1c19f8555248e4aec25c80ad28d2128424f828f299d02b62af849101521b1c19f8555248e4aec26280ad098e12e41a791c931ee021c0e5804b0942127c0be8187211a05145ed8927140e143450040ad85fe1032054c55f0cca2dca052d7ad11c9027e68c8db7032e2bda04dc68b094e4eaa046c34d0cf21922041c23318c102062c494d080d312a460840658cf65adc85e84b725160f7c946863e80c7011caaa403b807645ec4d7405d8dce522a021c56b00ba45ec02189c280bb0174a0589c280bb006c4df804d8baa2acca544043ad4a270434183a90d5e21343db829b136639fc14294d5072100ee2508563007627145f898de807750ec4dc869324620a14970862f00120a6c4d9403786b60d941b089af10ae26c2019c5bf282600cc2ee801b137d00ce2df863b182e26f428b89b92cba14b44da40318a5635ca016c683103a17ca010c027004207e200bc2850c5e501a005c02d006200dc019802d064e002c5ab86b52802005a019cac5070e00cc0368bd7142a06bc07880d1247500de376802c806700cc6b6940b005900ce01b803319cd00de016800b19462d5a019c02d006645ec6224033806601b45eb802d1d7a073c2e891cb1acd00ce016800b2a262d5a016c02d1ace002c9a98b56805b35ac00c801a80570d8459140199ad60064673802b109e35b2015c3a90056327c83d836114822c8c8fd884d0f6e0e2c49c800b091a24ec307402b8016219c5ab40198032596464f401980162d5c00c86e11ad100666b5868307521abc422802b0f461e340058b57054247b40e7988704620cc41ad880480170064622802d19ce610c6b480331ad6006c6b385b9001500ce016803191de339a00cc06d17ae00b4673965922f6327c00c8d6a805b00c40168d6d0dce18f43168d670b72192c98f84610bb500b60368bd7005a35ac622862d1ace16e496a800b039e35a4af0863b00663f22018c02d188a01b45eb940b1ada18b46b392d506a62d12016d17b005a327c3ba8d6d005a327c3168d67006235ac1d4824129de518c5489650806318b46b385b91ad60ea40168c9f05c20904317931f30362a64a408455047a357c1bf8d6d0d0247ec5628845109a1fec3db8033072200c40c78bd723162852019c2852f4e176a018c38b07220dbc2a4854502ca19748ea402da2f635ac00c802b80da2f5a00cc3a906560904150862d1ace1a946b486830d5e21143c6934d0585005e651869b188a01b45eb8d6d19ce3f143178ebd2a82073c42c885f1a8e1e343d187b713b2327a005c06d17ae17740e7898f0c2a241468f400986ca501a003c6831a51001600c802b1d92002420b80051f1e00b4005801720a2110482b80a500c61c5c3ef800730e2415200bc009082e00147c7802b1d9200b400c9325000a3e3c266802b1d92001c82a83af001200b420b87bd07a100260048fff002e00c469c4017802e0672018c0051f1e00ac764802d0032019c0039055002e41441d780091ffe1c343dc8f370fb1005e00583b7181600ac764905b0062415c00b8fb908da3d4c21f80051f1e02bc0158ec900324f3c38691b501fd00c682d80051f1e00ac764802d0016001c82a801908f6029421e80630e2e1f7c0188fb9256231cc24c4031803200ac764905b087a00147c7802d014a)))) (q (q (ReplayFast.packedGroup 6 0xc8c8c787291d21028e01d81952816283c4f7806d22f600cc4e583d30c5e2d1201dd6e5007627bc18b80330b92096c50780a3141a0f7400d815f23f62774422939d0f46073c15e40a38076328c4f7403b80da5b9405a803b141a172412d8a0f04820f544ee8eaf141616d45078eaf14161a241a88033070e3c440549917130628044fd80f1140a281c05181af047e15b44e58f8505665e421eac03310e221bc150836112b247b4a9e878f0f1608c413880a721a6097c5058e9b26cd02d601d8a0d070e172412d8a0f10de073c036803303ae074c4ce8d471f8a45ec4ee83010c5e272c150868d054602d4a0380a70f065c8201dc3dd07aa00ec2e4825b141e47ec42687b7039e18b44ce8d4713ba41ec90498fd2a710f7635585c90752184403f8a0b1d5e5b921eac5c904b6283c03680330c5a4e744c7899d13ba219c4e543d38d1a0a7c75e95410012073c42d82850bc21e6c83a8f8887a3323c1c6414d8c120532073c0e701c2117cba790688223131c08841e787d6079a1e0c17b0a150efe2df8814876b171c37143b181523c5a1d7c5c326390eb618887008733077c849437f804646921bcc68d1ecd0dbe1f78f1c86db105cc7d435381a258421a7c6bd0d590d26c5e9326864b0ab40ca8101064a45ec97a83490b720acc33c94cf2cea310a1a4d3c7299d0c96080917b25aa32f4a0981cf03da5da45488455124e0c6c1d48c59108a1174631431b9a86354464b8abd19be065c5e242ff9aa235142918d2685f3148c64542ad832a30fc53c82ad181a040461b92d5252e073c0f6976923da1e343d884612afe463c60f42ad94f24b542dc9297039e0f2c054960f186a345c618419585f20c6c64982ad19b60d340ca8d21322e0c9469f42f9832a532c70942ad832a34841568b4b0636324c6a582f918720acc05482ff1a6e0d246a483a9066253bc42296b50f1a1f8c3fd834f254e2f2ca4984870592561c0ea83d286930be4a9a4331875247ea17fc5670636324c0548a892a7634fa17cc2f90ace0bfc0ca831b1926352c95b91b11796524c0c6952485ff0c6c6498d3f05f202a454442f99a960ab45a5940904a201b4b458bca832b2ae40ca8c3905f2336c33d8d4b05fe113c69f42ff8636324c054819518720be466d83311a9506560ca917b1a91065618d8c9305f2336c6a5892d125e0ea48fd88431096213486988110f6e02a469b82ff1a7e1f547f5819485ff0c6c64983a9015234dc2b28d4b23f6210c86988450ff61a0437988b909424adc17f814f00ca249cb0f85750c5e1b54862865106b61154af192bd28f211d217cc31b2c06324a156c31b19260ab466d829910790ab618d8c931e560c6c64982f91a9630e433882ad25b62f2c31798e71d790cfe3338f2a86632a24929432f88de09ba17cd17b0636324c1598d491fea0be218dc31b06621bb433b82bf0656352c55c833f19b60d8463f941510be28241a98c39297a0d241ac8f0f22960cba1a9c6ed1a9652648028d3f1fe2249a1a4cd4b067e336c55c8c7f10be0cc41a0d5132a810cfe4778331857e0cac6a58d4900fe1a041d486af230621340658ab9292631fc068856519b62824993876922410af637a9887046249dc1ad82bc802f4c0c00b8652865f2a2469f43258a1a1494493832514110c6e0368bca85ff352c36186c5069e02a42508d3705fe5a6c49342ff85661a9c0328f5f2ce2348217cc3a91a9629042b3837919b60be469f8d4b316247fa17ccd4b0d022ae40cb97d6857b0c2cc5c429381de4b52141c5270015058e1418bfb036e083c9a9816317ed0a2e0db820f242226f2141c1b71946083a124c151318e4d0a0dbc1b717f209249248bfb299a0ea40db8bf924922fec2df863b283a2fb412f8231041e3abc0d28bfd2ee247ec535884502a21e8c19a4249836e2fe431d820f06c62fdc00d8fc517f506de119820f02ae2fec0db8bf70c260a5cbf58bc8836f055c5fd820f03da472a0abc20f0c224d4c5fb40b5aa8221643d195cb2196216c3cd836500125fd415182e9014e0cbc05a81b70eee1de42bc85770e7a469c0ab818f01fd08ce2f18bb9041e0904467823317fa1a241248bfb2c8a2114421884d0f46434c3cb87b705062e4caa0862f0c620a2c0d2976d2412432cbfa80a7036d0a2e10783b500362fda141c5e3049208cc5fd9645109a1edc5fe86891772083c12088cf11a20a0c59197d707ba0e2a141c20f06b6215cbb8424984921bb43588bc917c61474a0789bc8493503c9648bb9006653540d782488467502c1194249801603c441a8f8684672fec1198bf70487213c00d4233a6a6083e10785b903f22fec3768233048651b487a4243a52e1184329423383f22fec8bd8b9304662ee410785b928162ff4312862f04860c9ca6a96d2848707e44298bfa846707e45fd820f25aa4a5c644976908c2463a107cbf70c5a2c1a0fccb07041e07e494b420f8c5a2fda102c6412c4507e635583e707e2530a0f2c3e5093a2bd48ca8ea6834b06940fc81e4834b069410782050016036c2888f651955083e1d48cc10d061abc422878d040a002c0368ba7041e073c16480d91529083e0368ba7040a002c06d8fb7197e280c54a420580da2e9c8bd8cc3040a083c65f8233108a1834a0980db0c5a2cac0e78297093e490c64a864f0c4260f2119c3a92b1247ec66096a51989) (q (ReplayFast.packedGroup 6 0xb7c4ad41ab91de122c03c8075091223bc4ad81ab12864b04400875500e64b8c44e4319a972122a0d5c48911de125c43d895b00ea01e4039831911b212644bb889d035605c49ec874d095a45048ed894f0a9252e434f85672c4a241a0d5c1ab091223bc4ad807500f206341b488ef093225dc24b887b0632236440087a929724abc4834499891206ac477849710f60c6446c895b00ea01e403992ff0ada20043ff87550f522174a5c8907113a05cc065965911e21a34be786d106b618bc8b088bb0c5a1d2c4b7449780da06ac24488ef12b62364039849712ee2274537892911e23c54483449780ea01e497f88010eaa0d4c44e4495a61a52e2244c8ef091103de2a7807300ee03dc24a8f511eaa18842f38f5a81ef153c249807300ee3d8c31080f6892b01cc2f485eb1eda188437c449380f201cc7b48f5689132274244848b80da2362244c967091222ec316896f2d5e4a5c49983f10a42250a244c3c11e4e250a1e0c07500e64b8c3a691db29720dce0548906835723bc4b3415580da2eca01ac035069a0dcc8f44035823600d41d098c530860a6cbf8936100e23cb411340358536046c01a912522aa0a6c0d589ff0782437c0aa438f8b3e0e3a1e0c3c1308d00d608d8034848b4c9c1c74035a20a610c14d86f522aa194cbf88b8d0e52472494b803508fe4d8c0788d2d1f2e3e4c00182451ce9120e9638880885b10b40b1445f864a2f3a1fac5091ef214121f6cabd187a337c6a892531a850f1608381af201e009400d898c877f004c48e43ab92022eb218ec0292c56510a15bc01d01d90ad61df831d056a0adc03683ab00525eb441d43bf8756011c1df43ab87560f140259338878b0eac1dfc0131dbd0eae18e82b527e20c7415a82b700521a9c25b83b7022e141a18ec31d27a217142e3801326720eac08a802900963b7a1d5c31d096e4ce49e886a70cf60efc10b83ed28650c76353806d27a2171c2e2831d052e004c25b867b281a0eaa18ec11527a20074353831d221230ba1d5c83b22e2579c076431d856e12dc26b93d1022a1a9c9e48013294e062430f97c704cd085e08a84c3003a191408fc6a70306141200ec01d042e01b46ba40258b62047a00ec21700da03c426a82b700da03c42cf81150d4e009400e8023078a08340c48302845f2a9c22f421786220adc08a933f004a007401186a703120f120d8c67907ea17643bf40fd9d86323205fcd63145e14946ce4035844e00d4117409d9a5a01066fb86c6806b00d410e91e9006a08748944035817e08441aa834d21be010410d821d00da085c4778387003e06c40dd807123921afc07e8003063a3e347cb8f931f3e00d404e87850ec607742e98653088e3e6a07ec6c51a5a122c26f40bf8416010436280fd06aa0d3486f821b00da085c05f40fd89be0114b3640bfa8620d548e4834d11de34b418e836d1cea48f403f4041843608740368041090602fc5b491430dea0eac8a782bd1a025ddc394821101fa4c0a05fc04100da122405f80ec8913086c24486c5229e135c245c72924d9122610e8d76890b5b5c8be8d9689070104036912a890306fc0de86cc880b13848b6856f080911fe26f8041057911f628c85130015117e74e812f1f5d116622f845888cf0fe4025826e88bf20ec2074459adf203c222bd11b2dda3bf2229c06d17cd07de6c781f71b4511460bd87c688970d5405181ae8887065429684428893147c4934443abf60652216d1f7034910660368162880b15a457143ef89724cc4234855683b7076c4bc899b032e26920edc1db1f8e2932058c00b016229421f0c6ed29910f568f681a482cb60040b291f68653008cadf8b9681df0a7c8779150816b01b4019830f034a03bc4f680b500d21bb489e86990d3627844e3856f053e0ca44ed8301070a5a2ca048393190642ac0e782850b3607ec28a850d221a08a4854803b13be111cafa432991de01a2187c06911de01b44ed8069061e03bc4f680330202279c8bd953b138e159caee968b03ae2662187c3e10c5a005c03440efa81601a205ac06901de02d44f340ef80d21bb435880ef065200ea077c069259203bc4f389df00d20c3c4f0832900760f4c28681a487a748f425186b92da20894942432980d2105c30981c713d10c3eadb806881df01a405ad17b00da00cc4e392d5039e01a4376940b016a03bc4f6923513b5041e036832880d301a44f089eb020e04041e9410780d227ac08389e707aa0fbc42190d300d2278418789ed13d618b44cc815d13c6587c1ffc62f2a7d0f564f583a907aa006c4f343d580d204041ea43ef861e27b48fd89ea86c704040d2406987de279c4f585b900d2241401d861513d20d8cbc9406987de279c2dc83ff13be0c3c4f689eb23f610640d28069080a278a20cc3ef07c10ffe1f7877113cd0fbe036830f13da27ac1f791fb108a00cc4bf801b1406277c945803b00ca14b40d243fbaa0650821f7c6110c2e27a47b2803a87d70ea4357430fa8ea0f5418783e18202279a1eed13503990f560d289e10a2e27aa1e9c51703490c3e4f581071cfe006a15ecdb309bd005e01d80a30ac61bbca1d89a1249226a4209861307fa42449a7917b0646005ca0589ac802f266c4cb89a10d1e0d94250801681470a5c918403b807606542dc80a3020231343b88738814700ec0ca80a3016b0c3c94b98430536) (ReplayFast.packedGroup 6 0x4e84164825904a2595a12cd17b11d5058618c82590c5a478c0b0425984b2030c18c807500e6063c068862d02da1d4489a93a122f60404476425980da0c648f180332876232c1e9851d118d09268b7920883e318b40ca40c381862214084d17b0631030e036888101862234025887f00ea01e403b810904a253e49f488870f16450431692c11132518c4494109809621fc0368881053e01cc03b8257039e075c96a8898818713cc084804b10fe0404061410986321bb40848893015a0afc02584c323f904260568889112a0c6424a889f092e45ec44240c38c5a2262025c4950095020603a807900e6451a025c081063202b403a807900e6012c084895d113e24844b481f1128a4b04254880127b21d540c792e302e621f446d80cb06ae0c7c061894083e30c64025810912d21bbc44f808112ba01d403c8073077e2544256854b27b220040c6875502e6032c26041098096020418c80ad00ea01e408481f1122a255412c800b04921d443a6879b228215342a4854b296a25242b386570cba1a6415a850511d603e49954249809607c4040810904b2002c4aa80ad122a0c6403a807900ee098c0d2836126860924b4b87a5094a195c32e89490f365c4434c82b50ace14149ca88ea84c7012c0f88109015a245403a8073010205c40c7887502e6032c1a88259033a002a12cc955015a245418c807500f201cc26492c10952098c40093d90eaa063c971817310ea456c14541f186321bbc0848081015a01d403b81f112220964362835706a2004c46688fd128e0d8434594152e2221cc2b397a483e3042402581f0861f230ca5c88f483e30c64056807500f207c4c8b835100260f0448787a70ffe15320f8c319015a01d40398077062a20043ff87550f5221740b89343031e09641a881f1061e15d4b4b9499297a0da218ac07500f25cc42a44259b22e0c620f8c351002623ea084c04b112a07c43ff810883e30c643778081112601d403c92c10a9a22341df888e8213012c44a83190f4e122c1a899168097020418c80ad00ea01e403b804b1112227c44984d525fe15b424b8801110a1edc3d4848b056608ec967979106b60c548b38860809702b4040831900ea01e4039806d03e2257449088db258e065c3a8874d0ea64f6489a914104b21ed425284a9095a15241a8894512a2159c34c82b52a3e1414479817f14de45449f4839110fa032c0e782852672042413783b700960c720f8c08100da01d403c80ad03e24b1c3a6914125fe23343a987b504b2065c26a8373126e0364aec83d111d10dce788831883e3135404080ad00ea01e403988c312224bfc40087550f524b8c1a981732972243443680cb11ea0676adf8395090207c2040c3190dda0dcc24a808112120d4418c819d12d247f44a2850d0d6225420cec08106e624241a8819d06311256a05831881030dcc040889f2376225424a888d0a1a49544474495810201b4284888081030dcc18c8677010212642ae850b12d21bbc9a580cb092a5f7c46d450b80da46ec0b18509abda125224cc08100ea01cc24c806d2376058cab5800a89330dcc03a8073128a12643d3875325c6131a24cc3732972131a040c49900ea01cc03b92c7306a1d348ed94b9066a0d6c04044f980da2322040c37306320204263c06d11b5020603686e5010222fc46596850a3200ca24cc0ad00ea01cc444806d098d0dce24c84d506e513ce036888089ab1afc1ab83510026135427988870916223c3d4881a89e70c64056807500ee4b1c3a690d323b64d0c47d91ef2c1a14641b4968510d5135618c80ad00ea222446188f5121e52e43d387a90ea6217c1a991ef286e21b4b42836889330c6433b80ad00ea01cc24c8889122a1bbc2ad92ef0ece23d4263c8c329721e9c3a992e3098e243224cc491093205740d244c7abda05ca24cc361015a12640ae84c580da06da24cc49902ba225224cd41526a612640ae896089330c6424c940f10e9126612083190ab64374a078016891702b403a8077110e4d0c44443c1863202b447a891529722e6c46143738632157c9a74319815a247c44e807500f20f044b392c70e9a450418c895b241a4bfc2a4894f12ee159c37392ec86332274056891f0782259c963874d23b60c641b943c18782250c33d80ad0916256c9a2806d0932130e05483588933122c0ae895a8783122c4ad889d00da0f0446c448b8de6227403a8073093220043aa817302e2032c0c684c112864b8c24544c18ac25f9c7d5846d08c216ac0c18f46893301d403c92c10a96250c25697b9129d125e1b2807500f24bfc8b297ce891318b44b843a381aa002a18ac31520dd0da6470836111bd0b7e93f85e91a250abe2f78f4484c701d403c8077122a25540d2800b2a6e4d0a12cc07500ee476c12c891112ba4d0c47e4259a3b6450403a807900ee4bfc2a592fb121106ae3d48a7482c3040443b40ad91de02b2069c07500e64b8c0b980d3006502b605688bb035618b4080896e815b22740d586f700e601dc1aa8f2f12860b7c3d38259120e08ec13196b10cfa02b46f088d902c263dc06c8df284c7227403a807900e6256c96088010eaa4b8c35488d884b30d540d586f700ea01cc03b832b29720cd419b88d906b60a9433e88f1055e0c1495282f527a60e8c13182591e810b7e44e81ab0dee01d403c80730ea61ffc97192c111b2))) (q (q (ReplayFast.packedGroup 6 0x11c998817382e618b42a588b2805b02b488780ad02120bd41578565005a08f4b3642af805a021c11e80290176503433d8063070e012c355807500e63d1c7a186210c46041c7a496312e3658042a782f710560abc79f402d853e196c182808726e602ec01492d5005a0c3e18a804a860b0a7c32d856500965174182830f08d23e640168315803623b2187c07900ee40cc1608f94860b01cc03b8f4d0582000a016c04b0752008c83985c70f4210040fd854f0c5e00b217ac0ad1086434c3c682c50196517417a866f097a433c200823d0c5e0ed4031804b003623b4aa0981712e10bd6056878d058a032c7b742838ce60a7416280cb21e23aacb15410980c621343db878d0476453408483bc82e701d403c854b12ad04260e782c3053a3caa056c7a30e9e018c02580d3015a05cc47c8491021224fc2dc8905111a040449292c7050505cea5c84f8821302b4069884d0f6e24dc27c87fb0f1a01d403c8173039e552c16140ad81a61fec3a7807500f201cc96080c300da0424056416180da05820b9c04b00c60afc0b692c50035030e248806d018605863d1806300ea01dc46093432b960cd446d88bf06b6203a084d2e31125034e06992d5021201b403c80750ff64b043a7806300e604040b092c725c6058a0b0c7a31102224ca5c80a902e50426069874f00c6040400592c71119034e17a80d305ea18b408480750e9e01cc0b042f58ff61e8c031807500f201dc49f92c112ae0ec405489712686240a0b0d2e310fd03de03681cc81a718b44574081809654ac3b889350a4e2512031c0d300c60204025807500ee03dc00d815f06623cf448494f9098d03de17a808100c6012c0b080f712e247ecc21854f0c2a0654bfc98c510ee14c44b040f785ea034c031807500ee01b446994f9225e240a069c2f5009603dc00d80d312e20c14b52854e860b0bd402580f70036034c4b888ed0d0e020435781718c2a335a069c06305ea034c036817110b203dc025801b12ae02048fd98430a9e18540ca933d318a18bc3ea896081ef03dc0b0c04b01020cc41d482f500c625c4943816081ef073c031804b01021c7c07b42f580c6012c8c792d505ea0ea494b984308c243a4236854f28fe124a17ac06326a62abc17a428b80da234a13cc06d117d058635786830a9d03deac4854e81a7012c04080d3066201b413c88db00c601d403b9659121252e4a7c87a5039e44d496a889f2fc205844a281d71e4e22f2069c06301a60a2c07b42f58102012c031829b308615aca2a40f7a31e4b5494b984328fe439c236854f01ee124a069c04b00c6006c1458081032a23b434380d30c2a610c2a7428bad5e018a13ccf3d00c50586025808106620ea403180d312e21a142c1894a81a71abc025408180c621140b0828b00da1e8c069867b1e4e1574040942b039902063d1804b0102006a069c7a30e9e0bd418280d311f252e446440d38096006c3d1874f00ea01dc06188c11102034c3168335061a09e445040c38f461d3c03a80732972030a182c15f00950bd603a807311a624fc971889885172114036817084c7006c47693e911a505c63fd87a3009605c40b681cd00361bd413141cda976234a0b6c7fb0f4601d403c80ad039a52e40b64263923a1e8c1aa80818c5a02020e6c7fb0f4623e4a5c80ac82e3012c0af834d0dea01d403c89572582247449f416180da058442296590dea0d343fd878d0e9e02a448e80ad039a01d4039888525c6239a0b0c8450ff61d3c03a807900e605840b886f50202069403688c104c60d5479e890925fe23f48fe956c84c701b44608259a5aa05ce3fd878d00ea01e40e782c30cba152cbb4845d11f905c6036884502c2040402588450f4652e40b1874f00ea01cc03b888102e20cdc19a8191053a0d6c019965f0a2e232a0b0c7a30f1a01d403b806d02c252e4c1d88be82c301b40b088c082db4b0447e40ad80ea01e40564161839a237a061d2e3110d02b646492c1119902062e4804b00e601dc0af88a529722284745830530720bd414691951eb9018e444804b00ea01dc03688c300c602b4a7c88f501522444040890d0aca030c4538775124218b41988919108a04041f885b90f1a24548bb8c10818701b4461807700ea02b4a7c88f501522444040890d0aca19ec031804b2eb20ad448a8517121d02b603688c3015a2454080891903ae229c0e78063009639fc6a38921061e44fc19840ad839e018c03688c3009602b448c81d7114e504c6a3854f25460c3a056c04b0a4600f448640638096006c48c85b90202241448a852d1215012e02580ad04b221b403688c301860c640318751226a4e848bd88e080c7012c056825910da01b446180730186034403a81728097012c0b08063021301b4450406382c2030c0258319015a01cc15f816d116a065c0848863035e034453788a3062601d40398f4b1fbe018c7c041098186012c0b0816d116a4b1c3a987b5032e0c64193810911464ee487988bc82db0584025831902da478c431416d82c2012c061831900ea01cc0c780d102da1d4489a93a122f6228a12cd40f0631058618c940f02c201b4061831904b200cc43a92c722f61d4443491350c5a4fa49a6887684b3058403680c30632063c12c8163090645ec3a988bf0f6a4ee4a0588da84b3030c0c78161063201d403980d102da1d443a991350f6a) (ReplayFast.packedGroup 6 0x258c8eb408980ee36940408d3d03ce022203bc0811a7a57740408d3d0d5601dc6b28089a516360c28b8d9e8103020451885330a5e14746d58d9f2876360a040c0811b560c9c83c86b91b0614546cf408181023694293852d0a3635946cf8d8325aa42f40f196de8103105c0408a312e2a14cc297851d1aca36ac6cf8d832da21a64b5b96f907be103a040c081011221e46d540898a4e14b428d8d651b3e360c1d68aea8103503c00d8daa80f301e403bcdab09921aac036807680f356dca078d830a2628c203bcd6515c62fd46d5801b0a460ea44b186af1406211203ac0d71bed01ce35d86c3074e4962031c2193099012eb3483a91a5900b67668f030bde3c32008c02d00224bd451e4011802227f437a802d0cf6159488e90ae805b00444fe96af0e7200444fe8101147a3a948574011802202d40168a2f00da00cc025899125ea03d450d405d8c7a1b9c149404b8022012c522863d00c601b401980b5054200b4517899102a2017414291f480c70d6cbfb873e80bb00b451780b513220544373806d00660e1c02e91f11a460094441404b802202d40168a2f00da00cc1c3836113220544a73985b12ea5a5c5ba80252cd24b3451340118096286c2b2867b005a28bc1c3801113564bd4c8440119d5e629c19e9759035a29141ad8a370022501436e404b932200b4517806d00660e1c25480d9009628f43168a0313561ec442c8eaf035a16d4ae489d70eea215c522835b0d1200441ff86d2809713242dc8047920a040439c402d805a1634522402d805a02a4034402d805a26ac023990900da00cc4c88c7f10be0e1c08097b7146e0094afb83e31fe25a04c2d96d90052289c065814f0c8a275a023c06d00660e1cb34862d2d0228f40808024805b01b40198387005a59a4b40815d004900b60368033132231fc42f838702ba28dc0128ff12db2289c15a89d6802327f4012838c801f012c0168845001e0fac341854f00220814008804b005a211400783eb0d06153c342833101022542008c011009600b4422800f06621224008804b005a211400783eb0d0a011c316894a808f0044025802d108a003c1f586830a9e5b7431689610a4614c4296893f10ee210412d4011809600b4422800f07d61a0c2a786850662004445e88b12dba22d429185310a5a22bc431884111550046025802d108a003c1f586830a9e5334025802d108a003c1f586830a9e1a141988951056a2514293924d1269003e007830f001e012c08088eb0a5a148c471930b11cd003e0168859108a1ec43cc804b00c61a1c357804706ca5504a5e862f0ace003c2f480732c924a5c98f93b9031a165c00884610b510046025806d02ad003e01680630f621e64008800f0126024431a882d0e7a1dac10182e509d643b407f4073809600b442286870d5e1e64ac485e92c920a2a023c04b005a211434386af00ea153cac48615008e335c4b84047808e1e7c03b8073117a0a444554077898e01b42ea849f118d01ce96a81cf0b7201cc03b829f04ae0a142b58905126901d603180471d5e5a9445e84c70c5a25c408083dd12d2227c3a892c6808f012c031804700ea00b442289090f62594c1c5835b0dce18f48c982930a9e5624481407580c601dc03a8759050a01e42b584c680f301dc031807521961e9489a804b0eb200b442286870f325fd40448011012201e4ac495a3224501e603b806300ea432c3d283dd0eb20a142b5897080eb01b445f807700ea53e40e792d5061d011e023807900ea01dc031804b0d02531c317802d10b2506c3d892092eda0a142cb935f11d501e603a807700c6012c34094c7005a21143cc801101260244bfa875905be47ea023c0470f4e1d4c0318079034a4b1c44340798096006c0808902808f00b403188df0f62011c07b88872bd60d8a023c01b009500b60368079039e011c6a3802d00f2073c3d1804b25aa006c0e6402d80f2073c0618047005a1e8c025833107d61a1405694b9121251d447d40ad91920ad4465407980f202b4023878d00961e7c13140ad808e00b43c6804b10060cc41f590cd11b501e6016804b00f21e8c3c6806300ea02b203cc07907d5030e26480471a8e030c0b64047808e034a056c0ad2b9652e413c40ad91824fa446f40798f461e3403a80770cb20cdc16188c0808f1d3c016806d00f2011c31692f500c62584963889880f3012c0318387117204041ac8079015a153c12f8c0f06760654489851b129502b6080804b0d061abc30a936d032901e6025801b06620fac3ba82b32b121a144a889130a9d011e03188b5258e21fa016c06d008e00b43a788a100f2040431688d280f3018c025848303f1011e023802d015a1d3c031838700da627c24181b6808f0584016c7a3057e52e40168047114a18b412c81cc808f00b415f80ad0f4604240e78047007a0732023c0ad005a1e8ca5c804b00360ad447d804707ca146c47b40478f4652e42b287fb0f1a01d403c8fc122ee011a084c7a329721fec3c6807500f20b0c32e8fc1008f152c47e402d8212012c15f80ad0f1a01cc03b802d039e4fa402383f307e2132c146830f08d20ea47b14047815a1e3401681cf0592032c87882c30cba159408484dd266212f4bbf8172805b02b42b281090f1a00b41f985e122ee011c22e81738ff601d403c8172808f15943c683f322ee1fec03a80793092)) (q (ReplayFast.packedGroup 6 0x350c0368bcf192e34ec4bd8d25056a1ff4493435784b6118c62f8cdf1aa201b45e7833d169e325c59081ad2a7e2af43178c7f20110cf60f8833d05c201b42e48356867b325c1678d3b187a01fc0808d43009a354436c8abc859f04f40548363187a0cf455e82cf0f164544c0193e90196633c69242cf992e0d8c61e91db059e4acc6a842cf859e0ec21b1c33d0b920afc1708357809a117a19ed485059f0b3c18dc04d04b50b3e167815d0152527c18d89268677006c0ca433186620b6a19bc2b925290b7e29382de8663538c18fc31f0d2a1a7c24f94ce863f1a7c34a94cf0d3a08b4942431dabb6119a18cd7952abe4ca4c6e402d9d9600b218ac3150dda4d2410f90f4862b4bd4bf595b7281e04046aa430f880a45b42de8ad8860b20c415a963c85ef0f540b142f5875253bc0b1856d176e00ac5d242ad85a621143c69741055a148c0b142ada3da390a14ac52d048714846b14207855a2e2a0f9c2071b1a4d4c0f94207840e0bd45128295035a0b4c422878d00da2f9c1218caf23ee034456a424383e6081c17a8a25052a06b4169884d0f6e210c869824319ee200c42b8d9526d60d6c36991670c5e54fc6c342f5840e0a540d682d3108a01b45f38ad51406356414a81ad2dee180c37984a105ab06a4bf34295a2f6081e1038d950036502c0d6420798aa090c67b806d17ce07cc1038d870036158c0d686770dde4bbc6578ad518fe217cb9894bc840f3154103824319ee217c3db95eb15a9081e1218cf706ca2354be78d7e83e72d9414a81f305aa28945b2806d17ce090c67b810122f6361c1038c5485ab503c0f942958c5a3632121c8ef035a07cc6c6801b04860e846c341f383e606b2121c1ad0b260a546c682432616180a14ac1ad052a090e1218d58852b114c3168b6506aa006c9ea82951b2a0b54b2c8cae85ab006c16988450f460ea43168b6523064e7406581cf04ce1594118826f15aa4b2c0a7815107de35fa121c5230359081e14f820705860b14ad19695039e032c6c6945d1ab1081e0cc878d0f6214c49dc81ad281636520f9d2f51ab204042918d86819b168c06641b1a156165c80a4155836233a40aa82f5048633b20d8c04d02ab0b541038ceb19de0bd467681552b8616e417b806d25aa57dc0f985db176606c430a83e719a506c60e78ce50b72002c8fd898f182230840d88f6085ef02a40aa95c325aa1174bb44155852e0bd467682d505ee58f49a98ce902aa006c0e7974c85ef0bd467682d5317d0bd616a800b281e45d44f886990a32338a0aac15518420b5400d8ced281633bc376800b0c5a2ccc55082f517661aa43b68c7b0db2339217ac20719d616d416a81551842006c676940b19de18b459986ed0d22002c9f4878b21a6571c25282971f8a493c147862f26261b442b68ce482ab05548bd8cec82ab1724ae182d3108a210c3c690d305ea31ec8f6815485eb0b54005820719d61dd442b80a919de0d6c36e8ce485ab028c08095c2840f081c0808ce92b822c84103c00b04be3f242df924919da0bd4757823d166618b46748679078e04c416a820685eb3f2431d8ced05ea33a49e197872f4d0bd6a09801a85bf14b400542d3a996213c16940e781ce4d2a169c3a905a60fac341868523f65af4a338d950c764e44adf42d3a3860b4c3b882d3056a0ea41f5868323f60bd429682f705be2e0c3168dba85ef31e40ca42f58ae636c216fc4b7022e438a169c3a907d61a0c8fd86ab2c9e0b4cc03810f08120ebc771849f2b010ade1c18ca081834ca485e82b72d6d011e06081ed03c619e4023918f252e03f6555846b2855011e676806d1596246c6bc81010016073c5ee85b915a203f4118953d194a02a46b1856d24a6011ca67963b1e423b0a07ecacb123635e4080825f303618bc07e425388c23f2207ec1ad0d1233b4005819700da07cc0f181cf17ba3af41518c4b194a0acc07e94ce818316ec48d96a51a4a103c16f82532d4a06b42b582130c8e030216fd5b51db9003e007927085a3003c65a42af801e5a62149c00f1dd50a2e00787e484f3003c37f4263801e1c9212cc00f2381095e0079472840b003c9f541f9801e46e20f3c00f0e45076e007872c839b003c3e841ab801e1caa0b9c00f0df505b600791b282af0c2c01a406582da055c2e4825b075201b4a098c59108a1e340b981d700ca046c4fd91f72e1a351c2958c8a82e701b40b9811b239d05b60b6806580da019422441738c5a05ca0b6c11b00da473c08d806d02da0cc442289fb0c1905b608d85c904b60b420abd413039e1bcc0ab862d0ac219ec1d481730b92096c62c816d108905ce08d86ab00da2bfc15a963282db1e3408d860d23da034438c92ef149d058657f8c75273a2c920abd413039e0ea4036811b13f6172412d8c59108a18348e7410996622d445a48a4f2afe2c9207bcb8f03b503d61f990ce81a7156c2bf8b2e818736f45778daf0db23322056c1ab24ed024e0498191031e33f2049c9f5032e28aa044c6c9281601da03cc07700f2335c48d940b1a7502065aa862d1ac101e666b891b020234d429192f51a3901de03b8dab010234f49648d6500f2369408080771b5635946cf8089146241e42868d82811301dc6d58d650a2656dc6c1407780ee2dc4044862d1b490226040891b1a7901de03b8da50112359429181011b3d024606c85230592) (ReplayFast.packedGroup 6 0x68e33d86790cee384a0cac6610cca61ca08bc065017a089408482210cee06b414b86c10cf219dc71380051c9e01642f48e510c8e392c02181ff022e38141718e45031205ec7268e1b0b5a0a4c2cc86131b5d045e270867b291e01d2084c6610cce5dca05ec29b017a019433b8109002206540e7822b24b2045c03286670cc20a6c05e8677021200440ca81cf0456496418186651e3d065614b86610cce065492c821f1b96045c7008303024605ec70b419589c219e433d867d04562cf499080748213019405e829b021219ec33b82970d8219e436186bb0cfa06541d4810704562cf4990809c832b38bc10f8e4e8213019405e829b09c21b0436186bb0cf619f40e7822b24b20ea406b80f381e22bca05ec29b017a127c05e864700ca00ec08d80f31c72377473582810212057e21a8e5c821311842368e651bd6121c8c640f38076198c21983670076198c6ea842b1cb6434431240bd817a0a14a81867702be06b4003916b0c5e0654079803b0c2604220cac6790cee344463780091b79057e33c86770cf64f5c00d80f31c2504267568ddd1cce439c2188e5c81e7043427086790cc2199c36186770cca105c2828e410312060cbc88d2b1c2a374c7038c070345036e0279222817b0194333966080cb086c10c8065017a0842032c4e100ca008c00f867b0cfa03cc03a40bd8cce199474981170df90196720979c8077036c01d924900c900ee01d8c3b03e2337405e8195063601b45e6862d169a00ec6a780651936042201dc03b01b745ec032403b82be0c6c61f81f119c2036c032806d17a2070c1a88abf19320724a0a940f0075070e0af831b0d22070c0ca85b500da2f4403286770dda4d3c8a58565157e01e411f8d2683e323bc03241c3a6a6036a0afc15f039e019437680db063601b465183e1052e3f148bd828f0c5e070c0f88f3b26ce21643d180a3040e298c0b18b8b173e1b642818bc6840f1e8c75e8c37181a29e426782a12f1a212461a41f180ca19dc0f841c381b601940af829707c2073c3768677038607c697781e388de2f520e1c06501b6328c8bd8c1f00da2ec47e2862f06363cecb44936682bf036c2f1810980ca45ec7e2829702121b140af8269219218841138477064e3e220afd17b052e0f84376826108ca18ac33485c722ba0844bd94109852e0f84197934e81b7019418a8195063631e40ca810901b601940f888a90dda45ec1478b1302be18bc32692e125ae0a145a49501168d057e1b2829f0d1216d49b38ebd10b2216c42f81d903a617443c688390f3620843db85f122a202cc996838d07660474278800e827b13bc12b410980da54c206dc06511de2cc40f880bd862a019203fc1d72431019605e807f067602f40ca807f075207c40af81c301b6019401d8109149e2c84250813d2a7e38cc42b4109817a01fc0f8815f03860b4c06d884d00da042425081e315fe2cc463f911e83c701fc0ca806500762c8409ec6f32a2a01fc169884321a618bc9b88567035246c2084c07f017a07c40af81c305a6036c42282b31e561bcc036819515fe280c25084071685036e0ca807f0d020b4c42687b71096204442190d30752096c06d88a916922cc4527810929fa065c0548b4703c61f5206dc07f05a62134422806d040e036c0b18cd9140631fc00581a5056a0acc1a880a9124e1d0469a40db80fe0b4c42687b705160aecabf813d01b50aee03f82d3108a01b45d88a0302aa04f615a813c851701fc169884d056608ecac78304840f0ea4036888b14c62adc54f802b151a02a442b988f2a1500ae34082d31086434c422878d075247b4a0d953900560b440e985b2838702f412d807f03e22d4455f819505a6211403698d51406629415a844d0de6019425082d50075057e0af835500fe02f40ca83a10dea0b4c422806d0386058c55b8a03123a002a0e1c07f027a057c15a816107421ce20b0c2992701057e03f80bd04b606540f883a102be0b4c42283a900da2bfc5a88b49149e447c501918316860344a09803b0bbe04f205ec07f0b9201b405e82e102c2013419281c281b70be406d41c384820b4c42287fb14c6081c0e192d4840f04040b1804d17a22314169884d0f6e212c408884321a632f40548bb1178e065c3ea839103c70a2c87f41c38202058c0268bd12ed22e7c22a845d05762f1a0b0c04d020201fc05e82d3108a1e341d4806d0b724d4c5a4852316864b540e781612c0204f628b8926817b16e4b0780bd020201fc9a98864817b01fc03685c9009a081c34381010b724bd42ee813d039e0e1ca61829f07ba263c9f482ff0f661e2ca6780bd2d163af485f93b90f2e0b9c2b3862f01f2165c0fd85e91786350209ec07f25ea090409e40fd8b72176c2ee867903c603f48c7413d8b721774080963d0386078c8c78321011a2aaa03fc2cf00fe219c09e42cf86362d3c09e806d05c218b422f413d827a0d5c61e833d04b6354434682cf1a760a7c19f8d2509521c0c3c5980315790d5e1ab833d032a01fc2da8eaf03590cfe19f86f500fe5a8c1ab433f987a0cf412d8d5119be0d5c03f82cf1a760cfc6a1856d31ce5a2a19fc35700fe0d4419f8f0e86af521419ec33d0b7201fc33c942b1e4a11ac2ed433d809a04046a182cf1a7635442b683ec80ff0cf45a7835726a601fa1abc33d169e4d4c19e8b4f059e096c6a88357157a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0436186bb15e501d603a804b0cc21994081808f088a140408641178276534a086c04b0cee19ec1164109809619ec33e814101e1040e03a867b01e70b7c01d40758d821aec2d54067b15a019c025806f0096001433086770cf619f4332877309c201d49fc80b90a0e11148bf40db80de012a033ce4f0076019c2138e4880cf00ec079804f809619e433d8e528097023c24f804b009e00ec03384290876128472f404b8076019c21f804b011d013e002917f0cc219ec33b94cf0cca013c01d80670852036c283843f0095036e05e867b0cee1ce4a6784fd1bfa04d47244067811e019c6e28103094202f46e181351ba1019e01d80f900ce068c6ea4067811e19e433086770cf6199425094cf017a141c06d8dc2809f198433b867b0cca023c084804f0a0231b2027c08f0942042401d806702be042400286790d8619ec1db944b2bb60c7402780bd1bdd042e00291848213127c04740bd8cee19eca6784e101ad027628780d680cf023c36086610d7619dc33d86651bb602746e2850509d602f406b8dc30212533c03385aa8213035c6e180bd0cf219dc33d84a30082374409f8dc90b2e26546c4409d811e0274081c0051b9e1b0c33b867b0cfa02f427080d71b8602e4b3d93211b8209bc6e5824f1cea0db4251803a817b19dc33d8ec0813b37446ed808f0d821aec33b867b027204d46e485ab1b86165c06b800b09c2139c26694cf1bae11046ea408f800a45fa033c13f1ba1019633c86770cf65a9c6b84063827e409a027c03b0cf60b7cc5d404b8d821b0c35d803b02be521c02584e1009e035c579404b8cf219ec2209222800b018c002803b017a012c0818065290e019c6ea86470211019e0328117044a392c002806300ca0894a438103013a00ea032c103009602f4002864700ca375c72f8221021a019a025c0bd0096086c10c8dd08097042c00280630826042c0258005007619e433b808f1c6a0a5c0d6861716f5023e04780bd0cc618946ee80bd00c6001491c8dd70076108c0a584611bb1042eae8866300c6001491c8624817b001403180bd000a00ec08584291cc1042e002843f0075012e002803b00c619e433186610cf619f4120804b00420884aed82132c3a10440b4404b80c6012c0858129025e1d7c0ca8dd5000a00ec0d1c4331bb906560028063025e1d7c01d815f887e057a097c129000a00ec097846d02d305a40a5946b1bad052e20e842b1ba904be6f58de708563702094c225025211946f141298cc63b5208bc21b000a018c331866129ae104a085c12902160894725410b8252012c08580050076045c6ec8e5f0856399a094c04b0216001401d810d31e2045e00298b7000a3bf401d410d800a018c360810d247262dc238410d844a392411280050076108c727410b800a00ec03186c10cf219ec6f4810b1bca20dc23a8de7077210941fc80451b81042e002803b085e37aa025c07b000a018c36080650206012c41b8066821310dc2178dd881e710cc723406780761b0433c867b1cbe10bc21e8e5b00ce375a025c005007603cc02584331cb5040e0328e6101e7001403180bda4723f242094065800a00ec21480651bba023e1128e4e80cf2e5c7b980451505019600284270075012e33184611da90106ace9044800b19e433b867b0cfa019c05e8005044a010403280f1009637b40978dc280cb1b0436186bb0cf619f47118ddd025203ca020c225082e018c0208e231bba023c05092210b261c5c3ef849d0936399a020c67700220ea414d9258800b02f433b80671c9e0014020801107520192020cdd11c361b0436186bb0cf619f409480f10081001672780630cc6198410d8005020639242f5860b0cee19ec50c81ac82071b0435d86770cf61114c2b40bd817a019c330866702f605e417e8064817b019c10c86770736041c330866702f205ec181408f8cee19ec3b94067a666018c36086610cce19dc33280670622042c1588e4f05fa0ea40c486b31e363932033c29b00de046c20b80630d82199405e8219043e019c0bd81890302154c04795030211023e0c484171c42376c7348e2d24421c5441481170cf219ec04740678236018c33c867b00ce023e00d959c80cf043403186610cce1b0c35d810308a21b7c0c397910306052c0338dcb1c02385ca168e2480cf019c6e28dc71cc63732033c063005e019c38691af011e383c701827f036652448df8203032a382c2f185d324ba3822047c02f00ce1c348d7808f1c3238e470880a1238a17440cac6790cee33241ae8d108297374c72c8e1d1c52488438a8829022f174430d41038cf619e433386c30cee040cbc88ec51cb238a42e890448207199c36186771cae376c71b8e2d1d8a00bc0d9834500ce05fc3868e0d235e040a086c0630cc21aec33285670dbe4c4c084c6790cee0f3a05ec29b00c61b0433c86610d7619dc33280bd02f611440be81770aa60f3c08640bd853601bc05e8108821b19e433386c30cee391472697911a550426ba98e450cf2198433386c30d7619dc36f814b02fe0d1469540bd80de525a04ec42f1c8d019636086790d861aec33b867b0cfa03c404e406380ca198403180650cc21aec7278f651f926134bfe803b0436374421b84611c8d019605e80650d8219e436186bb0cee19ec33e82250212045c00d8195021a523c04e41959c9e06540d1806f1c55) (q (ReplayFast.packedGroup 6 0x53ac01d40db91de3a94b6640bd813a01d400d8d610a46532c6cc409d80ea027405e801b18ba03fc6cc8531145a036cc218da10c2a5fe401d40dba7da01dc4c791fb01fa073c42298870f46580c11880da81ff027405e80750036317456e80ff288a03443b48a2c81ff4a74c21803b0c2a368207ecb6d27da01dc4c791fb108a092c3d1960301b740e465b40bd80ea23bc6d180bd01af0d549c140bd91de5b3204ec06d11de2fcc00d8bef00eb4d4c07e407383ca1d92027c775002a006ca3a829100e6314a00ac2e1003600540278cf500ea4ba2011c23d057255c419b401f8b8e008c00f8e7908020d62047c5630b0101d617080150036013c67a851102aa4db4039c51b0075013e170801b002a013ca658d06809f148c0aa804ba516019a00ac01528ea1a1c170801b009600540b886af109a1edc198806d0dce18f40278be50a2e08cc25091f1050a0e440c697e6809f005431e804b02e20cc4a2280cb29520b642ea84610cd6136a00ac2e10036005402585e30d0e01b402788450d5e4734a658db10a4614c46b996f7147d013e00a82e10036300c0278af10096178c343878d0f464fa48a881cf01962a146a38765161e332c8e6806382ca5f5a027c2e100360054578804b0bc62dfc0278845109a1e343db806327d209441c8818d032e5c946d8404f85c2006c34386af239a532c55d8b4080970054170801b0096013c31d92e11b62145c6c886e900cf14b401d406380da300a027c015009651d48af929105c2082c3028331003648e49b68331009e361429895bf1445013e19885170a3e56fc4a6404b85c2006c6dd863d05b215ac334869f050a605c6c682310eb2331c1c092030b0e145c6d640158d0e0d9402780150d5e435442a97d71086213424687970f6e0e2c022c277014e018a00ac2e1003601b402786ab002a0a140398067008a07ec03a862f0c763af40e7804b21f600ea03ac2e10036193432794a70de601d428b808f15da3634aec852301964c9c6b7408f8b7e5bfc30385231aad01d66d685bf2dfe361430385110015011614f828506ca1a1c03281a1096a18bc053864d008a1bcc4af406785c2006c027806d002a0a145368bff0c764e9437984c52bd6494c2968067007501ce1b2827704e60a1c0d0829f054a2ffc5848eaf175100561b282e100361a1ca0480092dc218bc3d9879b002a0a0417382e52c920a742758bff17ca019c489803b0a4e2f6200ac48d06ca1a1c31a882d0e7a1dac40986190a66146c03980ff002a0aa4101913080e70b9417482a70405018e031863480cf159c90f87af21a61b24170801b2baa23544c940638f5a202c0ed820500b20b92027c2e1009e1a1c03180092dc218bc3d9884723f61854aea803a80c70d9434396b90076185442a97d70ace62c2027c5e306ca1a1c00d86ab00c61854027803b15ca01b4536806503f617a4a038ebd050a073c87d4065853e0d9434384b50b2e320a031c01b06ca1a1c35788551086213486987b700c657ac2b688d515b9018e34386af109a1edc1b290d50c6218cc57293b90716064c4af86870d5e21143c684c52c2a05ca027c61500760d94027806d00c657ac92985230f5e15b486988d51ac1018e0b1800b300603643c580ef21a617a4369404fa5160f9488796c500de4f2a025d2d50036185429694cb1b5901160d08c83091a18d440581aa807f029c0b9400583ee2bba001c10b0096019c111800300e619dc33d867d008a59a2001c67b0cfa011407880050d86013c1378045007e19dc33d8003247a39d2027c67700e60114008803f000a19e433d804f00ca018c03a8def0ba648f41b740758cf619f40784063809600fc03386c10d861aec33d867d15e6018ca478e23024a383a032c04b007e019c33d867d1bf6018ca478e1f024a3822027c04b000a1aecc41404581b600fe033804b0d821b0c35d803b007e05040228af3084e10cc6fe804f1bf5011601f806700ca0014361804506420c441338231011e01cc31786c10cce1aec33b867b0cfa01d45ee8c4b02aa0a7c05e85ab0ace1604bc88d792e42329203ac09d00750196111804a808b012c8e4804b00ce00fc0a0813b011e00ec03986770cf6011400180651c2e377c0b58ee101ad01960258067007e050403980650276011401d86770cf619f40eb809d17b9000e0028def1bea093c00140458076012c33c86610cee19ec33e866516fa2d6c31b83cd1bf6143c02292230a0e2d9a01fc07300ce012c00286770cf619f4111803f2cd2042410e8f8900e9023e0398067009619dc33d867d0286088c88b8071007e0114b348075800a1b0c13786c10cf21aec33b8af31bde37d46fd80030ba6093c5be407380ea019c025807302861b0436186bb011e045c08692eb0076040c579411780ce012c03981430cee19ec7208772821b128c8a9408f80961b0433c86610cf619941d48cd524b2496cbca9357266e468401d407582fa01ce33d83310c5e19f403a8567011e01cca77882f01b60432039c10d00ea019c0258005075206240378072821b023c01d81038a36035a047c06700961b0436186bb011e00ec08181410a4e2bcc33c867b0c2e185431d8d6e8207012c002803f044604246fa80031bde08746f882730ca9023e03a8187020619e433d8665011e38ac66a90e326ad040e0338109022e012a047c0670212) (ReplayFast.packedGroup 6 0x40e3b4856501fe00ec08193270196012c00d93ed2c0614b40d28db115ca614c0a889748207006c22140ff862e00ec299852d00661da40b140fda112109c21f8ee6817f06ec108409d8b7204c496a85bb08ba100c0de837f0051024e14f83650f1d0246297803a811347b4150807e80cf092c81c404d8006113a025c089009601348f18067017d0226001804b036a3c3a026c067009a0044044831514590226316804d00ce012c00889a32bba005a03bc3cd0075019e0018093066203f4044809d05a601dc07f930700ce21143a783a90096158c0818d61196e0364048975916da5c9412a959a8207000c16988450c5a280c5aa9759193903fe001806701fa02740448093066201dc025859312c6224456e862d14aa158c590975915be0b44549409d85a621141d48089012602745528155140602449a68cfe81fb012c08080fc8113012c036808900da024c04e8bb7066201dc025801b05a6210c426862d21a61edc58286f30942158c06d8ba52eda565ca0d40958f1a206430682c30196196c1668faa8127012c040c5610de61284b25407f909a1edc42287a32eda4824c7e973280f308dcadf406383525c92026c04b00da046c026803b00f201fc0318081009502260808bee80ff018c026862d007601b408d804b0a5601e4aee8b5480f301ccb9c809480c7027403c804d0076012c03195b719e2144c9b6815480f301fc0c78063009a01e4049960b011245ec18a8c5c81270134025807900da45ecba58b908113013403c807f0096018c377960b22f202243168b1880ff0224031804d00f2012c04e806d14d22a9452a810122f656dc56e8a7f00fe2b3a044c04d0076577402540638006013403c806d009602745708d0317e6063c06896811976158cbac80be809b000c07f8063009a02742998d03031e024c068804b0112158408d975919765a0403b9355089646aa07fc04d0a6602fe0339900817b19540ba4093809a01b42998bf281130134299811b082e0512040c1010a563582033c1010095018e026853315c10136025943b009a1474567404d809a012c031806701024ca4044408180ce012c026841700da046cb68808101135bcc8ba869500ee582c28e8c4e81031a6422c406780960274a1d851d19e1018e294804b287614746a9404d80da013428e8be0809b50ec025c06d0096018c0338a6902c6022403b804d17224ad4adb8be080cf012c8bd804b0112019c031804b00ee020456d8a7f13120a7c1b28c332de2032c05f8349159d0206033804b0102316c4e785192b6e313a040c067013a024c03b80630096582c1c995b72e5d019ea07804a80c7012c04e8063281e27d2031c09d009633f428c95b719e101368bd804b813a012c67e8d030a4605540268cff01fa18b459b82b50a2e33c202ec5150075013604e852300ce0552025c04b1b3a258c56d806d02c6027402e80bd0076020403b804d0c7a366407e804f0c2e0b4cbfb81a5108a0d6c3c687a300c50206036804b02c62b6c6ce805d25ea2b6c036808102c502f656d806d02c6105c98580790103366407e862d05a62dac98388670349017600585110a4e35ec01d8f651b36246c6cc8a0329b1012e025805d0b72020412189050075020697a805d8096368c02e8cbb010218b45b780bd0db601da05ec35100da2fcc57080bd18c25764b0580cb033a004205ec2b3056a29f46c040819ac65b34570806d17e603640cb808118c25764286807728ea3602040c85706b63212025c05d017a03f407f804b020602044338a5481030b4c42687b70a464564647808082070904086404b813a013c03b80fd05a6210c869804b15ba18b452a82b510ae25ac567404b85a621343db915906b6215c28b804b1cd903fe07e8cb70a4618b464e8b29056a145c6544067a616019a05ec5b9120a019a02ec06d017a29a45f9819700ba03f41d4907b02050176195806d00ba01dc83d837907522e4205ec2a101fe073c8f6878d0f6202f48f6878d0f621e54426878b21a60cac16980fd00ba01dcbb68597283502f657081972afe1e3c03b835b06ba02f496c40ff81fe2b840cb8109178a5a046c080cb01b250a46b1410980ee01e4a3a85151b0103fe96a80fd0212224456e80ff0c5a0cc4015807682130b4c98381038a5a01e207fc0fd05a6210c8698add0c5a295415a8acf1fe2146c03c40fd813a005400d8c5c817b1a84630409d817a03f404e810b16d618b45578d9881fb0e8404e40db8006487205ec0030212040c1aa80ff0b26027406d80bd05a621143c693ed00ee01b408b8a6101fa4bdc2b29518822f040c07f809d01b602f49f6807714820d6c8d4830d143d042604e959506e2040c0bb98368207040c07f80db017a042428b8b5e821303fc06d80bd0c5a145c6be40ff822e042c084809d2cb2036c05e93ed00ee0ea478c856501fe04bc3168129196d04be06d80bd27da01dc04e83a9165204a6a209182822f027465e810b01b602f4086c5230101042e909809c8213040c036809d17de18b49098b04820732f404e40ffa78e16e425b856507ee3afa07ec6c9061e15bcbf08ca881b745ec04e40bf81a2035456140bd813a01b405e8355017e0a6427d8157002102fe05e83550dea036c48e80be81b702f40b0809c817b0274b668cbd1b45027603a88ef013a02f46d180db1b3a18b45b782950dea))) (q (ReplayFast.packedGroup 6 0x2bbc2af81b50f1a5f848fb8d710196117425c86d70aae031c08840ada3de02b442c824b273502be0558cc9011e36f40da836b286e02b442c82310f464f8c8164003800631bc04780ab0186012c25f8cc91b7a0dac34680af036a384c2ae934b0196081a001c0af0006384c35380ab01cd000e1d680051a220c3405780e306be000c0d383770749038e0258daf036a02ac6648d7112f62bba057c0af000a34440d387f4815f023c05580051a2231bc061804b2ff202ac664808f1b7a31bc1b581b5054212fcad894bf21c502ae0368c01000a34440fb8202800b06d4002818d2e4a02ba002caef015635c406c8005041102be57780ab1ae203640028b7d070e36bc07182108157001405594cb043901e60c780d1015d0016055800502d605c42b08d70800b0014055823b15de023c03c804b070e36f46d790f701c6494c8b98c6f029e39ca0b8c0ab011e36f40f8823b15de01e402581e51d5e2164aba902f10ce08fc63740ab9992023c03c804b070e36f40558aef01c65e2a055ccc9011e01e402583871b7a2bbc0ed815116fa06ec12894e6811f023ca3a8d8e811f023c00894cb0a3236ba04bd2992291023e0478daf012e157c055802300761454a388d8e8157157c9f68daf00da35c41fd80a906b2004cac24097812e51d40204097812e15940368c0102e2087204bc04b27da36bc0368c0119922bbc07180972a3a032c6b8856500464c9c10d803a80f302a41c38dbd199213dc03c8d8f015636bc0718bc481571a2c577806d180231fc42f86d50ace070c10a814f0155070e5778c0118fe217c15084a50972197c6b897e10f16476c60e4079870e13dc6648dbd15de12fc03c8daf2176053c0da80ab839225d4bec8d7080f32bbcabf87b10f5e1e8c86981c2800b0e1c57780cb01b235c403c8daf259a52549a585611b1e19ac025816b199200140a88ea30ace455c40087a92b9639fc637407995de03646b880cb12da065c03c878b0f261e348a088110f620e341c882752696012ca148d8f0ad2431c28a859d08f602ac0f3407995de03646b880cb26962bbc0cb804b00f233240a891ed30b6073c6de94751b1e60142b484ad10024f6c3db87a900f60e44af892ca80f32bbc06c8d7101a228f41418078843b36bc5778b7d2c06008c2b28d1101c600ec10880cb264e086e28a8d8e84234ddc375952284131df45be412f8542034416287930ea636bc49483530096053c403812e840f25d48fb814f0f161c2c2a94205804600ea0fbcd110dea0dc4637829f06ea36f4346834d03ee24743c58aef300635c2101c34d02c2580c6b88daf0a4a620451e41f7a282434c1a680a92c06058402590f71ae236bc36884a92a2218bc91b870283e30d6c1b2885718dd07961a8878d1a8e22e40e795211ae1076e364832b00962bbc0fb8d1106c24b346b88151036a072606c8974838712fcc3f9313029e159cae941bb849251320dac06d180103f607e803a83470e243994095812a068ca058cfa834702548bd8c2300da2ed437681a319ea18b459a9249014653ac7e281f319e60a3c3178aa30b6a06d43c593a1281e27ca0dac68d21a6571c36884a5262658820d1c315012b33e40d18109109e01b45da8cf9034604241d482d3108a06ec67a862d166a33ec04a860d2306073c6a38c7c812b06ec67a8cf90346042404a85b5282607ca04ac1b5019633e4378806d176a068c08482d3108a06ec67a8095058220e425294951061025667c806d176a068c0da810907520b4c4228095106106ee0da8cf90346042416988450f1a01b45da92d5039e0b24065874a836b068c7f7803a834733e40d18cf500da2ed4551801b05a621143c687e300464a3c0aa41a399f2068c4f996c3020205542918cf28347046c35596fd0236008cc37803a8007000c1a7419d80062eaa028c00300a1065600192f682eb000ca1941718006629a0b5c0032eb105a6001877e82cb000c179416180063c3a0afc0031e9d055e00196be8297000c94d41458006584a09dc003232104e600191e4826b000c3634131800619d2094c02305ba1dca06ad6c7151e035452f407392ea0692011d2c9004501be3499076806f56a4629402380da00dc037928b26da008c00d96f72d89008e0368022806f5bdc1f2856509ae00dc3b24023adee0044037928b26da008c972804b00e61b9cb508c9480e701cc28c812881cb058c5388bad300a2fa204bcaef01c63004bee8cc880e706946348d892c5e36da011c3e500461d94039889b221e0d443c498c1097a04d484e4023a5ca4a2c148859100de04c478d96030272025cc6083e52516008c11e849f0596097c0724139820e00940d7900c826b008c9cb413180de006c94596032616005498c412f9b5e14646c7412997d22b5c4948cb080df127c09483e50aca01b403782bc82534a2c1f2856508e2116ca0984152aad01be2b283e500de0c44adf84d704121d147634117800619bc7f0410d97be2b34aa78ca68217157c02541098206042401d810105bd042697a81038036034a07fc0151851034e0698015007603fc28d8c5281ff00ec07f852d18c903fe07f803b020614cc4e941038006158471d930481ff034c01d80150a4e311a069c0d301fe006c01d85330632274c06594450c2a610c51d40d382063f04081801b00760b7c0699548820700ec081876905bd) (q (ReplayFast.packedGroup 6 0x749a98d7300ca07ec1b28681082e1aac02081cf00f2624c3e6800880f302f41988019003a4d4c6b98065008206cc0e781fb06ca1a0412086ab0b2e066c42a940924d60022020c0930b2e5a2a00ec0411236007407b80bd0662027403c82d3108a1e34020806d0b725eec96a81cf05860b2414e882f01c65af204ec04100f2002c169884321a621143fd878d017a16e496a81cf058619749db809d0095007600e804080ff09dc12b40798202010600c8041018e01e400a8c4680f3010400c80c719d20cc46b980bd05a601e4005808900fe0adc1ad82b30a62285c18893152b3901e600c8041066235cc5ac82d3158e01b4063808f056621143a78ce9017a01e450b9413062203541ad9315236e552206ac6f305a621343db8b23071618bcaf240c7818e0e84b578102818f006435596af1c250226422878d01110106293803b0a46035400c86ab01fe010405587f5018e319207fd7250352035600c852724b60b7401d40bd817a006453380d501ef149c01d40d5817a006453380d500da148c16e820e81ab01b400c80bd01aa00ecaee982081ab006405e852714cd031eb578014817b246c03686ab0202530a057c56302bd023e00c8d7302aa2f640478ac68153008c084408fa60e3282042c56700d340f4025401d9236042200dc0a70151006600e82972462006c00c801d00d200ec10082de8033007404780690036532c00c82b5164d01a600e80af00d2008c04282bf00360b4c422878d0752127c0638a13079644cc06a88670586197405e804b06620b4c42190d3108a1fec3c682f7055a1f54317932f1dfd0356132825d02c2219c198804b057e0b4c42190d3108a1fec3c682f7055a1f54161862f0cba4cbc31440c7803a01a4058801a817b158cc3a40b1839e0a5cba640af815e007435e94ea815f127c00e98af00360ea41698845010a127c23c83cb1426073caa1801c80d3008c05796af00330cc404282bf0036007435580b1130220bc00c807f06b60d8442b80d500d10066a7480188163021400d82d3108a007430681cf1a8e0b4c422878d23ee0782057d5dd00390216036801b003a0714042815d293e02bc9df82d6815f3b443fc408580360074433801b003a213c0e280af0026625c08b808502fe047a042c01d003601b4047884f015e004cc4b8161036e0ad40e28085046202c417a807f0c5e0d6ca4086a700525d3c322811521ae0bf2058c1b705a6211402587a30a460432042d14d003601b4047801d052e02bc15a801304d605841338085036e073c0f5974f055a191408a807f21ae5dd2057c08f00da012c00d801d052e0b4c42190d3108a1fec1d480b10de606dc05e80af05ea00ec317943e817b29cc5d7980517d502c6047806d00360074169884321a60ea4a75803b015e146c5f540af816202bc28d8ba28163146c04a40afa83641ec2b398b114c1023e00d9213003901fe169884321a60ea459191872a1218bc047401d803a006c31683a10d5601fcb57975480ff01fc2b2801d2d5e006c1d0984300da1aac1c7407f803a5acc00d404f8aa2012a015d48d00950076036804f017a006c16988450fc61e34027862d003a00ac03f8a4b251e2bea03fc01b009e18b400e82d3108a0cc4015878d00fe296cbf08b0c80ff006c027862d003a0b4c015884d0f6e01fc57e957f148d01fe00d82d3108a1e3431682a123da280c03f8a4c809f0074027806d06b20582027c01b009e01b4057404f8c5a295c59c801d034a006c169884d0f6e21143d1878d0aca01b4107835929420fec5bc401d8b92013c00e80b130d202f629682048163013c2e4801d01ee006c169884d0f6e21143a7862d1672295c4d2838d072209d4036820f01a202f430640a984ee05ca00ec01b0566013c05886a701524ca485e96b7003a03b409c81ee8153031c02792b70c5a006c169884d0f6e21143c6874f1d3203fc0aa899f1602063c16480a9071903fe501852b0065031e027862d14a214ac4bc40b18c5a02c402780232e1102c602782f08153068c1c8404f818e006c16988450ff6013c19880b10ac603fc05484a1009618b45ae8b532bd215d42a28455039503fe2e480ab2e4902c6063804f02aa01b400d82d3109a1edc159862d015e29448ac851706b61fa45a9404f8036013c1da95be809f18b405880630036504c2e4801b0bbe0c441d4804f0152164484b804b2ea215b4b5d40e781ce11e2058c06d0b92006c1888021039e0b4c42588111086434c422878d10320ea4063833102aa18b45808a51115a2d7416186810cb602a4a0985d700960f2c07f80af01621f54a7e825921fd03fe25092fd2e8a103c01d80e7a3923b92071c3ad02d1031e03680c70ac6149c86e803a818f006c2648523015d00261c382e11ae6002414290fa81871fd4055c0ab02f6043c188827b02fa4c3a057c62d05a621143f1878d0d56058c00c928f14ad02ae0d480ab015b008c08140ab8156069c00d80fe8157006c1c380152bad023e9e2804a805705541988b01115a2d740158382800b143c01d4003a99606d40018011015633240978aee8007023c0018005009636bc6de8d8f036a02ac66487fd15dd00160558cc91b5e000c6c7808f1b7a06d40028d110abe06541aa8b7d015e31bc18680ad06b6030c42c93fd0c5e1174a0e862921be0bea061cdaf1b1e02bc63780ab1992) (ReplayFast.packedGroup 6 0x13a104c10b0222012a01dc4230075081e210803a840b107c01d4203884a00ea100c4290075017e02f803a83ef10f401d41f5885600ea0f8c435007507be21c803a83db14a401d41e9883600ea0dcc43b007506d628e803a83270ff401d415d8a4200ea025c555009504de2ab804a8223117402540ff8b16012a07ec55d009503de25f804a81eb091439c4047862a011a01ac06d0069036e1988d72801f015c007403d807a0294020862d00ea000a01ec03d008218b40018101123600ec0b194c30a2a1dc4088403d83b6021c01e80f70de6057406d80f481ef03fc0ed808702c607a401e925301ee219c01e8163032e076c04380fd01ea2f14a4f811081eb012c07e81b501ea0294020862d000604040b186d9197a03da07ac0fd026e03fc1b080f510021ffc3db87a910ba4d0cbc695d30cb206e42bb86d304fa5db4b93920881eb03f407f8361204a0444956813703da08c412f81ad0d1203d431786d310b2217c3d187b72eda4824bc68193048e09c432e81b903d615dc86d40f5b03618a400184550c5a4b0497f804101ea4b340b141ed81fa0d8419a87a910be07b40f786d50ada05840b141ef8cae1b2c0f541ed86c2531c9b38657035a545c2a541eb8a8e20043ff87a910ba574a0f4c5670ada15bc025903d02210236046800283cf040c0cb80d283c313b47ea414d829a00ea0edc1db03c217520f2c457007507862b583810c8e480c16c866d2f221b14a7194a908c219ac26b831e83b7527431e94e303b64c04b4382db08c219acbff831e83b75274a7186e700da0b6c3b0831e811f0a8414f808e80e701cc0b140eb8d2603aa052cea5014a484406b8738814b0a6437a924e804f009c05241c98c5a000a0e1c197042106f642c86d480130024c2f40038012000a072c00901c906ee00481f4808f002402340838012020a090c009024100460048010836f002424241b580120eaa021c00900850096004802481bf002406f41b3801218da04fc009013d06b600481ac834f00241bd41a380120d1a0cec00911b9066e0048964831b002452e4173801207a20b8c0092cd10596004903482bf0024762415b80123a5209cc0092c0904de00488d68267002429b412f8012356a08fc00918ad045e0048cb0822b00246c4411180122fa2087c009190d04360048d0a8213002457441038012296207fc009177d03f60048bac81ef00245cc40f580122f72079c0091859039e0048c4a81c700245ad40d580122dda069c009167d031e0048b848187002463440c18012346205ec00919a102c60048d96815b00246db40ab801231da054c0091af102760048b2c811f002460d408980123292043c009181101e60048b1e80e30024556406b80122a6a032c00915ed014e0048b6680830024585403d801229c200ec00915ad006e0048a868033002456540158c2600ea004c009003a00f400a801b001202a401180192e4a56fc1d684428037002405480150622008c2b280ab00360f7c1f98041222e04dc19484d90cd632e2020c0090152005418885650156008c029801b07e6021c41b80fc8037002400e80a90622008c00d8041082608341154041801202a41888023210e00ea00dc0090046159402991c900d620dc0324015802a006400480232abd0056004856500a612840e58009003a02a403688e500360fccba7801500824b8402988b906b20ed4310861d2ebe03d40b2815b0695006e036800911ca02a400d8023081a128401d856500a611e48e48efa80830024054801b0942008c01d856500a601047f2923901cd0106004801d0152008c1f9807100820834afe407180120fcc011807080830024054801b00da23940118411011200ea00ec041003a01b402980090ac200540b0923125c212840e58359043e084c310837d073d007600e80088083002402080ad05a621143c6874f00820ea400a8019039e014c03680790196499c3c082c9062206f45368bbb16121314838824d2a4501e6004802300820064a14844280a7002401180a9056a014c0f6807900760064c6e40898942513a03cc05303be56fc0044053801202a401182b50076006402098dd00a6002488780410152008c15a8019088607147f340658012443c011803b0152159403697ff09be0af433584bd062232e4099908680a700240548023056a00ec2b2806d00a60fcc840847f0cd619cc0ce4041a5ea0022018c4b9009500769b68108802b002400a80230039005665e8014803b005414d801d27020064aaf401d8742005200dc00900da030200ac0a9001300249a9801c8013002400e8019002a285c291852700ca28ca00ac01b0a561a04063801900da055400e8331002a2b1c623818f07520b4cbeb8c8f011d006e19880190061002600e93530082002400e80bd003201e406182d30162225c554801b01120272058c2d3108a1e3400e80bd01b2149c16480b10075030e00a801d0032040caee95d6813b0d6c42b8a9680f30054198801918e214442938d91018600ea032d5dd0075010619091550039002600e93530012007419880191ae624f4069804119d2019400dc3a90d0200741208b2314825f5c383848d003501961ad885704690106004801d1efe03ca004c01d24220074aee801d26a60064674800b008200240054041803200749a980c32d81002600c801d26a6311c05e83310032)))) (q (q (ReplayFast.packedGroup 6 0x1d2028d6af008e000c316805101a601a403ac03d004a076c956816100f101a624f86a7055601a407b803502620fa410b920e80d3011c001862d01c612a40ed80c7004a0274081806902a254ec2b381ea80a3004c24f83c9052e625ca7581c52e9e1af4014864f02d2187410b8470808f4d4c03a80510776011a03cc2bf013a034c06a81b300f2031a023c051008e010203cc1e72d01011e028802503b60e140af81f712360afc08097930b723c6420781ad0bba011cbb480bf019a593c22a936710b21e343fd9511005d01a6071809d01aa0cb40814061822a045c00e812f016251ec04a40518202246ca67404da3da089c16440438ace15b4034404181ee0832017c0090859009e0858474804b00bc0ed80250202000c05780270c5a031c02680d2804f04041014025804a007cb5797550e7218b4190808c804b007c0fb82bf005e0094090801b018603cc0e18078804b076c0fb82bf003e1384013818d02e2056c0128009023618b400192d5039e011cb458ebd012642fcaf080cf0ae201fa013c1f703b645443c687b100a2009c03280c1038602b2013c01f03b601048a8878d0f6201443c590d30d1a18b40018043004d014608180c701a657ac06a4043a2a21e4c3f397a90c5a0f2c94b80028083006407181550386002a01ac10b022211c2017c2b303ee0afc00f802f031a00d40b8402facb20acc0fb801f005e040c07180d30082010c06a8e7503ce4c541ad838d0f621e343f18a030592561c00181cf2cc9010e00f81f70d4e5964017804101a6038c08182bf0202000c50187b11d660acc00f80f10022063c7c0838d06b605e499f4041acb2034c0718103062200440c78e750202000c50187b102de0e4201ac3ad0c5a000c2dc8050805f18b41dd8002804f01a408885671539009604380a880430a7c34684b4803f00843b880232b6e007c10884b71226159488790812c565e4a010d5b728ea00843b88023003e08440018c13096e5ffc06b92cd004a56fc1cc81df070a057c81f40218042007c25b97ff043a463a010c4b70aca420488797ff28521dc401195b7003e08443518c13020e56fc2e080e901c205040a2820b255a5bfc8e3814b0451007eadb801f0022009c020401f803e00840ef95be804f4b34010c01f0ee2009c994802100da499a010c01f0ee2009c994856125a61e040df96b70382008c01095b701c242f414683cb2762073c00184b70c4e18ac4898175223218bc23081ad0cfe02642da85670bae47441114027803e073cadb87710006304c0ed806d004e18b401e80d300f2031c06a81e70125009eadb877103b6000c60984b72c06068c316820d00c201e200fc4b7003e0f2cbff401fab6e01b401780270ee2000c01a8043096e1594c6483df294a02e4956801f20e618bc31d81fb027606b433f85b50af624c42eb40b9a852032cadb87710006076c6098161034618b405c8078806b00bc0099429319200d4bd640438ee256dc60980430006076ca1480cb0c5a02e406980c7009a035205cc62d007a034c06395d90205018604e80c70db2040a017c02f004f1bd4013848f275100be01795b70022010601195b70122068a017d5b71826041c011820f2d6d009e03695b7004e00bc3b88c1309420f14c6484610082008c3b898c9065212dc2b290812f5a08f47f44041b19211842b29327255a247432189530c49009e0138565005e008c02098c9264e11847e48953081e189432397d51f5101063b895b70aca00bc0018023014a580c250862d008203d201ac23912a609b2017c1db006a008c3b898c9065212dc2b2908100da009c993811b09c202e4bd69095027e0e740a0904920423f6c78480a1005e080403090b70e1a439c8da86a302ae082c1fa9369240a0514177906503060b8c7fd40b9806a0c8484a40358aca01b405c803508c603b406b95b70ee2000c316803d032a066c0ce8041072e3e0a01ac0b92b6e00d2076d603017356dc008806d0046304c0838127265242f407680b901fd009608381af004a403c10e81ef024f041c0d78025201503fe7e78127024a3ba488b900a809f34348b48c268083032c0208103033a0274bee80ff009d06f62b681eb1f5a195c0de422780d60364044404f8222013a111c62d0da2031a101c0030c5a01e20fbc06d0079021e04380d900c9013e07b804e806b00d400841f59e163c1c758403b8076406c81081f51d7100ee0fb820300763aea0fbceb703ee4072110c0fd009d0876129821c81cb06dc072808f0e0612b40ddc1bb0229087610e802307e2084210ec49f0dda1ac418a81db043a0b84250806d281e1ca41108223044e08ac5118a3f305600cc4fc8a33053e15bc641968b281207eca01422b845658d40b1422b8d22076c14f81b5012a36146c88365033212d42f496d2844f07cc6dd8dad17fe28ec687856f053e03ecc4c4223802a07cc0ed8223148614646da422380ba34240b18a352c162b9a10ed17b0439088619197f0843b128410e940f04461bb435883150442314c28c89d28443088410e4223862a3194110c49f00290876250917b18ce1bb435881f3281e14644ea421b8196085601880fd09b1084e4e9801513a908460d680150005083e35c8011041e1ca47768201320e42442d085a523be1d7a107d09521b206e47764139827202b42b480b0841b044408581370306) (q (ReplayFast.packedGroup 6 0x1de193800280eb010453d407180822612035c027035d01a6001943b0006018c193803300d2012c0f6406980822992032c6ed0005002e0f680910015018e429800280a7000c07e803109ae0f6c419404980060c546d88049002a49246da404980a6007c0248061a81e000a029c00300a60c546d8800b00ee1bb43168b7907c20d0c0308a39064e11ac845406183da002a029c02700060c546d8800b00ee01b48bd8473070a421484f83271f3a28e401a8fa280a3159400f96ed314501260248a2900ba28e2024c1b50122362a020c041007a01240288003004e055400592b5281e11f44e6405183b6000ca0780490016010428c8a1c8093000c024940b008213848f1804b2e25012600191e300821384024804b87a6000a024c00300da03c402083150092012c50b862d002d012e0138003062a00f402084e102aa582c0688c470096104c6248193002a3e92025c1c70005012603681b50065010600180490082001c8bd8c4680930104013800302aa0124025960b062a036a025c003062a355c83c8a168093000c18a8a66808301b40018041001650ec01380030082002ca05815517a635740258049009b0c4c001404b800601040058ac1004e000c0aa940b1aba2f4c024cc412c16478c50840418082011c0ed8d5c8083000c8bd8041009218b45a94049804e05540cb802702aa18b458a8043072501060018041008e45ec6204047ab6e000a020c027000605540cb93b90f5e434c1a0403da2f6000a01ac3a302c5009e47780028027004cb968a38802715d4009401d821604da00dc01b03d207c4779401b9de2080484d40198aca61e406284d8802715b4510401187c2000a003c3150007000c97a80068007004c00380110046000c00c81c900ba035200cc007003e009a009c1db00920064009801b000e007c0588361022d006e0ed80490026006400380110046006c02e80ac80370d8400d4013800e007c0088023002620c200cc01303b6012400c8007003e007404a807101824094087401d83b60124036803d000e007c0088019004600740208035022e012c08a4041802602f404f8151110500d6812801a803b076c024806d007a001c00f8011003204e4001801d00ca01ac08484ad0d160a847f8937f10b217342e585cf1425006600380310aca044400c8183026d00460518063000e007c0e480530022001c01181b4805f1a2c36a85670aea00aa013c62d00a5006e02e81a48027610c003802308c6001c06b81db003e4bd4001801b082206b40128139199e004c170830b211e064c3168164802701b401e800703b6035cb018025004e06b40c9801f199e04e497a806d003610440098321211d009e003801f037500962b2801f00620092009c08f000616d40038565003e004400980d1058a080c3c591412ef20394252802582220f5c00cc1110031006e8878006803300c41104013800e007c032810900360074937806a8013129c3458702800f011c0018007004a004c017804100da00f400c963b004e01dc558815d0011009e03a800a803301040178027014a004c0128083009a002c0aa801924a600d40a4404d808e000c0888fc9035a16d40178083004a01b401e82a10082009c052832b03b6057c009800700ee01340868009013601cc01a9006809b001c0ae404b82a206f2020c1db0026001cb27402f8026076c003964f008200bca0981ac808300940038027014a004c1b0963c805f1a24036803d004e029400980250656011c001862d005e00d436a885910be1e343d187b7009a47dc93b815b07165db40e99262806b053c2b382090ada0544084402f8d120094036803d0542009c05280130656076c19987a50f5244d442f802f23de1b7436a808500c1009e0098007008e5382009c007008e000c316801301c607b4b9281a90021004e0b080070026018c8724025800e009c2b18161004a05ac0098089000a045a012c007008e000c31680e3013a00940028052804f011c001862d004e038c04e80d5004a14340294027800e0124044815d0349001e0ed8007008e000c316802700a600d402084630206158c04e80c7093e037c8128111039501060138047000618b401a80c7000e035404e80532d5e034c0f38bc4806b011c001862d004e038c0038053006a143406a4035808e000c31680270206001c02980c701c64adc01e8a0310b2575431794b3022217ea013c007004e57740248172804f577401380070191009e05280490082057c003849f008e000c01380350016055405492b501cd00d601a850d015900d68128111010600d47e482a5079606b42da809b01b207da013c0a50092057c0db8047000604bc0588095022a047c19682a5021604440138fc900f606b4c1a85b5029e069c025856726fd01060528049093e001caee8041025e02c404a811500c204a400e803d065a0c241ec8034808357740528041001602a40aa8bc5032e0062020d5dd008214340844041abba029424f8047000607dc0208a03035a14343d8863b021a02b4ad3920880830a8425395472fc1001e02880470006076c7b281ad0b6a001c03480a9015601b401e8041047e0192034c047000601a4009816100a2076c052804902be3d940d680070b6a127c0368297007a193c047862f26ce216441c80410952002c04480e700eb1b6400c4069808e000c316806d2d5e) (ReplayFast.packedGroup 6 0x19406b864b0c9a104c03d80cd20c6060405e81630ada0822000c00f004217bc2f480010b6a0a7c17086890bc600fc36782e300a620e43f584f500ad014e032805f003e025402984ad0826019c7eb403f801e00fc42c829f0f32011c3008094807f00040078689053e16d441c878d22a2032c02f801f012a12b410a400f8042016400780010b6a0a7c31886330d120d94081932d01f200fc02d85670f6220e425284ef01a202c42824021801e000414f86310c6601f48989261004101f6037807d0152001402b407d800201bc00a85b5053e1a2400f8095032617d440f882510721c2427282ea80df18bc0634053812a12b425380a9042a014c05184e309ca3f5a033c0a30429017e05484a700ad003e31680018bc618bc007800700ca1934030808900f6027400085e90bde031c06b800d005a42e436780cd030a05ec9bc82ec801b43441e1840e8003001c007862f00c20274032864d00f6022403b86310c661a24000902b1d9a0034367906702fa061c801816d1f7900360779061019606140bd81048003001c007862f0002018404e80650c9a01ec044800d0c6218cc2f2806703aa0744063805f012a007c067800a80bf0a7c34485e309c201bc2098799005a20e402f84af0962098a033c29f05861e2c3cb806f00af011c04a400f800e0d94000829f0c6218cc34480570656020c2f681fd00ce4cb40459135104e4fa48a881d5012650241c587b10e9e025c27780b704f25df40fc800f0e921cec25584b302b2468c06e880d00fa4b0a04bd40909de582cb4a8ad3003e2b1a049c0010106022c89a961481171a243198631000217b4033932d06ca0a7c3d9885b071a0e2ca5e828904a20b0c3c5870309de02dc09281f880cf0d94033408386ca0a7c89880678f321e6c3c687b32b71015e1b2829f0c5e015c898879b0f660e2c03294ac80af0d9414f86310c661a242f680670f4a1e8c89a879b0f624cb41c691f900ad019e34486330c62000402c85ed0106018404580670169022e34486330c62000402c85ed01060d9414f862f00ce022c03294ad012d022e0238cac81070a7c1618093217e5a2caf0878b0512476c38180b709de07e40cc82af0a8212a48f38ca1003e32b202bc365053e1e943d487a3226a209c42f87b122a202cca5e838d027a0e2a000c62f0002001c06c8082801b001c0524001853e18cc3448365020e015c000800d0116622485f879b03ba1ecc3b190310715041e3178109020e02c41b2829f0c6218cc344810322624cb42f680f9007e159c02d87b1107212942824109853e18c4319862f021100fe1c9803f28110426003836500c203644d388b702064522083c00701b22d8a068c62d0c5e034404a960b01b2294a081c79b0f66016e1c6803f071500862da829f06ca1a2401082e70f3a1e6c41187b30bea0e2c02d803e81a3001c032809500c201b406c8033144626840eb864d050a578205ec5e30946104c01e806d00c2030433480650c5e189c32690c9011203340c2817b017a051c5ed404d809a159426c80ad8cd60302026c3db003e01e420a804c80c74bac03140a3b0f6018a048c14100c5023e0a1806281130894031407b8432018a03bc21f00c50136011801d803e01e488b801d03c9010e0be85a6803b445c2698461043a05f40bb801d03ea0804081403780c60134316807b006e532c58d403780c60134316807b00ee265c01b862f018e024201bc0630c5a013403b807b132e02340cc85c900da2be452480d100860a141c887b10f5e1e3450190d3059201d49fe801f006d010e03180770b2618b4026807b011a265c0cc8079163a01ac06280d7002a01748118043162d01ee031829700ee013403c81070112023c05180c500f6035c00a806b015a01740c880950086408a083c011052e0424083806300f20364317829700ee013403680a3018a042c0868163150250544e8410d80c601dc026809112fa55bc4ea410b816a02440d2410980c601e4008829700ee0134364835b06c2041c60c80a3018a638c00a805d01ae01ac073804320fd041e03281e3068503c60ff82770341029e2da80f103a60764053810703ae0a7c346803f00b2016cc44879d104617442fa4107853e1a3424685712a82216442d878d10721e6c8a8932d023a09e43ad819e81e316d41b2829f0d1a5a2ca5e8c83271a4dfc1c981d303ae076442c81ff014e1e348a891f904f240c2069c09501e2034c5454103a16a42e42a18ffc82030194a7589a081ff03fc0dc82071de503fe77a8201214103f62b48575009103de0208ac8817b02f40c48e9e809f159400f841524ba12ec26b4027804e013a07ac027060d03ce013840a800720cc0014017802e000a078c027178103b6013982a81d3009c23940e7804e0462072c0271319038e98b800281c3009c5d040df8d62000a06ccfc50005035e147800281ab009c18040d3804e622a067d43b00050326a588002818f4d4400140c5afd6000a061d24b000503068ba8002817f44f400140bd8dde000a05cc69b000502c634c8002815f1a5c00140ad804e29da055c0271a11025601380948153009c0aa40a5804e245a04fc0270709027601389f88137009c4fb4099804e2eea047c027185502360138b108113009c4e44087804e2e22042c0271851020e0138b3a80ff009c4cd407b804e309a03cd2490005))) (q (q (ReplayFast.packedGroup 5 0x7c2b284d709b20134b76801c801f0194007400183b60002001cccf029a034c07e90b9216608147854001807a018400080030b2601aa001c023000500662b28065088e006a001c065003e02fc057800303ca003e04486528007019405f85650cd6135c0008593013e007c017821d036201740734001800203a400c8021001e007c2b0979b0006019405f866b015e226c07a821d203a5ebc07081831ed6059c7fe400f800203a400c802100ca007c05f80e30cd6028c44d821d088e08bc0074019800203a42b08065005601e400080e900ca014405f80e30cd6007444d400f80c20352000c09f003e003c011802d00f207cc00c80070001006603c84c90ac205e402880430b42006426f8027025a04cc3f691b5006208048518fd127463e82018cef71d2e4e8c740401980f2014400e8018805b001c03c802d003e008c007809f03e6104c00080e30032018c10e8ef904024292000c06d012a06946288d8b02c649046c2969d0002044c9b382a32a5a03c442f8c7f014d00b600f800f0042001c6c2862d00222d82015c04d0037032426b400f813e019400f800f0036159401680a3005500b62b28065017e19ac26b8441043a00b200dc00f013e006a017c46107ad006e032801f0aca02fc33580af09ae1364028821d003500b60f090a48037429405181e08033018c00d400380ca007c3af982d0005003e0078043001e027c03c81790032013402880ff004f023c86c40198aca01e400f84d70062333c02782c6801f008420c8021034a027c26482bf2e320064013800f005a05440a9803f0aea00bc80990a710b21e3417b842d007204acbcc8fdc807f008c024402d9ff260042ba84e909d61e9489d8c6a801f15940108065029e003c065802b81921362013c021005608540a780cb001d008603297e68033159c15f801f199e006401080268033007c66781a52e32159c15f809f00321a2c36a802190b21e3410d842c8033007c032804918d64c2c06180611b62013c6da8019147216d407d80eb09c63f42007d62d00e50036037806d007a0004003800d006e2e52006c001007a18bc003806500c2003c31886330bc6035c326800d050a022403d802d20c61b3c066838b030a05ec3d8878d004217a42f382131f76048c800402180aa3aa405081ab039a4674386876f059205b4a2c8fbc801f0004317800f007a01b4037808700ca001c06c864d010a023403b807b002a075c81585ef208d003e03785e30c5e0032000c06d0c5e031c0078001000e026403285e30c5e005403080d700661934006808900f6418c36780cd02f60614117400f808e00040368061006601bc1b285e30c5e) (ReplayFast.packedGroup 4 0x54ca007c001001e006c06d85131b21002e0008007003a07b400581b5019e355a00ec001003200440ed800700c228fc04e800d2a8221643c698a880230044000803d000e311c03089d300ca037c2898c528023000401e807500c200741208011052e007c25181ed002d007e00080c1016201840628d54803b0304058862d007a01844cb8513162d006e0068fd280330004030801909fe011c16e800100c200cc0b1801b0a4a2f4a00dc061006614640b14019800201a200ac00100822b32009c36522a21e2c3c690d30f2e1ec4aa094bd07160e34006848d0089003e00080a90a260252001c071000301940618081015a000400180911edd000e0018001001e02b4031872909b5000e000808900ca0064329400180c200040288021003e00740ed8ccf003605fc001801500760874811822f0025008600f80010826018400f801d03b6333c000801b0006005401d8461043a408c80f85431fc5005600f801d03b6333c003800101a603cc07280fd0326005485c400383b6001c000801d0036007c001814d01e600540724001803e4a1400d8565015a136400f8065017e02e405184d7003a11840ed8ccf0cd20004010818b0c560ce409a40218aca02b484084d707b6136405d802900ca02fc2308669000208f4315401d83b6009200dc079015a)) (q (ReplayFast.packedGroup 3 0x400180f7018202c400281f28007004403080190012000c000800e801300240f6800b001218b403080170002011c6aa40098002002c00881db00ca006406f8009012a005400d8d5d0a4a362caee84d08013002c2da801900220a7c030801d0a26129c286801f001200343c5809b2b46577403f401f80ca037c0ed8061009628e200ec00100ca037c00881db00c2006400e8a1d009611f200ec0010152006c001400d801a5aa4b6d401580ca037c0ed8061145202540068ebd03ae0402007c1db0152006c00a400b80220194003803d00c2006400580df00020a7c0ed800f142e28fc04e80ed144614349918a330f5e) (ReplayFast.packedGroup 2 0xf2002c036800505ba000c0ed80070002003a003c003299636d2001c0030a1a01e4023800b03e5000e001806d0031000e15f800300f20022000c007015636b400c80010019003e0308a34801b004c01b400b80da000a002c06d0009000600080348013000407b400580f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42754 : (runProg 6 (evenMask 217) (s42754,get4 s42754 0) p42754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h79 h84 h102 h108 h116 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s42754 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,Z7416,(R u1 Z3 1)⟩,⟨(R Z938 u20 20),Z4839,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1788,Z5406,Z1788,Z1788⟩,⟨Z2657,Z6178,Z2657,Z2657⟩⟩,⟨⟨(R Z269 u38 38),(R Z4059 u78 78),(R Z7734 u28 28),(R Z269 u38 38)⟩,⟨(R u7 Z1148 7),(R Z4959 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),Z5514,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),Z6739,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4395,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1392,Z5198,Z1392,Z1392⟩,⟨(R Z2236 u108 108),Z5627,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3323,Z6864,Z3323,Z3323⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z4738 u78 78),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u79 Z1595 79),Z5305,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2430,Z5794,Z2430,Z2430⟩,⟨Z3545,(R Z7072 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3787,(R Z7481 u116 116),(R u65 Z23 65)⟩,⟨(R u84 Z1008 84),Z4869,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u44 Z1823 44),Z5433,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u117 Z2761 117),Z6338,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z339 7),Z4191,Z7777,(R u7 Z339 7)⟩,⟨(R u57 Z1242 57),(R Z4981 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 (R u102 Z2070 102) 120),Z5545,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R u121 Z3057 121),Z6765,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u44 Z550 44),Z4467,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u84 Z1437 84),Z5221,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u44 Z2253 44),Z5666,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3380,Z6893,Z3380,Z3380⟩⟩,⟨⟨(R Z782 u15 15),Z4775,(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1653,Z5330,Z1653,Z1653⟩,⟨Z2489,Z5823,Z2489,Z2489⟩,⟨Z3589,Z7138,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R (R Z7529 u28 28) u116 116),(R u65 Z63 65)⟩,⟨Z1076,Z4896,Z1076,Z1076⟩,⟨Z1845,Z5464,Z1845,Z1845⟩,⟨(R u117 Z2862 117),Z6502,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4259,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1296,(R Z5012 u78 78),Z1296,Z1296⟩,⟨(R u121 Z2123 121),Z5567,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3205 126),(R Z6796 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z586,Z4571,Z586,Z586⟩,⟨Z1490,Z5246,Z1490,Z1490⟩,⟨Z2308,Z5688,Z2308,Z2308⟩,⟨Z3428,Z6920,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z847 65),Z4794,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),Z5351,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z5954,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3637,Z7229,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3975 u78 78),(R Z7603 u116 116),(R Z162 u20 20)⟩,⟨Z1110,(R Z4939 u78 78),Z1110,Z1110⟩,⟨(R u102 Z1951 102),Z5486,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z2949 121),(R Z6646 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z470,Z4319,Z470,Z470⟩,⟨Z1341,(R Z5034 u78 78),Z1341,Z1341⟩,⟨Z2189,Z5597,Z2189,Z2189⟩,⟨(R Z3261 u125 125),Z6833,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z644,Z4651,Z644,Z644⟩,⟨Z1557,Z5278,Z1557,Z1557⟩,⟨(R u126 Z2386 126),Z5762,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3489,Z6975,Z3489,Z3489⟩⟩,⟨⟨(R u84 Z892 84),Z4817,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1744 102),Z5382,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6054,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3707,Z7300,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3754,(R Z7444 u28 28),(R u1 Z7 1)⟩,⟨(R u84 Z945 84),Z4843,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1799,Z5417,Z1799,Z1799⟩,⟨(R Z2662 u116 116),Z6202,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4071 u78 78),(R Z7743 u28 28),(R u7 Z302 7)⟩,⟨Z1196,(R Z4965 u78 78),Z1196,Z1196⟩,⟨(R u7 Z1995 7),Z5520,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),(R Z6746 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z523,Z4419,Z523,Z523⟩,⟨Z1423,Z5202,Z1423,Z1423⟩,⟨(R Z2240 u108 108),Z5633,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3339,(R Z6876 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z4743 u78 78),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1614,Z5314,Z1614,Z1614⟩,⟨Z2439,Z5800,Z2439,Z2439⟩,⟨Z3550,Z7083,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3799,(R Z7491 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4875,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u44 Z1827 44),Z5437,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6366,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4205,(R Z7789 u116 116),(R u7 Z343 7)⟩,⟨(R u57 Z1251 57),(R Z4985 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2089 57),Z5551,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3069,(R Z6769 u28 28),Z3069,Z3069⟩⟩,⟨⟨Z557,Z4479,Z557,Z557⟩,⟨Z1443,Z5227,Z1443,Z1443⟩,⟨(R u44 Z2257 44),Z5672,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3386,Z6898,Z3386,Z3386⟩⟩,⟨⟨(R u79 Z791 79),Z4779,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1657,Z5334,Z1657,Z1657⟩,⟨(R Z2502 u108 108),Z5831,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3596,Z7181,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R Z7559 u116 116),(R u65 Z67 65)⟩,⟨Z1082,(R Z4922 u78 78),Z1082,Z1082⟩,⟨(R (R Z1865 u108 108) u116 116),Z5468,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u120 Z2924 120),(R Z6542 u28 28),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z436,Z4275,Z436,Z436⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5016 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2136,Z5575,Z2136,Z2136⟩,⟨Z3211,(R Z6808 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z596 u108 108),Z4595,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1498 u125 125),Z5251,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5696,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3445,Z6931,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z854 65),Z4800,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,Z5356,Z1706,Z1706⟩,⟨Z2560,Z5970,Z2560,Z2560⟩,⟨Z3645,Z7241,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3991,Z7631,(R Z166 u20 20)⟩,⟨(R Z1125 u118 118),(R Z4944 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u102 Z1957 102),Z5492,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2955 121),(R Z6702 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z482,Z4339,Z482,Z482⟩,⟨(R Z1364 u28 28),(R Z5040 u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2195 44),Z5611,(R u44 Z2195 44),(R u44 Z2195 44)⟩,⟨(R u126 Z3293 126),(R Z6843 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z657,Z4671,Z657,Z657⟩,⟨Z1564,Z5284,Z1564,Z1564⟩,⟨Z2402,Z5769,Z2402,Z2402⟩,⟨Z3500,Z7016,Z3500,Z3500⟩⟩,⟨⟨(R u84 Z901 84),Z4821,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1751 102),Z5388,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2620,Z6082,Z2620,Z2620⟩,⟨Z3715,Z7314,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3762,Z7456,(R u1 Z13 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z4859,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z1815 u67 67),Z5422,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2668,Z6242,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z309 7),(R Z4089 u78 78),(R (R Z7752 u28 28) u116 116),(R u7 Z309 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z4970 u78 78),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2035,Z5525,Z2035,Z2035⟩,⟨(R u57 Z3033 57),Z6752,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u79 Z531 79),Z4439,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u84 Z1428 84),Z5209,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u44 Z2245 44),Z5641,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3353,Z6885,Z3353,Z3353⟩⟩,⟨⟨Z771,(R Z4749 u78 78),Z771,Z771⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5319,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2448 u103 103),Z5806,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3568,Z7107,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,Z7505,(R u1 Z39 1)⟩,⟨Z1023,Z4882,Z1023,Z1023⟩,⟨Z1831,Z5444,Z1831,Z1831⟩,⟨Z2842,(R Z6410 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u1 Z392 1),Z4219,(R Z7810 u116 116),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R Z4992 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2099 57),Z5557,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6777 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z573,Z4495,Z573,Z573⟩,⟨(R (R Z1469 u30 30) u61 61),Z5235,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 Z2261 44),Z5678,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3413,Z6903,Z3413,Z3413⟩⟩,⟨⟨Z811,Z4785,Z811,Z811⟩,⟨(R u1 Z1672 1),Z5340,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2506 u108 108),Z5842,(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3615,Z7204,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R Z7589 u28 28),(R u65 Z71 65)⟩,⟨(R u54 Z1089 54),(R Z4927 u78 78),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5474,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6566 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z452,Z4287,Z452,Z452⟩,⟨Z1326,(R Z5022 u78 78),Z1326,Z1326⟩,⟨Z2169,Z5586,Z2169,Z2169⟩,⟨(R (R Z3232 u61 61) u64 64),Z6818,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z609,Z4619,Z609,Z609⟩,⟨(R u126 Z1535 126),Z5257,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2342 u125 125),Z5707,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3454,Z6959,Z3454,Z3454⟩⟩,⟨⟨Z869,Z4806,Z869,Z869⟩,⟨(R Z1734 u38 38),Z5362,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u54 Z2573 54),(R Z5990 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3661,Z7258,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4003,(R (R Z7650 u28 28) u116 116),(R (R Z189 u67 67) u72 72)⟩,⟨(R u7 Z1132 7),(R Z4950 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u102 Z1971 102) u118 118),Z5498,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u121 Z2962 121),Z6719,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z489 u78 78),Z4363,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1369,(R Z5046 u78 78),Z1369,Z1369⟩,⟨Z2204,Z5617,Z2204,Z2204⟩,⟨(R u126 Z3303 126),Z6848,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4691,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1580,Z5291,Z1580,Z1580⟩,⟨Z2409,Z5777,Z2409,Z2409⟩,⟨Z3506,(R Z7036 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u84 Z905 84),Z4828,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1755 102),Z5392,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2634,Z6118,Z2634,Z2634⟩,⟨Z3727,Z7348,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R Z7466 u116 116),(R u1 Z17 1)⟩,⟨(R u84 Z1001 84),Z4863,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1819,Z5426,Z1819,Z1819⟩,⟨(R (R Z2689 u20 20) u56 56),Z6298,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4099 u78 78),(R (R Z7768 u28 28) u116 116),(R u7 Z335 7)⟩,⟨(R u120 Z1223 120),(R Z4974 u78 78),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2055 u56 56),Z5531,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3047 121),Z6758,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z543 u67 67),Z4447,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1432,Z5214,Z1432,Z1432⟩,⟨(R u44 Z2249 44),Z5652,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3372,Z6889,Z3372,Z3372⟩⟩,⟨⟨Z777,Z4770,Z777,Z777⟩,⟨Z1646,Z5325,Z1646,Z1646⟩,⟨Z2463,Z5817,Z2463,Z2463⟩,⟨Z3574,(R Z7128 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,Z7515,(R u1 Z43 1)⟩,⟨(R u117 Z1056 117),Z4888,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u44 Z1835 44),Z5448,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2850 u56 56),(R Z6442 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z415 65),Z4235,(R Z7830 u116 116),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z4996 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),Z5561,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6788,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z578,Z4561,Z578,Z578⟩,⟨Z1475,Z5240,Z1475,Z1475⟩,⟨(R u44 Z2266 44),Z5682,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3422,Z6912,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z828 1),Z4790,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1692 65),Z5345,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5855,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3620,(R Z7217 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3882,(R Z7594 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z4935 u78 78),Z1103,Z1103⟩,⟨(R Z1897 u53 53),Z5480,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2941 57),(R Z6594 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z459,Z4307,Z459,Z459⟩,⟨Z1337,(R Z5028 u78 78),Z1337,Z1337⟩,⟨(R Z2185 u108 108),Z5591,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3237 u61 61),Z6824,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z625 u15 15),Z4631,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R Z1547 u78 78),Z5271,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2347 u125 125),Z5756,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3470,(R Z6969 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z884,Z4812,Z884,Z884⟩,⟨(R u102 Z1739 102),Z5376,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2596,Z6010,Z2596,Z2596⟩,⟨Z3690,Z7277,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4031,Z7707,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z4954 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u102 Z1976 102) u118 118),Z5509,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6732,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z493,Z4383,Z493,Z493⟩,⟨Z1388,Z5193,Z1388,Z1388⟩,⟨Z2230,Z5623,Z2230,Z2230⟩,⟨Z3317,(R Z6854 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z4734 u78 78),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1586,Z5297,Z1586,Z1586⟩,⟨Z2418,Z5788,Z2418,Z2418⟩,⟨Z3522,(R Z7051 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z915,Z4832,Z915,Z915⟩,⟨Z1762,Z5398,Z1762,Z1762⟩,⟨Z2651,Z6134,Z2651,Z2651⟩,⟨Z3733,Z7367,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3750,(R Z7421 u116 116),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),Z4840,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1789,Z5407,Z1789,Z1789⟩,⟨Z2658,Z6182,Z2658,Z2658⟩⟩,⟨⟨(R Z270 u38 38),(R Z4061 u78 78),(R Z7736 u28 28),(R Z270 u38 38)⟩,⟨(R u7 Z1149 7),(R Z4960 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z5515,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z6741,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z519 u15 15),Z4399,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1393,Z5199,Z1393,Z1393⟩,⟨(R Z2237 u108 108),Z5630,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3325,(R Z6867 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z4739 u78 78),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u79 Z1598 79),Z5306,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2433,Z5795,Z2433,Z2433⟩,⟨Z3546,Z7077,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R Z7486 u116 116),(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),Z4870,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1824,Z5434,Z1824,Z1824⟩,⟨(R u117 Z2764 117),(R Z6342 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4195,Z7779,(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),(R Z4982 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 Z2073 120),Z5546,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3058 121),Z6766,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z551,Z4473,Z551,Z551⟩,⟨(R u84 Z1438 84),Z5222,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 Z2254 44),Z5667,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3382,Z6894,Z3382,Z3382⟩⟩,⟨⟨(R Z783 u15 15),Z4776,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1654,Z5331,Z1654,Z1654⟩,⟨Z2495,Z5826,Z2495,Z2495⟩,⟨Z3591,(R Z7143 u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,Z7533,(R u65 Z64 65)⟩,⟨Z1077,Z4897,Z1077,Z1077⟩,⟨Z1848,Z5465,Z1848,Z1848⟩,⟨(R u120 Z2912 120),(R Z6526 u116 116),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4263,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5013 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2125 121),Z5570,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3206 126),Z6800,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z589,Z4583,Z589,Z589⟩,⟨(R Z1495 u125 125),Z5248,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2310,Z5691,Z2310,Z2310⟩,⟨Z3430,(R Z6922 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z849 65),Z4797,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),Z5353,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z5958,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,Z7232,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z163,Z3983,Z7615,Z163⟩,⟨Z1114,(R Z4940 u78 78),Z1114,Z1114⟩,⟨(R u102 Z1952 102),Z5487,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u121 Z2951 121),Z6650,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z476,Z4323,Z476,Z476⟩,⟨Z1358,(R Z5035 u78 78),Z1358,Z1358⟩,⟨(R u44 Z2191 44),Z5608,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3263 u125 125),(R Z6839 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z4655,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1558,Z5279,Z1558,Z1558⟩,⟨(R u126 (R u102 Z2388 102) 126),Z5766,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3491,(R Z6980 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u84 Z894 84),Z4818,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1746,Z5383,Z1746,Z1746⟩,⟨Z2613,(R Z6062 u28 28),Z2613,Z2613⟩,⟨Z3708,(R Z7305 u116 116),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R Z7448 u28 28),(R u1 Z9 1)⟩,⟨(R u84 Z947 84),Z4844,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1805,Z5418,Z1805,Z1805⟩,⟨(R Z2663 u116 116),Z6206,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4073 u78 78),(R (R Z7746 u28 28) u116 116),(R u7 Z303 7)⟩,⟨(R Z1203 u20 20),(R Z4966 u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1996 7),Z5522,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3030 57),Z6748,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u79 Z525 79),Z4423,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u84 Z1425 84),Z5206,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2241,Z5636,Z2241,Z2241⟩,⟨Z3341,(R Z6881 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z754 79),(R Z4744 u78 78),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5315,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u79 Z2440 79),Z5801,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3563,Z7084,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,(R Z7499 u116 116),(R u1 Z36 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4876,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1828,Z5438,Z1828,Z1828⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6370,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4207,(R Z7794 u116 116),(R u7 Z344 7)⟩,⟨(R u121 Z1265 121),(R Z4986 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2091 57),Z5552,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3071,Z6770,Z3071,Z3071⟩⟩,⟨⟨(R u44 Z559 44),Z4485,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1447,Z5228,Z1447,Z1447⟩,⟨(R u44 Z2258 44),Z5673,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3388,(R Z6899 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u79 Z794 79),Z4782,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1658,Z5335,Z1658,Z1658⟩,⟨(R Z2503 u108 108),Z5837,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3612,(R Z7186 u116 116),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R Z7568 u28 28),(R u65 Z68 65)⟩,⟨(R u54 Z1083 54),(R Z4923 u78 78),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z1866 u108 108),Z5471,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z6550 u28 28),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨Z440,Z4279,Z440,Z440⟩,⟨Z1319,(R Z5019 u78 78),Z1319,Z1319⟩,⟨(R u44 Z2140 44),Z5576,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3228,Z6811,Z3228,Z3228⟩⟩,⟨⟨(R Z597 u108 108),Z4599,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1499 u125 125),Z5252,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5697,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3446,(R Z6936 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z856 65),Z4801,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,Z5357,Z1712,Z1712⟩,⟨(R u54 Z2561 54),Z5974,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3647,Z7242,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3995,Z7638,(R u84 Z181 84)⟩,⟨(R Z1126 u118 118),(R Z4945 u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u102 Z1961 102),Z5493,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u121 Z2956 121),(R Z6710 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z486,Z4343,Z486,Z486⟩,⟨(R Z1365 u28 28),(R Z5041 u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2196 44),Z5612,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u126 Z3294 126),(R Z6845 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z663,Z4675,Z663,Z663⟩,⟨Z1566,Z5285,Z1566,Z1566⟩,⟨Z2403,Z5772,Z2403,Z2403⟩,⟨Z3501,(R Z7020 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u84 Z902 84),Z4824,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1752,Z5389,Z1752,Z1752⟩,⟨Z2623,(R Z6094 u116 116),Z2623,Z2623⟩,⟨Z3718,Z7315,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,Z7458,(R u1 Z14 1)⟩,⟨(R u84 Z997 84),Z4860,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5423,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2669,(R Z6254 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z310 7),(R Z4091 u78 78),(R Z7753 u28 28),(R u7 Z310 7)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z4971 u78 78),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R Z2052 u38 38),Z5526,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3034 57),Z6753,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4441,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u84 Z1429 84),Z5210,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 Z2246 44),Z5642,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3355,Z6886,Z3355,Z3355⟩⟩,⟨⟨Z772,(R Z4750 u78 78),Z772,Z772⟩,⟨Z1633,Z5320,Z1633,Z1633⟩,⟨Z2454,Z5809,Z2454,Z2454⟩,⟨Z3569,(R Z7108 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,Z7506,(R u1 Z40 1)⟩,⟨(R Z1046 u53 53),Z4883,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u44 Z1832 44),Z5445,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2843,Z6418,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z396 1),Z4223,(R Z7815 u116 116),(R u1 Z396 1)⟩,⟨(R u121 Z1274 121),(R Z4993 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),Z5558,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3119 u116 116),(R Z6783 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z574,Z4507,Z574,Z574⟩,⟨(R (R Z1470 u30 30) u61 61),Z5237,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 Z2262 44),Z5679,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3415,Z6906,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z814 1),Z4786,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1674 1),Z5342,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,Z5845,Z2507,Z2507⟩,⟨Z3616,(R Z7205 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z87,Z3875,(R Z7590 u28 28),Z87⟩,⟨(R u54 Z1092 54),(R Z4928 u78 78),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5475,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6570,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨Z453,Z4291,Z453,Z453⟩,⟨Z1328,(R Z5023 u78 78),Z1328,Z1328⟩,⟨Z2171,Z5588,Z2171,Z2171⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6819 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z618,Z4621,Z618,Z618⟩,⟨(R u126 Z1539 126),Z5268,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2344 u125 125),Z5753,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3456,(R Z6961 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z873,Z4807,Z873,Z873⟩,⟨(R Z1735 u38 38),Z5373,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2576,Z5994,Z2576,Z2576⟩,⟨Z3663,Z7262,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4019,Z7655,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z4951 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u102 Z1973 102) u118 118),Z5501,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u121 Z2963 121),Z6720,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z490,Z4367,Z490,Z490⟩,⟨Z1374,(R Z5049 u78 78),Z1374,Z1374⟩,⟨Z2207,Z5618,Z2207,Z2207⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6849,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4703,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u79 Z1582 79),Z5292,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2412,Z5778,Z2412,Z2412⟩,⟨Z3517,Z7038,Z3517,Z3517⟩⟩,⟨⟨(R u84 Z906 84),Z4829,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1756 102),Z5395,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2635,Z6122,Z2635,Z2635⟩,⟨Z3729,(R Z7353 u28 28),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,Z7469,(R u1 Z18 1)⟩,⟨(R u84 Z1002 84),Z4866,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u44 Z1820 44),Z5429,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6310 u28 28),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4103 u78 78),Z7769,(R u7 Z336 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z4977 u78 78),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R (R Z2056 u38 38) u56 56),Z5542,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u121 Z3048 121),Z6759,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z546,Z4451,Z546,Z546⟩,⟨(R u84 Z1434 84),Z5215,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 Z2250 44),Z5663,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3373,Z6890,Z3373,Z3373⟩⟩,⟨⟨Z778,Z4771,Z778,Z778⟩,⟨Z1649,Z5326,Z1649,Z1649⟩,⟨(R u44 Z2472 44),Z5818,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3575,(R Z7129 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3837,Z7516,(R u1 Z44 1)⟩,⟨(R u117 Z1058 117),Z4889,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u44 Z1836 44),Z5449,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6446,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4247,Z7831,(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z4997 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),Z5564,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3200 126),(R Z6791 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z580,Z4563,Z580,Z580⟩,⟨Z1478,Z5241,Z1478,Z1478⟩,⟨(R u44 Z2267 44),Z5685,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3424,Z6914,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z840 65),Z4791,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z5346,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z5856,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,Z7220,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R (R Z7595 u28 28) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1104,(R Z4936 u78 78),Z1104,Z1104⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5481,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u57 Z2946 57),Z6602,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z460,Z4311,Z460,Z460⟩,⟨Z1338,(R Z5029 u78 78),Z1338,Z1338⟩,⟨(R Z2186 u108 108),Z5592,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3258 u125 125),Z6826,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u79 Z637 79),Z4643,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1553,Z5275,Z1553,Z1553⟩,⟨(R u126 Z2377 126),Z5759,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3471,Z6970,Z3471,Z3471⟩⟩,⟨⟨(R Z885 u20 20),Z4813,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1740,Z5377,Z1740,Z1740⟩,⟨(R (R Z2607 u116 116) u118 118),Z6018,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3691,(R Z7285 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z247,Z4043,Z7718,Z247⟩,⟨(R u7 Z1143 7),(R Z4956 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),Z5511,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6733,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z503,Z4387,Z503,Z503⟩,⟨Z1389,Z5194,Z1389,Z1389⟩,⟨Z2232,Z5624,Z2232,Z2232⟩,⟨Z3318,Z6856,Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z4735 u78 78),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u79 Z1589 79),Z5298,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R Z2423 u15 15),Z5789,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3524,Z7056,Z3524,Z3524⟩⟩,⟨⟨Z917,Z4833,Z917,Z917⟩,⟨Z1765,Z5401,Z1765,Z1765⟩,⟨Z2652,Z6138,Z2652,Z2652⟩,⟨Z3735,(R Z7368 u116 116),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,Z7438,(R u1 Z5 1)⟩,⟨(R Z942 u20 20),Z4841,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1793,Z5410,Z1793,Z1793⟩,⟨(R Z2660 u116 116),(R Z6194 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4063 u78 78),(R (R Z7739 u28 28) u116 116),(R u102 Z292 102)⟩,⟨Z1182,(R Z4961 u78 78),Z1182,Z1182⟩,⟨(R u7 Z1992 7),Z5516,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),Z6742,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u79 Z520 79),Z4403,(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1421,Z5200,Z1421,Z1421⟩,⟨(R Z2238 u108 108),Z5631,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3326,Z6868,Z3326,Z3326⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z4741 u78 78),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R Z1601 u87 87),Z5312,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u79 Z2434 79),Z5796,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3547,Z7079,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3792,(R Z7488 u116 116),(R u65 Z32 65)⟩,⟨(R u84 Z1013 84),Z4871,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1825,Z5435,Z1825,Z1825⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6350,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4199,(R Z7780 u116 116),(R u7 Z341 7)⟩,⟨(R u57 Z1248 57),(R Z4983 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z5549,Z2083,Z2083⟩,⟨(R u121 Z3059 121),Z6767,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u44 Z553 44),Z4475,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1439,Z5223,Z1439,Z1439⟩,⟨(R u44 Z2255 44),Z5670,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3384,Z6895,Z3384,Z3384⟩⟩,⟨⟨Z784,Z4777,Z784,Z784⟩,⟨Z1655,Z5332,Z1655,Z1655⟩,⟨Z2500,Z5827,Z2500,Z2500⟩,⟨Z3593,(R Z7156 u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,Z7534,(R u65 Z65 65)⟩,⟨Z1079,Z4903,Z1079,Z1079⟩,⟨Z1851,Z5466,Z1851,Z1851⟩,⟨(R u120 Z2913 120),(R Z6534 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4265,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5014 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z5571,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),Z6801,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z594 u108 108),Z4587,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1496 u125 125),Z5249,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5692,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3441,Z6925,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z851 65),Z4798,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),Z5354,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5962,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3642,Z7233,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3985,(R Z7625 u116 116),(R Z164 u20 20)⟩,⟨Z1116,(R Z4942 u78 78),Z1116,Z1116⟩,⟨(R u102 Z1954 102),Z5488,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2952 121),(R Z6666 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z480,Z4329,Z480,Z480⟩,⟨(R Z1362 u28 28),(R Z5036 u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u44 Z2193 44),Z5609,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u126 Z3291 126),(R Z6840 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z653,Z4665,Z653,Z653⟩,⟨Z1560,Z5280,Z1560,Z1560⟩,⟨(R u126 (R u102 Z2391 102) 126),Z5767,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3495,Z6983,Z3495,Z3495⟩⟩,⟨⟨Z895,Z4819,Z895,Z895⟩,⟨(R u102 Z1749 102),Z5384,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2614,Z6070,Z2614,Z2614⟩,⟨Z3710,Z7309,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3757,(R Z7450 u28 28),(R u1 Z10 1)⟩,⟨(R u84 Z952 84),Z4847,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5419,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R Z2664 u116 116),Z6222,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4083 u78 78),(R Z7749 u28 28),(R u7 Z305 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z4967 u78 78),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1997 7),Z5523,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3031 57),Z6749,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4431,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1426,Z5207,Z1426,Z1426⟩,⟨(R u44 Z2243 44),Z5637,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3351,(R Z6883 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z758,(R Z4745 u78 78),Z758,Z758⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5317,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u79 Z2443 79),Z5802,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3564,(R Z7085 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3821,Z7501,(R u1 Z37 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4877,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u44 Z1829 44),Z5441,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6390,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z387,Z4213,Z7798,Z387⟩,⟨(R u121 Z1268 121),(R Z4989 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z5553,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u44 Z3079 44),Z6772,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u44 Z561 44),Z4489,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1461,Z5233,Z1461,Z1461⟩,⟨(R u44 Z2259 44),Z5674,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3390,Z6900,Z3390,Z3390⟩⟩,⟨⟨Z803,Z4783,Z803,Z803⟩,⟨(R u1 Z1663 1),Z5338,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2504,Z5838,Z2504,Z2504⟩,⟨Z3613,(R Z7192 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R Z7578 u28 28),(R u65 Z69 65)⟩,⟨(R u54 Z1086 54),(R Z4924 u78 78),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z1867 u116 116),Z5472,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6558 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z446,Z4283,Z446,Z446⟩,⟨Z1320,(R Z5020 u78 78),Z1320,Z1320⟩,⟨(R u44 Z2151 44),Z5579,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3230,(R Z6816 u116 116),Z3230,Z3230⟩⟩,⟨⟨(R Z598 u108 108),Z4603,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u126 Z1530 126),Z5253,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2321 u61 61),Z5700,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3451,Z6947,Z3451,Z3451⟩⟩,⟨⟨Z859,Z4803,Z859,Z859⟩,⟨Z1726,Z5358,Z1726,Z1726⟩,⟨(R u54 Z2566 54),Z5978,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3649,Z7243,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3999,(R Z7647 u28 28),(R u84 Z183 84)⟩,⟨(R Z1127 u118 118),(R Z4946 u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u102 Z1963 102),Z5494,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2957 121),Z6713,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4347,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1366 u28 28),(R Z5042 u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u44 Z2198 44),Z5615,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z6846 u28 28) u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z673 u30 30),Z4685,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1571,Z5286,Z1571,Z1571⟩,⟨Z2404,Z5773,Z2404,Z2404⟩,⟨Z3503,Z7021,Z3503,Z3503⟩⟩,⟨⟨(R u84 Z903 84),Z4825,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1753,Z5390,Z1753,Z1753⟩,⟨Z2626,Z6110,Z2626,Z2626⟩,⟨Z3725,(R Z7322 u28 28),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3764,(R Z7459 u116 116),(R u1 Z15 1)⟩,⟨(R u84 Z998 84),Z4861,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5424,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2674,Z6258,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z316 7),(R Z4095 u78 78),(R (R Z7761 u28 28) u116 116),(R u7 Z316 7)⟩,⟨(R u84 Z1219 84),(R Z4972 u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2053 u38 38) u56 56),Z5527,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z3045 121),(R Z6754 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z535,Z4443,Z535,Z535⟩,⟨Z1430,Z5212,Z1430,Z1430⟩,⟨(R u44 Z2247 44),Z5645,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3357,Z6887,Z3357,Z3357⟩⟩,⟨⟨Z773,Z4768,Z773,Z773⟩,⟨Z1643,Z5321,Z1643,Z1643⟩,⟨(R u44 Z2459 44),Z5810,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3570,Z7112,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,Z7507,(R u1 Z41 1)⟩,⟨(R Z1049 u53 53),Z4884,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u44 Z1833 44),Z5446,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6422,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4227,(R Z7821 u116 116),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z4994 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2102 57),Z5559,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3120 u108 108),Z6785,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z575,Z4511,Z575,Z575⟩,⟨(R (R Z1471 u30 30) u61 61),Z5238,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u44 Z2264 44),Z5680,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3417,(R Z6907 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z817 1),Z4787,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1678 1),Z5343,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2509 57),Z5846,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3618,Z7209,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3880,(R Z7591 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u54 Z1095 54),(R Z4929 u78 78),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1871,Z5476,Z1871,Z1871⟩,⟨(R u57 Z2939 57),Z6582,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z456,Z4295,Z456,Z456⟩,⟨Z1331,(R Z5024 u78 78),Z1331,Z1331⟩,⟨Z2180,Z5589,Z2180,Z2180⟩,⟨(R (R Z3234 u61 61) u64 64),Z6820,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z620 u15 15),Z4623,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u126 Z1541 126),Z5269,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2345 u125 125),Z5754,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3458,Z6964,Z3458,Z3458⟩⟩,⟨⟨Z881,Z4808,Z881,Z881⟩,⟨Z1736,Z5374,Z1736,Z1736⟩,⟨(R u54 Z2579 54),Z5998,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3665,(R Z7263 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4023,Z7679,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z4952 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u102 Z1974 102) u118 118),Z5502,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6721 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z491 u78 78),Z4371,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1375,(R Z5050 u78 78),Z1375,Z1375⟩,⟨Z2215,Z5619,Z2215,Z2215⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6851,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4707,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1583,Z5293,Z1583,Z1583⟩,⟨Z2413,Z5781,Z2413,Z2413⟩,⟨Z3519,(R Z7043 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z907,Z4830,Z907,Z907⟩,⟨(R u102 Z1757 102),Z5396,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2637,Z6126,Z2637,Z2637⟩,⟨Z3730,(R Z7355 u28 28),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R Z7472 u116 116),(R u65 Z21 65)⟩,⟨(R u84 Z1004 84),Z4867,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1821,Z5430,Z1821,Z1821⟩,⟨(R u117 Z2757 117),Z6314,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4115 u78 78),Z7771,(R u7 Z337 7)⟩,⟨Z1235,(R Z4978 u78 78),Z1235,Z1235⟩,⟨(R u102 Z2067 102),Z5543,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z3055 121),(R Z6762 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z547,Z4461,Z547,Z547⟩,⟨(R u84 Z1435 84),Z5217,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 Z2251 44),Z5664,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3375,(R Z6891 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z779 u15 15),Z4772,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1650,Z5327,Z1650,Z1650⟩,⟨(R (R Z2478 u46 46) u64 64),Z5821,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3577,(R Z7132 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3840,Z7517,(R u1 Z45 1)⟩,⟨(R u117 Z1067 117),Z4892,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1837,Z5452,Z1837,Z1837⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6462,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4251,(R Z7852 u116 116),(R u65 Z421 65)⟩,⟨Z1282,(R Z5000 u78 78),Z1282,Z1282⟩,⟨(R u121 Z2119 121),Z5565,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3202 126),Z6794,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z583,Z4565,Z583,Z583⟩,⟨Z1479,Z5242,Z1479,Z1479⟩,⟨(R u44 Z2268 44),Z5686,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3425,Z6918,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z843 65),Z4792,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),Z5347,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z5862,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R Z7225 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3885,(R Z7596 u28 28),Z141⟩,⟨Z1105,(R Z4937 u78 78),Z1105,Z1105⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5482,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u57 Z2947 57),(R Z6622 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z462,Z4313,Z462,Z462⟩,⟨Z1339,(R Z5030 u78 78),Z1339,Z1339⟩,⟨Z2187,Z5593,Z2187,Z2187⟩,⟨(R Z3259 u125 125),Z6830,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u79 Z638 79),Z4647,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1554,Z5276,Z1554,Z1554⟩,⟨(R u126 Z2380 126),Z5760,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3472,(R Z6972 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z887 u20 20),Z4814,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1741,Z5380,Z1741,Z1741⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6022 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3692,Z7295,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z261,Z4047,Z7724,Z261⟩,⟨(R u7 Z1145 7),(R Z4957 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),Z5512,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6736,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z514 u15 15),Z4391,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1390,Z5195,Z1390,Z1390⟩,⟨Z2233,Z5625,Z2233,Z2233⟩,⟨Z3319,Z6858,Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z4736 u78 78),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u79 Z1591 79),Z5301,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2426 u15 15),Z5790,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3525,(R Z7058 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z932,Z4836,Z932,Z932⟩,⟨Z1773,Z5402,Z1773,Z1773⟩,⟨Z2655,Z6142,Z2655,Z2655⟩,⟨Z3737,(R Z7381 u116 116),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3753,Z7439,(R u1 Z6 1)⟩,⟨Z943,Z4842,Z943,Z943⟩,⟨Z1794,Z5411,Z1794,Z1794⟩,⟨(R Z2661 u116 116),Z6198,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R Z4067 u78 78),(R Z7741 u28 28),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨Z1184,(R Z4964 u78 78),Z1184,Z1184⟩,⟨(R u7 Z1993 7),Z5519,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z6745,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z522,Z4415,Z522,Z522⟩,⟨(R u84 Z1422 84),Z5201,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2239 u108 108),Z5632,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3333,(R Z6872 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z4742 u78 78),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1606,Z5313,Z1606,Z1606⟩,⟨(R u79 Z2437 79),Z5797,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3548,(R Z7080 u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3795,Z7490,(R u65 Z33 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4874,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u44 Z1826 44),Z5436,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6362 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4203,Z7788,(R u7 Z342 7)⟩,⟨(R u57 Z1250 57),(R Z4984 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2086 57),Z5550,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3060 121),Z6768,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u44 Z555 44),Z4477,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u84 Z1440 84),Z5225,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u44 Z2256 44),Z5671,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3385,Z6896,Z3385,Z3385⟩⟩,⟨⟨(R u79 Z790 79),Z4778,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1656,Z5333,Z1656,Z1656⟩,⟨(R Z2501 u108 108),Z5830,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3595,Z7176,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R Z7550 u116 116),(R u65 Z66 65)⟩,⟨(R u54 Z1080 54),(R Z4921 u78 78),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1857,Z5467,Z1857,Z1857⟩,⟨(R u120 Z2914 120),(R Z6538 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4267,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5015 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2128 121),Z5572,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z6807,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z595 u108 108),Z4591,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1497 u125 125),Z5250,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5693,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3443,Z6926,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z853 65),Z4799,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),Z5355,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5966,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3644,Z7235,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3987,(R Z7630 u116 116),(R Z165 u20 20)⟩,⟨(R Z1124 u118 118),(R Z4943 u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u102 Z1955 102),Z5489,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2953 121),(R Z6682 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z481,Z4331,Z481,Z481⟩,⟨(R Z1363 u28 28),(R Z5037 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2194 44),Z5610,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6841 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z654,Z4667,Z654,Z654⟩,⟨Z1562,Z5283,Z1562,Z1562⟩,⟨Z2401,Z5768,Z2401,Z2401⟩,⟨Z3498,Z6987,Z3498,Z3498⟩⟩,⟨⟨Z897,Z4820,Z897,Z897⟩,⟨(R u102 Z1750 102),Z5385,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2619,Z6074,Z2619,Z2619⟩,⟨Z3713,(R Z7310 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R (R Z7451 u28 28) u116 116),(R u1 Z12 1)⟩,⟨Z958,Z4848,Z958,Z958⟩,⟨(R (R Z1814 u67 67) u103 103),Z5421,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2665,(R Z6226 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z306 7),(R Z4087 u78 78),(R Z7751 u28 28),(R u7 Z306 7)⟩,⟨(R Z1206 u56 56),(R Z4969 u78 78),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2030,Z5524,Z2030,Z2030⟩,⟨(R u57 Z3032 57),Z6750,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z529,Z4435,Z529,Z529⟩,⟨Z1427,Z5208,Z1427,Z1427⟩,⟨(R u44 Z2244 44),Z5638,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3352,Z6884,Z3352,Z3352⟩⟩,⟨⟨Z770,(R Z4746 u78 78),Z770,Z770⟩,⟨(R (R Z1630 u30 30) u64 64),Z5318,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u79 Z2446 79),Z5805,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3566,(R Z7097 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,Z7503,(R u1 Z38 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4881,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1830,Z5442,Z1830,Z1830⟩,⟨Z2825,(R Z6394 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),Z4215,(R Z7801 u116 116),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R Z4990 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2097 57),Z5554,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6774,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u44 Z564 44),Z4491,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1464,Z5234,Z1464,Z1464⟩,⟨(R u44 Z2260 44),Z5675,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3412,Z6901,Z3412,Z3412⟩⟩,⟨⟨(R (R Z810 u72 72) u78 78),Z4784,(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨(R u1 Z1666 1),Z5339,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2505 u108 108),Z5841,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3614,(R Z7200 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R Z7588 u28 28),(R u65 Z70 65)⟩,⟨Z1088,(R Z4925 u78 78),Z1088,Z1088⟩,⟨(R (R Z1868 u108 108) u116 116),Z5473,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z6562 u28 28) u116 116),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨Z450,Z4285,Z450,Z450⟩,⟨Z1322,(R Z5021 u78 78),Z1322,Z1322⟩,⟨(R (R Z2161 u46 46) u58 58),Z5580,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3231,Z6817,Z3231,Z3231⟩⟩,⟨⟨Z599,Z4615,Z599,Z599⟩,⟨(R u126 Z1533 126),Z5256,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2336,Z5701,Z2336,Z2336⟩,⟨Z3452,Z6950,Z3452,Z3452⟩⟩,⟨⟨Z864,Z4805,Z864,Z864⟩,⟨(R Z1733 u38 38),Z5361,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u54 Z2567 54),Z5986,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3651,(R Z7252 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4001,(R Z7649 u28 28),(R u84 Z187 84)⟩,⟨(R Z1128 u118 118),(R Z4947 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u102 Z1965 102),Z5497,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u121 Z2961 121),Z6717,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z488 u78 78),Z4351,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1368,(R Z5045 u78 78),Z1368,Z1368⟩,⟨Z2202,Z5616,Z2202,Z2202⟩,⟨(R u126 Z3302 126),(R Z6847 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4687,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1579 u15 15),Z5290,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2407,Z5774,Z2407,Z2407⟩,⟨Z3505,(R Z7025 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u84 Z904 84),Z4826,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1754,Z5391,Z1754,Z1754⟩,⟨Z2632,Z6114,Z2632,Z2632⟩,⟨Z3726,Z7323,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3775,Z7461,(R u1 Z16 1)⟩,⟨(R u84 Z999 84),Z4862,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1818,Z5425,Z1818,Z1818⟩,⟨Z2680,Z6294,Z2680,Z2680⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4097 u78 78),(R (R Z7766 u28 28) u116 116),(R (R u7 Z317 7) u15 15)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z4973 u78 78),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R Z2054 u38 38) u56 56),Z5530,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u121 Z3046 121),Z6755,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u79 Z538 79),Z4445,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u84 Z1431 84),Z5213,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u44 Z2248 44),Z5646,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3359,Z6888,Z3359,Z3359⟩⟩,⟨⟨Z774,Z4769,Z774,Z774⟩,⟨Z1644,Z5322,Z1644,Z1644⟩,⟨(R u44 Z2461 44),Z5816,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3572,(R Z7118 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,Z7513,(R u1 Z42 1)⟩,⟨Z1054,Z4887,Z1054,Z1054⟩,⟨Z1834,Z5447,Z1834,Z1834⟩,⟨(R (R Z2849 u53 53) u56 56),Z6438,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u1 Z402 1),Z4229,(R Z7825 u116 116),(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),(R Z4995 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2112 121),Z5560,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6786,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z577,Z4559,Z577,Z577⟩,⟨(R (R Z1472 u30 30) u61 61),Z5239,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u44 Z2265 44),Z5681,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3420,Z6908,Z3420,Z3420⟩⟩,⟨⟨(R u1 Z823 1),Z4789,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),Z5344,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z5852,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,Z7210,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3881,(R Z7592 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1097 u30 30),(R Z4930 u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1894 u38 38) u53 53),Z5479,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u57 Z2940 57),Z6590,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z457,Z4305,Z457,Z457⟩,⟨Z1336,(R Z5027 u78 78),Z1336,Z1336⟩,⟨(R Z2183 u108 108),Z5590,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6823,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z621 u15 15),Z4627,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u126 Z1544 126),Z5270,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2346 u125 125),Z5755,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3469,Z6965,Z3469,Z3469⟩⟩,⟨⟨Z882,Z4811,Z882,Z882⟩,⟨(R Z1738 u38 38),Z5375,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2584 u58 58),Z6002,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3689,(R Z7276 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4027,Z7700,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z4953 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5508,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6731,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z492 u78 78),Z4375,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1376,(R Z5056 u78 78),Z1376,Z1376⟩,⟨Z2226,Z5620,Z2226,Z2226⟩,⟨(R u126 Z3306 126),Z6853,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4731,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u79 Z1585 79),Z5296,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2415,Z5782,Z2415,Z2415⟩,⟨Z3521,Z7044,Z3521,Z3521⟩⟩,⟨⟨Z909,Z4831,Z909,Z909⟩,⟨Z1758,Z5397,Z1758,Z1758⟩,⟨Z2639,(R Z6130 u28 28),Z2639,Z2639⟩,⟨Z3732,Z7363,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3786,(R Z7477 u116 116),(R u65 Z22 65)⟩,⟨(R u84 Z1007 84),Z4868,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1822,Z5431,Z1822,Z1822⟩,⟨(R u117 Z2758 117),Z6318,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4119 u78 78),(R Z7774 u116 116),(R u7 Z338 7)⟩,⟨(R u57 Z1239 57),(R Z4979 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 (R u102 Z2068 102) 120),Z5544,(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨(R u121 Z3056 121),Z6764,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z548,Z4463,Z548,Z548⟩,⟨Z1436,Z5220,Z1436,Z1436⟩,⟨(R u44 Z2252 44),Z5665,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3376,Z6892,Z3376,Z3376⟩⟩,⟨⟨(R Z780 u15 15),Z4774,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1652,Z5328,Z1652,Z1652⟩,⟨Z2482,Z5822,Z2482,Z2482⟩,⟨Z3579,(R (R Z7135 u28 28) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3841,(R Z7522 u28 28),(R u65 Z62 65)⟩,⟨(R (R Z1070 u69 69) u87 87),Z4893,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u44 Z1838 44),Z5453,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 Z2856 120),Z6498,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4255,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R Z5001 u78 78),Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z5566,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3203 126),Z6795,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z584,Z4567,Z584,Z584⟩,⟨Z1481,Z5245,Z1481,Z1481⟩,⟨Z2295,Z5687,Z2295,Z2295⟩,⟨Z3427,Z6919,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z845 65),Z4793,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z5350,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5868,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3635,Z7227,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z159,Z3886,Z7598,Z159⟩,⟨Z1107,(R Z4938 u78 78),Z1107,Z1107⟩,⟨(R u117 Z1914 117),Z5483,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6634,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z469,Z4315,Z469,Z469⟩,⟨Z1340,(R Z5031 u78 78),Z1340,Z1340⟩,⟨(R Z2188 u108 108),Z5596,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3260 u125 125),Z6832,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u79 Z641 79),Z4649,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1555,Z5277,Z1555,Z1555⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5761,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3473,Z6973,Z3473,Z3473⟩⟩,⟨⟨(R u84 Z891 84),Z4816,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1743 102),Z5381,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2611 u118 118),Z6046,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3696,(R Z7297 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z268,(R Z4055 u78 78),(R Z7730 u116 116),Z268⟩,⟨(R u7 Z1146 7),(R Z4958 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),Z5513,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,(R Z6738 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z515 u15 15),Z4393,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1391,Z5196,Z1391,Z1391⟩,⟨Z2235,Z5626,Z2235,Z2235⟩,⟨Z3321,(R Z6861 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z4737 u78 78),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1592,Z5302,Z1592,Z1592⟩,⟨Z2428,Z5791,Z2428,Z2428⟩,⟨Z3531,Z7061,Z3531,Z3531⟩⟩,⟨⟨Z935,Z4837,Z935,Z935⟩,⟨Z1787,Z5403,Z1787,Z1787⟩,⟨Z2656,(R Z6162 u116 116),Z2656,Z2656⟩,⟨Z3739,(R Z7413 u28 28),Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42754 ok42754)
