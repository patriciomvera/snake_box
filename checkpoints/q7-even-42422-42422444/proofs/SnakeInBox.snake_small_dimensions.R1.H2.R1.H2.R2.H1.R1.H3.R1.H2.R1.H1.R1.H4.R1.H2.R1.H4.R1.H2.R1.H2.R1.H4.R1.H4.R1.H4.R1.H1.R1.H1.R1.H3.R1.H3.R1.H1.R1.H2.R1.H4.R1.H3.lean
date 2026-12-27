import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s29201 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144013269854748683) (lf 57349) (lf 57349)) (node (lf 12416508069) (lf 8855473082258443518004) (lf 12416508069) (lf 12416508069)) (node (lf 57730333810761) (lf 1103512759717183496) (lf 57730333810761) (lf 57730333810761)) (node (lf 8523800663) (lf 93465468403754) (lf 8523800663) (lf 8523800663))) (node (node (lf 11543879812) (lf 8412490000317058220056) (lf 11543879812) (lf 11543879812)) (node (lf 11216124826914795126800) (lf 9371810782835944980538) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215151126) (lf 1103489672254357546) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293443)) (node (node (lf 1253401) (lf 1144037460855996440) (lf 1253401) (lf 1253401)) (node (lf 136902151184567) (lf 9371972915721065496640) (lf 136902151184567) (lf 136902151184567)) (node (lf 57731139264581) (lf 8781397851398063046664) (lf 57731139264581) (lf 57731139264581)) (lf 3260721)) (node (node (lf 158333969637392) (lf 1080983768879988780) (lf 158333969637392) (lf 158333969637392)) (node (lf 9445602264933595545760) (lf 139653412798566) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1941733) (lf 101165002588180) (lf 1941733) (lf 1941733)) (lf 3285391))) (node (node (node (lf 1335443) (lf 1026922976333217803) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 105565330604086) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 134702523645972) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 1071971072872398928) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 8412535036313332006936) (lf 3288604689) (lf 3288604689)) (node (lf 12282405043) (lf 8855401027962940342330) (lf 12282405043) (lf 12282405043)) (node (lf 5973286937) (lf 134703463465030) (lf 5973286937) (lf 5973286937)) (lf 3293453)) (node (node (lf 101715094462601) (lf 9371756731943835041836) (lf 101715094462601) (lf 101715094462601)) (node (lf 1414164371814563866) (lf 8855401035659521736776) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 61029942616163) (lf 74773770731528) (lf 61029942616163) (lf 61029942616163)) (lf 3473723)) (node (node (lf 3422871587) (lf 8412535051706494795828) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 9150621006130030886998) (lf 14161633475) (lf 14161633475)) (node (lf 17114734831) (lf 891795195497594902) (lf 17114734831) (lf 17114734831)) (lf 3424633))) (node (node (node (lf 13221568645) (lf 1785863) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 15033876534) (lf 97318390292645) (lf 97318390292645)) (node (lf 15034097864) (lf 134700510019610) (lf 15034097864) (lf 15034097864)) (node (lf 140753864851644) (lf 936856480538820676) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 12013723795) (lf 8855301930079440338968) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 981894682815037504) (lf 101716973740197) (lf 101716973740197)) (node (lf 140202833862875) (lf 134703462809670) (lf 140202833862875) (lf 140202833862875)) (lf 3162395)) (node (node (lf 1794203) (lf 9150422824656682041388) (lf 1794203) (lf 1794203)) (node (lf 1548469) (lf 9150611991234194735176) (lf 1548469) (lf 1548469)) (node (lf 131407143297191) (lf 8191020978444014092300) (lf 131407143297191) (lf 131407143297191)) (lf 3293511)) (node (node (lf 55528357404677) (lf 8486367063997741006900) (lf 55528357404677) (lf 55528357404677)) (node (lf 1630279) (lf 1117018066946818148) (lf 1630279) (lf 1630279)) (node (lf 141303419363505) (lf 747687705076613156) (lf 141303419363505) (lf 141303419363505)) (lf 837753097467133963))) (node (node (node (lf 9740205138888510980100) (lf 125359358771211) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 8486529194683838267446) (lf 7449485359) (lf 7449485359)) (node (lf 679957) (lf 1103490771363348516) (lf 679957) (lf 679957)) (lf 17249067257)) (node (node (lf 1237015) (lf 136349643374616) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503480342) (lf 1008923977160769600) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1153045214564843680) (lf 6493920521460625080328) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3260711)) (node (node (lf 103364831641740) (lf 9371846803936382615596) (lf 103364831641740) (lf 103364831641740)) (node (lf 140200686117051) (lf 15302606948) (lf 140200686117051) (lf 140200686117051)) (node (lf 66527500738633) (lf 7453376395475658784780) (lf 66527500738633) (lf 66527500738633)) (lf 3318163)) (node (node (lf 15369281669) (lf 136351522422836) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453701) (lf 1103458883646619656) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023651) (lf 909828290939273254) (lf 2023651) (lf 2023651)) (lf 123156845395975)))) (node (node (node (node (lf 548869) (lf 123157516566535) (lf 548869) (lf 548869)) (node (lf 12416508041) (lf 9372026952319524274228) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614661) (lf 134702523580428) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986667575) (lf 1071957878195994672) (lf 7986667575) (lf 7986667575))) (node (node (lf 647185) (lf 9371720692151699734552) (lf 647185) (lf 647185)) (node (lf 132504104607917) (lf 8486403096093294919738) (lf 132504104607917) (lf 132504104607917)) (node (lf 999917328870719638) (lf 134701583761450) (lf 999917328870719638) (lf 999917328870719638)) (lf 3514795)) (node (node (lf 18143619768329) (lf 9371972893730832941080) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288703129) (lf 9372026958916594040896) (lf 106115288703129) (lf 106115288703129)) (node (lf 1603338648727339076) (lf 855758701897170952) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3424565)) (node (node (lf 1843361) (lf 9150611975841031946284) (lf 1843361) (lf 1843361)) (node (lf 4765294659) (lf 123159933796438) (lf 4765294659) (lf 4765294659)) (node (lf 15906676909) (lf 936830092259754004) (lf 15906676909) (lf 15906676909)) (lf 3408241))) (node (node (node (lf 872488965) (lf 900825483422728199) (lf 872488965) (lf 872488965)) (node (lf 12550774955) (lf 8412580088802280210486) (lf 12550774955) (lf 12550774955)) (node (lf 5302214727) (lf 134700107235348) (lf 5302214727) (lf 5302214727)) (node (lf 206716307046488) (lf 882809987549134910) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1543675923) (lf 7084387477402337886232) (lf 1543675923) (lf 1543675923)) (node (lf 12550856883) (lf 1080987068354396218) (lf 12550856883) (lf 12550856883)) (node (lf 122610245001371) (lf 16443179112) (lf 122610245001371) (lf 122610245001371)) (lf 3260687)) (node (node (lf 101715631349897) (lf 100067101294636) (lf 101715631349897) (lf 101715631349897)) (node (lf 855787295844221082) (lf 1026940575230492744) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 57731273252903) (lf 5903624713299868942348) (lf 57731273252903) (lf 57731273252903)) (lf 3350935)) (node (node (lf 11476967587) (lf 7379535397975390371892) (lf 11476967587) (lf 11476967587)) (node (lf 55530236715075) (lf 9372062999808240975958) (lf 55530236715075) (lf 55530236715075)) (node (lf 1974385) (lf 828752501724708890) (lf 1974385) (lf 1974385)) (lf 3539321))) (node (node (node (lf 11074183301) (lf 16107044871) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 136351656640566) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 134702523744288) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640382) (lf 1071964470836527172) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1220629) (lf 7896107267041817853976) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 8855337980866691924032) (lf 101716973625493) (lf 101716973625493)) (node (lf 17114603743) (lf 134703731245130) (lf 17114603743) (lf 17114603743)) (lf 3293467)) (node (node (lf 14698111123) (lf 981890283426283564) (lf 14698111123) (lf 14698111123)) (node (lf 35738356244527) (lf 9371981927318366765128) (lf 35738356244527) (lf 35738356244527)) (node (lf 1071983720075411622) (lf 6272586616372495335436) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3211601)) (node (node (lf 88255274414894044026257412) (lf 981894682009731124) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217785703672605851654) (lf 1144046261780856944) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9445818464107209818288) (lf 855774096133701668) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 1080947480969019403))) (node (node (node (lf 110511187370117) (lf 139653010145291) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228243495) (lf 9371981917422762115126) (lf 4228243495) (lf 4228243495)) (node (lf 5973254165) (lf 134701181108260) (lf 5973254165) (lf 5973254165)) (lf 17249018097)) (node (node (lf 10256777027746147745798) (lf 8412679151501408124952) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 7010591510958326464662) (lf 9371909865326282195008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6778806339) (lf 5903633718300100444168) (lf 6778806339) (lf 6778806339)) (lf 3195179)) (node (node (lf 1826977) (lf 125355869110316) (lf 1826977) (lf 1826977)) (node (lf 12819325111) (lf 17047437438) (lf 12819325111) (lf 12819325111)) (node (lf 13282196226605860044872) (lf 6493929535256949604372) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3391845)) (node (node (lf 1368103) (lf 8486466143189543338036) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 1103472077786349576) (lf 48933703852103) (lf 48933703852103)) (node (lf 1859763) (lf 101166210678822) (lf 1859763) (lf 1859763)) (lf 1080958476085460999)))) (node (node (node (node (lf 548875) (lf 1080963973643681799) (lf 548875) (lf 548875)) (node (lf 12416589961) (lf 981886985562439734) (lf 12416589961) (lf 12416589961)) (node (lf 114362699792580) (lf 134699570364428) (lf 114362699792580) (lf 114362699792580)) (node (lf 16712130743) (lf 96764003287088) (lf 16712130743) (lf 16712130743))) (node (node (lf 9961593105863934033926) (lf 9371756720948718764056) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 3691421747) (lf 14631256122) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 1103490772168654896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211529)) (node (node (lf 48930482233365) (lf 9150666008041444212760) (lf 48930482233365) (lf 48930482233365)) (node (lf 12953526425) (lf 15034024008) (lf 12953526425) (lf 12953526425)) (node (lf 125909316706469) (lf 882780299661443080) (lf 125909316706469) (lf 125909316706469)) (lf 3359031)) (node (node (lf 15100813465) (lf 9150666019036560490540) (lf 15100813465) (lf 15100813465)) (node (lf 5033746499) (lf 1035951073959657558) (lf 5033746499) (lf 5033746499)) (node (lf 62129856897071) (lf 720658410730946582) (lf 62129856897071) (lf 62129856897071)) (lf 3539313))) (node (node (node (lf 1409392645) (lf 1080969471201902599) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 9371810780636921724982) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 1103472078725873686) (lf 7449862223) (lf 7449862223)) (node (lf 136905708437688) (lf 936853182003937342) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5570224147) (lf 1008908581313396760) (lf 5570224147) (lf 5570224147)) (node (lf 12550824083) (lf 8855464078357723643962) (lf 12550824083) (lf 12550824083)) (node (lf 120410617757850) (lf 134702925938750) (lf 120410617757850) (lf 120410617757850)) (lf 3211543)) (node (node (lf 828746454143238280) (lf 9150404810258172526636) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559227) (lf 1144034165542338632) (lf 12953559227) (lf 12953559227)) (node (lf 108203214782563847118798918) (lf 6493920523659648335884) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473729)) (node (node (lf 15235113123) (lf 8412553066105004310580) (lf 15235113123) (lf 15235113123)) (node (lf 125907571876035) (lf 136354476015736) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454063665) (lf 855785095008075808) (lf 62129454063665) (lf 62129454063665)) (lf 3359103))) (node (node (node (lf 73735) (lf 17046683659) (lf 73735) (lf 73735)) (node (lf 130303739076749) (lf 9150548930943806783542) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151123) (lf 1103496268653133856) (lf 5839151123) (lf 5839151123)) (node (lf 141304358887647) (lf 999907975907491910) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10268876947) (lf 9150485864056349065240) (lf 10268876947) (lf 10268876947)) (node (lf 9002857884217955877012) (lf 14631305280) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 17114587351) (lf 134705073340504) (lf 17114587351) (lf 17114587351)) (lf 3277089)) (node (node (lf 12684845205) (lf 9371810775139363586092) (lf 12684845205) (lf 12684845205)) (node (lf 69823350956079) (lf 14631485526) (lf 69823350956079) (lf 69823350956079)) (node (lf 62129454243941) (lf 738667310608580620) (lf 62129454243941) (lf 62129454243941)) (lf 3490133)) (node (node (lf 99517413499043) (lf 8855337974269622157364) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007083520195) (lf 9371981942711529554020) (lf 127007083520195) (lf 127007083520195)) (node (lf 974899) (lf 999889284209819684) (lf 974899) (lf 974899)) (lf 837764092583575559))) (node (node (node (lf 106507) (lf 1144039658134208523) (lf 106507) (lf 106507)) (node (lf 35737416622125) (lf 105565599039546) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106587159) (lf 134702523793446) (lf 48934106587159) (lf 48934106587159)) (lf 17248952513)) (node (node (lf 118207768879251) (lf 9371909843336049639448) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 1026943873228505152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789635) (lf 675614717875765256) (lf 15369789635) (lf 15369789635)) (lf 3326251)) (node (node (lf 1564823) (lf 139649520484396) (lf 1564823) (lf 1564823)) (node (lf 1144019871287689398) (lf 16644833400) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 16040878251) (lf 6493974571253223391252) (lf 16040878251) (lf 16040878251)) (lf 3359079)) (node (node (lf 10847144907794593103878) (lf 1035947773143072820) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964745) (lf 1103486371437723656) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007269) (lf 855775195645329446) (lf 2007269) (lf 2007269)) (lf 837768490630152203)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12482723851) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166211170440) (lf 8855274924974350483510) (lf 101166211170440) (lf 101166211170440)) (node (lf 114362699776136) (lf 1103472078591655956) (lf 114362699776136) (lf 114362699776136)) (node (lf 16577781975) (lf 107764488273988) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957261) (lf 100065759117336) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 131953878499386) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 1103503966308384816) (lf 66526426882121) (lf 66526426882121)) (lf 3326217)) (node (node (lf 10330573011789929414664) (lf 7379508371979579588652) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1531963) (lf 136352864600136) (lf 1531963) (lf 1531963)) (node (lf 1099004218327990436) (lf 891787499989942280) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3522871)) (node (node (lf 2617548835) (lf 7379517383576880857140) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 8855464093750886432854) (lf 15235326147) (lf 15235326147)) (node (lf 69826438291503) (lf 855785094336987158) (lf 69826438291503) (lf 69826438291503)) (lf 3473779))) (node (node (node (lf 4630814725) (lf 123158724673543) (lf 4630814725) (lf 4630814725)) (node (lf 1351106279510458404) (lf 8855337975369133785142) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396716465226540187664) (lf 134702523662358) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2105533) (lf 1071961172301512766) (lf 2105533) (lf 2105533))) (node (node (lf 10403094675) (lf 105563317338136) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856932) (lf 9371981919621785370682) (lf 169328347856932) (lf 169328347856932)) (node (lf 192420910907470) (lf 134703328591940) (lf 192420910907470) (lf 192420910907470)) (lf 3326231)) (node (node (lf 155032951603210) (lf 102266124582956) (lf 155032951603210) (lf 155032951603210)) (node (lf 12953559221) (lf 1117015866312949832) (lf 12953559221) (lf 12953559221)) (node (lf 131407143526567) (lf 7305577262904345001996) (lf 131407143526567) (lf 131407143526567)) (lf 3227973)) (node (node (lf 55528357404707) (lf 105565196386356) (lf 55528357404707) (lf 55528357404707)) (node (lf 1026930679425286276) (lf 1080990369036763238) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1657386792259289136) (lf 891800694129475616) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 3473791))) (node (node (node (lf 1122313) (lf 15034171399) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 1035947773277290550) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569923) (lf 1103478676735262756) (lf 14698569923) (lf 14698569923)) (node (lf 1153061708850118846) (lf 1071971067906162768) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12147957909) (lf 15033630744) (lf 12147957909) (lf 12147957909)) (node (lf 11437260579116744491030) (lf 131954281152576) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 141302345490593) (lf 134706147213416) (lf 141302345490593) (lf 141302345490593)) (lf 3309861)) (node (node (lf 87971266199692) (lf 8412616112101741101100) (lf 87971266199692) (lf 87971266199692)) (node (lf 11732696719620923899950) (lf 131955757547606) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 62129454243913) (lf 765688909446594572) (lf 62129454243913) (lf 62129454243913)) (lf 3424599)) (node (node (lf 11611185285) (lf 15033860148) (lf 11611185285) (lf 11611185285)) (node (lf 126457260597442) (lf 9150666050922397696102) (lf 126457260597442) (lf 126457260597442)) (node (lf 2023669) (lf 828759099599880230) (lf 2023669) (lf 2023669)) (lf 11543085063))) (node (node (node (lf 1155085) (lf 7084324427007554584600) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 8412580091001303466042) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641470535) (lf 134701315325990) (lf 52232641470535) (lf 52232641470535)) (lf 3187075)) (node (node (lf 12282159251) (lf 1026943870544150552) (lf 12282159251) (lf 12282159251)) (node (lf 101717107974297) (lf 1144037463540351040) (lf 101717107974297) (lf 101717107974297)) (node (lf 15504007331) (lf 720650714149552136) (lf 15504007331) (lf 15504007331)) (lf 3522861)) (node (node (lf 1318945) (lf 8855401020266358947884) (lf 1318945) (lf 1318945)) (node (lf 175926223028256) (lf 136354743648356) (lf 175926223028256) (lf 175926223028256)) (node (lf 130857723052202) (lf 738671708655091732) (lf 130857723052202) (lf 130857723052202)) (lf 3228009)) (node (node (lf 15503515811) (lf 8486529193584326639668) (lf 15503515811) (lf 15503515811)) (node (lf 44535120437257) (lf 1103496267042521096) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147495) (lf 8781650069469870669862) (lf 8121147495) (lf 8121147495)) (lf 119858847449099))))) (node (node (node (node (node (lf 90117) (lf 837769590141796363) (lf 90117) (lf 90117)) (node (lf 11208532105) (lf 9150620987438333214772) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852041) (lf 1103472078054785036) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523800631) (lf 936849889374634032) (lf 8523800631) (lf 8523800631))) (node (node (lf 139275) (lf 8486276976612030644248) (lf 139275) (lf 139275)) (node (lf 11216124835161333678096) (lf 109963645616186) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 103367511405016791359471638) (lf 1103496269324222506) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3318163)) (node (node (lf 18143619768341) (lf 8486529178191163850776) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416639129) (lf 8855473088855513284672) (lf 12416639129) (lf 12416639129)) (node (lf 57731139264549) (lf 101164197281800) (lf 57731139264549) (lf 57731139264549)) (lf 3309873)) (node (node (lf 1297071879269580816) (lf 1117012565899018284) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 9445602264933595480224) (lf 136355548954736) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1941677) (lf 7231979442191768993812) (lf 1941677) (lf 1941677)) (lf 3309935))) (node (node (node (lf 1597587) (lf 1080966172666970119) (lf 1597587) (lf 1597587)) (node (lf 10994466657705893576714) (lf 7896071254737473241142) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465223) (lf 1103489670777962516) (lf 5436465223) (lf 5436465223)) (node (lf 1693419988264484952) (lf 12348883032) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5436088337) (lf 8855256894083166552088) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 9371909862027747311674) (lf 12550840499) (lf 12550840499)) (node (lf 8120901657) (lf 134703731900490) (lf 8120901657) (lf 8120901657)) (lf 3162383)) (node (node (lf 88520954912905) (lf 6863008545114027376684) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414162721943142426) (lf 9150548940839411433544) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731273482279) (lf 1071931485487693832) (lf 57731273482279) (lf 57731273482279)) (lf 3522875)) (node (node (lf 6644097059) (lf 8855256909476329340980) (lf 6644097059) (lf 6644097059)) (node (lf 15235375299) (lf 9371981935014948159574) (lf 15235375299) (lf 15235375299)) (node (lf 140203907735783) (lf 891795196571336726) (lf 140203907735783) (lf 140203907735783)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 1785867) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511147) (lf 125356540198966) (lf 103915728511147) (lf 103915728511147)) (node (lf 16107839688) (lf 1103472079396962336) (lf 16107839688) (lf 16107839688)) (node (lf 2089087) (lf 936856481612562500) (lf 2089087) (lf 2089087))) (node (node (lf 14161207443) (lf 9150449835259330035736) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 1008916280579260480) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101321435) (lf 1103512763877933126) (lf 15101321435) (lf 15101321435)) (lf 3195163)) (node (node (lf 12550627475) (lf 9371783753541599313964) (lf 12550627475) (lf 12550627475)) (node (lf 1548461) (lf 9371972920119112007752) (lf 1548461) (lf 1548461)) (node (lf 135805189808295) (lf 666609717644263436) (lf 135805189808295) (lf 135805189808295)) (lf 3342663)) (node (node (lf 55528894275589) (lf 8855301945472603127860) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687899719) (lf 1080990369439416422) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507191877809) (lf 765702102512386084) (lf 132507191877809) (lf 132507191877809)) (lf 864774695634010123))) (node (node (node (lf 9740205143286557491204) (lf 131956428636171) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3154468903) (lf 8855464076158700388406) (lf 3154468903) (lf 3154468903)) (node (lf 5570600981) (lf 1103492970386636836) (lf 5570600981) (lf 5570600981)) (lf 17249067249)) (node (node (lf 30238247673875) (lf 139648178307096) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015777091751) (lf 8412679173491640680512) (lf 105015777091751) (lf 105015777091751)) (node (lf 140752589553824) (lf 828743704423596040) (lf 140752589553824) (lf 140752589553824)) (lf 3309863)) (node (node (lf 1319067) (lf 117659287601196) (lf 1319067) (lf 1319067)) (node (lf 12953575607) (lf 15436824678) (lf 12953575607) (lf 12953575607)) (node (lf 66528037642313) (lf 909804097522712588) (lf 66528037642313) (lf 66528037642313)) (lf 3342687)) (node (node (lf 99517413499013) (lf 139650057355316) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 1103463281693196296) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023635) (lf 936849888703545382) (lf 2023635) (lf 2023635)) (lf 123156845395979)))) (node (node (node (node (lf 286727) (lf 123157516566539) (lf 286727) (lf 286727)) (node (lf 12416589989) (lf 7379535399074901999670) (lf 12416589989) (lf 12416589989)) (node (lf 110514274869385) (lf 1103490769752735756) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114800375) (lf 855780692129726512) (lf 17114800375) (lf 17114800375))) (node (node (lf 385035) (lf 7084360455804573614104) (lf 385035) (lf 385035)) (node (lf 16174817457) (lf 8855337977568157040698) (lf 16174817457) (lf 16174817457)) (node (lf 1108007568553951382) (lf 134702523875376) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3547567)) (node (node (lf 48930482233367) (lf 8855473066865280729112) (lf 48930482233367) (lf 48930482233367)) (node (lf 136902151184565) (lf 9372062987713613070400) (lf 136902151184565) (lf 136902151184565)) (node (lf 1603338648727339044) (lf 855758702970912776) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3473717)) (node (node (lf 12953329817) (lf 9371972904725949218860) (lf 12953329817) (lf 12953329817)) (node (lf 5033730115) (lf 1026940576170016854) (lf 5033730115) (lf 5033730115)) (node (lf 1957999) (lf 6493974572352735019030) (lf 1957999) (lf 1957999)) (lf 3441009))) (node (node (node (lf 1409359877) (lf 900825483422728203) (lf 1409359877) (lf 1409359877)) (node (lf 12550758563) (lf 8486367065097252634678) (lf 12550758563) (lf 12550758563)) (node (lf 6375989323) (lf 134700107366420) (lf 6375989323) (lf 6375989323)) (node (lf 140754200477940) (lf 891817185730150462) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1812111379) (lf 102264782405656) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 1117015865373425722) (lf 12282388643) (lf 12282388643)) (node (lf 122060489244874) (lf 134706147819630) (lf 122060489244874) (lf 122060489244874)) (lf 3293455)) (node (node (lf 6789122479188201341064) (lf 981884785868062764) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855787295844155546) (lf 1035947774485250120) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 61029808365607) (lf 6051198665889813790732) (lf 61029808365607) (lf 61029808365607)) (lf 3375425)) (node (node (lf 12013838499) (lf 102266661453876) (lf 12013838499) (lf 12013838499)) (node (lf 6778560579) (lf 125359359737956) (lf 6778560579) (lf 6778560579)) (node (lf 62129856913489) (lf 828753601236353050) (lf 62129856913489) (lf 62129856913489)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 16107044875) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 139650191573046) (lf 130303739125901) (lf 130303739125901)) (node (lf 712787) (lf 1103489671583268896) (lf 712787) (lf 712787)) (node (lf 1720444884563509310) (lf 936857580050448454) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 3556941843) (lf 1008916277894905880) (lf 3556941843) (lf 3556941843)) (node (lf 9002857885867424759972) (lf 9150485886046581620800) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202699612375) (lf 134704133767248) (lf 140202699612375) (lf 140202699612375)) (lf 3178785)) (node (node (lf 120409073868947) (lf 8412580083304722071596) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956091) (lf 9150666034429723279432) (lf 69823350956091) (lf 69823350956091)) (node (lf 1108012517094375590) (lf 7453178237092054122508) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3244369)) (node (node (lf 11611185315) (lf 1008916279773954100) (lf 11611185315) (lf 11611185315)) (node (lf 98531217821732469624815622) (lf 1144050659827368056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153054011597390000) (lf 7674728330355460833316) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 1143997876691730443))) (node (node (node (lf 13490004101) (lf 1035953265466703879) (lf 13490004101) (lf 13490004101)) (node (lf 7449468967) (lf 9372026953419035902006) (lf 7449468967) (lf 7449468967)) (node (lf 565269) (lf 1103512761596231716) (lf 565269) (lf 565269)) (lf 17249018081)) (node (node (lf 10256777044238889312262) (lf 8486466127796380549144) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9076653869361651925158) (lf 1026940574693621824) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913024067) (lf 6493929528659879837704) (lf 6913024067) (lf 6913024067)) (lf 3244331)) (node (node (lf 1269911) (lf 126455380754476) (lf 1269911) (lf 1269911)) (node (lf 140200551866551) (lf 15302656100) (lf 140200551866551) (lf 140200551866551)) (node (lf 13282196226605860028488) (lf 828744804740546580) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3424613)) (node (node (lf 56628540137507) (lf 8855401024664405458996) (lf 56628540137507) (lf 56628540137507)) (node (lf 57729796874311) (lf 1103473177297993736) (lf 57729796874311) (lf 57729796874311)) (node (lf 1728691) (lf 1071957877524906022) (lf 1728691) (lf 1728691)) (lf 1080958476085461003)))) (node (node (node (node (lf 286739) (lf 1080963973643681803) (lf 286739) (lf 286739)) (node (lf 828759099600830600) (lf 1008908583326662710) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 936859236700815496) (lf 134699570495500) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114783975) (lf 1071953475720118320) (lf 17114783975) (lf 17114783975))) (node (node (lf 1140957193) (lf 6863008534118911098904) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 15033909306) (lf 3959857203) (lf 3959857203)) (node (lf 5973401673) (lf 1103492971191943216) (lf 5973401673) (lf 5973401673)) (lf 3227913)) (node (node (lf 48929945329673) (lf 9372026936926361485336) (lf 48929945329673) (lf 48929945329673)) (node (lf 16711688377) (lf 125357748158536) (lf 16711688377) (lf 16711688377)) (node (lf 130307497435301) (lf 882780300735184904) (lf 130307497435301) (lf 130307497435301)) (lf 3408183)) (node (node (lf 15101075617) (lf 9372026947921477763116) (lf 15101075617) (lf 15101075617)) (node (lf 13356277955) (lf 1080987070233444438) (lf 13356277955) (lf 13356277955)) (node (lf 69826572574799) (lf 828753600967917590) (lf 69826572574799) (lf 69826572574799)) (lf 3359091))) (node (node (node (lf 2483134469) (lf 1144019866924613639) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 109963377180726) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 1103473178237517846) (lf 1712209) (lf 1712209)) (node (lf 140754200461496) (lf 936853183077679166) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 3422773267) (lf 8412553050711841521688) (lf 3422773267) (lf 3422773267)) (node (lf 6863008549520194945170) (lf 9150611983537613340730) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999919527894007962) (lf 1103490773510832196) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227927)) (node (node (lf 828750302635278472) (lf 9371765739143089799212) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685107381) (lf 1026943873765376072) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563847118798886) (lf 828743704692031500) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522881)) (node (node (lf 8338730055520019054755) (lf 8855274923874838855732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907571875973) (lf 1035953273251348580) (lf 125907571875973) (lf 125907571875973)) (node (lf 1657386792662138960) (lf 101165807894560) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3383707))) (node (node (node (lf 188423) (lf 119861129429003) (lf 188423) (lf 188423)) (node (lf 8707709976289488486564) (lf 9371909859828724056118) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698602707) (lf 134700912541728) (lf 14698602707) (lf 14698602707)) (node (lf 141304358887615) (lf 8781650087062056714310) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 99516071190675) (lf 9371846792941266337816) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857885867424645268) (lf 15033958464) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1144037465621479638) (lf 16442523736) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3178789)) (node (node (lf 10805747853) (lf 109962706092076) (lf 10805747853) (lf 10805747853)) (node (lf 69823216705591) (lf 15034138710) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500755045) (lf 828753600296828940) (lf 66527500755045) (lf 66527500755045)) (lf 3539285)) (node (node (lf 125905692565667) (lf 9150485879449511854132) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023060679) (lf 9150666049822886068324) (lf 127008023060679) (lf 127008023060679)) (node (lf 811059) (lf 1071946878650482724) (lf 811059) (lf 811059)) (lf 837764092583575563))) (node (node (node (lf 221195) (lf 1117024657037197319) (lf 221195) (lf 221195)) (node (lf 62125695688749) (lf 7896071256936496496698) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775721031) (lf 1103486373450989606) (lf 52232775721031) (lf 52232775721031)) (lf 17248821441)) (node (node (lf 12282175639) (lf 1026940572009267224) (lf 12282175639) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 1035951072483262528) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789603) (lf 6493974564656153624584) (lf 15369789603) (lf 15369789603)) (lf 3391789)) (node (node (lf 1826967) (lf 981902378054369324) (lf 1826967) (lf 1826967)) (node (lf 1581121) (lf 17047486590) (lf 1581121) (lf 1581121)) (node (lf 16040681643) (lf 828750302298767380) (lf 16040681643) (lf 16040681643)) (lf 3424615)) (node (node (lf 10847144912193109417990) (lf 1080983769416859700) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 57729259986953) (lf 1103489669972656136) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007221) (lf 8191246172719034187814) (lf 2007221) (lf 2007221)) (lf 900818886352863243)))) (node (node (node (node (lf 1204357) (lf 119859250151435) (lf 1204357) (lf 1204357)) (node (lf 101166882275464) (lf 9150422830154240180278) (lf 101166882275464) (lf 101166882275464)) (node (lf 1486230763019452426) (lf 1103473178103300116) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16577781943) (lf 108863999901766) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731785) (lf 7896026202248525037592) (lf 2214731785) (lf 2214731785)) (node (lf 3691405331) (lf 136351925076026) (lf 3691405331) (lf 3691405331)) (node (lf 48934106505241) (lf 134701986414640) (lf 48934106505241) (lf 48934106505241)) (lf 3178765)) (node (node (lf 10330573015638421438472) (lf 98967589650476) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 34638576050203) (lf 139651399532616) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003074083391570215076) (lf 8781541966586139164680) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3359035)) (node (node (lf 2885984291) (lf 100067638165556) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 9150611998930776129622) (lf 13624729795) (lf 13624729795)) (node (lf 13503521126143398363182) (lf 101165136805910) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 1026930672914726923) (lf 9463472261) (lf 9463472261)) (node (lf 1351106279510458380) (lf 9150485880549023481910) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12396716465226540187664) (lf 1103489670912180246) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007277) (lf 7674737355146901635140) (lf 2007277) (lf 2007277))) (node (node (lf 12013707411) (lf 7896071238244798824472) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856916) (lf 9372026955618059157562) (lf 169328347856916) (lf 169328347856916)) (node (lf 192422991355982) (lf 1103512763743715396) (lf 192422991355982) (lf 192422991355982)) (lf 3408153)) (node (node (lf 1270046982567772170) (lf 981886984891351084) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12953559213) (lf 1144037464077221960) (lf 12953559213) (lf 12953559213)) (node (lf 127008828350631) (lf 7453151215494289850380) (lf 127008828350631) (lf 127008828350631)) (lf 3162439)) (node (node (lf 55528894275619) (lf 981890283963154484) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026930679425286276) (lf 1144040763820064870) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507192107217) (lf 87967910264864) (lf 132507192107217) (lf 132507192107217)) (lf 3506559))) (node (node (node (lf 40133852274697) (lf 125358956118023) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719403) (lf 1117012566570106934) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 134702523777060) (lf 14698569875) (lf 14698569875)) (node (lf 1153061708849987774) (lf 130849266532440) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 99516071190661) (lf 125354526933016) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437512784544503578662) (lf 136352327729216) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140752589668560) (lf 5460866824533992112136) (lf 140752589668560) (lf 140752589668560)) (lf 3162407)) (node (node (lf 103364831690900) (lf 8486403088396713525292) (lf 103364831690900) (lf 103364831690900)) (node (lf 11732696719070832541742) (lf 136353804124246) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 66527500755017) (lf 792710506137124876) (lf 66527500755017) (lf 66527500755017)) (lf 3490135)) (node (node (lf 15369347237) (lf 125356405981236) (lf 15369347237) (lf 15369347237)) (node (lf 126458200129735) (lf 9372026979807314968678) (lf 126458200129735) (lf 126458200129735)) (node (lf 2007267) (lf 855785095410728998) (lf 2007267) (lf 2007267)) (lf 11543085067))) (node (node (node (lf 9887652990688889487364) (lf 94568200896536) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62125695672337) (lf 8486367067296275890234) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641470487) (lf 1103512761730449446) (lf 52232641470487) (lf 52232641470487)) (lf 3195139)) (node (node (lf 118209782145171) (lf 1035951069798907928) (lf 118209782145171) (lf 118209782145171)) (node (lf 136901614297269) (lf 8486529200181396406336) (lf 136901614297269) (lf 136901614297269)) (node (lf 1859779) (lf 828753600028393480) (lf 1859779) (lf 1859779)) (lf 3178801)) (node (node (lf 35736342700049) (lf 9150548925446248644652) (lf 35736342700049) (lf 35736342700049)) (node (lf 175926222913568) (lf 139653278580836) (lf 175926222913568) (lf 175926222913568)) (node (lf 129757540335786) (lf 828753600833699860) (lf 129757540335786) (lf 129757540335786)) (lf 3309929)) (node (node (lf 15503646887) (lf 8855464075059188760628) (lf 15503646887) (lf 15503646887)) (node (lf 57730333745221) (lf 134699301928968) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121147479) (lf 792726998811541546) (lf 8121147479) (lf 8121147479)) (lf 1026919677798285319))))) (node (node (node (node (node (lf 155653) (lf 12214255627) (lf 155653) (lf 155653)) (node (lf 12416589991) (lf 9371981916323250487348) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874249) (lf 1103475376589717516) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798679) (lf 101166881636400) (lf 7986798679) (lf 7986798679))) (node (node (lf 139271) (lf 8855211858086892765208) (lf 139271) (lf 139271)) (node (lf 12953460909) (lf 1008916280176607290) (lf 12953460909) (lf 12953460909)) (node (lf 135804653068487) (lf 134701583630378) (lf 135804653068487) (lf 135804653068487)) (lf 3449251)) (node (node (lf 13745439023113) (lf 8855464059666025971736) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622839) (lf 9371981922920320254016) (lf 16711622839) (lf 16711622839)) (node (lf 55531981545509) (lf 7231979435594699227144) (lf 55531981545509) (lf 55531981545509)) (lf 3375413)) (node (node (lf 1319065) (lf 1144037462198173740) (lf 1319065) (lf 1319065)) (node (lf 9445602264933327044768) (lf 139654083887216) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16175177957) (lf 855765298966937620) (lf 16175177957) (lf 16175177957)) (lf 3342703))) (node (node (node (lf 1597603) (lf 1080966172666970123) (lf 1597603) (lf 1597603)) (node (lf 10994520702000933650442) (lf 981890284097372214) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6376005711) (lf 1103490770289606676) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161192) (lf 7305793463174249873470) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5436219409) (lf 9150404799263056248856) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 1026940574290968634) (lf 12148170915) (lf 12148170915)) (node (lf 66526426767385) (lf 134704134553680) (lf 66526426767385) (lf 66526426767385)) (lf 3211535)) (node (node (lf 101715631349909) (lf 7084369473998944649260) (lf 101715631349909) (lf 101715631349909)) (node (lf 11584834533905444192282) (lf 9371909869724328706120) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 61029942616135) (lf 5534689831825006821388) (lf 61029942616135) (lf 61029942616135)) (lf 3277119)) (node (node (lf 3422904355) (lf 9371765743541136310324) (lf 3422904355) (lf 3422904355)) (node (lf 8338874188302428700867) (lf 9150666042126304673878) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114718439) (lf 8781541974282720559126) (lf 17114718439) (lf 17114718439)) (lf 3473785))) (node (node (node (lf 11074117765) (lf 15301640203) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292621) (lf 126456051843126) (lf 97318390292621) (lf 97318390292621)) (node (lf 16107962577) (lf 1103473178908606496) (lf 16107962577) (lf 16107962577)) (node (lf 69826438225983) (lf 107759119564868) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013756563) (lf 9371810764144247308312) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 8412616123096857378880) (lf 99517816152213) (lf 99517816152213)) (node (lf 140202833862871) (lf 1103496271471706186) (lf 140202833862871) (lf 140202833862871)) (lf 3244315)) (node (node (lf 14698111123) (lf 7379562415175108132908) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 8855473093253559795784) (lf 1564735) (lf 1564735)) (node (lf 1108016365720846534) (lf 8781316788803793485836) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3195211)) (node (node (lf 10773132750418740527108) (lf 9371810779537410097204) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687948871) (lf 1144040764222718054) (lf 56630687948871) (lf 56630687948871)) (node (lf 1153054011731837136) (lf 792723700276658212) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 1026904284635267079))) (node (node (node (lf 9740205143287027277830) (lf 136354475212807) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228243499) (lf 9371972910223507357750) (lf 4228243499) (lf 4228243499)) (node (lf 729157) (lf 1103496268921569316) (lf 729157) (lf 729157)) (lf 17249067233)) (node (node (lf 47832447000599) (lf 981902376712192024) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107859607) (lf 8855401031261475225664) (lf 101717107859607) (lf 101717107859607)) (node (lf 1859683) (lf 666607517547266056) (lf 1859683) (lf 1859683)) (lf 3326247)) (node (node (lf 1319063) (lf 14631141420) (lf 1319063) (lf 1319063)) (node (lf 140200686117047) (lf 16107913328) (lf 140200686117047) (lf 140200686117047)) (node (lf 13282160193960349040712) (lf 76972793987084) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3514795)) (node (node (lf 125906229436549) (lf 1008923976355463220) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259987013) (lf 1103464381204840456) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023603) (lf 101166210547750) (lf 2023603) (lf 2023603)) (lf 1026915279751708679)))) (node (node (node (node (lf 155659) (lf 1026920777309929483) (lf 155659) (lf 155659)) (node (lf 11879620745) (lf 102266795671606) (lf 11879620745) (lf 11879620745)) (node (lf 114912455614601) (lf 1103492968776024076) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712130791) (lf 855780693203468336) (lf 16712130791) (lf 16712130791))) (node (node (lf 647179) (lf 98966247473176) (lf 647179) (lf 647179)) (node (lf 131954281685164) (lf 9150485882748046737466) (lf 131954281685164) (lf 131954281685164)) (node (lf 1108003719927611542) (lf 1103486374122078256) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3383707)) (node (node (lf 48929945346057) (lf 9150620972045170425880) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416622745) (lf 117661166649416) (lf 12416622745) (lf 12416622745)) (node (lf 1603336999258325028) (lf 7305793433487435923464) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506485)) (node (node (lf 15100813465) (lf 9150620983040286703660) (lf 15100813465) (lf 15100813465)) (node (lf 5570601027) (lf 1035947775424774230) (lf 5570601027) (lf 5570601027)) (node (lf 69826572574823) (lf 828750302432985110) (lf 69826572574823) (lf 69826572574823)) (lf 3457393))) (node (node (node (lf 2483101701) (lf 12885426187) (lf 2483101701) (lf 2483101701)) (node (lf 102266125508770) (lf 8855301946572114755638) (lf 102266125508770) (lf 102266125508770)) (node (lf 6375989319) (lf 1103512760522489876) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410315284664) (lf 8191246185913173721150) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570207763) (lf 7896044216647034552344) (lf 5570207763) (lf 5570207763)) (node (lf 12282388627) (lf 1144037463137697850) (lf 12282388627) (lf 12282388627)) (node (lf 122060489244826) (lf 1103496270666399806) (lf 122060489244826) (lf 122060489244826)) (lf 3326223)) (node (node (lf 720660063086346376) (lf 8486322023603420708908) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 846779546229620890) (lf 1080983770759037000) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 56631493189671) (lf 6124985642184786214924) (lf 56631493189671) (lf 56631493189671)) (lf 3408193)) (node (node (lf 11476983971) (lf 7896044232040197341236) (lf 11476983971) (lf 11476983971)) (node (lf 6778593349) (lf 126458871365734) (lf 6778593349) (lf 6778593349)) (node (lf 62129856913457) (lf 828753601639006240) (lf 62129856913457) (lf 62129856913457)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 16643981319) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 981902378725457974) (lf 97318390243469) (lf 97318390243469)) (node (lf 680003) (lf 1103490771094913056) (lf 680003) (lf 680003)) (node (lf 141304358953183) (lf 936857581124190278) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 3556974613) (lf 8412616101106624823320) (lf 3556974613) (lf 3556974613)) (node (lf 9002857885867424759956) (lf 9371846814931498893376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967070935) (lf 134704133898320) (lf 14967070935) (lf 14967070935)) (lf 3211553)) (node (node (lf 10805797013) (lf 8486367059599694495788) (lf 10805797013) (lf 10805797013)) (node (lf 35738356211759) (lf 9372026963314640552008) (lf 35738356211759) (lf 35738356211759)) (node (lf 1108016365720617126) (lf 693631315408535564) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3342673)) (node (node (lf 12148056227) (lf 8412616116499787612212) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768226848774) (lf 8855473108646722584676) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974947) (lf 8781532974780047196196) (lf 974947) (lf 974947)) (lf 810742494416699403))) (node (node (node (lf 13490135177) (lf 1080989262411497479) (lf 13490135177) (lf 13490135177)) (node (lf 7449600047) (lf 9372062982216054931510) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257321074708) (lf 1103475378334548006) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 17249018049)) (node (node (lf 10256777044238822162438) (lf 8855401009271242670104) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651925142) (lf 1035947773948379200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504023779) (lf 828744803935240200) (lf 15504023779) (lf 15504023779)) (lf 3260715)) (node (node (lf 1564827) (lf 131952938975276) (lf 1564827) (lf 1564827)) (node (lf 17114325179) (lf 15436873830) (lf 17114325179) (lf 17114325179)) (node (lf 16040960171) (lf 675621313871790100) (lf 16040960171) (lf 16040960171)) (lf 3457381)) (node (node (lf 56628540203047) (lf 9371909858729212428340) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453641) (lf 1103478674856214536) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108019663920054450) (lf 7305766428382346068006) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1144008871808172043)))) (node (node (node (node (lf 548883) (lf 1144014369366392843) (lf 548883) (lf 548883)) (node (lf 101166882275492) (lf 8412553067204515938358) (lf 101166882275492) (lf 101166882275492)) (node (lf 110514207752328) (lf 1103464382010146836) (lf 110514207752328) (lf 110514207752328)) (node (lf 17114783959) (lf 104465953390654) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214731789) (lf 7084369463003828371480) (lf 2214731789) (lf 2214731789)) (node (lf 3557187619) (lf 125356808634426) (lf 3557187619) (lf 3557187619)) (node (lf 8120901719) (lf 1103496269726875696) (lf 8120901719) (lf 8120901719)) (lf 3260681)) (node (node (lf 48930482233353) (lf 9372062965723380514840) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711622809) (lf 126457259802696) (lf 16711622809) (lf 16711622809)) (node (lf 1099008066820260036) (lf 7674737322161552801800) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424567)) (node (node (lf 123708011454617) (lf 6863008549512073887796) (lf 123708011454617) (lf 123708011454617)) (node (lf 13624713411) (lf 1117015867252473942) (lf 13624713411) (lf 13624713411)) (node (lf 69826572574767) (lf 7305658333195195957270) (lf 69826572574767) (lf 69826572574767)) (lf 3391859))) (node (node (node (lf 4630618117) (lf 13422362635) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 981894682143948854) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843385361) (lf 1103475377260806166) (lf 62127843385361) (lf 62127843385361)) (node (lf 2105589) (lf 999903577189843006) (lf 2105589) (lf 2105589))) (node (node (lf 5570256915) (lf 8855274908481676066840) (lf 5570256915) (lf 5570256915)) (node (lf 1482805) (lf 9371972912422530613306) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 1103496271069052996) (lf 1826911) (lf 1826911)) (lf 3277079)) (node (node (lf 828750302635262088) (lf 7084387488397454164012) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12685107373) (lf 1035951073020133448) (lf 12685107373) (lf 12685107373)) (node (lf 108203214755541699262988326) (lf 7010429357724455305228) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3547567)) (node (node (lf 1351717) (lf 9371783757939645825076) (lf 1351717) (lf 1351717)) (node (lf 125357748953282) (lf 1080989269525135460) (lf 125357748953282) (lf 125357748953282)) (node (lf 1657386792662138928) (lf 855771896036704288) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3408255))) (node (node (node (lf 319495) (lf 1026938369496236043) (lf 319495) (lf 319495)) (node (lf 8707709976289488486540) (lf 123159933534262) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134467) (lf 134700912672800) (lf 14430134467) (lf 14430134467)) (node (lf 140204310257855) (lf 111057654448202) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12147925139) (lf 117657945423896) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 125357211287616) (lf 1499191) (lf 1499191)) (node (lf 141302345490641) (lf 134706147213400) (lf 141302345490641) (lf 141302345490641)) (lf 3195173)) (node (node (lf 12684894357) (lf 981894681472860204) (lf 12684894357) (lf 12684894357)) (node (lf 69823216672815) (lf 125358687682646) (lf 69823216672815) (lf 69823216672815)) (node (lf 57731273498697) (lf 7453232280287582666764) (lf 57731273498697) (lf 57731273498697)) (lf 3359063)) (node (node (lf 125906229436579) (lf 9371846808334429126708) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044291) (lf 9372026978707803340900) (lf 127008023044291) (lf 127008023044291)) (node (lf 679987) (lf 828755801064947750) (lf 679987) (lf 679987)) (lf 900814488306286599))) (node (node (node (lf 352267) (lf 1144046255204073483) (lf 352267) (lf 352267)) (node (lf 62126769446959) (lf 981890284365807674) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232775720983) (lf 1103490771497566246) (lf 52232775720983) (lf 52232775720983)) (lf 9482770504547611443392)) (node (node (lf 14429659287) (lf 1080983767537811480) (lf 14429659287) (lf 14429659287)) (node (lf 106115288719541) (lf 1080987068757049408) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892579) (lf 828750301493461000) (lf 1892579) (lf 1892579)) (lf 3440941)) (node (node (lf 1827007) (lf 1008923975818592300) (lf 1827007) (lf 1827007)) (node (lf 35738356162593) (lf 126459138850916) (lf 35738356162593) (lf 35738356162593)) (node (lf 130857723248842) (lf 720657310145576980) (lf 130857723248842) (lf 130857723248842)) (lf 3457383)) (node (node (lf 88859811120685952352403462) (lf 1080987067951743028) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 1103490769484300296) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023543) (lf 91266445148198) (lf 2023543) (lf 2023543)) (lf 12080021511)))) (node (node (node (node (lf 1335429) (lf 123157785034759) (lf 1335429) (lf 1335429)) (node (lf 101166882259080) (lf 9371783759039157452854) (lf 101166882259080) (lf 101166882259080)) (node (lf 14698504387) (lf 1103475377126588436) (lf 14698504387) (lf 14698504387)) (node (lf 16577650871) (lf 1071965575314260038) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288473609) (lf 981884784525885464) (lf 3288473609) (lf 3288473609)) (node (lf 3959840803) (lf 139650460008506) (lf 3959840803) (lf 3959840803)) (node (lf 66526426882073) (lf 1103512762401538096) (lf 66526426882073) (lf 66526426882073)) (lf 3195149)) (node (node (lf 84122774184073) (lf 7896017206044386557996) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414164371814629418) (lf 1008923977697640520) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1099008066820014244) (lf 936823495189987336) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3391803)) (node (node (lf 6644080675) (lf 7896026217641687826484) (lf 6644080675) (lf 6644080675)) (node (lf 14161600707) (lf 9371972927815693402198) (lf 14161600707) (lf 14161600707)) (node (lf 110621361578709332299202606) (lf 855766398478565398) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3375481))) (node (node (node (lf 10000343173) (lf 1144024264971190279) (lf 10000343173) (lf 10000343173)) (node (lf 1351104630041640972) (lf 9371846809433940754486) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132506252353737) (lf 134700241453078) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007229) (lf 891820484265033796) (lf 2007229) (lf 2007229))) (node (node (lf 14161191059) (lf 1008911879848329240) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 9372062984415078187066) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1576329145188270158) (lf 1103496271203270726) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3490073)) (node (node (lf 1269907) (lf 8486340038001930223660) (lf 1269907) (lf 1269907)) (node (lf 1581245) (lf 8486529204579442917448) (lf 1581245) (lf 1581245)) (node (lf 135805726941383) (lf 7674512144379207122956) (lf 135805726941383) (lf 135805726941383)) (lf 3211591)) (node (node (lf 29140078338053) (lf 1008911881727377460) (lf 29140078338053) (lf 29140078338053)) (node (lf 125357547602052) (lf 1117024663613931632) (lf 125357547602052) (lf 125357547602052)) (node (lf 132507192107185) (lf 1071944679627227168) (lf 132507192107185) (lf 132507192107185)) (lf 3539327))) (node (node (node (lf 9739988966106397196292) (lf 125358956118027) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719399) (lf 1117015865104990262) (lf 3288719399) (lf 3288719399)) (node (lf 981902380672499858) (lf 1103486373316771876) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153061708313116862) (lf 1071978764487688286) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 12147925125) (lf 126454038577176) (lf 12147925125) (lf 12147925125)) (node (lf 11437512784544503578646) (lf 139650862661696) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709957996704) (lf 5534689829625983565832) (lf 123709957996704) (lf 123709957996704)) (lf 3211559)) (node (node (lf 103364831690892) (lf 8855337969871575646252) (lf 103364831690892) (lf 103364831690892)) (node (lf 106115691405495) (lf 139652339056726) (lf 106115691405495) (lf 106115691405495)) (node (lf 66528037642341) (lf 855760900920426508) (lf 66528037642341) (lf 66528037642341)) (lf 3211615)) (node (node (lf 12148056197) (lf 126455917625396) (lf 12148056197) (lf 12148056197)) (node (lf 126458200121538) (lf 9372063008604333998182) (lf 126458200121538) (lf 126458200121538)) (node (lf 2007251) (lf 882806693175001126) (lf 2007251) (lf 2007251)) (lf 963864884028997639))) (node (node (node (lf 1206973497100812292) (lf 7895981166252251250712) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 62126769446929) (lf 8855301948771138011194) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232641372183) (lf 1103478677137915946) (lf 52232641372183) (lf 52232641372183)) (lf 3227907)) (node (node (lf 14429905047) (lf 1080987066072694808) (lf 14429905047) (lf 14429905047)) (node (lf 12953526455) (lf 8855464081656258527296) (lf 12953526455) (lf 12953526455)) (node (lf 1859747) (lf 7305658325498614562824) (lf 1859747) (lf 1859747)) (lf 3211569)) (node (node (lf 1297071879269580816) (lf 1026940573351444524) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 7121298999747529801888) (lf 131956831289446) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130857051963562) (lf 792714904183635988) (lf 130857051963562) (lf 130857051963562)) (lf 3342697)) (node (node (lf 126456052375714) (lf 9150611980239078457396) (lf 126456052375714) (lf 126456052375714)) (node (lf 48933166948361) (lf 1103503963624030216) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147447) (lf 101166479114282) (lf 8121147447) (lf 8121147447)) (lf 1026919677798285323))))) (node (node (node (node (node (lf 286725) (lf 119858981683211) (lf 286725) (lf 286725)) (node (lf 11879637129) (lf 9150666023434607001652) (lf 11879637129) (lf 11879637129)) (node (lf 57730333745161) (lf 1103478675124649996) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798647) (lf 101166881767472) (lf 7986798647) (lf 7986798647))) (node (node (lf 385041) (lf 9150359763266782461976) (lf 385041) (lf 385041)) (node (lf 16174686381) (lf 8412616119798322495546) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568553951430) (lf 1103503965905731626) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3482023)) (node (node (lf 48929945346069) (lf 9150611964845915668504) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526453) (lf 9150666030031676768320) (lf 12953526453) (lf 12953526453)) (node (lf 57731139018789) (lf 7305766411889671651336) (lf 57731139018789) (lf 57731139018789)) (lf 3391797)) (node (node (lf 1581217) (lf 8855464070661142249516) (lf 1581217) (lf 1581217)) (node (lf 9445602263833815416992) (lf 139654620758136) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16175177901) (lf 855765300040679444) (lf 16175177901) (lf 16175177901)) (lf 3375473))) (node (node (node (lf 106663500726404) (lf 1144016568389681163) (lf 106663500726404) (lf 106663500726404)) (node (lf 11611234467) (lf 1008911881861595190) (lf 11611234467) (lf 11611234467)) (node (lf 7449747535) (lf 1103496267847827476) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161176) (lf 882809986475393086) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1204243) (lf 9371765728147973521432) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 1117012566838542394) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066955) (lf 16443179096) (lf 122610245066955) (lf 122610245066955)) (lf 3244303)) (node (node (lf 101715094446217) (lf 7379517379178834346028) (lf 101715094446217) (lf 101715094446217)) (node (lf 855787295844221098) (lf 123159933681736) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 61029942616103) (lf 5682263784414951669772) (lf 61029942616103) (lf 61029942616103)) (lf 3309887)) (node (node (lf 11208532131) (lf 7084387492795500675124) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 9372026971011221946454) (lf 1613893) (lf 1613893)) (node (lf 139654084813030) (lf 82470352125974) (lf 139654084813030) (lf 139654084813030)) (lf 3506553))) (node (node (node (lf 13221601413) (lf 15435874315) (lf 13221601413) (lf 13221601413)) (node (lf 103915460059301) (lf 131953610063926) (lf 103915460059301) (lf 103915460059301)) (node (lf 131956429430984) (lf 1103478676466827296) (lf 131956429430984) (lf 131956429430984)) (node (lf 1720444884563640414) (lf 999906876395864132) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7748434236364146507923) (lf 109961363914776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 8486403099391829803072) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101321431) (lf 134703731114058) (lf 15101321431) (lf 15101321431)) (lf 3277083)) (node (node (lf 14698373275) (lf 105564659515436) (lf 14698373275) (lf 14698373275)) (node (lf 35738356244535) (lf 9150620998433449492552) (lf 35738356244535) (lf 35738356244535)) (node (lf 1108016365720846502) (lf 6125012663782550487052) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178833)) (node (node (lf 10773348923200854310916) (lf 109963242962996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98530627489893313900199942) (lf 1117024664016584816) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153054011731837104) (lf 855774095059959844) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1026904284635267083))) (node (node (node (lf 10268778629) (lf 136354475212811) (lf 10268778629) (lf 10268778629)) (node (lf 7449468971) (lf 8855473083357955145782) (lf 7449468971) (lf 7449468971)) (node (lf 729109) (lf 134701180977188) (lf 729109) (lf 729109)) (lf 17249067201)) (node (node (lf 10256632912558071889926) (lf 1008923974476415000) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105015642841255) (lf 9150548936441364922432) (lf 105015642841255) (lf 105015642841255)) (node (lf 6913040483) (lf 666607518621007880) (lf 6913040483) (lf 6913040483)) (lf 3162411)) (node (node (lf 1564833) (lf 15033794604) (lf 1564833) (lf 1564833)) (node (lf 17114341567) (lf 16644784248) (lf 17114341567) (lf 17114341567)) (node (lf 13282196222757368004680) (lf 5903633724897170210836) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3375461)) (node (node (lf 8412526040113556504708) (lf 8412679166894570913844) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 1103469878763061256) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859795) (lf 999900283486847014) (lf 1859795) (lf 1859795)) (lf 1026915279751708683)))) (node (node (node (node (lf 286731) (lf 1035927976698888199) (lf 286731) (lf 286731)) (node (lf 12416491657) (lf 7896044233139708969014) (lf 12416491657) (lf 12416491657)) (node (lf 114912455598217) (lf 1103496267310956556) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712130775) (lf 936845485422542896) (lf 16712130775) (lf 16712130775))) (node (node (lf 647215) (lf 8855247886883911794712) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 9371846811632964010042) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 1103489672657010736) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3178761)) (node (node (lf 18143619751945) (lf 9371981900930087698456) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622837) (lf 14631370824) (lf 16711622837) (lf 16711622837)) (node (lf 1603338648727093284) (lf 7674728314962298044424) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3522869)) (node (node (lf 12953329817) (lf 9371981911925203976236) (lf 12953329817) (lf 12953329817)) (node (lf 6644342851) (lf 1026943874704900182) (lf 6644342851) (lf 6644342851)) (node (lf 62129856897103) (lf 720658409657204758) (lf 62129856897103) (lf 62129856897103)) (lf 3482023))) (node (node (node (lf 4630585349) (lf 1026926274868150279) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 9150449851752004452406) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 1103469879702585366) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315284664) (lf 891817186803892286) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1812127763) (lf 981886983549173784) (lf 1812127763) (lf 1812127763)) (node (lf 12550824099) (lf 8486529196882861523002) (lf 12550824099) (lf 12550824099)) (node (lf 122060489179290) (lf 134702925807678) (lf 122060489179290) (lf 122060489179290)) (lf 3162391)) (node (node (lf 828750302635278484) (lf 8855256905078282829868) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 855786745484361882) (lf 1117012567778066504) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 61029808136231) (lf 6272559594774731063308) (lf 61029808136231) (lf 61029808136231)) (lf 3440961)) (node (node (lf 12013887651) (lf 981886985428222004) (lf 12013887651) (lf 12013887651)) (node (lf 11953940559313576148996) (lf 131956429504624) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129856716849) (lf 747685506053357600) (lf 62129856716849) (lf 62129856716849)) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 16643981323) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304007577741) (lf 8486466144289054965814) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151171) (lf 1103492970118201376) (lf 5839151171) (lf 5839151171)) (node (lf 141304358953151) (lf 108858631192646) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 3556941829) (lf 8855337958876459368472) (lf 3556941829) (lf 3556941829)) (node (lf 9002839869819446395028) (lf 117660629778496) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17114587355) (lf 1103512764549021776) (lf 17114587355) (lf 17114587355)) (lf 3244321)) (node (node (lf 10403094669) (lf 8855301941074556616748) (lf 10403094669) (lf 10403094669)) (node (lf 69823350956087) (lf 9372062992111659581512) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076870067985174806694) (lf 8781343810401557757964) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391829)) (node (node (lf 15369281699) (lf 8486403092794760036404) (lf 15369281699) (lf 15369281699)) (node (lf 118210990497987) (lf 9150621013826612281444) (lf 118210990497987) (lf 118210990497987)) (node (lf 974931) (lf 90166933520420) (lf 974931) (lf 974931)) (lf 819749693805658119))) (node (node (node (lf 109961364447364) (lf 1080989262411497483) (lf 109961364447364) (lf 109961364447364)) (node (lf 1450033) (lf 7379562422871689527354) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1103478676869480486) (lf 1761367) (lf 1761367)) (lf 17248952545)) (node (node (lf 100615582834835) (lf 9150548914451132366872) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 1117012567241195584) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1876195) (lf 675614716802023432) (lf 1876195) (lf 1876195)) (lf 3309867)) (node (node (lf 1826971) (lf 136350985551916) (lf 1826971) (lf 1826971)) (node (lf 17114325175) (lf 16107962480) (lf 17114325175) (lf 17114325175)) (node (lf 16040878283) (lf 675621314945531924) (lf 16040878283) (lf 16040878283)) (lf 3539301)) (node (node (lf 10846928735012479320070) (lf 1026940573888315444) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745223) (lf 134702523547656) (lf 57730333745223) (lf 57730333745223)) (node (lf 2040053) (lf 855775194571587622) (lf 2040053) (lf 2040053)) (lf 819754091852234763)))) (node (node (node (node (lf 548899) (lf 900822184887795723) (lf 548899) (lf 548899)) (node (lf 96768164659336) (lf 8486340043499488362550) (lf 96768164659336) (lf 96768164659336)) (node (lf 114362699792520) (lf 1103469879568367636) (lf 114362699792520) (lf 114362699792520)) (node (lf 17114783927) (lf 104465953521726) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288473613) (lf 7379517368183718068248) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 126456320278586) (lf 3557187603) (lf 3557187603)) (node (lf 5973401625) (lf 134701986283568) (lf 5973401625) (lf 5973401625)) (lf 3293449)) (node (node (lf 10330573015638421454868) (lf 6862999537914772619308) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9150449853405433594008) (lf 131954818023496) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1099008066820260004) (lf 891787498916200456) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3473719)) (node (node (lf 1335331) (lf 7084369478396991160372) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 8486529212276024311894) (lf 14161584323) (lf 14161584323)) (node (lf 69826438291535) (lf 747680008495218710) (lf 69826438291535) (lf 69826438291535)) (lf 3424627))) (node (node (node (lf 2483200005) (lf 119860189790219) (lf 2483200005) (lf 2483200005)) (node (lf 26941055082509) (lf 8412616117599299239990) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513254010252492816) (lf 1103478675795738646) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2105581) (lf 104460584681534) (lf 2105581) (lf 2105581))) (node (node (lf 10134659219) (lf 9371783742546483036184) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 8855473085556978401338) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825364418639) (lf 134703328460868) (lf 69825364418639) (lf 69825364418639)) (lf 3293463)) (node (node (lf 1269787) (lf 7379535393577343860780) (lf 1269787) (lf 1269787)) (node (lf 1548475) (lf 1080987069293920328) (lf 1548475) (lf 1548475)) (node (lf 131407143526599) (lf 7231790286609372577804) (lf 131407143526599) (lf 131407143526599)) (lf 3195205)) (node (node (lf 29140078338083) (lf 7379562419573154644020) (lf 29140078338083) (lf 29140078338083)) (node (lf 109964384813188) (lf 1117018066544164964) (lf 109964384813188) (lf 109964384813188)) (node (lf 1657386792661942320) (lf 855771897110446112) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 3441023))) (node (node (node (lf 581639) (lf 1080981565829988359) (lf 581639) (lf 581639)) (node (lf 8707709974640019669132) (lf 1026940574022533174) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 1103475378200330276) (lf 14430134419) (lf 14430134419)) (node (lf 1153061708850118878) (lf 114356189331536) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10268876933) (lf 14630977560) (lf 10268876933) (lf 10268876933)) (node (lf 34638307581975) (lf 126456722931776) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025113761) (lf 134705073422430) (lf 123710025113761) (lf 123710025113761)) (lf 3227941)) (node (node (lf 12684796045) (lf 1008916279237083180) (lf 12684796045) (lf 12684796045)) (node (lf 11732417495893935570990) (lf 126458199326806) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 66528037642343) (lf 765688908372852748) (lf 66528037642343) (lf 66528037642343)) (lf 3408215)) (node (node (lf 12148121765) (lf 14631206964) (lf 12148121765) (lf 12148121765)) (node (lf 117661167575234) (lf 9372063007504822370404) (lf 117661167575234) (lf 117661167575234)) (node (lf 1666396739890462770) (lf 765703203097755686) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 900814488306286603))) (node (node (node (lf 614411) (lf 6715389545532692463640) (lf 614411) (lf 614411)) (node (lf 35737416605713) (lf 1008911882130030650) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106488855) (lf 134701315194918) (lf 48934106488855) (lf 48934106488855)) (lf 3162371)) (node (node (lf 118209782161559) (lf 1117012564556840984) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639157) (lf 1117015865776078912) (lf 12416639157) (lf 12416639157)) (node (lf 15504007363) (lf 720650713075810312) (lf 15504007363) (lf 15504007363)) (lf 3457325)) (node (node (lf 999903581619568790) (lf 8412679162496524402732) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 175926223028272) (lf 131956697071716) (lf 175926223028272) (lf 175926223028272)) (node (lf 130857723248810) (lf 720657311219318804) (lf 130857723248810) (lf 130857723248810)) (lf 3178857)) (node (node (lf 12282290339) (lf 1117015864970772532) (lf 12282290339) (lf 12282290339)) (node (lf 57729796874309) (lf 1103492968507588616) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523817079) (lf 999890383721447462) (lf 8523817079) (lf 8523817079)) (lf 12080021515)))) (node (node (node (node (lf 1597573) (lf 123157785034763) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 7379562420672666271798) (lf 1400875) (lf 1400875)) (node (lf 14631395522) (lf 1103478675661520916) (lf 14631395522) (lf 14631395522)) (node (lf 9372063017957162926262) (lf 114361558040656) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 5435957257) (lf 1008906382290108440) (lf 5435957257) (lf 5435957257)) (node (lf 3959840787) (lf 8412679170193105797178) (lf 3959840787) (lf 3959840787)) (node (lf 8120901705) (lf 134703329247300) (lf 8120901705) (lf 8120901705)) (lf 3244301)) (node (node (lf 101715094462613) (lf 981883686356418604) (lf 101715094462613) (lf 101715094462613)) (node (lf 1414164371814629402) (lf 8412679177889687191624) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1892455) (lf 936823496263729160) (lf 1892455) (lf 1892455)) (lf 3440955)) (node (node (lf 2886000675) (lf 981884786404933684) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 8855473100950141190230) (lf 15235342531) (lf 15235342531)) (node (lf 16175194343) (lf 855766399552307222) (lf 16175194343) (lf 16175194343)) (lf 3408249))) (node (node (node (lf 11074084997) (lf 1144024264971190283) (lf 11074084997) (lf 11074084997)) (node (lf 1351106279510409228) (lf 14631223350) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 131956429430984) (lf 134700241584150) (lf 131956429430984) (lf 131956429430984)) (node (lf 1941693) (lf 891820485338775620) (lf 1941693) (lf 1941693))) (node (node (lf 10403111059) (lf 8412580072309605793816) (lf 10403111059) (lf 10403111059)) (node (lf 169328347742228) (lf 109964048269376) (lf 169328347742228) (lf 169328347742228)) (node (lf 123710025195735) (lf 134703462678598) (lf 123710025195735) (lf 123710025195735)) (lf 3522841)) (node (node (lf 1532059) (lf 8855274919476792344620) (lf 1532059) (lf 1532059)) (node (lf 12685058221) (lf 8855464086054305038408) (lf 12685058221) (lf 12685058221)) (node (lf 135805726941351) (lf 666609716570521612) (lf 135805726941351) (lf 135805726941351)) (lf 3227975)) (node (node (lf 55528894341157) (lf 8412580087702768582708) (lf 55528894341157) (lf 55528894341157)) (node (lf 125357748953220) (lf 1080989269927788644) (lf 125357748953220) (lf 125357748953220)) (node (lf 141303419363537) (lf 828753601907441700) (lf 141303419363537) (lf 141303419363537)) (lf 774702701744422923))) (node (node (node (lf 79791760533807327459983364) (lf 131956025982983) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228259887) (lf 1144037462869262390) (lf 4228259887) (lf 4228259887)) (node (lf 680005) (lf 1103489671851704356) (lf 680005) (lf 680005)) (lf 1148553160883421374)) (node (node (lf 810731505810817156) (lf 131951596797976) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512780695877238806) (lf 981902379396546624) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 140752589668512) (lf 5903624711100845686792) (lf 140752589668512) (lf 140752589668512)) (lf 3227943)) (node (node (lf 103364428988556) (lf 9150485875051465343020) (lf 103364428988556) (lf 103364428988556)) (node (lf 12953575611) (lf 1835226) (lf 12953575611) (lf 12953575611)) (node (lf 62129454227529) (lf 855760901994168332) (lf 62129454227529) (lf 62129454227529)) (lf 3277151)) (node (node (lf 15369412773) (lf 131953475846196) (lf 15369412773) (lf 15369412773)) (node (lf 1646665) (lf 9372063014101892137072) (lf 1646665) (lf 1646665)) (node (lf 2007219) (lf 891813892429758502) (lf 2007219) (lf 2007219)) (lf 119858310512647))) (node (node (node (lf 11610988677) (lf 1008900884731887640) (lf 11610988677) (lf 11610988677)) (node (lf 11215908654132681342992) (lf 9150449853951027707962) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151174) (lf 1103486373719425066) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260675)) (node (node (lf 963870386017198226) (lf 1117015863091724312) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 106115288719513) (lf 9150611986836148224064) (lf 106115288719513) (lf 106115288719513)) (node (lf 1876069) (lf 747672311913824264) (lf 1876069) (lf 1876069)) (lf 3244337)) (node (node (lf 158331889188880) (lf 1035947772606201900) (lf 158331889188880) (lf 158331889188880)) (node (lf 9445602264933595545776) (lf 136354877866086) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1974509) (lf 855785094202769428) (lf 1974509) (lf 1974509)) (lf 3244399)) (node (node (lf 11879637157) (lf 9371972909123995729972) (lf 11879637157) (lf 11879637157)) (node (lf 57729259970569) (lf 134699302060040) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523800679) (lf 855777393594843178) (lf 8523800679) (lf 8523800679)) (lf 1080962874132037643))))))
set_option maxRecDepth 524288 in
private def p29201 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eb436a45d78f32175a33fc7930bad006633f80188cfb19f400c467b8cf6006233bc677003105f604d805102f93e8e05780e780a6039a319c5ef0c653a4e2f78e929d2b17bc74a45178be2145a167c5f3059d0b462f982d08a2b17c428a451d8be2147228cc5f10a31146e2f8851a859b17cc16642d38be60b4a165c5f3059518c62f786308c5f17bc3174e998be63a627d0c39b07ad3e7e33286408dcf1b9c1114f9d822a05fa0bec17d00b93e6e27d80269f3308f438586f78f1e1bda7cbc6cb030118ae307862a9f2b097c050837504fd3d8602a82d71ec13d5e2d0865d8cc61972363cf570d8d1c9e00283858ec21c9a1bec3850c720df2360c7ab0d813e4e0388097046e00cc03d4f91804a0ef27c7c0ef018d3e361e9848c9d07007403746a980823a0a0f8c05503e1024635480909f17015416b8f1e9f13008c1de4f87887a172a7c2c73b0d1d3c8e7ac81829e3f3c7c04847458f5a1d12351c05101221a8c3d5868f00c2001c77e473f81223c8c07446a781221a8c35387ab0f361a3c39f805f00120f1a7c1c0731f053c2e16b8f0a9f0702bc16b8f369f033ce43754f7d884201441c88f7c9eff01447bec3ed07911ab635680909ef7024435187ab0d1e01827bcc051021203a277ecefd03e11b8e371876100e61b2409c47958f5e1e542eb4f7180a23dc27bbcf390dfd3dd61c983d69ee7026c032c05100c93dc6016805c9edf042404d825d1e153db60288ef69ed7014401783ff00bd3da61ba82829e17014400287610dc607bc00980071e15001602886970d6e001278fcf1f03e51a4e349879b1ecf1b3c0bf47258f021c92362c6b30d893c3e00c80911e1e19ea377c7610ddd1ce63cd87388e871ca43a146a58d4a0242247c0910876123c351417d9e7605f27b2c051012601ec02f8f639e721a7a7b0c0af01cd088618d82209ebf058c0b04f5d86960dda7adc7b50e3b1ebc38e4f598d661b3a7abc7810dd93d5637787610d413d4e3d0872e8d031bbc00c87610d013d461e984908d131a243a847bb8bee18923d0c7a30f411aae35580908eb71d6c3b287ba8e9f1ebc3a74f4f82060aea753c29305751b9e3738ea704fd3b661bb871b9db21c6a7a6cee505713d2e14982b89e93128c3134f478aa639ea7a2c29906a60c7a3d8c7b30f623bb27a1c17105dd3d060b383869e7f015435486e10122165c0fa46e98446024478786e89e7b1eac37346df8f361b7a79dc6cf1e731e6c3494f3780a6024479180ec9e6b1ecc38d4f339dca189237ec6e90dfa0a02091c03d02453b9e77386248d3b1eb434e4ef99df20a02798c6a301213ca673687669e07175c78187669e4301d402a819f1e52088c36e87ad0dd13c7e79086de8db701547944683807600f40af46798db61b8c33c86830d1e1d0478f4f2f8d4e024278fcf1f00c13cb63cd873e9e571c0c1404f29833e07c2002c05d000a039a793c07b04fe1a7437ec7ad0df93c9679180908d671e6c3594f238d663c863cd86a68e071a0c3814f1f80120f2278ec04501011abe3d586ae9e37014c7864f1980a600b404d81091def01740488ef70d1d3c5e3c086c69e2b094c04043b988120ee2783cf070db53c4e3d586da8d871eb4361473b8f561cea788c13901221b0c787c7ad0d493c3604886a30cf21b2c0bf46b58d6a1e043704f0b81ce0174784c6af1e0f1eac3474f05881a121a781c7b30f253c0601d80809dff1a0c3714efd8dc6024434186aa9df709fc77cc0910df63bde3d586a28f1b05740ad804301011a1e343878c9deb17dc3248ef39cde188a739c5f71ce51c6633185a30cb11a2e34587189da33b4438d46898d121e9a778ced70d1b1a343d84eef81ee0bba776c5f70c953b26764871a9dd70a4c774c6271dcf0aec772c79f0e0f1ebc3834edf8be63b7a342c7a10d0a3b8e39783768eab1d54346c68d0f3a189a770c26f06ed3b7e15082cc860318442f7866d060218ba316c5ef0cd218b276ec5ef0cd218aa76dc5f70c4d3b66346872a9daf180c3254ed58e561c463d987108e131c241bc86850e5d3b4e3d88ed18f661c12767c29105753b3607282dc8f2f1e5c2eb4ecb8c16196235ec6890d793b263d9879c9d8f17bc3154ec58d0a1c5416e4ec38f661d52760c7a30e113afe13e817b06f53af632385b31d771ec43d987869d73180c1a782da848f06a4123822c9d6f0d841944eb586760cc449c4eaf8736107a756cead1d5e3ace2a88eb18aba2dfa757cb830aa62df2756cb7916ee155c5ba4eab952a2a6c2ae8a989a2b345468e83eb1a2d18ce33586329a2b3a7c68f83ef1a293aa614086db1d4f1eac37d4ea5866a0cb2751c6671d430cec3204e9f88020fa468c4e9d87b218641eb4123824601ba74dc7810d693a6619982a30595117605e845c9d2f17842f3848a9d2b19b43194e938c1a18c2748c5ef0c653a3e2f7860b0c5d123e3d587468913123c2f184889d1b13543204e8b872a107a744c4091d0f0e4c1ec4e85881a0f62741c40f00dd3a0620684469cff115422b85eb0bba0b2c0eac1e503aa009a73ec33d0c8106b60d6822c9cf718942858e798f3e1da63d787689cef17ac2f1830303f60bba73ac5411cc139ce3128e718c9239be3ce8e6d8f661ec2735c5fb093a189a734c4951725399e2fe86269ccb09e42dc4e6385320d1c18e4e61835a07f272fc2790471) (ReplayFast.packedGroup 6 0x43c61ee8414a1df1844182862e85f30be483850bb8c2e0d9485d50ed8aba43b43b6850b0b9a174c3128ee5057943b638587a5057a174431250eb8bee188a3c6c63f0f1943a61238fc0a1cf13b428a50578a2e14540269056a1cb0ec41d98026a1c70c3403681309f13006c7c450e1869e0de286fc26f0b691dae3b5878aa0a7414c3b750dd83ae0b4a7f3cfe700c11c663098718a1b70d1432c50d986720b2a86bc195070d43560368132a1a739b432450d18b0a1902867c58b0c9143363cf90cb8e0e3a9a864c4a3019a3ba2863c50b218b1db43854f8d8c323e32861c59d0ec21aaa860c3531ce542fe3cf87071e9542f63048ecc8ea71c3c3a950bb8cce196a805c429201542d616e90b50c4942de2fe90b69d8b3b143db50b9a16a0b7285bc2dd0c4e42d634587a8a07717cc81d50b38bfa0a6415d8f2105b942c6307862ea15f1de43db50ad898a137a855c60f215319b431741af835e06c42f650a786860202852c52f0799428e057873ea14301dc2158734a13f09a479741c58332071284ec043048b0914040509b8bfe1922120c241213306a41165097807e01ba84ac5610aba2d12849c5570ab6154c59f50918f621e72847c55d0a1e39e4312508d88aa12141cf85eca117199426d508988a640aa843c5b5210b1a1c3d24ffda03a399a6d2cffd078d365669f810d1a491ca620f857c85c3368c6d285271b290b6616c85d105c11bc639486f0a10715040fe50818cc23b1a83fc0a9015e349a39fc0530e7d41f60268026a0f7199432b50798c1e41de3358ec6a0eb096c0cd8231044541ce217852507913c9679280eaa0e30a841a082cca0df0d1410f8326a0db3b043974ef186a63bc2835c4e70a1541a629987710ecd175e2eb85b4a0cf0c4c74a506581b20b32831c1d7059541863368640a0bf114c256505d8afe190282dc39b07b141663348640877f16142e543b5876a007c1df5057872a0eda82acec70bc2145a829c70f057141460bc84dea09f0d2c190504d828e057a825c61d05d94126338828b0b8d411e33984daa08b05a426d50438cde1902820c66f087a138a81fc291069e0b7281ec5e70a2e14540268397076d40ee19c8640a07312d477650378322137281ac71f1d823a9a819c2291d4940c62778574a05f064c1c0502d8c3a03dc245502b828e12b2814c67105160e1a813c79f0c4d40963388640a04713cc2788026a0430cd4320501f8312138280ecf5306f1406e0bc84e0847709e411d501983be0b2a80bc34506f140561148576a02713bc28b501184520c9a191c2930645403e142837e8cab1954194432585320d4c192474180aa1d047968eff1e5e003c0f8500d8d3a1cf2805c39107e640261e490079f0a0182802c25f06ea0d5a801c02f013a0ffc030500189ea15d27ffc097006a01ea7fecf8500bd3fee22984aa82fb0dd40be4ff985ae039a7fbc453097e12aa7e0c5811f813fd6118819b0df93fce02380809fe311d40764fef805a01827cdc4fd1f353fb601180bb017a0f7429bc5370a7a17b27f5c39f073a17b27f4c34105953f9e78381f09ec30b5c7b086b503dd3f960238fe39eca0eda127c24f01013f862f0862e9fbf0a841654fdd8c2a1994262865a9fb73efc02f4fd99daa0dda7ebc4ef0a293f562bf85a10af13f4e273850c9fa31a4c02e4fcf849a0202375c19b04461bac0e34fcd8b4e13d42bd4fcb87120f1a7e4c7290dc9175e34385d69f8f05fc03e869d0d993f160f8801707913f0e12e85270b5a166a7e0c4ef0af53efe348869d00f93ef6149831c9ac335842948d629f5f3ebc1114fbb85721c1c3968376803303a474d80189f730e4c1db4fb78d2601927acc47502fe3d640744ea99d5207c27dac507038d3ece01081e69f6303540e680268d8b03a436281389f5f1bb478b81389f5b0e4c1ee4fab9e7201827d4c5f30bde0c5a7d3c67f0e093e962c182529f07139c73d46fd84b61bf41114f818042030416681e687770e4c1dd46e780ea08c40cd86e69eff3e040304f698e660de27b2c399072e17b279fc05d1e123e8a747c6611d1d3cc63328615098a195a793c2db1e431c4438246eb8dae1baa78fc097006608dc3d64efd85923a7e02480de8f6704247d147af8d1e0bc6360813885d30ba42f282f08dcf096c37347ad80e23c9a3d5c0551df91e8e02a8f1e8f3709ac79f4799807a037a33cc0570cf1088603a82208f2f097c7b4479384d23e0a3c7c0711ec91e162118f7e8f07098c790478188063a7a030c05100c10176028805c80c70144031405f80a2017a0f7c05503dd088e03a8222827301cc09c43cb80ae0f2a1e4c057079101ee038807a883701dc20d43c780ae0f1a1e6c057079907d602a81f483e701540f940ed80a603b2074c05301d103ae02980ea80fb01c403e422580ea089209dc073027518ae2f7862a8ef31e8c3cb47738f461dca3acc7a30eb11c563d187148ed71e8c3b546f38f5e1bca33ec79b0cf91d963cd87788daf1e6c36b47358f563cc233bc7ab0ced1cce39a87328e471cd4391470f8e6a1c3a37cc7350df11afe39a86be8ea31d943a847758f1e1dd23b6c78f0ed919fe3d9867e8ee31ecc3b847298e521e123bec7290ef91d8e39487628e9b1ca43a647618ec21e0a3bdc7610ef51b663b086d88ebf1e043af46d18f021b4233dc7ad0cf51cde3d687368dab)) (q (ReplayFast.packedGroup 6 0x414e2e89052a49f1ea47334e3b88020fec1f78e3aa49b17a4193524b9cf2188a924c4f3039e145a2a6c627036a1532923c58521cd491605091108d0b1a143125243869e3eea8f0d1e1090d490606691f2a04f0a443ca9026a42707ec909523f8bb2176c2a2523d88fa350291cc3c30ab6126491c8626a4771dc43ce52398f4a1dd4298501782f2405a91bc1bf1e8f139c2fc8f46a46b0a44303867e9dc30d14770437f85160dfa919d0c5057d48c630d82eea45f183c76e522d837e47f68fe8e669e9b0a447a68626a45719a48775229893e399a913c61907a6121a901c5f9240548961458264a447162c8ed5221832a137a90fc1bf243b0a4415c5193866e464a87fc3a121fd41861989060a43712545c75219887a171290bc1792375485619882a906ba0ca2909c61b230548462188ef8a41f0a1c129520d84de094a905c5fb15d1482638882daa40f116c0a584aca40b179475b52038aa61892900c6190a893da67b487bca3570e548d551ff9d4a05b419351fd85223d328fdc4990c4547e60b28488a3ef18542f651f59d4e0aec1488a14a3630cec8d851f38a9a189a8f8c14302bd3b967728628a3df15742b089d0a3db0cec83051eb868e3ff28f4c34f1ff9479e09b8322a3cb008c00f80de857b0a4415e51e38bde19ac32051e18bce15128efc455004d47761438258a3b7180c1a78648a3b304fc0ae51d7886616ca768ced11f7947561a587bb1d923ef28e9cea71dca1eea1d1c3a3072a14528e8c1b10352145a8e7c557238a46be8d787b6a39b127c59b4fa79f4e3b3a8e5ced30c913bd62c685571de947262ae85b4a38f1e7c31451c58bfe163432351c3936e0d3c4cc454d8a9a1e7a8e0c02705621e0622b85ec8347068c3c051bf8ac2451a8dec0a5091d41662f79058a37719bc27051b98bb219028bac3d322e941862f79060a36f0c8c7688f4aa36b424431351b386962a828d8c28504b144ee89d8e66a35f1e843dd51ad8b1a426a792c0531e4946ae0ed851aa3531c7473151a783b6145a8d2c06d0259468e1a98f4523433d6c32450818aa242027d5c09f1f553bc63018ef09f6307747d84f81816e3e023d6c0970f5941a62a89068a1f3154c87c51558bfe45528b2c4532059427e02a909e9f3b026c7ce44bd884a12f27b0c2691ec145262fd9148a29b160c8b2513da29a44f28cfc19109bd071601681c4a14b10bc85250958aa64252856c09900f93e1e33290ac84cb19bc7c3422184ca08823cbc0a10f2d1e3e014878ea0cb0d04832519d8aa241aa8cdc34f1dad3ade1988eb69b4b199c6d250318b0240c2858c66b21610be606c82f8a1eb198c87a4ecb8cc23b2a8c2c5a92309466602281e6a32f463c4105195828e12ba8c9c147232312b42f5832ca31f01cc03a8322a31b06fc11e518b8b0616043f351898aae18928c3c7a10c4946162bf884aa3070aa41755181862a3a428bfc3610cb136961b291048d4f1a9c00180111b4945f62f4854aa2f713bc2c08516a2f3042489a51779e12017a804c2311f2919e68048678a2eb185422984cb090d45ce332865a955f15742ab8aaea293125422584828c0b18142fd860117b92f3e2af85590ac62f3a68ac61b09da15120d1c1a31a291e060d18d1f0f0234820d1d149034545c62a8855f0aba2d1a59ecb4121262cf28b7c6b501d545b60cc826903dd45ae27c80269de717dc7798646a2d300e41fb8507075d450e1a1866f2285440600f91010542037a8b3c1a703f945961148252a2c7163432487b70e2a1dcc16d85d30a6541a6273906b0b1a41a287cc5f909ce43e431251398aa644e431244918bba1764248468d8d1a191a8b0c0a10e7d3f4604d802b1fa1457e23e80e8a2bb09e41bd47558bf61d5423f515b81363f460848fd0a2b31d3c2365157833207ba8aac58d0a61454e3448628a2a316341a7909aa29f17ec3134d0d87de0fec686513da27a38f42038e3ea27b0ff489e514d87ce0fcc1f88e44a297067c3d5514987e20fcc1f68e568db7098c36d5147a1221eea8a2cd1907c6344a8a1c5870c8145062fe8f331d9d44fe0a382a906511a4e3498f70a27b0ffc727513b8f3e1c1c76741a38346100c2028e4e8347392c2038e4c8343068c0d0867ea27319fc3ce513789da145a89ac2691e1516fe2df8640a1ef19c487b454d8e0e0afa2a4c54d0bc215226b6c1091ad944ce2fb8646a2630b5c1348f24a2230664888512f86963bb2896c707057144ae2738508a19b43343145129837e143a804c017000e4022893c5850a2944961d787370d214036806807ca247162475151218b1219027ddc2911f754206829906a9d7b3ddc1404e5d8c1642026fcc5ff0b1a3af2676cd03021633b26b9c10319d935ae6b98109021e35aa6b9cd73020a3632076c1f50d6a03b26f9ce531bee37cc2928df89ca7397472885271ca53976294852f1cb9447e1a78ed7223b0ddc88dc7330f79446619b814702b5445e38382baa22b0cc41c1511389da152a888c25d0f5519e633c81f0a21f179c2f581b2a21b031405d815aa2170e241f183c6a213066413581f09f5710dc7d5874aa20f00ec03751058c2e1962881c0530d55440622a90ff874617b287ecb6521fa17d422984c520be13140b5848aa1fb17ec5ac50fb85fa0e0287cc79f0ed2142287bc3310c8143d62d190f38c26195a750c6731d41) (ReplayFast.packedGroup 6 0x224a8e5c585226e13b40fd91cb03c23ee2960cf5f02bd4ac69a38b5ea397186c2a5503d8be216149c984ef20ae40f49908b5e89e71c1c95841d389e6074c28b4e9f82c2057405c8e9e9617012c06f4abd957a2c2a82fc16702b13e3e013814324e52e8e30e92c08c0b03447c741e58c0a2e8a0eac1e503a935ce1a591cb1e9535ae25f905e99c735ac67a8d7319c54e4e19b9042a72308c41bb538f8b3e15da6fdc2311f791e0630c87809b8b06b499a4dc38c7205826adc5850a2d013e06b804e9aaf05d41944d519aa237ec6ad82351b8935466a88231046e355a6a8cd510466370a9c6c34f0696248a9c5c34b063d4e261a389a4a66b15244bd8fa09aeb051499a4cef9aea33ba9c3c04d0a2942b601a90aca0270a8c1664d758b0a13bc82b93809adb0e540134cef8b0a404a672ccef1aea35b46724d8f815203a2677ccf719de043c6c74cf78206041467b43a18742107a384c709057107561a081d4827b04f40ad8165018d4e16301903e957b2af41a38a6ca7070d2c1bc538189de16149bfc57b03524db29bec41d2061345e1f28d16a6f74874790903ea6f3050425650b98bee42e476d534ba69636120eac1d526d24de29b0c61b26c617b29a4d34926c14de606a82cca6ef0d2c505537587264da29b9c58526d94dc617780c30bd94dbe30e8780a6db08b42bd44f18a2e17a427884f305a24dae06a8026a6d30a941538026a6c70aac9b1536782e604ca9b2c0ef02594d8e15680269ce317dc738468d8bee1a329b0ca7f06a628ba7a1cf4305d54d7e0b3935d82da056a7adc34b0c963d6c19048c3828206140ad48bb9176230a9adc3b10be20f7487293598c3a115c15685eca6a34d445e553578c3a3bba9aac0f705d14d4e06c82d2a3430d2c8d08320941f0d2c1a78a0ea6a3127c59d534ba69636729a7ce151c0a0dd46d9534d86960c7245bc347116d4d2e0828d088d4f015c3535349869e0d2c50d5347828212c29a2c7150f6d02ee05d80bd0bd94d0e0b4815aa6833d2c1a58ed0a67f0d3c4cd533d89de469e2c191a6a67742fc3dd53398182123299bc34b23594cd622d84ac974717e45d15333932e0d4c4d351afa35e44ca8d5c229266608a427785830af646ac20f53338686051c8c8933182ea0caa997c5831d4143560c890409177125425188ba91cb125425188e4974b064407b830321a92c8e0bc84e291a32344250849716452b9e48884971749230e573849711854cb62ae834f1ce54cae24a84a310f925ee30c854691df05ac09648d191a2124c477488792f6125c4435329891a05cc24353278bee17ec5d353258bee17f453553238aa615745005321828e12c298fc19109c54c760c484e293a7281c2af89d2a637086c84b821497b315545ec5319a4f2188a87dc67303260cdc1ae90faa62f0c1c814531581ca366a896c1bf22594c4e1a7837685370a6c7875311828e1e32844c4bf21114c3e4c881bf140d4c3688d8648a6170d3c7b491daa613183483b5217896a485a983c33706da4aaa829d0530a1545ae30c85ed09ee45aa982c337255704fc19444f989f24aaa981c14706514c0630080e523361d6e3ad8480a36b17dc8da52ff85fa0dfe338837e8edf0a443b752fd8bf617f452652fb839a077401352f98c3607ec27b92f787a2152a97ac2910c061de2979c31120514bc61e98410a5df1bcc396528f8aba4a3a976c17521e94bae05285af04c23be2813c5fd204d4ba6251849511cd4b9e79082baa1a7434c3c352538576494c24052e581221d7c25c52e3899a4222970c291019a0aea96bc1bf25ad4b7e09b815a9f6701247d952dd861e18c2945d19b1da648723b7c1bf25151be60df9129047a1be43b747318e620dda96dd06d05754b661468216a4eb051c93a52d78522420296ac30f1d1d4b4e7f583dca5a3056c0ae92cf8086037a738ce710c4d1cc63438730a59b030c07f52cb8c261962964c45523ed4b1e1869064a58b0c248325019861e4062961c1df0a314b0622a85eca57f03740f282d0a57b011c0af52bba1ca145295cc3050c614ade100854aa56b09e42da47718ee21e1a959c27704e20242958c0cd057d4abe06688d8a52f186494b52ad87a6105a955c1f90a954aa62a592a784061052952c3d324014a8e25a865aa5430a4416e529f8c364a5a94ec585226d4a6e2c584b522654a662c2851ca52f0f4c2a552658c2a499294ac08102bd4a4e00e8025076d4a460f0851ca51f09e43424b39967223fa946c49f0946232a945cf9905714a263018648a50f1a242364b3989422ce28b1c60322c54a160f49282a2a7454c2365283852217f416d527da4e20c9a93dd27d24f54a060c7927f82b605ac097527d892a127c58e527b9672124c5ca52798bee17f42fc8a688a3713cc0e7851aa4ef0e041058382a4eb0cdc194816702b549ce1949271855e0ac4013526f8c4e17f42fd8a22a40b4814932526d84f20dda935c1e10a3149a631b8658a4cf0c9c2b885eca4cb199c1b0865aa4c717ac2f1836b05d949862f882af09e617b292fc61b03f613b42a3511da23a192292ed0870f75496e2c685570b6549661eb854aa4af476c1a7911ca1db0aa41b58328a11f06fc847846b21d949560df855d225b17dc89652538e0e1d5a928c279037e3eea772cee5057d44b63dd8e7b9cf61e7c2e9912ca11f06fc2ae908f2252))) (q (q (ReplayFast.packedGroup 6 0x452406680e11cee21ea175c4f90c1625bc07889630bf60bec48d82eb12a615842ad89690a9a25aa175c60b12de03c44b1924710f60bac4a38e6b0f521ccc4b391cb04de0dec0bc9040a397259c75ec57f04c93ad604e8ebd00c11f66305896f01e2258c43d82fb123613e42fd924085d70bec48d860b12de472c27c80f112c60bac4b485f10b0a449c824851d0bce17a42f081b5229e1e7c3838f4b12723ad41af926685d70a2c17d891b0c1625bc923887b01e2258c2a9896b1cd61e7c38387d912520bf40fd861b25f2086c10a803f036a4d8c7a582eb06ba24e23ecc60b12de154c17d891b2546070c0dd850301e2258c07282fb12360a44305896f09f217ec3ed87d91cd642dc3ce871105be09a40f886dd204e113c228867aa5470bec48d84f90c1647f44b75247a39601b49ff8966a397182c4b783a709f203c44b182fb12361a2443d90d512cd1a2622580cd08da1a248a74f4d8896409c28191fc9af3063c19e92f289f303c44b1860b092a25ba078c60b12de13e42f0861912d6154c2ad855712d2254c4b68585275a145c6bc84a312ce21ec132806d01e2082c76fc18d026535e6305896f09f218644b5855312d217842ab896d0b0a145c0da861d125217d417d8f4d123513e6305896f09f2254c24f8d789b0350149b193569af313e417d891b0c1625bc4a9856312da15844b4855b12d64bb44b885f70a9b4a740da92471e9a472c49444f98c1625bc2a6896d0aae25ac1e9855d12d213b42a584f9254e146227cc60b12de15344b6855712d60f4c2ae896909da13e42f890e508af115c99c85ec8a9b182c4b792a312d6154c4b4854d12ce01b42c2924927fe439422b80f1098e122a2a6cedf0c1625bc951896b0bf2154c4b485f10b0a492417d891b10f6128c066854d21ca35e427780ba9af33a242c292491b024b9c6bc851104164d6c2e58671062d4b9e0da917a8a9b0bec48d887b019a182c4b784a30b0a153428e4edf8c1625bc951896b0aa625a42c292491dbe21ec305896f0946182c4b7855312d2161497389669dbf01b420a90e508ae3b7a973c43d04ca105c103821127914a8e1e992a30bce121c2668964a5470f4c2cf8544a07f44cc9a282dea03301340f3460b8c16258c83c89668c17406417d891b08960c54182887b1252033424b80e50522182481f82bb12e21c1430586610e223b0c16e92a3090140fe1488315062621ec4a380e525ce40fa80cce910cd6259a17dc2fb12de0c3c7f08969203219a44b685511d2625aa80cc2fb12de0c3c7484fe1861e077c80c82cb0c7e18e47f08516a03317942f4862f0c6e145a17dd40305f624a480c89690aba15844b68953262e251ca039412a82b0e4c1de541392ce10f4337857f0b89501e2c585a312e20d3ca038e70a62f0ce498b830702ce0dfaa08c33305a1501e24a84a312ce258c43d843d00da4ab280cc2fb125217cc0ef84ed0a324a7428b83a712da18fc2b1895307660ec49b482cb05a20c34064887b0946399c3cf874f08da112422585ed0c32258a76fc0f109190beea08896f05f6184431786391fbe3b7c024940712da0a8480c89690abe15444a9896b25f207ec97d8f8105dd5046a079403a80625aaa07c2f7281b0a84a05c61b1e8707ec7a1540983be13b4165863f0a2d501e17d862ca80b13dc1ea854aa807154c4b4940183be45ea9ffc43d083142be857864a90ff128c43f4887a656221a9fec4b902721b0c3ae53fb8b1a155c860476b8b661dac28453f98b1a46743b591c8a7ef07ec9fac61b27e713d42a353f186c60df29f7c34503d20baa9f6c7750f714f7e19c93dea7d710742554efb86aa3bea9f4c45709194f9e1e984889e5346b4794919ca7cb150420a53e39cc208529f0c2f51dbd4f7e17a8fde9df702942128efaa7bb0cec144867107054f6e0268d6c9ff7132c7fd5273a4e602fc013537b8c064dea762c6031d8a3b5a7bdc0511ef5442e216910aa7b310a41c883c69fb70ff47ed41b1845a06c42ba4d69821e04246b453d789de15da9eac5a10b8d4f0e9e1872ca7a716842bb53d19bca0b5c70a52a3868a4a8a9e7c09d00c14f362fd8eea86930d241bb53cb89ea405232ac5e50bc6051c81583370ca94f2670d85291bc94f1e0a393c5866e0ca29e1c71d27830a4c18f5085a10a18929dfc10306f14ef6082810319f14eee149867ea7730a641a382daa76f161c33882890b8d404619a9010a76b4054114924ca02b160c80a50698bfe41a29c7c57f271d4d4e1a09352a62f0ce498b52bf86824afa8a6c3352299074e2c481d2a0270ccc809513180aa44c278dc0731e351a4e04d8692a7670fe4017805ea14701cc85153b1807a01ba831c33f20c54ebe33284dea5db4bb438c53ad8a2a492487253ab80da110a9d4c33f0c810ede02583b6a03b407431252dba5b64e0a935c2ad055613b497c90e524d64d8a848d09121d54e9e1a5911c9a2f44f46888d171a410bb6176820105e54dbe9b1936ea09703bc177502d81ee40b42f5904aa07b080c1774fe58b0a17c481e834303b60a1c28e851704b217a42f08fe4a74b13b49d1c61b03f649629d0c33d032640a2249cba909262d3a9cfc34b135133ae087810319d54e7617481ff0a2e17a42f082eca73707dc0d9503da07a33ba9ccc49f092a2c929cbc53f0bd94e5625a84dea64305cc26f48938696) (ReplayFast.packedGroup 6 0x7d435b8eff22ae52ca0facff11a7d03b602982d701da3cbc79b86df002607d2076c00d001e03b28dec5af2379123e212848e8dc334cc1008d2a81d71b8474d80eb01d20b5c83f816d1a6952cea4d8d2aa963097c39a4f079e0e07ca83ecf6520f952be01694a8a47b05d491e54ad802607baa55c4771a7d52a604f8060a94f34c4a52c2111a65528e05285b10875528611882808de3099c11186f10b35527e0b18d28a93b01d48a54fe784621e0a661c5271fce330aa4dc20f1a653f9e001800f1fcd3c2e6928d951e15526619b81609f933f240f8538d840234ca9a4cf9503030dd40c0528d849a3fca59cd28d167136ce2c3828728dd36360408158945728ac55c834714d1285e5328b01068e2ad24a8c95114520d4c53c4951869e0d2c50a493594560d3c1a58a16924b3634492893506a625426c6d38d12660d1c4a148b7912622dc46248a7a2ce0872449c893114d33d66d98cf5021a363255ed3491579525e7338a64848f091c513835314ed359e0868113022a359aa4ac33523fd524e5f6837517e1524618d8224a91f02847fa548d88ee03aaa45ccd9198214bc63c5489809a0ef2a43c047289f17c4a274f918be200747c84cc384d61a8a63dccbf08ce309263acc750a4e14a46614c7598f6149463a48958b3e4fca449c8931129090e2f786690afe090c3204d8f836a4532121c66904863b1a123c34b069e284a121cd8f0afe19a42f0844109ae3a440b784c3048615ec20f8023003e429c0ac82c7062a037a121cd8f08821784261857f048e170c1218575083e009419b822ca30319a48c05377869e4dda741caa314a60d1c5744247868619a42bf8d8f08823a442e386110c1a39842f085ef062a15cc2bf9393048e4db474182169b1f05a4a438d8f1621521e334857f0b8a167ca4383db090a3b1aa43c57f0cd2172c0d182111d21392e1fb8e4aa90b415c1da548385160872a40c1fb043551fe13c8ed89d93399c7648e6295cb2b948cd52dd8c1a4b72a3ec2870b8d51ee2f285e90a894b6e14992da9a3714a468d517d8bca45f2a3ccd2b0a0e34daa3bc66121dd51d62f585e5090d51ce198832aa8e33cd49e054038c2613d4a014ea583ae4d4a158c58720b1052e011822905623f04752814b083d51be19f81d704a54c361a5930d2705519e5ff9467199951b625f84daa8d718d431d85caa8d3154c485546787da3302a32c5f10be6518e99189f90aae27eaa30c09f013a3252799c5fd1e664872a2fc5d3057151760a39214a8b7029413f5459a8563e1aa2bc19309bd51562d38576a8a70dbc7ee4f039e061422a28c3b51971513e1ca83bca89b0ff42018cb4a8970ff465c544984ba07c2a23c423086d51161f883b51965510e1da8c9ea88310847d5543f881232e291ac4e72469403604c900d27b14ece04f93b2a87b13248b9543b8c6a18ec2e3543982ea137aa1bc5f1076950d638e8f44a86718d498e5429a85650a2a18c041077550be1da8bf2a85b128c467855d119950ae2ec85dd02d2059424554298c6a131c26f541f8be2128ca129045283e240ca13c5571209509625194230aa623e2a11c4a311f5507e2ae8553283d508625188fca83f128c48550458c6a10f48229040a83b128c474541b8c360bcaa0cc583282f13d42bb520582d2058c902520d868e398c1bb821f2419504e05d8026a01f199c19d8365201d436e1bb858b21b5501e0df82faa40313d41e985a52401500e2d28544a6df4dbc01353d7842a085c03683169aaf05bc6ab53c98c2616942a3538f80a2027412d8090a6b70cdc19682c30562037a78fc37504be3c7a9abc63f02b93dd67ba8f708eb718043ad864aa6730d4c14c831ca5e713d49c74fdf85ee3f7a6fcc5511bf14ae62cf9000a54f0564853815a974318f40ad490d9742125c48652a384d207ca933c25d0a520042515cb0514f60d4c5155125805e0e2c892924781260182920c0a30d593b6673183471db146ce17e81fb0429446e33383670cb5421638a875905ba17542414ae5a236438236ccae523662e9a2dcd0850b711a8636c86a08e0300b402f418183021b443804ced99da04540848d9aa39702bc0745149815e04e27bbc33d02b906be0d7822c9eeb3ddc13f46798a5219e26b4c4091ee90f261c88429079133ae014805e863f0a6418f4ce19ad233ac67046e79a6234ac3738d2e9e473c8c07351098d52138a829c611257139ee1a1858323c5363e33584e292db05940ad496987360f723a0c52722121b943be856480231d041e48011002e1eaa4b1c585209123be2c093d68fb3014c02a82de8427441c109467d8d6619f42278d8e8d131304256460b823e153605b80fe89f3033488b437b81ee04ca17dc2fb0b9a414a17dce7b0c490bae2fc8f8281e3182c4b782eb12da15742b1855712d2254c4b585f109da03c428c81b5039e078417d892903f6186c97c926b004e4dc418187d885f7182c4b782eb12da15744b4855712d603c42768519036a13e417d91fd123503c6305896f05d625b42ae89690aae25ac276856312a613e407889630bf60bec48d83a707660dec494868910f601b44b38191052247f477481b50192145c31f88ef25290dee07889630c1625bc175896d0ac6254c2ae896908960e9c2ab896b09da17c427c82fb123607ec30d926b0a960f042f6914f0f3e1e743a78ec308da)) (q (ReplayFast.packedGroup 6 0xe2c21b87490e8a106a09dc0111a72001469683d907b6416c00f839d08de34ec0378077020203d469291311a6a05b40ba84b3161d03ae07580051a5a09a40f68d351b2a39d418d40eb9a7e0d646a18cc300061b9a044c07500ee1674697401181d6001c69e80111a4a05940b98d411a7e137404483e908e6232c07a8b1c81d7001c69e8423002234940b58d2700e60014696805502ca34a405181711a6a09a4048875f1e5e3cb40b98d4107be123c2d48d3f08e612f41e690a50c86147c2d38d448113004469281711a6a001c69e84230dc1004669f80071a7a108c0028d2d08ee004469481f502c6059c66d8d271a6a027c3c94011800e34f41f484230146004435c805d8e9a10da008c10b000a34b4a468f750d81001e0088d31000e529466d40119a86001c66d94b31a520014696825d014201741ef840d081e34fc69c8d370a520e2400881f3085a1b946a0874302e60f2c23b8d2480bb110c0038cdb296634a405080051a5a09746a180550b52526c695805d03320224354806f28f24a6400f883b01d61bfc37d86df0e6a07c40f9851f1d0a34e2075cd290f2e34d40b6815881130014696800719b6350ca4d8d2b033209bc10a94b31a52028412e80550202048469f8d2501121bfc3cb8d3502da05d46938d4100e611d479780eb03e610ac0f88d391a76147c82d4089800a34b412e86b30dbe07bc0f882d70a3e14a469a8d3902da0f6c83f846f01d101766a1800719b60174044929d1a7e3a241f78d388113010469f83ef077634e202ecd431a6e0fec69f40079a8600146968089013634a40b2816302ce34946938d3505ae0d643d98f610d6e3a6c0038eff0d2a017428f92a2811302240028d2d027634e429483f3002209a469a8d951eea39d6784806482770d6409d4d9582ce05c469481091a4904ee09d8d3b00ee022469f8cc3800a34b43538d41080e01943478f390d5e427c69a817102da349423a907f01d104ee0028d2d011204ec1ef84091a6e00bc6618d450dce34ce13185731a5d1b9e1ac80051a5a015477b80731a4e05ac0b686e6998709ac661413b87360014696905b1d3a147c09d8d37005e0ffc030868f1e261b6c697872789ea15cc2a3413ba0b6110c2bf84f52909022604487271a8a1a9c6a0842d085634e469d813b07be416c2cf844282771c9c6a280890d4e35042168d3902761a3c1ac80648d4f0014696817302ea05a469286a71a691c9e044808f000a34b42188d4102e605d4373cf0b1a6907ce04780051a5a14a421681f31a8205cc0ba8d250d830b5c69a413b9e261abc04780051a5a04ec28f86db03e207cc69780130d82349416b8d3502ce05d469494b51a811b060b98d41085616762b98d3a82771abc79e8089000a34b42ce8d35027635040b981691a4a1a9e8bc8d288b3b059c0b8816d02ea34a4692907f1a823de4215846f12d234ea09dc089011e0014696842b1a763c2c0b58d270ae634bc0cf9490800b16741ac86a7000a028404e80879a5252cc66d40059eda34cc104820119b6350c69580511b2a1b9c34b8d410e063e5c69a825f214234ec0028d2502ca34a41ba90091e7e34bc2b98d44800b34cc1048f971a6a097c66d8d950d2e1c0c6a186e71a821c9c1008d2b1eda1b043578087000a35146948163027641fc13f915f046234e473a8d2e9f2f3db4357872702e205b47ba8d2520fe34e404380e91a8a48f4841413b82ca058c0b387b31a4a349c83f8d35068e04ea7bac17102da05d4692907f22be35027b6c68f1b2a167279fc2611ed936566a186a7013a01942038d3e8e4f4e34393405d80ba018c04f83ff07e634f469b8e891a711c9e69587270d4d1ece0b281631a4a3e8c69347279fe2336c01682d5013a017434786af063634cc1728d431a4a3cfc002949f1a4d0c6e0b3817102da34a418d8d248dcf05cc0ba81691a4a001469446e19a7e0d6466d94b31a52042c6928d3302d608241088d271a5a34c4039805506ea0284a588f9686b334fc6ca811502ca34a2043c35902ce34a404381090b3b3fc466d43599fe2336c2ce80731a4e058c694810906b1167666d8d3504da1b840848d331a52081410081691a62350c6958d41013a16b401684310c8a440c7bd876107e60ffc202859d1a7234dc69e851f1d111b8666d8d3504da0d64694816302d2349c6a084310dce00b469581ff0dc2027469846e782d23504218826d00a63bdc04e86a78e4e34c21acc0051a85021e7f881751a8210c40b68d2719b6026c04390a2800b1c9c002431b8f66349a002d4b71a8a336c04d8d351a62097c1ba8f7505aa0d640028643070a1c0c8028f9505060c6411785a9035a169c6978541063634e43738d270d4e05bc6a04f7599b634d41ba825f01364e34695802d1eea08c46978e751cc234e428f8573201634eaa5bccdb013634d43938d310b5a1e5c37f938d1e723dc46954727840a34ca1acc09b06ea1c9c1ac46a781360fcc23e842d0d4e097c0ff8d309edb16b414146e180e61b847b6408799b6021c13682611a6a34c40b3817102da05d46948d2520fe350408481ff1a5600b402e868f0d5e52d6a558f78a147428ca55c4751a7d48f6a558541247a34e2a55c46f004a0f74a558d388dc300b437054b383ea3fc61048d3283eb07d46964f37871645a20fac1671a6a0594134816902c634946a082d720fe) (ReplayFast.packedGroup 6 0x232446848a7914e086a86fc09502fd434620690bea187007c01180ff079e01ba85fc12727613fe635986df295a3fe27acc10b1eb1429632290c287730e4c1dc459184ea16442da50a3868e41ca850c71505b5425617e8d3f8cce34fa845c6e9063936962f890d08b47168c6d25087862a3a4a7d6c4191f5a105a158c343056141fe335862ea0e70a6485e505f82ea22da81dd0870c4940be06492dea05318641e991e0a04b16347394e9f9d3e09622dbc6491d7616da77bc58d0bfe3bda803c3150c6540162f891209fe3127498a4fc5a7721e0c7314faf9ea64e0a0c0c0a103013e5e22184da9f1706fc8404f798dba1a747c94f75899e446a266c4cd26f13dc62d290010afa160c0d64f6d866e051c94a4f61866e41621ebc01f07ad3cfe06082b29e4b0cec1bf8167205123c625188f09e47139c8e293ed22a93c2e2d385749e1319cc81d4ef7a1a616ca3b5c58d0ed5232624f84a3092a2322374c0750dd13bbe2c691ad27da14ca16fc0e505bd3b5611581b29da716947654e9d8602251274dc2cb0bca18ba69fcd3f0cb53a1676a82da8a3b160428e4e7585321e526cac4cb22c93516343870a8a1706fc3b4870728be142a272c4e50b9a433c2bb4797a17e3b6a0c0c1810f2d17062af855d169d16f62e085bd0c81350e2f482ad055643948934d418cd251f269fc66702d20e0269ec5a11b4934ee1a38353159934e60ae804302b534de024804502bd34d680393d89a6702f48ef4bd986062f62698c3351a5f08a48ff4d2d8b0647b2695c66f20b92f6630c81fb1dde4d5407b85eb02ea122a511ca0f14452f3e2bf858305190f2e1e58bcf17b215842ad8bcc97b32f3c5ec8bd29a53130c9bc4bd989fe2f3c5ec4d278aba39ca692c30d26a5293606e8a4c99eb161c0ec91dc99db168432c4cdba75a492481190e52521330e90e8ed323b52e362cf93ca97130cfc9b482d095bf2d7c3c8cadf0f2217d433284c90cad2cf61a1815a8f231e4456fc5f716d11cc639885b494ab0cfc0eb8fde8f232e242d18b3d14aa1e445af4a4d83c60d623c8c5fd0f22293451f84c521762b42526c7910bf617f45268adf06ca22dc2fd85fd05fa29323c8c58b0bf617f42fa8b8d086616cc3c88733287a330c80b8f8699870dbc5264b8d8992422a5c4c5f9175a17e42fe8a590bf62e3252ac5fb0bf217f452a8b3d0b46330a52ac5fb0bf217f42fa855d0ac6330c66d8b27171229545d583d303f6444a66dc5f50ac617f4264917306de05c497e93e71469330e52c8bad171b514c5c64b3da1fa2eba58ec4a3092e2e5247fc3310701232e97488fe916f19cc19e902e915301c412d82331df11dae2a884e70ed5224e131949c8dc333b467a46a78be64ea2351c58b11dd16262f185e50b121a9c3708b5f0d46125476d879d1cda224c76b83531525224e25a8b5f0bc612b409b85890dc2179435386a31526125476d94350f3d1a8e19b86a29077160411590e51fad1ece0508ef88f5f1254313479385ba11d476b4745a6723ebc7a246c5815e1b12373c3530532039424e90b88dc318645a946c18b065064129858b21bd1a9e30d8a408d47355c815459d852213e43cf8e6a8b13184c5b945438b0608a42bd453b8b12076c89b4539884a1cd225ec33d2049060e05081828967224c45b834f06a622a2247c33d07050ede1c983b6885705b482f441b8b860a321e6c33927c10f2e59e909522e22d2a1acc2a32821039e0738f091ee10c6e0d3907c83eb00bc1fc94a883e7096ca50418384c23cba09dc25d08460fac29494a30e963cb436f8fc481db160c12c40eb87e641ca044ce7501d1021e29d85430bd9017e29c93968023195c2f08574800f026c08a805e800b0b5c8b792a28007001469680071a7a021c0758cdb296634a40018d4102e605d40b78d251a6a41fc16b8089000635040b98d2501d6336ca59813b1a51000e0758cdb00060f7c0038d3d0022040403780411a6e0fdc6a14011800e34f40758cdb296634a42128087000a34b402a80111a4a05c40b58d351a4e09a403980910da207d40c14011800e34f4212800307be021c0088d39000a34b4076816d1a6a09a416b81f30a3e0f6c82d846f1a7601dc79240ed81d6336c0028d2d01da0974a5340ed9a4e001c69e8425010e428a075c003000e34f42018d3e8007001c69e8087000610946a080eb0d4e336a075cd3f000a34b40038d3d000610946a081751a6a05cc69282d702d234a40b7907f010e042c044c1f51e45000e0038d3d010e03ac69480031a6a05c40b681751a4a41fc6a0813b1eb234fa001c0071a7a021c044800319b603b40758d29000a34b402a826901221b440fa86e1030507d61ba94a683e7001469680071a7a021c07682691f1504ee0858d3e81db001c69e8087000a34b4039808b1a4e05ac0b6816f1a4a34d46a094ab01d9000e0758d29000e34f404380051a5a04ec0398003001a349c0b5816d1a4a34d408491771ff104ee0038d3d010e02240028d2d0d4609a469a817102da36546928d2720fe1ebc03240eb800e34f40438089000a34b40fa816302ce336c6938d3500e609a43514087813e028c04340898a3e004469c80051a5a03ac66d813b0816350c69b85271a8a02240088d39000a34b402a81f312d211bc18d80910ebe3abc26684b91a810c6e0028d331a5907ce0038d3d1a76)))) (q (q (q (ReplayFast.packedGroup 6 0x170451b85f706a61b8ca1684a301b20c344ac837129a608fc2ae91cc92b3119c6bf46e38b8228dc37183ca847f53441a98341167e2564466818f01b234940b0815b036a01e409b8f450e421c8c37b87bd047e16b4324489386a60a642fb8e0f1cce47ac3cf879d0f523bc438e87110e6610c499c82db1eba02844494d8386822c3c77a8d8329a6535459c818f01b20c24a6bc1611e0204d26c1cef521ea34ec1b884a3076a231c06c846708ca360a77aca8321ea3bd458d8a3306a64bac5884ef5950643d469d8b17163643ac77a879f0f3a1ea438e87110e6617dc55f8a3326724c4c9dc82790f055356a698ea51671534e82f9177061212fc46454d1860e3a9486e81d7050a0374037821c8dc7180c1a982990a3e189c85b879f0f3a1c74388831f063a0b6c05786e30db54dde2518896a0bf417c8bb52eba86a451a51cc58b1d2d28de51c8a36969b02bc9fe45c1a1ea2d0c2e08b4ca4ff064493f4d3ba5d6287c9758d3b14dd4bae975834726ee28f20d7c5a10afe06ba676cced1eae1794a67c16f06513f56264919e835f06bc7ea54cd9fb2428aa65c6130b4a197aa1ec16d2879532619e9094a4a7182492954c79396501c4ab54c5830a04d2a61c06f043125b60b5896c939f3d1c4e754c1830e123aa5fc4c922ed52d60da906aa91b0cdc69552c989f64b228cac4c1293546467cd9014a1eb2c4487a8337161e130432a8147232a52348c850f59cba43d232bc5a10cc63d5c32b85e3227305b425650f596222c4ca5a8b0f098243d454194b3297a2c645868b151466112c89c54bd88a634a2a5dc5f306824172a5cc5a1098241ec7ab85e302da1a2284ac617212952de22f8e74a96b2c3c58884c10cca3e5aa59c6172921406e732915d0866406aa58d22b124d52be9158a0aa95b17a415294ab845a45929f0c66327c1529e10f8576a94b0d1c7dd54a18aba2cb284ac365212928e651c855d1475527e564855d15950e860fd9170836348ac51941af83620e840d74d418b0e35027eacfd528be459289cc5f909ce0a6489c40118afe168433180110aea05d42f08ceca3af162c8eb901e9ee3500c8b88eaf1ee14cc619a9330a49b08a49268542a9370ccc0a3949b205603749e9549d8f124ad2765cecb0ada0caa9f5cdbd27d6009aa4dc35905460ccc0a38d3720664a52826c337209952462609172a91b15cc83d547d8b4a4f2a83dc4c120f551e60e692fb09f64e82a2fc4fb083d1a8e10f86a2a71b15fc9c650f38b4a43ca9d7c4c1275d515e2c186409eab13d42d285770c6e43ca073c09d01cd08860198235033601ec7aa8220a6d703749b552198cde48621dfc671077d514e0668eeaa86b12d48bb4db9821236e2a09c5830aed494e072829124a550463378da4a27f0cdc89f54058522180c1a791db0f6a1edc98587070e2a3d3c16e5391868e4e4473153ed8686094a965c66525954f460da83589b374f446cd53e785464c0a9f0c5870d4d4f5627385510a114f4e2f58dbd065b08ac19652bd80964af2998c229266134fe1b38d3ea79306bc2bd52618be249848e050558b0a19a482a4975892a25d29e1c02320e23ec47ef4e138b5616c47094e4f8c6a136a725c3e51c950f867228e4f07c2395a6a5c07100ee352a253c4a70741294e2fd8a52a75b161c132536f86a629f271acba326dd232e58e88ca9c5b38b423e84751c5538b671684771c694ea61e8947aa74317b46dec45b1b794e6e0c88b3c9b7b1164013443b884e16bc21d4db99b7a36e42978daea2e719948b9939782ce137a6c7c26f1b1d4e3e7348bc69ff30b5c7ca825f1ff21bfa111c19f04c6088a8dec58309fa089c2bb4089821a022286ec33f21b9031e22d80c69d2f3a5c4bd473580e61cd2737c4752395396658a83ad16e9383e7338e6f23b52f7e01e941294a301041de48a5892a27b244dca51114a125444d4a51892e128c5284bdd884e46f25ebce590b5a383a4c8cbdd17be15445eb498d931a26442a88988a71b198c9ea5389845223ba838c2f720e14dc618393a09ed33da48d6536d8bca17a42a35355844e13f49cd5315844e06ca97ec22709fa06ca742ce8506f1445e2e89116a5d74ddc54752e98b4a4002859c34b1ea53cae9e183788d6f17f41a3829921660aec77387050e0e1c4479a872d25060c7c1bc837704ba02bc08580a101d21ad435b85571e5533760858cdc9ea70de47a987baa5bf087ca0c50cba1961cb295dc3cb1c454ae60e581d9004d4a8e2a083d9087a169a94ec3df00c13e1e30a84c50cb6059c7c3529182f24e524cac34f069626524dad38913691ec63d88704a48f114c24551ef868e0c7a4e9d1ef13a535de6bb93bd1b2148f62f482ad25753ebe7d78edaa473162c910c26f0b8d285e10482f292a3254450b51ff86964f0235ac31f063a472c35a86daa3db0d4c76b4a538bfa17dc52951e18ac22efa7b8c4f51ee13c8e2a88f22a3bf01d49c74065813a01928eec405295d45e63399220a2ef19cca2b4ced8cc633b2752c30d1d49403e17e900ea2e313d49e44ceb812633aa8b7c029248d442e30c940488e711cc88551658afe4f4a0f2c62103c93f5e2c08fd6a2bf15fc95c51018c3a4402278c34109e13e3e19b8f8ea2630ab49b851218afe4db288dc42725d5440e2fd92389f0302748054cf780363e02468c10719ed07962fb81e49193) (ReplayFast.packedGroup 6 0x170607983cd83f6186c44a41358dfe0a02079c621026a03cc1e683cb0b8218742ae8553174a27344858bdb094617dc47e932328ca0a8417b834120e23fa49e18fb122023fdc5dc45c1826a0f342a9855d17850f3631080f3026a15845ec855d1dea170446785f70c42128c47e940f13a503ce3108ead01e622dc1e640f3879a04d42ae8561119a2c8407988ed09461574476940f13d6274447ec0cd11f9274687e932691fb189c8f98ee90f3e141c2ea9158919b23f44668135281e15744ef48cd826a12540fd855d119a230422580cd0bf6453c3cf874f13a1233630d914f0f521ccc3cf874f0e0e1e742fd855d089623344e880c9019a22d447a89b113eb405c88c49d1955e47ca47ec3cd01e604d42b089d0919b3d2c28193ba879b04d42a9855d178604d42ae8561166e04d446689fb150e157417e861b03f64be41e68b350bee27d447e8d8315512a1e4fd88cd03f604d42ae8af5026a157430d8a870b164fca557c50708d92a1e5438e71068a0d2c4d88aa893f723344fd4a879726127447e49fb826a1574a0781fb0c362f2486b89f517262aa447e85fb1b0523366c08b96826b04d45b58621150e0f2c4668bcd174a24142fc861d155e27ec150834120e203547ef80dd20712a1e7ea88cd167e04d45b5940f13f6127c0338905019a2a1c5ea85f7155f360c5da908915612a1e7ee90fd06d63bac55840678606064403348cd96d622dc46649cd898a45ca466c8cd0aae2dac09a86211dbe240c57d8bb30aae1874a48908917a22abc2518ac4919b18845b581350ac63b7c7ea85c1119a17dca0789cd1b062ca48448a869fab04d477ac4f51de93b7e07b8bd907960c0c0368ede93f301b418189f9043241f40138feb082923fe1ae88fe9e9b130c26f4b97a5f207ec30d830300da520410c8f4d13f30ab482547a79e9641b47ae413596d604d43d394b317691e9e3d3855716d604d4a598bb2826b1e9c31083cb16d62ddc2ab8b9717a222dc2ab8bb30aae2bec09a8903093a2b147ea41358aae2bec17c8191060601b44fc8135019212549e68fd59e363bc455747a796ee2dac3d38b1f8312199426484de916719947ea47a796d622cc45b8ad50946503c0fd861b16f61e9c4d883451e3526c6154909327891e9e2518ac51db61ea439987a70d7a1e74761879f0e9e17dc2b1882113622a7c06684f908963c6c75f91f308da0a3c1a2835100720bcc0708481023212dc7bd4ac586963c6a459cb6b116622de17e8363116d22ce2b18b6b11662b1407988be91672c7c48488e9092a3c6c1a2834b116644fc4794b1f8ac62dac310830301e6170458f84951e360d141a59213150d03ce181819100da03cc09950d785520cdc876836b212705ac179509186d644fa81cc5f328f22ed281bc145018d3ebe17b8f429de30d1489f4d8185fe3bc2033c1fb0c3603dc6c080d700ce04aa7a6d2b905193c6e76d87a90e6639c4784c5ad06ed2cd61ae82fd24250f3615083cd166a02dc1774ef583f64a7a778c1fb06c603cc1744b35a5f64f7a599c335276925764ae8b1313a3157458b445588aa45aa4aecb3316261b8c7788b3512ba44b44e84b359de21b8c5998b13106e2cd4a634ef196222ccc56188371e12064c9888b0e966b064c33985f725d6138c1a28433091e09bc2dc4b33906e1b8c5888285091e0d149754b318622417a58dc311146d20de58d8b130dc628cc561883716661574a4f8b311db6473424a908916412cce0a383370f762cc456489b724aa2514599834504520caa599c7bb0f3a39b473991ad0b164f2c5634b318f3a39b40a38337233612d481585eb2606059c592cd3927a520dea508ac10f761e743888e6d0bfa0d3c8ed919b08622cb44e4883722a23ccc342928304fa444258dcac3066e2c6c5874a4d85462934819814323212c6e9f3817529352b0e0718b18912f167c824423f897e491a071cb1101c608fc44b8ac3150635e458d88c9098f131c8bb4b1ba86a3bc2561d0f5151e35e44698ac305324dc44ea859d019a2c9459882bb1ad61c1409b9470912f038c11f90f5112e282a561c3450516123a44bca3d1af217dc44b93711331256620e857481c728cc87a8d3b06e208fc3718a831dea2ccc0718ac292af036459a40e381c62ce493d89591396255c3da90391635255e383871d243e3d2c99c8957036a087c2c38343241d256607180d912b12cd6186812e96370a642fe87130f3e1ed49dc82dd240619240f480e114722cd24acc30d12b1038e14c8e671de2383c85b8b1b0f3e10c437380e30e3a4ff49c54ef5950608fc87a8d3b14661b8c5898abf0cde0a642fe8ef50202064458d849509be12d48a3864b1d8a154c3da87b70e3a1c5435a93b896370a647338ef11c1e3ebc85b879f0f5210c438e873326724e2c7ae825b16353bd677a84a3118d3bd63378ef125223eba6c1c4a328a5225e9bb9453112d35fe96f8fbc9637028478d448f8ce6064c247423f847e2c6251bc67321ad08fe541823f0dc62c4c5198b0f146e274c849855d163650b424a91cd164212fc221903696370d4c14c85f70c4e3ba485c879f0f3a033438e87111e9a1ad49414a378dc60a6451b85f708ce3b9c4e34a3786a617dc87590910f3e1e7425a871d0e223d1499c8137095a112473a84e7138e48b43c192828dc743d458d423f96322c3c87a8a831b06)) (q (ReplayFast.packedGroup 6 0x8f2988c4b50ea94c0e1a991aca48312545ce48d5a6be3e3a41ec49511a9017641e805d24810f561ea9328a19b033486652ff9e9e4e12816d1eb205936362f28f41079e4da209ec2870b0e04f25e4c16b0a9a05946c642138be62f2209ec25304b2398410940c181fe030409e4fdb81263f6a4aec62112b9038e31080e28877029421d524d866a49325a1d0f51685352e0398d4a8f2718043c9467d816219f2454c09711512f761308bdca10b18248424fdb806a3f6a33cc3f30cf12436050934889d323ac48641d583aa3bd21d4c3a909d21422456c495094622b297cc3a50bc6152a975c8cb1c45194e0c4815a8ca319443298176a5c7011c96052df9192388a95fc34f1c2d2d565218b5501ca236a94fd2e3161d4a0622f867ea4b30ce418680d9250149560ee804b05a5436e3d487330f4a1a1c13c90db2569491e1ea8f409f5f186c7d7521389c6232a907c2791eb947ae3328f86a39b16bc7194e13888a10425ebce1317ad464655b8553156145ce26f816f0f19438e1a0815b02d6438a8b5cbd50aa62f6a8acc1451ad5453e236844b16b144c657e855316054446a348904a203114c25f9226a1d7125425188eca1af03cc531855314cd279624a89e496370cec1428b1aa19312545cc50a5852228624d9c90911420d3c45f488f9412223c4f589b30dce268a849c25d1d6941f62838740a0db154c49a504b9e96487450a50418966385267ac34300fe33d281ec41708320f441de4a2b8ef6159249ac935145540e66ab8488a06f198c21e84c9203d40b62668b5e949f17e452750178946227a802c4a3121d3fde25188f89fdb0a2c45344bd8b0a17c425e4fdd80da0c3406c94c495d3292c7ea8ae911c62d748518a9c95d328c45748a8120e623127eaca4b15ba0d1c54e4edf9dea07740e68ede9f63274c5af4f77866e49c49814f418bd64ca277ac3411fd20b4c06e93689dd74dac1684edf86824dac9b482cc8fc70f449b5437f8ce23d041bf47e18fc61f8477c4dfb8862429247ec43d11f913c62c281df09e2356c2f492be949f17ec2fe8a4e9b1307f410a4d81a1fa4c92692c1df1a4935f62fb86489a870c1c82f4bd98e0a1c4475c4b9f893e125458643d787ae01ba5bac66f0b8d2d1673387a90e66383c21891e90f664c4a596c5fd05224322590c4cd161d2b26338828b298103e6040816081e703e430b80f30be213bc2c0917b1fae469c92481e11592008c15685ed2742030c176836b045a23d2564c58109de17c46a14a8b85423fa24fcc343200923fe780816091eb107c7e048cf808a01240b0479789da444c1c9925886df3b7c5b741e5843a0b8c10b41318cca0dba07cc8ff01f2155c079917b03be04c44ee40f981e645ec0ef813101f2277a098cd8101e6233c8bd81b5026207943cb413181e645ec2c084ef1fae233c0988d810be2186c0fd925f222635a41c982e91fda44c410580cd094636242d88d7c919f04c447f80f30b0249242ab88f519b648f446e88cf16c523fe079917b03c2160492484ef1fae36042f8861b03f6497c889858b07260ba49b193a326c24e844fc80c305e60d144728e7116d123d62ab85631629233e07780d1206d04c66c080f901e64c9c8bd81b502621e5e06684a323e504c607985811b0203e46fd8131092a127c59088ed0f2e336a098cdfb11ea360407c88ff0ab62e14079858101f204c466d88df0f2f01b40c88b74826303cc8bd81b509de469c07c9327119e04c4564862723e61e5c3d480c915161ccc4fa8b2c91ff37ec47a80f322f606d427791a70b02360407c9327056a242c5cf83030262453c8f987a90192064439988ff025e03bc66d48ff81f22c0c5a28bd913ea2ee2098c3030ce6065447f9099026123d60798fd722f607842c0924909de360407c85f10c3607ec889839326c64e8c9d089f911e939f63398e7c9dd336f42554d819b0203ca76fc55716d937ee07c8b6e9b0318742f884ef0b0245ec7eb8bc3234e49246a1c4e127b641f41cb82a927912f662ad8a0117b62adc24f8796966f156c58b44e183c2073c01342e9a26e49240f080268263169c47740bd817a2c2a07cc0f30b0a04c459b8265087a336c337917b041607fc07c82e902ce05d42704bc98682410a5cbc165264104c6079933d02612e4e0368303043904c60798b370b0a336c07c81310c422f244658b9301e616149248b3719b6008c00d8d43172e36048bd93810b0a49245b98e8b1aea12d4346858b17b136061b48f8e97b308b44774bc981e62cdc2c28cdb178717c42779358826303cc59b858519b601b418180ef01a204c25cbd29921e2083c2c28515253243c42f0903c96a712545a94b93966e03cc2c28cdb003649246a185f10c3613b49d08b5e96eb03449b24b3f8816080c8894b379fca03ca1dfc28b077d0dbe30b836f0992196a591cedb0f521ccc3cf871d06961e5c6fd8f5c8b831254a0e40f38b8203cc44a8b22965319bc98e48eb8946125447545c1965217042ad8b128b8317045ba8b298ac217042a98b1496472dac2e0855316d92bd6143914c93eb27d489f4aaf80960ef21bdc06d06060dec0b3816920592aa6198835d25fd2a1e0ca904093f7156c5e849d3830e0cf40a089d19a7202047bb44cd88a613324e6c04702c123f63378b2306f103f607e82e891e30a1c9d648cd892a23c244ac1892081) (ReplayFast.packedGroup 6 0x36222ddc22d1d29111e29385251bd90fae0ea8d1a8257009409584fb14e615d45a3858304590e665688a9106962da2095cedf0256068c012839f21060e6489081d7050e08521cccd9b02560e4c1cc81df0a390e661cc80d9003e3a9494a816b030a255a1ccc12b07320f442d3439982560094841839d003e17cc5618b3929860fac86182f525762364162853683470e6c76f412b8b7e04ac0d1862d0bc64ac20d1c12b1fc216fc0d19255077a0e6422385bb1d2218dc78545bb83ae4d64306854b0c6e06b47e6444782560b2c2f2863083470e947f482cd03ba03547cd81a30bc618bc31b9063087f10fc2a58f0a887f06b42bd43a58bd617a40d1412b8b7e04ac8328d250bd617a47ee83b503470e9476f412b887e075c09582871b66167c9f1412b887e418c2f590dd03ae16fc0d184470b7603b40a7812a8b774d842d3443f843216fc5e48b431a3e01ac2dd843f039a077c6d883bc81e30dc40788e0b1aba08cc6ff443f9a3e2f2478085f30b7a10fa2ddc21917922d0c2f985bb082136c627d91209aa313dc97c4d1f84322f245a185f30b76105a5a1cb391fca2d0c1da81d51a192f2610c81a3088e01ac7808e13074e0a3421f81b503be080c1de83971792232c994910b1b612f2610c83711792347c7568e369a3f39fc71d4bc984320dc48858bc91a3d10fe10c82cb0bd6179499488cb01e208540d68d5081e30dc449280f11c6d068e10c8b39087e2d0c0ea81a29b6317d45b88db1284538ee4a88abd0a1e39e498c4d9b9d26169a123c24716e5283e5078e828b7f29cc76f43e188220f8456145bb8b7616fa5a1c3711b3529ce20e8b5e9447180c32490a10f6d283e5118353141e29ca41bcb49169e154c5a146a18a92106c10d43eb88861a821f0c3e11c7620dc72183e91c7d0f861f08e4b1c820fac71e483787ea0f8c726412f906e04ba835c27927f1417e103936c9f9f35743c78d089f732544529864914ca2c0476c8ab49f63371c71385071c6d338e2bf8ce31f2f167c90c4f518aba4afa74dc5e1224138c61d68b789c573b644564cf799ee03fa09dce371c1637bc718813b1c552f4645d889b069e23324c8cbd1132136c6a128f831fed24462a88910914f0a344534d999b62042c6cc4e7f92a241b455e4e1f9c3e4d9241bc837159628ec1a78b4e9c8b110c2008ac29c3f158c2b089049c0b19ac74d4dc58c6e3e5a043c5ed073614f4043857d0482086a6e1c5e5248d366e69d8e149aef24d42aa89509a074ec46814ce3a5e613d48af859f1b89236646c81d519c535be0b581710651350e68483e71c552f468b585570aba2f4210cd259043134fe11694548433350c10c4d1f9b36290268ec0812581345e7cd8e3497bf03cc5b84ba38946240210cc21903ae3ec25a3c4fb0af92d061e88f65255123fe5ed906b17a90f562ae837f8aae2eca19cc4f50e510c1e93c862684334c5c1bf830706720b4c86c85e5054a4f7c10c80f500d642a415388ff042a160c8d8825302a639841be817102ea11149f583d51196388c70f8e050b622eba47fc37f04320c1c19c818706fa05b4780815c86ff0c1c19c90d90bca34fc07a830721b208642f9833905a617942f482a517be23fc74c8285045a01ac1bf8b410b4e15f25a0c969072a384a47fc3d126c10866183948301ea0c1c9ef8ef504320f44223c445082d0f562f285eb1ea10dfe6c680f483ab425c037803d05a503d618380f5067207540c780d91d4a23fa0eacedf003e01bc07a412f92ba2d2c5a38b4f1e522d02095c4b116bd03d607a82a1025e0c1c2f98edf09f62e8a07ac30720be0c1c07a81d5067204bc73f8307025e04ac0ef8218825718641ea40f5860e0ce4223837f060e04bc68b818f01b203d40954d17860e04bc8558d1196720c2a223c28b088e0ce418382cd01ba0354962812f0be63b7c22a90ab16724aea223cd11058a0a8c2f28307025e0ce40ee90a9088e063c7e781609a230a2c1838fe90bca0ce409793531d3242a4223c5e50bd62b0c59c9329088e345c6884219a1b2086415281fc9a2f49549ba4d0f9aee043c0848d6e8d43068c7dc84018d42344420383fb0802343a686cd17227a343472d478189ea1e02185c43f076a0c2a3c0c78108aa009a689ce8b1e151a8668886a107fa0fd468f46a19a26100c721430b9a22451217ad0971c8904be185830705ea0ce4169820d0d420e1c1be8dc302e204bc88346a1831e425a185c2f501b20c2606e806e85eb0c2c17a83b503be0bd48bd83b4839300cc11b8f930d42072217acfd7061219cc93d82f48613350c18488c905eb4c5c21f8d111632257407982f51c4534466888d1d07ee0fe46904d1d9a3a0ffc72b4309831e03641845371a77a33c21f6c3ed19f54d96488855f120d4d86103917ca3c3158c8f04e1d9bca04346c94d1b83fa0862680cd010a4e14a470e4d019bbe14946f54cfd9a3633f42928d0087db377c1f68de2a28b257458c4e959f3615da722c12305a536ee6dd8d210212369a688ce451c821014688430986120ce474a83809a37149c68d4f799b7e354c11a8dd49d2b05c40954e5ba27a451270dc1991ef251225ebcbd71cb638442d78e569a07340c70c430b86163a52681cd0307ce386a9acc60d061e18ba11fc61d01ee08fa91dd23b0c494d2624a8ae2a64f36f40c48d38a647128c45e5321836a))) (q (q (ReplayFast.packedGroup 6 0x84410480ed0afa15242a5814f02a6087c2b985e30bea12c40bb86a71aa2134c26a83a7027628b444d88bb05a62d9a02fc12b01e2021c16182c90a7e4dac1e8830d0be603742c187810a9a12cc06484f504320c3c81e841508660e9c1cb8f65072a17d42bd8575043e162c02f821704de111469482c106e2072455e8bbd1b3a16dc1ce41c98c4e1e7c3d2879d0e9e1a1c7368fb92392453a0d9c1c926d503c604382c705860b2427a812b061a0c3c10c8401059a08441048f0101e24344207854b1c2618642a684f50a9618642f185490b160624694815d02de06cc160ca2d17922d9a0d9c371073235746ce8dc71c163ec4716823712ed03c678080d501ba17cc0d983bd08160e5c1ca802508aa15241168fcd0c6e4c749a388cb073203c20d9c3df08224bc41e884f50be64dac0d982c10a6e15b422e8641028219d40c4815c85830f0427a85470bc60c24465931d1a5218dc160430986e22f5c18486d9157a0e64225931126f10b3606a80dd0be640f416681f90fc610541de84a51ec90b3610c83eb07a20b349b5440181ba021c16382c3059204ac2f981c926d60f443178401041210540408e8b072e017c95581670c591006095808705920b0c0e4936b07a203741638219061a152420083eb081e354409f857326b51006317813f1aae0ca40b384dd16bd04ee1b8813b157a283c313844b250d0c2671c8e371b8e37bc7d8874085a722b487581991792473476c42cd83f24b62160c45d1d5e14dc80041c989ea13da0ccc5c10aba43aa097d0eb15cd04ae043830f08020f2c1868219056a04ac8838211041e0824184812f06b20dc4037804105a637247148e0d1be2357c0cc83ad039104ae1da83410256147410c8087061e1004097830d0be6187c0e681dd05821a8446a837105a60f6416646a19a1a13ec82d83db211a3714785461f825e0f2c1ac837105a6110c30f451d810e0c3c20082190a3a0ed4350451d958614742d38a4c8d43035406e84010e52160c7cd86a11a191ca6043830f08020f2c18682190e520dc41698d0b1c520ff471b472981aa037404382c9061a08647cd828d042e39840fe935b004a169c0a38728825f04bc9e88ac28d43416c785461f9a1638a41fc8e328afb160ca3744018256021c1868401220e0d049d8853d83120582076c33f01d910061da8087061e10040eb853d06b2391229ec401010e0b0c0eb830f0be613d42c184b31586343429f936b1fd60e6c29e85748a7f13d40fc93148803110c0438219061e100428ec95d15862d2c5658b4f1476257c13c911f165e12d4a4d44f783f23b52259c2a31a610fae1f58216894b13d40fc81ad0a7e35b42be43eb883615221cecba9122a0394536412b810e0c341878219073a0844107834107d62b0c1b8910716722dc48f0812b1b9e38446b280ed046e24921f5d3b106b10f86687937119cd0e961a092e31a390e76043830f061a344217ace310ab63962169cd7712a20eb449a8abd096625448959279094a492a166c2d3059a350a169ce251a0a0fc471342cd87fa0f8c68341df83be0d4c1a78a7083bf28341a58a20810f0d04043412b967238da043c5f3025634ac04340f99ebe4a5206ccdbd0959021e06c82a30be63b7c0958633010e03e430f90ff1d3206240ee90632556169c040862c83ab2d8c7a38b6081f3036407c82a31ade3b7c1e7903881f303641519013010e41949d890630432229a06cc12b0c660364166808701f2035430f8fe903be08640ee85f328f20bd207cc21901b20b3406a8fe903ba077c0e6906506e2021c09580f90732385470b8b6707aa128c88840f9897e4faa06cc12b1dbe007c0ea8ea501b2064407c41d59dbe007c0ea812b1c0a021c2f48edf05a614742c083951e150b4e16980870bd23b7c15285eb02560fac68d839d083a12c40a68f0b0c6e44241d2840d09c50e7610c82f596ce0dc45b08b65147e2b447a88b68858b36341f541d5858a075c68e4087810e3a640ee82a320c604ac0c4808123b1021e76f84f703aa255c8318fe92812419467b812b168608642f983e1073a0f4404388c905e90f8627b81d512ae418c7f4940920ca33dc10c837102562d0c1f08203041a152c2a485e30b16062447b43e183aa3fa4a04906302562d0c10c85f307c206b43508ac3076a3432350c4f71682105429f88d887c31a841f08417076923661ca8b4683ab04ac46c81d4913b03640c894d683ab075476f42f5841a0bd444e41d583aa4374095801f031203e2370cd0b1b6e367c7e88d8683ab007c153895701fe0a942f4812b1686086416281d507260f449618ac31192530c53990830312227482f86e083ab51ec8be858b058a0a9c4ab80ff0bd608641b8812b168645ec0c481d5040e23de694889d145a366447b8bc9a1d6170469388cc945b2f4455e489d86e24d3c82083711c46385455e8951141e15747f88a2c83ab08644ab85eb054e0b140958b4328f606240ea80ff06e2087413784150dc20e542598bcf1a523f3410f88f7113a385471588ba968719ac9ac41d5a2f603fc56188c914e607543704a7386e212cc70f8e3692af17cc4ab8fe9039a07743c049579b863b7a46cc0d924fd04ae09586319dbe2d7c317c14708b21074258462d89f615d40b693568b7f15fc82c412b82563b7a2dec01f004600942bf8e95045a418c0eb82872752) (ReplayFast.packedGroup 6 0x1574314879f0f4a1e743d486870e221ccc38e855d0cca075451f8929048f130480d41d58bfa0a64764834723de4ee485b928f038302bc09c86c7044506ce2738e74816b086417b80f1061a02d49918ff72842405c43f85fd251e0d1c16340b585ee03c45b78b6b05ee29042fe86270f3a1c4410c8ad3016a2a4c764834727724a3c3c140b58bfa189c3d487330f3a1c443cf871d09ce43e47a3803915264e4476491ef053239d49dc822300ea066c05a87d9071a1a02078c5f3066603fc695830d00be03fc8ca80f123d62392078c0ff00be0c3410c8b6103660d6407881b883672d8402f80ff061a08640d981b995a228fc5b285fd1cce15743d2879d0f521a1c399824711ae259442181d516a22d8c4208ebf038206e495a844b09ce43e42c8858f0cfe0eac14d42478cca13148eb8f308367037406a8f9b05920a8c2f986130b4a091c0d942cd8982481c9f542c1876a340a07fc0ff0c610a9e27d86130b4a091e7f5854481ff017c07f835901e206d4151927516d63d1c5b140ff80be17cc19982a301ba03547cd8b5f0caa051c9e985ec81e308048b8405f80be13c4078805f0afe084a078c21901e2091c02f80ff1b66087c1178087061e086407885a9054e2f2c5558a5d10ca2bdc43386031cc63b6438f87230e3a1c543de872d27723b5c8ed837904d610c43d942a780be03fc6d9821f010e0864078830d054e0b04556890114be17f41cb8ec885830864043830d01e2017c07f8db3043e0a9c11785a90bee0b0416682d3202e0e5e73182990e3e1c7438a872d05ba0c26085837885a717dc47c889f1cc60a6438f87230f421c543de920327720b7477691db0f2623ec0f480e1096a162c74b88e6859b03c4043830d058f128c45842c1a36a39c476d84310f3e1ea438e873306f20ddc050826105021bec1608ec90642202439a42c19426207440f8b44854f2bc457c8a77144e22f42fb86e705324ce4570871f0e461e8438a87bd24060b7416d8eed0c922bcc07081e9096a28e20e4cd7527d503fe10c80f1048e021c1878b71010e0c3c02f830d01fe2ce44658ff70276508c23290f88277167c095c4f5254903fe10c80f1025649e4313879f0f521c743998b6b15a604ec5e28aad130a03fc52f413b81e2086493c86270f3e2b4c3d4873306f20ddc050805f0e3a16a48da8e71086209843f08a93148203fc5b6412b81e2017c979915f035a162439340ffa7223d1a078c5f30666017c2bf904301fe2d7a02fd40100bd02ce75d92b480bf03c402f8219010e0c3c09d81d701662dfc5c38abd0b060cfc5c185ff235a1ed43de871d0e6604ac54d920d149104ae3b48aff09ce0b049ea40b38276160c19f81d7010e0c3c078805f043249e405989910c4a1e7c3ce87a90ed21c74399812b03920a9c54e920d14950a9e58082c709ce4a049ea41c995762c249068a6a82572c1455c920d14d102ce02f9279027603c410c8087025602cc2ab858d03be39ca059c219010e0c3402f80f10276075c19f858324f204ac423893503921894739879f0f52164c2ca871d0e662b5c7a98377014209bc2be821f152e4834827934d101e02cc788412b8b060cfc0eb830d043204ac56c82cd0aa644441538f48859b0b4c312879f0f521c7439982cc85a70d2c1a78a18859b160c19f81d7045e0c3473985970b320b349068f5d2706204440988a302f63be2166ce730b32451c117830d116a2864412882309462d12153c7a90e661e7c38e8ab1241a298a095c90b156e299c0958b028277021c18780f100be086409d8b87157a2dfc5c185ff235a16343da87b90f7a1a1c39982a70aa22acc4c4920f15fd0a9e3b485b5054e139c9ea82c104f22504a5b8930858328bca5b8a7e854f262495a8afe8277021c18780f100be0864186927902762644312879f0f3a1ea43b4871d0e660a9c1668fd505810b3647f899315762c249c88a6a85830b0427390f908be19fc163837704f224cc73a8942858f2a0414c8a3085832c04936898a854f2c144c78bdb126a49b209dc1df1d5a04ea0e4c1c92222435c898812b232107262ae890315f6128c78d413ba4f218943ce8e6d0f3e04ec8d68b7709ce43e422f8a991cea291a09dcb7d0c4a1ea43998ad706ee09e4441892d127a04ae251889281e303fc07880ff010e0c3c5b340ff85460ccc6ab949a81e3017c259821901f203c45b440f987aa2ee42a98bb481e349e431287a90e661e747368b65147e2b44989915104f225aa02fc0870256017c1a080f9043212cc0eb82d1061e0c3407880ff157a28b452986270f3a1c440ef8ae881ff021c186834100be03e40eb82d1054e04ac07880ff043212cc1b885eb0bca0c3c27a813b17120f442a58209207a11140c48d290dc207240cc8b668393371c6c28d9d1a1236d401b915a82770d0411783df061a0c3c03f806b027614f446540f9839207741a0805f1e3a03e20e4c34100be0b440958087039201ac104936907a245f20e4c12b0682017c16881c905824da41e883a508290b061a082d1054a086416083a5082a1064841841b042d0b0600f85e50bd613d42a381ad06720b040a092bc8583106469484448393017c1ac834105463c7421592aa82774d2c7e740f18bca0f4c7a0405f825603c404382c3059214fc9b583d1061a17cc06e85830f02153410c84b306e20c3c06484f500be)) (q (ReplayFast.packedGroup 6 0x25c1758b66810f0d0409e85f301fe086404382a120e23f7c06e80d5039a345a10cc13d1d1e025c5b880ff068204f404b90b10432021c8388fdf0c3a037406a82a716cd086609e80ff2162025c1ac8b6681ff04f404b85f301fe08640438a55054241c406e80d51f363b7c152922b16e10a965b8861121de43fc9698637087d086607f809725aa2dc207fc341027a025c07f808720e23f7c06e81cd03ee2d9c6de8d2883ef184483f40ff827a0d6407f41dda0a6021a0d1c1f71a7d05de47a83951f8103fe74780fe827b0c3c04b8b7103ba0bdc02f813d275e1304332814d034605da0eec097061e2dc41a081dd03ae08620eec1dd061e088e04b8b7083bb0d0411181dd1a39088e1a0821985ee017c33282d10bca50f40ad816902ed03c600881af01e217848b241ff803a07f20e2d491058e4eba0d1c5e30d1105de0b3865a827b0c3c07fc09716cd03e62bb945f0af102ce0b6816f0cb5025e04b833f03ae03fc16585eb14aa017c059947d01f23dc207fc09714aa017c059947d03ae03b68b88f7101fe081407640ff8b4a46f427a86130be603fc1618043274103fe19f82d10bd603e626791392995034e0138d33016e122a059c09714aa017c19f81d701a63a6477a9353016616842de813c8167025c52a833f03ae034c16590dd01ba4d4c15282c5012e295402f85f30b060cfc7cf862103ae034c16593530bd602cc46580fb01f2388a069c09714aa017c9f0809714aa017c0eb85f301a603fc16180dd01aa4b247cd936b23ee089c88782050af903fe069809703ae0cfc1688a5500be13442f5861512da122a069c09714aa017c2f98583067e3e7c310830d0166075c11782b5119603fc161860b01a60844102830b07be0dbc6908df51b9e071436986d51e7a1a44111916f1c0242746b240d3812e29542c180dd01aa3e6c02f833f03ae17cc12c857d02a6053c11386a726d6034c87f86510ae903fe04b8a5503ae0cfc16885eb00be17cc2c18f9f16be03ee267937881a719343278176816b33846b88cf3020a362a059c09703ae45ea04bd401016a02cc04b92ed079a021a04bc0b501a603fc0ff80fb059e03cc31092df016a034c07f81ff01f6025c80982cf016615fc0798621063607342bf820d03462abc7c493db09f615d42e18fac834708342bf8219082a10648788969073e106c2ba40fb83ba073415085f30c3a38d417784fb01f64bea04bc0b301fe07340ee82c103fe0b3c06980f3016a1884166931b039a15fc2d482650346232c7809099012d0b3696f820d082a0b3487841ff81fe07fc06982cf03ba0734059857f01e60a8405a86210be60b4c1999013072e38d47cd80b906d20ca21cbd2df0637099497542d38be603fc0ee80d3054207341698e3509f602d476f42d3816603fc0e681dd0582080c16780d301e602d431092df034743c420a81a31b610b3e17c80d2859b25a46d840979bea35947008e11012e067c11986fc85833e241de93db1b61090612085c681ff02d454580d281b73e6c4ac802681a702cc05a862100be16842bf80d301b6404c07f8f312432232487a83db0581036e05980db059e073402f85f305990b3e0d9805e81b702cc02f80b51d3252b47f440d381b602cc2bf805f0cc616842f985c501a60ccc07f8e8d06da1972069c05f039a17cc06982cd835e0b342f08db101e24592069c1cd01a610746d840d3a97216842bf86630b8a4bec069865702d2438c22042cd835e107c74d40db8166017c2bf85a1016a036c01284fd0aea107c0d9c4cf0cad036e74c805f0afe16840d982cf01b6034c2dd41b38bd252aa059c1b3054202d4a0580b283ab3ca49f79068816707540d980f3054202d410c85f301660ccc74c9013036a07340ee82cd05a60e6431088cd0b8222ec44390eb20d613a2175c62f1dbd0b3630b836b21da460c17680b9063649cc7f582cc816707540d980f3054202d410c85f305d60b4c0598397039a07741ccce3509f63b7a059c621119a22b445d888721d613a499b858d01650bae0d982a1016a17cc17592c91dbd0bae31081b303aa0b4c1cb81b501e6170417584e8872f06cc15080b51fd10b4e17c81b2859b080c72d841521e90a9e15085f328f107560d980b501e6388a0dcc58d256906ce05a86210be6017c0d982a31d3206d476f92c725920a9c169805f043217cc0d982a3016a3b7c74c82a7258e07340ea81dd059a06e45b042d38b8213a40cc8a4f1f0506ce02f81d50cca086405a82d303650d662608d751dbe009400f93ea85a70d0444e42c78bc6058c34442478c26169427a82470a8d075605a80ff058e075402f862116be2dac5b68f471dbe06d420e93531ff6232a163c05f0c26169427a82471dbe153c012839b045a2d1a0eac21901fe2dbc5208b6b06de18a43cf879d15a61c7438881d51525091e27a85a50c2606b47aa857702ea49a2078c22d004a107a05ac2f700be02d433194ba816b0bdc10c80f100be0c3405a8665036706cc1238a9516c252f45aa8a4315aa0a6e14c8347216d091e7c385c0836706cc33286211f0e22ec995812f113622b42fe8347251d06ce0d98a0d0bfa2a6431387a50f521a1c3998a710aba199449c8247152106ce332829b15a2288426094bd21e649bc3cf85fd159e112c0d98ad685370a6c87e8b650c4e52f43ce8711148e237c8518b588537) (q (ReplayFast.packedGroup 6 0x421c96840c580be0d0c1148227017614049d040bb8566031405d93428a030d0c03f816902de05720ecc5d70b06017c1a18d7503b24de422485eb02822dac5b78a4113b22dcc2228d2f095e0dc429f93eb00fe4af412b815f0ae6032432b85050a0614046e685ab1b9514162c785051ba637243228dd08caf0a443018fa68baf017c32b85d7033207660ec81cb039106662c1834304b23e9403f81988baf017c137937908922dac5b78a4113b22dcc5b686030522163427385510bad195e25a8b6b16de29044ec8b7316da180c14884e70aa247143da87690f2a117c89542b18562259a32ac2792485194699891928c9f05dc7eb464d8452464a06cc5f101b1147673094548a37470c4ea44fb8a721d1a023c0470d52103c7f980d1076a408c8d344f1a286110a247c58727d90d9602f89c6858b13c44fe40fd8c4203cc078831681df16ac21c401ba67a160427782fd06fa03f428e917b19b60c0428d801b039e0ab4077848f1a7d03f61b280fd0b020b121b2c58105fa0d9207ec2fd09f603f42c084ef1a7e0df609f921486bb485417e835d02c60df231fc0251ab5039e05480e68c633b44753462d8c060b6c9a28ed68c3f0d2c2a990b323aa501c73991470d0a0284133858d242118761898f248c2b142ca4e460b81e644b22dec61b0be20aa47f145bb93aa3d2c54745918c4a1eec2fc8b488adf4e7c4db44a98b0a19bc2e2856f224e145c745804d0b2212a40b191ba8b23130c25681cf1b790b1e0e793a0835706ac79f41b384ba455a07cc16102ba02e43cc4045967e439a01fcbb101e22eaa012c2c7004a00fc02681b327fe0b1c0128049008a03e484c42c7836606a47eb90e51e3a426419b82c7028616422dbc10b021a33e22c8c16702b906ce0d9866f21320cdc6d280250312233a2c7ce471c52191472441b3835208b47f28025008a012407cd04d16bd00960d4805f03cd00460d980110afe168420f80f9004a08b41b6833719d9139681985e90a850f562e983d509c9162684c8fc08afb06fc7e94251808a429c78e82511d19124e9cc84928af34e84745456d8056402a2a7cce51ace153c468811119d1153e6b38cdd19bd152643c888b117e44b4462401b85fa006a180c8b70601151624b8b9a86030bf418088cb17be388a29ecddf085a379a29bc0f31ce5098e2fd91fa833f067c13186e889ef0d0c74f41498bfe3bba06cc5811cf9006e2c28cdb003649244b1828b155213dc1b1837d02d23f5c0bb814901b114767eb917b17860ec4270451b8be2185c7eb917b09de16041d981cf19b60d649d080ef0bda05dc931822c89fb186c9358f4289f72aa467744f78ae215cc9b94365a1760d940b48173273a4fc207ec61b03f603f43cb8fd681fb0d8c07e44a5855234c2155c2ab094913c650385511405137686992b489ab1d4423644d3a0a62dc2268c9d9037e259a262c63f0aed12960e59354891f07ec91843bd8092079a144c5f72415066611381c8831f0d0c46141878e0e1c7426540f180be03c41de828901e2063c1de932f0bba158427f895d16360a142478171030e507c7c68198830f03c41de818f0aba2c6c142848f068a061c6c0833d0326131c1af888f0c4e1e7c383871d099622d450c859d15410ef625280f0830f52fc078c18f0aa6157426984d101e219c49db858b0b3e49e40c393dd068a0d7c26294231ce20ef44878d831571134e0c7855309a203c46bc857f20920eac2c5942307562b244e983451ce22eea268c18f0aba2dba267c14301a2056a262c28505a50cfe05b92d0831f063c26294bf067d0b4e19e831105a50cfe19f8b5e89973a9c81793c0831f13045b984cb098a0a1426084cf0622063c1be84cf031e0cf43dd879f0e0e290476780c926b9133e3dd879f0e0e29049578ece899713044ec44c589821312264c147164a40aa262c9d9280e259a22ac4551f1d130625284b3850a123c0ba91768963177c69844a585a205bc8bb4289851219c40c99439091d1176717852f1be110060da840088ab08ac93e443f85264292215c57f2449106e73687110f2510068088ee122990fae1a2826f0d090f5610f934c877b017c5048a05075715fc44b43a58b1a440a1cec28b236506560ca831100da4d9c8bc439b8c4220dc2b089fa861b19bc186439985321ad21cbc05f27ad0e1e029867c86df09b46fd43678c7e3b2a1acc2ab24790d060ba9396867f160c75185d91ee9029e0538f5881e3199c9c685a105120d9c32c8f570bca17640b784cf1d6e03c219cc5a525950cce38e8fbc863710c45a6430fa18a44a2186c43d28d90c2e6b68ee8809f01fc02742ff866e062409f8ff302b90bde172821c85df035c4e642eb8606388a169c18f070d0b460c9833d13a10b3e0b5941a859b0bfc51b42cb894620f2163c3b307623e3a162d2930a350b0e19b8147257a4f4c69442c189964992153c5a50c264ba483d8e8a854b0cc41b08cec8447098c37542198c3247020eec49f0946234a0ebc6730c8107362bf8f96827b408c9d040ff8b0a0992076c5a511dd037669b929481ab17f414c90b4810f0f4419c405f810e03541518faf01aa017c151930681ab021c96e822301aa021ca06808700be199426490f281ab03740eb80d481bb021c17b824700bd035604382f701da017a04bc7570905021e09e808703ba4b54043c087027a) (ReplayFast.packedGroup 6 0x26c0bf86cf0da23ce404a8dbf0e020fc46f240959fe631c4946824904a237646ea853d23bd00560128d5302a636b400b8de3014605fc3678f39012a005467d83ed1ee500566f180951bbe108c0128d5302a636b400b80a31bca0fa400a4095804a354c0a98043014e0e4c04a8cfb0816138c037863707b2034417483ba812b00946a981531b5a005c6f180a302fe1b3c79c8f7301de378a019c40907723f942214025804a36b40198cfb002e437c3678f3902be33aa012c033014e05346d58025002e025426b8de71bca39bc35886c32291025667d8de31bd200a400b8405027500ce05381550066378c05380af1bba02546f280170132377c1f48423002b00540a8c03d1b2500560bf8477002a1b2a04cc40b076d00ce0578ddd081e00cc1db8dde806702bc6ee80331b26005c0538095081e048c6d6817f0d9e1acc6f28477239636ac0a883b52822110a04ac099012a378c6d681910d5102be05380af012a05560c48dac815f37940578d9302aa005c1fe8ceb0d2a1b4486f82aa82ab00f467d40af806a005c057814d1f8e36b2057cdab015e00d403e82f10d3504ee67580931f7d04764f289f6802b1cec35783c7002a03a201ec0b7007a047412b40bd85222f6476740418082509c48340418aa62442019c11d0d51005e09d8dad002e33ec0b28e1c802f04ec6d68189002e378c080813b1b5a00cc6bd93b1081a017c3cc80b7008205a46ba4041827636b40b48de91bca122458e8e911d1e19a47498bad0b4e3402019c2b11b26041c6f24017802e04ec6d68de502a635ec083802582ca364a00bc2b1002e387467d4017827636b40b38ddb02d2379c0b18dab0562364c0298025002e37746a9809900e20404020820d00de37946f48dbf07be102c23a8ddf017a00cc04c900d044237842b98dd4817b37ac68085ab06dd00966ec810104364c6c10a82b11b2604ec6d680171bba37940838d7b0816377c2118057020237a42d8805f1aa631c44548dd523ca29440aa805f017a144c28891a70c8200941b39421178e05a49bc8e931d1e344a1b3c63309b247e409742b182760aae0b28dac831f50845e340ef8806379200bc01707ee37a200bcd53002e33ec01a813b1b5a0aac7d540179aa602646f4818f041a36fc28380171bd616ac077874b0eca15ac2518de4802f37a40c78d53041a36fc283803505621b5c39c91691e6e005c6f081c70ae63de2158c69f2159063e6f48d531bb216c404c813b1b5a063c21c82ab884a05a46f3418f8e921a74856413b831e04ec6bd81111bc904ee09d8cfb020202dc02f879884af017c06f41d9815e364a0c7cde50216364a077c42701dd057e6f284071bd104ee08a8de481ab30ac32040c7868a12d40ec40bb8aa21852053c0c715a62d7c05d805f13b20354520815f16de09e40c78a93066e051c0538b710bde04ec9218fbb16e60d1433083670c8104ee02f813a831f02ec0638ad302be2dbc13c805f13b20354520813b2949057e06a8a4100be27640638ad30afe029c5b886691cba2dcc09d92432472330a09dc0bb045e06d4268917b16d5029e053805f13b2035452080bb280e3ccc9738b6a814f017c4ec80d5148202ec11780a716d613440af8b6f031e2dc47a38561245a2db4588813b16a5063e06a8a4100be276405d80c715a6029c5b5921f0e0a3cd40af8b6f0afe1c44736822f09a20a4472e8f6116e62a4c1a792431dae330c75c9341231e09c413b84310a4e452a0afc0d51482017c4ec80bb018e2b4c0538b6b045e134413c855d24a215449218b71068a2db47698b72814f017c4ec80c715a603545208291017608bc0c7815f04f209dc5b785852492095c5b8917b00223f5c0da8b731fca43948fe937b2516029c38442578176031c56980d51482063c0af827916de415405d80c715a60354520818f02be09e45b7858504de19a42e3858b00be27640da8cc31cba2dca0c7c0c715a62d7c1a2834715260cdc0a3862f22f634dc22a415f80be27640638ad301aa29049738fba81f7181c1a7858d2239035606a80f309a5035605d80c715a6017c4ec80d516e248ac5b78279060a08bc1468e0681ab031c5698b5f01761884a03815f16d61e7c3d4917b0e0e1ccc0da82bf1e9603244fa8a92818f2d7c05d822f13a502ee05d89671a5a017c5b880d501e6057c3cf8707018e2a4c4ec8ea701922d7c266818f0601035607882b0818f2d7ca2e80f123562daa05dc0bb12ce031c5b88b5f01aa03ec848913f16e60d148a384b50c9903ee54980d50176259c063815f01f61e7a0afcb5f16e218943dd86290bf22dcc5b68b531b2a45d459c40fb8b062b4c5af8b71018e0d0c383871d0a0205e48598b7300be27647a58ea7036a032415580fb04ae057c10f91e681f701fc6de80fa8a031c1c5af834300be27640e0cea7019205040ad40d596be2b4c05d8b7112ce031c52085fd0c4a1e7c3ce871d0e220acc549834701aa398c8f781c127710ace0a382290ca1031e5b88ad316be031c158d33d16d5031e0798a410b060d0c2a9855d0ac22db45b78b11171a167c9768cf502762a4c8de8b731126036c0e4814102d205cc465910d01a2031a0ecc0f3228d02ee05d8966818b1ed40bc818681772d7c158905300be0d0c2f78583267a515c33085d70c1a13d40ec80c50af605d40b784a7065617b405d802102d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2092186c157061a17dc3dd8edb09ea19c419d8821101a21bc38f872305320d4c2b187150f7a19243c9895d0b164a9442a467180e601c403a853b22f606d48db88030fa612f629e86f504790c36039807510e21a6c41343018c4a17e442342d3a406211a127c1570496093c254830d105a19c417e828b03fe0b4c3e5424f905a12f40ab882d01e20c041258b13101a17f4127855b0afe225c423430d9a7a20b2180c82d0d02029c1868a8706011a06416815701e212f4215c42b10c1093e3128156849720b43cf824f0496017c42286810e3a1b4c3fb4681854e055a19dd1970ff9092e02f833b0f3e1c1c00d824b0ffe1464409433b86760aac412435d8fa61bcc038807526410cee02f879f0e3a463c15589de849f1e7c38e882d02ae1b6407886e10d020d74333805f045e462c19d87fd231e20841b08229049d1a063cf86e102ae03c43ce8e6d0e3a1b9c40688710bfa0c9441082290df20d1434088608df319248d686f8864b01cc03a83248df3162ca0c88468dcf4cf4370c7db0f3e1bcc03a8071047a06d40ab80f122f6211236cc82d0dab22dc05346d3a31e206234dc69b22f51b2e02f87cc8d8f01c403a876e8d6b017c3fb46b18e363d72353cf9924391a8e0e280a68d43017c400469b836a46da0abc84f02ae029a344cfc30a4e3f221b6c22906da0caa0abce7b0d12017c35381570d4610f435081790d351a86335917282af19ac8f1818909be05bc33584df066e4c2435881571e0205cc096854f0d422232358c84700e601c403a8d491a9606b42b98d471a9e149c6a646a78cd64c72351c7f70d46478c353918500e201d442287db106a212c1d6855f0df11a9e2c091e28d47401c19b87f70d42033433e88188d4301c403a87c30f7e1f048c787210dee463411d87c701fe1f2234dc07100ea20b43ed884b04764bbc8ae4689a0ce213a340d32f0bbe404233ed035231d19ce03b80711ac2355232ed24d02da139224ec9ab12360acc4eb429b893a039414d46578686066446781c88b7b15742de42a3854634ba10acc27183e16bc61641ff8202029c45b842b07560a2c7f6909700de07fc10a46518572277a30ac40b27d116de6dd85b70c29193661086408c2b33c408a8d90861f0c3c90f4605a18a44aa2ebcea71d9e248a2e1c5510aaa2c5a2dec05f13bd16ee2c7805f019a02ba2c7c04112163ac44814585805e424a2b5c2911e4e3b3a2a6c34328ad0c5e02f83168a87174429fc0f30c4914f67608519a5ce487228bc87b0bde450a1f6c4ed07d9144e1a992888a2348cc2be45058bfa4a82022c045226d133e19b84ce8a0715742d94501855a181200bc3fd002d098e2b1826280bb20fc02e4399800a0e6209ec5f102790bd61ef82f489f7128c5e044f1869e46fa26ec6f311de087c72f44d986960f52269d2e7248513465198b1320a613440538b1901fe2c5c1be84ef055217c4079917b036a076c0f081cf1c6a2c342fd84d31fae13bc2f882a91c6a03fc58b83a70b7a2c341be80f30bf618943d487330f3a39b43d2868709b21374563915d092a112c8a981790192446459544dda38a16348d6839324b612dc95a825f04f610dc415882909f513664ad91ad1de22552269cacd07762582268d053014e2c640798fe5162e0ad499e80d909a6497c8bd858b036a1364254933b0f4a1a1c26844d9959a25842dd8d452569134e0798fe5162e134c2c8405d81460172269c79f0f4a1c1c34384cd09a303cc5478a6f126e09e495a83930b16497c54444cda5ce3d2a0e9c0c91ed9052e0e9814a895303cc3dd4489a0e62c32239c71d1afd0906120917a829713bc2a1814b27b510e62fc9188833f02840cf43e98c0e16341f443ed8c1a1e5c28c43e9869e13721e3c557077718943cf87a50de61a1c09dce5f0d464ad2019c5a50c2600cc09d435d8be2448a142c28506b90ede9ea87690f121d9c736858d235a1dac8e291511df616d21c9c58d0aae49721b3c0f3015e0d9c5bf436f89c245ea1b3c0cd00810c9e2ab8b3685e33ccc44642e9a0f2029a162c7710b650ac633580a6855703fc05342a786fa03c212bd3870a2d08362ff911c81ff1614337917b0be2417407f939321d103fe106858509de145407f9484841b095c106843d0951083612b84ef0419095e81885c3165109461af9114848315fc12088ee849f19042ef8326849b13d4a53424b8b0a17c487b40c18a9a4b34060422180be268a106c58520ad076602f889082bf441c07c41558b020a9c7eb4151a612029a09dc4ed0b0203b484c851681df17e491d8532815f518c1624099813a41d40168f7e812b3c847a54081869614da023c34f223900ce333917e804b3cec7ce4015802a35ec2338de4802f00bc0034015802e00546ee80331bc600946a981531b5a053c6d580a302fe1b3c79c93b319f61b34361914902a100ce00a8ddd004a354c0a98dad002e00cc67d809b02fe1b3c79c8f6b1bd100ce0128d530086029c6388033081a13c404040339bbe00546ee83891bca015c0128d5302a636b40a78dab00e6055c02180a718e20204019824f049a09147468dbf1baa379c01c819b08e61cf433d803d03b100ce117801718e23764050817f0d9e3cb436b84731bce09447468dbf049600e46ea8de903363ed200ac0251aa6054c6d68043014e00540198095008e33ea04acddf002e) (ReplayFast.packedGroup 6 0x2dfc30986670b4a45c4a018659010e0d840d6415780be275a0aac33723c5052e80380a6825704ac11a823718f904ae62b823318b104762338c2081d318d431e83831f51031677e82c91f6502ce2c7818f284a13ec2a88b7e811b17543ad408b811638242d88e20811716ac2d68e02810733fc68c852f1a4501de21f865080eb12148e040738b822e6a038c33d06be04fc128815b02ba4274a3940338c06468a008c00d076d003e062930c801b055c059879f001a14fc2fc88470742055c059879f00ee0036059879f02ae01cc00688050bfa399c31285570ac6211c0078011006651f4a0187d707a605544ba403380660044007933d0fd900ce0ab8033100a02cc3cf85fd0c4a00448bd81b5001e003403987b5069e476c2c585ad27123eec3654011801e00340ab8033100a02cc3cf85fd0c4a155c423855d00e61ed43f3947d2796488c438400f801a055c019880501661e7c2fe86250aae211c2ae872d04f24c4c1bb8345001e21c419c8860801f055c01980b30e5a2014006827906ee0d143cf931300be01c403a823b0dea17f43128557108e158c73386210a7a1a843f9833924020472006c80501661ed43cf871302ae00cc1b98621001a02342fe8e670c4a00441a791db2336162c007851f0a4e020c16c88ef08ea398400a8317020203a435c87630971003e059879f0066055c733872d0e26003c006808d0116166c3bf86b30dbe07c416c8475061203a2041c15701661e7c2fe86250e26480c293928303ad00460ab80b30f3e020c423920303a604ac438938d050e0042095c07322f63f5c0a58241025600443f6424180221a82095c12b22f5074e0ab80b30f3e020c423920300be21bc4ef933d22f61fac095c1b5049d020e0ab80b30e26020c43a805f22e2277c0f49283068a0ce4431408380e62e3497687ed0d421b1c43880ff10d101ce0ab8033025601cc40180b30f3e17f431288270e5a020c1bb834503a6209433185a10e32090442392031041074e0ab812b00e6200c059879f0bfa1894413855d0aae2084423853b048d020e019815704de4e3441282790aba1f4c99e882080e702cc3cf871302ae00cc03a81d30bfa4ee476c862503d209bc03986a100be4e348b887ff0aae211a039c0750066074c731871f1d82055c76c80b30f3e17f431287132772020c007808b00e6480c2ae921f1d5101ce03a81570066074c03991b7036a398c38f853d01661e7c2fe86251db209bc38993b903d20dcc3108871271a45c41cb83ca83a7205405381c5147d04ae059879f02ae04ac3dd81d300e601d401981570bee46842c580b30e5a3d7413785ad1026202c2bf8b7483a701cc03a803302ae17dc8d080b30f3e1c4c007808d01164ee476c86890f7504ae059879f02ae1eec09585810afe20842ae88248257029c05987b50066200c8cd84b523b6162c3cf81570f7604ac410855d0ac2209490c8816825713bc81888ef1fae095c8e881c91d1502ce059871d1086017c3fb918f05662062059c0b322f61c740da805f0e0e07843fb8843231e0d740e982be81672114379807100ea1f6c8c686b480ef12a44284033816620b4019824b02ae01cc03a807701e20a9c2548d3d104e46dc3504077806601dc125882d02ae04ac43887bb0756211c2ad842b162504ae03b8033016620b4039807500be1ff48db82a5104102ce4168077025602cc0ab80f110b902ce0598157049612a4079803300ee20b443885a3060102ce0da882d02ae092c019839d05a500ce01981b5016500ce0198157105a01dc43780f100be1ffc0398075236e0df441240b38066055c125882d00ee21bc07884a910ea017c3ff86170cce01cc17e900f0fd602cc0df8da880ef4b9c02f803300ee1ffc0ab882d0496098c3dd887500e601d48db882506624254799881284c7017c3ff815701e645ec40981b503b6093c3f54077825620b40ab83bf267a45ec03b80f31fae0eac7458e891fe6211c8b3867280ef20b499e917b12c601dc03880751e3a35642b98d6283af017c3fe403382ae20b412581d70a7e03c4095803310b9093e03880750d4d00ce41681570496075c29f80f10c4a158c2ab884700be1fdc038807522f606d429d8033049e134425e87d6849f092c0ab81d70c4a155c42385810be213d466d824f0c320f4c22b424f8256214c0eb824b0f5e055a0ebc12b03ae017c3fc41d782ae17f4095880703ae055c2fc8847105a2cd4095881a83af075c33e8157049603cc233862883af055c2fe88070257055c41686d901e2093c1868331025621bc2f8858103ae218a095c157049604ac21c88468257055c35a830d105a1b64078824f0496098c16084530c3204ac8bd84ed03c218bc930412b82ae203443885fd05221eec2b184f512ba3e34913812b252e038425a858b03d240fa131c157105a1b64078824f04960c9442a8e6b04c61f1c4ae819510c10c96416830d066217c4053858103ad0c360ab882d0db203c4127805f061a1ff43f787f1064a1a8c400432593be01c403a83250e421c8c37b87bd2606211c29d917b26421f32186c157105a1b64078824f00be092c18681c510c2017c12786d902ae20b4078824b061a4cf419d85fd006620948c7853d0e3d00ce125882d02ae18942ab8033108d0cee03980750d36200a186c15700e601d4186884724f218942ab886f0d36)) (q (ReplayFast.packedGroup 6 0x1dc4ef4239a43a3d2c506419da04e0e3c01780630d1e0b640ce91fc845b18fc327408399fa020a112d207061507fe8ed919b08620d3c14887330e1e1a2c1bb8379243a0e1c75c41dd862607fa0d9c44708b9050e0528425054d03be2ff858d0aa2139c3b68775233a06cc29940db8b1a190c2a884e705aa036c07783931e8e14dc3d281b30eea1a1c36f915524b6108c0528324827b0cdc22a40f784120fb2076d391243903761b493c6810f07ec1674045808a021c15485f10c3607ec9d28feb2225021e06e80690f3e1c1c8bd81b51e96011427685f10c360ae4548828f0bda11649d2404589da160412b861b008a3f5c034879f0e0e45ec0da80dd05720a3c15f84fd0be203cc0e781fb06064e8488982cb010e0f7c6b48e551a42395c015944081bb029c07680dd09da17c430d85811fae095c3cb82e71fc5037606e80ed00be0d14276861b01e613f417185470b1639cc4f140ed80be14ec8bd84ed0be2186c4eb913f0b02162420e825726c60b1a06ec05f038a275a034c53f01b601a40e2879080d314fc03485f90bf62e4406e80f30c5201a490d80f30c5201a406d85a509ea14fc2fa86210b0203b493d8d1522f601148738d690352090206ec0dd0a7e17ec03480db00be17e41d089e881bb03cc314853f0ba2173423382bb0e161db4232850881b703cc3dd80690a7e17ec5ae4079804645ea034d02d0a7e17e407987bb00f2036c5e2404f80d20bbc027407981e61eec06e80f30c521eec310935100f22e8a06ecb6901e618a43dd823f2202077206dc53f0bf203cc31487bb200a08fc5b440c3870a0a9a03ec05f124101e607b8e771f1900c649b805f151a43d45898a8f0c1626a2011c1b5076e1e2c37a80f3045e04ec01882ad0352185c27785f103c2008c27093630bda08b4061836b05d9008e00d8617004601e409e8ad080f30aa4116403181e606d41db86f50f1604ec11781cf03c2006c018821f047208f403c85af00fa2b748d784b527d62b4203ec01b036a03cc5e182890c4a1e7c38382bf019201f203cc01b03c2073c2c081b5076e1e2c07985b30b16497c03c80db15a101e603c83b70f1603cc5e182890c4a1e7c3838f4b057e03240a1925b01ba2a020a1ca7b01bb0cdc8f8407d839e08b419b814301b900c607981b5076e1bd43c5813b00360b544778fc10b1616d4139827b06ae13845e182890c4a1e7c38382b9057e0a54112823d006201f434f86df03de37f41008dd6844b06d407983b70dea1e2c09d8fc111de162c1ab85b504e608bc11243578b020e8a112c01b03c206d41db87b701e60b542708bc3051218943cf87071e960ae415f8295019208943768725077e0d5c6be43bf95023db45b442ad9f82185c27785810be2073c0f0851527b60ab42bc43b79d821e842a182b88033029c0e28b66801b003400c43b3801a187a1d5c00d16890e760068f0c870f00349224183801a060a1bfc00d0a710d8600692e486bf00345ee435d801a0e1a1acc00d1e1d0cee0068f7a8673003488d4331801a4aca197c00d22c10c96006909e861b003439f4301801a19ea16cc00d0ced0b4e00686ac8123003404842c9801a1a92160c00d1e5d0a9e00686aa854b00343d54263801a1e8a128c00d0f35093e0068ef8848f003478c411d823a329a120c5f10832160481883b306b24e84757423b848208ec27f90f501e60f342c8879f0e0e1c741b281bf12a60a1c57a8343091e087c5418ea70646032409b86528483017c4e380f3048212a4279879e8483040427f90f503ba0334772423b879a06d408084ff21ea03cc02f823b0b221e7c12084f312310906a0389ce847708bc8a18287076a16a465c8c9b1952425c1008bff0b0a31e20ebd41716fd05de9b78b0882af0eb44e340bf837e431c90e407596d201d45b28b0f206e029a03acb691cba01d405f8157014e2da445991eb11ca04c43328317194e15320abd4bf267a2eac80780f0817f2da472e8b6680eb2da472e807516cd021e7458fd680eb2da404381d702ae25948478075017e162c0bb8aeb047603cc119423ba11e2bac52b85a506fe028a0bbd17b036a08ec7eb85a502ee087c120423b8c2e0aa41b582ed047605ac197423b8be215c42f680c3107502fe11d861705520dac88286370c7243b4123917b19b602fc17642478cca423c5d5423ba11e091c5758a5704f2028c2ab8bb322e207a412583450475092e7ec928284774b2c5d540a3801a17f413c908f10b60c6479986852282189481d85b9036e09b4064879f0f52109c379873322ba05e405186ab0dde089411d80792931091e8bd903111de06d4757821f280609061208a2514b22b7c1e342418a7a3ccc37a85571cbe2bb203ac1570b5243d456085f104f20904079832722f628d42c084ef165606d40e781e11f76184c2d292e928060d1432f83a300ea3e82120cac121ea08cc2c582410c4a2c9c33290db0b020cdc8dc42418bfa17e451a925f165508ce13c8adf2075075e72e815703ae08ca11ac55d05f508ce0e98983176e2a9c57781bf052609e4a52908114b60e845bf41d782ae074c4b2908f16c1021e5b481571cba2c3c5b4808703ae0d84198866722f6481493b41d7810e074e8bd8fd70b0213bc745937e810f2da40438bb729922da40e988f311662eaa0e9cb2d14ad021ea6480f114b60a444c181bf2102) (ReplayFast.packedGroup 6 0x466c8ed826b014212dc1ce401188f60cba007c031001e004402e801b01560d0c8f140ab9676006c87a866113f1004600d801128ee0044007805d003602ac5478155017502ae007896100be02ac4ea40bb801e2cea055c29305aa006c91584d11f162c5a008c00f0022038c4b08b3b001e017c4ea8acd00ba006c0558b130556401c58b9079118e09e458681551a76533454740ab80ba006c2f792d7243e2c5c382918127261c4483c88c71a76122454740118036397451e400f8022003c02f81f68023003c05d805d003617bc008805f123226a415890208023003c05d805d00220aac58b93030f6a1ef402f871d0e66246415681db06864832008c3530532003c05d85ff00362c4c0088b21161a017c8c08919118e3504072858b05ba4d1484d401189ce0d4c05d85ff162e170c98191630f6a015473a845f0021003e05d801b001e03bc05582ab0cd22c4c8c088c7029218ac586414989ce0d4c2ff90730e261a2c383871d1cea1ef490e8fbd08a2426c0dd82670e8902ae00780ef06a60a4405d85ff162e163498180330f6a1edc383871d0e2a48747538fbd05b602ac0cd81ed0e8903be05d895300ba006c077833523c6029a077ca851cf6006a007c01b0292003c58b94af017605240078b1701de006c2ff8643245618746a08a1f1a76162c986909b02f21ed41a1818681df52c400d400f8176006c00789271d3a02ec0a4800f126e16a4321834b09a2170c077400f803617bc2a68149003619b43358639150a2afc2c685ff001d052602e801b20c206c458b8149157d06c602e8f610035052632185a90b1a13442e1814900aa03bc1a881b12102467414a87670ed207bc73687891dfe47142d981430b6906c60d8835100aa139c2c685ff038606ec8b686dd0dca1b7c3a182c104fa16d43c4878b0f0e1da43b98e6d225645548e283891f960c0423c82970ef106c6273858d0bfe06c47918531084a0b120d8c423085a37e2077c4e70b1a426c7b487311dee1edc3dc80a101de1dcc37291550e9a511a0a4c5a90b86139c2c680bb0bfe017400d85ef029214cc1a887750ee61ee43c591c50b6616d4212827d086e1d1c1bf88390faa19ac81040bb8c8607740d88b170b1a089405d805d00360a1c830822503622c5c0ee8a1f0552006c308864309a20c140df81d4850f08940d88b1703ba190c00d84d11f1606fc14782931416184418281d4817702ec268423b84f24e9a112c05f03ba07de0fb8998836307740d8801a83bb08ec1128b1300be006c0ee8b1725ae0a1a0eec4e700be17fc00d9181118e07744db921f05221c2c382867f0eda0b3622f857c84770894589805f00ba006c2f7834f04762c5c8c088c7059a476c3da87b70e0e1c5490f80a7272641e424489a8859b0b3402f801b044a2c4c11d8b170cd20d3c2ff805d0bde162c29385c704de0ddc396872f0e0e1c5490f93b913520cdc82e42cd80be089458984e7017e271a11dc55107d108962ff82ab162e16341128279008d089600d82ab162e017c02e82250d161ef4981823b044a1c4c3838518844b017400d9249055a00c416688c7044a0ba4586422585220b5432190bd1a760aac58b805d09de3f5c8bd8257036a0ae43828e6d238a12d41128ac0859b052c00d42ad8036017c143d067136d08ee4db9061135107de00d830503ee272a02ec36500ba160458940e39cba006a02ec4ff0dc600c455f805d0afe2c5a02ec58300ba254a007c34b001e4cda02ec1bf0caa18dc00d90ef146500c6833801b814e2c6400d805d12ba22dc58c801b00ba257403487a90e662c4c87a8b1701e6017c071803113aa26dc2b78d27228e49b47a983770b1612d448c817904de46f432b89c88063006c3718b1900362c4c02e8b1712ba01a43cf908f01c61c7438380f3050e00c44a2823b23aa020403c84f5043e162c262428792ba2afc1a180f300d21e7c38e8707150601e6859817900f1038e00d805d162e2c644ae82a900d21ea43998b1301e6017c06e89c91582423c17d840112a9017600d8b13163215fc02e8ac3014e038c10984b11466254c4e3922d253e2e7a11dc05f162643d458c87d5123225844ad8031128a17dc1d9405d9632006c053805d00d21e74736879f01e6017c2bf8b130476231c0c8895306860a1c16684a50dc62c4c541871d0e0e1da41568079157d0ab60ab89b70ade0f5428440798696132a02ec0690f3e03cc02f8b130a16271a00dcb1900be0174156801b1fca2c5a00dc0690f4a1a1c3cf86f301e601e48bd81b50276006a156c05d05aa13fc15682c709a10ab602f933d1231006e00d89b680bb3f9416c8b1705c609e458c805f146617f42c084ef0be20b1c02e917b064e095c0da81cf05da189c1568fbb138d0ab61638373069e34ec5a484930c320ab403a42ed86e61e7c3d487070e66487428d926c80bb0b1c13c85fd0c4a40ec2dc87a9084e1ccc8ae926d26260d3402e42e7a2a207fa171cb1900be0b645198b1722f606d417181db123225847998cc30b5a490a171c0a70c86071403a42d9814e036455f40e381c60b3e9c980a6859707848bd42c7963e029a157c2af06590ab6317927127410a2619b813f06d909ee11e81c50f221894332908f21b62baa111cec92722088c9dc42738a5e0052120d199077a000a11ec23d047f0364053423da99203c4a5f8b6a80ef))) (q (q (ReplayFast.packedGroup 6 0x2fa205cc4d7014d0226744800318d232c4660816900932ffc016803f1936097c62a804908523324a438f1f182501265ff803f1936027419d83f119a5001663a948a800704c400182010bb2176c02681dd0a96513c1638004806b0f7c1da40058bb618ec7854003806a000c064863d000a194c053400582d606140964003800617bc05c85f11d59000e01a810101720634098803f0be218d42f781a707a60804001811f024a00145f68c97186e311c637809b226a32340ba84df01123262002c0350262063405c81a70402000c092811f07a6147c08085f10c6a17bc0248bfb17ca00140ba84df17fa02269c7807108ea15745ca400597ce2fac5f2803f0bb2177c31e86350bde0bcc5f8838329260b5c0028495145d012601a8131031a0f7c05c81a707a208040018125023e012428f8101013a019434786950d2e3c4c3688703021a067404481a901a2009a088c6350221022604e8c8518da30d4a249135002631fc044817508ea321a0cec22f0c6a096c36d827f188a0dd4639819782ea044626f80a6821b02740928049020217c42f981e7032e51240bf8c448007147c080803f0be217cc5f18c29183e308c60d900304ba1a3c3488f130d3a1b6c0f88c1d032e000c7ed8240800700fc60f822f04923ffc0014035806a07ba082c52916fd03166128529183500d601a80b9031a04c401f85f10bde2fec64b8cb7013a00bc80186910d2e1a7438181051852080477e80c518ee02dc117825d187a09fc03d837318220c5c0a982d51ede314a082c02f00a20f7c2f885ef0be616ec28f83d3021a30f408280a911c2223407980fd08c60674450410d807e325c31e8201018231dc16a81ca806b02e40c68131082a086c0868bf3006a2f8c083811117ca05945f34035807e2fb42f885d90bbe17bc1008efd018a2fac05b822f04ba2f940858be702a62f8401a87ad02ce0dcc1798316821b086c1ef803f0be2043411282011dfa031405b822f186e30cc12e8206844b086c08a8113021a30540b28c16843717c42f785f30b1e23841e980fd0b81081e10386ff1e720194801810d1875081e04e85d90bbe17bc13f8373062e03cc17988e1021a04540b38c2e817306341ef8131036a00fc31e86350bde18ec2f981ef287e2ffc64d8cd3005e081c06a93cf0d1e1abc10d8efd016e02e461f8c41021a3e8c17888e084371abc01f8c9b023e30fc1008c79013a040489a8cb10436472c0b68c40843711d40ba8cd6840f06340f7943f08d2334a0fbc16919ad07be20a818c834f176c2ec92b6831b003c0d3818d17fd069e0d3800f03b70ffc1fd8bfa834f003c5f9818b196d04c6098803f0be218f431d85f317de327c02681db034e32a480c81dd19420fcc0f78525195607dca43857304a907de653822f17de00fc645809d0bb618ec651857b049230240148d35092e1e3a0f7cc9f009a077465083f3007e322c04e85f10c7a18d431d85f329120e54651856d079219343a191e50d32040403241dd8be20ee20edc03f0435072e12e8f07279d04c6098803f0be218f431a863b0be6322c5f78cab04c200bc10d8ca9034e16b41ff8eb5045e0ef43268469194d04c609883a7082a110a098c03f0be218f431a863b0be6086c0d381311812322c5f78ca920061a4434e8ca708d219341de822f1ffd04c60d385f10be646642a085a70396420c0988444831b04cc0c5c407289504ce65b810f87fe334a071c02f005a317a01fc03f001e17c4099818b021e0ed40c681d501c62fca0eac3ff07ee2fe20c6c5f1007e04cc0c5810f076a003c10881dc821f00fc00785f10bb617642f7818d021e32cc1ff8bf5040e152c17a418b8266062c660818d807e05447d083db22be110a0c5c03f001e17c466683b519720fd46694133807e003c09983f307ce043c65c413382662ffc1088ca882930ed465a4133807e003c1f783e5196e043e01f943680e3486c5e0404f9166029a01fc03f009e04cc1088071021e2f9c0a4816b031505260998211021e013c5f3803f00e22e840a4818b97ca042c5fd410f807e013c0998071021e062c0a48c2f021a314a0c5c63d182e056c082816b185d043e01f804f026601c431e8109021e062c0ad816b1829062e01f804f026601c408a8109187a052631e85f303b501c61088071029231543498bfe80e317bc47082c70be608140a885f10bb6176431a85dd01e603f47d485c1114224241458edb0b1e1e742a38e6d0b16029c28980711a5222ba099c04f007e0f7c624813317de026c7db815d97de312431e86350c7617cc0ea810f02d60cfc3264133995205442ed85d9040e00540998ca10a52152c2f78b7f11d6329a099c6350bde10349098ca6809f0624053403f807e029c822828d058e029c822806d0bb617642ef863d0c6a18ec0c6919f02e605bc099812d040a082c027815d01a24bf4122802725ee515201fc63d0c6a0c440c5838106c60654188863d0c6a17740c5838102ea05b425685f10bde00fa0eac1d51871077665283f7193d076e05b816b25a107565f78109189106c616385a682a350a4053414998d2082c65440ef999a2ffc00794671d0e0fe465c40e3880a32d200dc60106a63b32007c00f02a2006a007c00f162902ee1a7829105761c1c018c72d00620de2055d29106f101763d392391ae500c61a787130e5a1ed475c90bd06ee) (ReplayFast.packedGroup 6 0x33642a08cc128ce007c6548201002d00a60048007000600a40158541199a336401cc03918d2080465440398be200e41ef83f928a100e601693cf0d321d3421d402b800600a40fc8009000e147c2f885f3198248fca33801f203231a401693cf0d1e1cec1e48cc90ae602646444029800e2ffa00fd4670826003a00bc25918d2521c01693cf19923e147be4009800e00fc64d4007801200fc003820119150026004803f000e2fb40018c95080a147c62c91dd0d2e08743bd8038801300fc0038bed00063254202800f013e147c2d58c9d0a8232442098009040231648ee802d0d22402c34e8c93290e301c2b9806300f5002601f8c8b000f147c0018007001216b42d88ccf0a82000c65e83f3001e104c01f9461004a00b47f7900b0d22331434e94871f26303a004c0070a3e000c00b83df003e09840148201007200fca30851f0eee1df439d869900c23fbc004802518d61e142a08c608053007c130851f000e000c00b83df194a010465587770efa150439d8699194252a40048784803f147c0038003002e0f7c0fc81fb0be6277c01f94610be2007c0128029043a01043b2877d0dfe1a6414094a922de08bc015824080830f7c28f80030c6a17bc2b482c702a2029c0c4931f203e31240ae9213096a06048da891280530f7c01f94610bde00a401cc5690aca18d42f980a7263e03f2014c7650efa1bfc34c828300ca0dcc0808316804b31941008ca4803f00b49e78eb50d2e06fc51540178be2003c0ea84050291001e00185f1000e003c0ea942e800f000c5fc85b117f6000c31a85ef255a4c749c74003807e17c42f78003002e110c0128415000e2fb45fd80b9042e007c9f283d3180216b48648bd2803f000c01f8017004a001c5f680b9042e17c42f7809317a616b40d88c00800f005c2218025082a000c01c803f0be217bc0148c9718b2323c28380070d2e1dec10e82170092024c5e9801f079e029c2f7809316fe00fc2f8945913224a8c2c68c9c803f00fc62c850707be18f431d896907ba324c00f9125180e010478a4049882a0f7c2f885db0c6a17bc31d851f27ca0f441e9856700e217048cf85750986107a014c003007e085c014844307be000c0128039013a005c03086970ef610542f885db0c6a17bc31d80490a3e4f941e9810d0b5a31ac65d85070ace01c42e085751d5e06447a6410d87a6147c1ef85db0c7617742b48e690aea34a47574049802e024c02480eb8bde2e0a049c5db0c760b1c079851c8093005c00185ef00520094759804908ca317a024c017000600fc10e80290886009420a83df0082119404c8c80808317bc2f8803f1cc203cc5c980b3043650a42a2402988860f7c00180250072027400b80610d2e1dec3818c67196e141c0148cc70092010404985ad19aa15cc04c8c84812717c42f78bd303e603cc7308c8480830f7c28f93e50aca16b466a40298006319c00b8025196e141c22183df0072027403086910e6e0e2c1d74025804a01040148cc68083521c08a402988860f7c0128bfb007e325c0018c67005a4f3c347873b081232fc00b83911f0203ac28f81b119a900962218409007e044c0958f91004a04b404d810d188d00960018029002e110c20485f11f123e44095811300920f7c04e8025005a4f3c02086950da231ec0a98f9d1899009604e840907be17cc63080410056306458581530202310c012806480533e4409581130006005c22184090092024c096813118c2300c01480408263024c7c883df005a4f3c348869d00823e4c605404187be00fc2f885ef1f0234d428f81fd092e2e4c020412d8006005c024844307be00fc6488c59005a34d480584770a3e30dc17b81fc8257044c001844307be00fc095948718c6324c01693cf0d2a1b4422281891f3a313a095c1130006110c1ef8093007e04546318c93181a3fbc7b18f92822b17c431e83950229044e2f8863d02262fdc1ca9487022b513c5578f5f2579044e01f8bed0c6a044c7f98445045e06245f384df121a05d45f841139f22110c2048bf500062fa401f8bed00920f7c31e85ef0c7609645f082371f261a7c79683c927b2147c23781fd1726221a05ccbe90a0e2fca044c98b0aba264a031c03f0256301c6018231180901260018088802f334c5ff8049002e000c1ef803f193631a404e802d00c21a3c357817502e2059c0b68cd7187e16dc7378c4080932ffc669804b0171005e0018c6917fe005c660802d19a600fc0318c9b1962027412f8049022a07da031c017082a04b2003c3df007e018400380630126311c0898153183d04b600b80e38be2003c0718bfb197e0f9c092c3b5196d038e00785f101722fd41f1942e8173003c2f883fd2889005e00b8003007e2ffc64d8c691962334c016804b07be102410b80e327ca31540b480b8809718f431a863b001e062c0ee804b023f119c06a4017802e000c31a85d90cb6335c6588bff18d200b401f8c9b04be0274669811519823a240c585a7017104561f8842d0675043601f809d0126054c2338c1e817300fc5ff8c9b18d232c466b8cd9013a00b412f84310675024e01f809d0126301a044c03f042d005e05c803f19362ffc0018c69013a022465c803918aa005c34b8703021a085a00bc061002e04ca086c03f193632c42ef863d20123e54644822f299e06b2071c11502f900e60718bf30072)) (q (ReplayFast.packedGroup 6 0x10c4740832f08fa31ea012c025000e00fc31a863b0b9217642ee8cd5192e30f424584db19a2332c65f82610862014c0a185af0ec22ebc25589690a3e166a012c0070782124491f8cd5187a3344669801788fa14945ab40078006001c107801708ce334c0148007000600ac01a8209004900d623380168057005c0158029000610342058467007e18d431d85cb0be217bc64b803518cd005e0158029000e000c01f85f10c6a17bc31d80170412325c6338cd3004a103420585cb006b332c65b85b10a0e2f4a012cc7719a6176c2ec85ef197e152c082401f803e000a00bc0030c7a17bc2f98017004a03e401a80398312232a01ac0030c7a17cca1580f8804b17bc014801711c200ac0038003007e17c42ed863b041200d401c8041004a306428384fb092e099403991eb252e169a012c0030076176431a85ef0be647940a98799007a008401280d309be232a020c0030c7a18d431d80d502a600f462a810b187d00d6001802b0bb218f431a85ef0c7617cc354803501aa054c3cc803d0c2a484a01cc0031846054c01e8c4b021630ea01ac003000e08240158029007e17c42ed85d90c6a17bc31d86a90816172c2a580b316fe138c0a980c4802f005c015c007000618f431a863b001e00ac0938035185203541f783fb184a002461140358056001c001803f007208241178121020200d431a846718a6325c61e8c771ff2065c657403980063c0400180070056049c01a863d02c100ae0158035800e000c31e812900de058c3414029800e000c01f863d0c6a18ec2f982c7005205e4094820f0072010c02080490246441c12c8c13193631a406a823700690106163800300b217c42f980f301fa010448489ff14ca033408d86bf249d01260018007005204a402180390092334c163863509b62e8a024c2c7000617642ee840d19a6121c46640438086334c00380430b1639c41a28003005204a401f863501e653047d440438072001c00180290252162c31e86350c7601043dd87a50d0e029c02190bf023d010e00185f10bb217bc2ee8e4f086610f42068487025e140c2e04041800617c42ec85f30bba03cc07e8fa91fee127c2e090471e0a003a01cc169005100d644480cd124100a631e81110052032401a815b02d6009201ac0170052044425a82c70b1617c40078467006a1a342b185610736167c5ea40358052119c6694029800e000c014800f0056049c24f8c288057000c31e85f302bd00a600380030052048409391a4805304440018175000e00fc31e86350c76009407480f3007a0352012c007000600fc2ec85df02ea285c074401f824e30a2003c007014d005e03680028013000c2f89430800f50cc00380030bb617642f78009081a32a46538ca1002e00542a5852916fe4eaca0f401780060024654840f193e329c00385f10bde17741018c5b0a0e50a49d585c11a522d9a004c443000f17c42f78017087a003c65483b5193e167c17a400380060024003801e8013038c004800f004a101c001804b002d0096007943717e6076c5ff401f8006005e01f946a80132fec2f88125021e003a003c43d014d000e01f8007042e000c004800f0be2106420b804d282900262f883df001250bc001800917f20fd45fd40098006005c004944d1995005e20183f907be50dc65b40098be200d2003c007000600fc2f885ef0be6005c64a8ccd015e024c00f8025001206fc1188bd3190609e473082fd15fd002601f80030012518400385f10bde005c66683cb07be007c0128fef0d2e1c0c1008c950c7a18ec2f9803904b2094c73081e506060d9c6568c271f2a054c628401f8006329400bc03f0012001c2ef863d0c6a18ec00b8029005608bc00f8e61035a0b5417e81e506060b941948041193631a461f82371826053c0b180d507c2039a020c03f0be217bc2f9809306ce163c0208c37183e04240a68c46808317c42f785f30b622f4c583930f18ba30641ba814d1885007e03180410092010c181804f003d010e2f885ef0be6163c2dd8c1902a6010c06f8c43016e04246184049812617cc2f885ef015e00fc0df8bd30b6216ac64e85a700920c0c172836700a2163a024c0930bde17c42f980af037e2f4c2d881fd0042013c01f85f10bde17cc2dd92cf183d010601f8c9b18d208c4644402b8052005c01f800300125184003863d0c7600ac1b982fd1cc2094c01c8c9b18d23224016825b28b61bfc79c806103ea0f7ca338e87197100ae0148017007e002400385f10c7a17bc31d85f3005639840f2830305ca0104049803906ce163c12c80510b6201245838c1918ba0dd40a98c4280a300fc60f8c3702a604246234049a3ba1a643a6802d080a16c475a808f2945010601f800328c2014464d8c69196200b412f833919b215cc0778cc907be108419d402b802e00fc00180070c7a18ec129803900560f7c077402b807e001c31e863b002e094c01c800918d2000ca308fef0d1e3cf401540398be217bc049898c805700fc64d8c6920ea3222014c017007e087200fc5db0c76147200bc007007e080464582011952024c2d880ea801300241008bee8013001c5ff80930bde17c401f8bed00062fe42d88bd310e617cc05780a50c7a18ec5f480b9261e06fc12c8253290e39845fb81e508422fc412f824e800f001c5ff803f000600a400480070a3e18f431d8ccd0072) (ReplayFast.packedGroup 6 0x1ea4736803b006a2a942528064806b0d2c01a91d480772d9c3dd87a90e661e94343804915d625f413c823303724c4c2c58bb327ee295a00fcb6700e6017c02480f30aba158c2ab8aeb14ae27bc03a8bb30bfa0a441a784f5003e25f413c926d0496011c397872b03d2162c3d087151cda25ec31387931715007e5b380f300e6157452b805f13de0124575856300ea17f41a7803b1d9e0324148822f0686007c552935f007d023e5b380731e660bec52b8069076e1e7c37a872f0e0e3d2c15c8aa5051e0cdc252897d1cbe41bc936408b836a01cc02f8b67058e2da4045808f13ae0bec5b0408f96ce17dc079855d14ae27bc1a7803b2439022e5b3807300be01245758235137501ce0248ad116ca0b1c8bd81cf036a2d9c039808b267a2da4047827900461e9c5088fd705fe029a047c00316ce13bc165933d125601a4079879f26761c1c49d82b90552174c71a804512e625fc01483a5068a003c09e83b11fad022e99e805f133e247c03480f30f3e1e94379868725ce04ea039c07300f70b1c5b4407396ce4cf402f834f00e6217c4f989810a7a134c39787b704ee0de48ed919b08620cc436892e726f647f4085817e80e70d3c5b385fd267a017c03984d3123e49b4023917b0e5a162c0da84dc80e72d9c99e805f04f2247c29e917b0f6e06d48ed85ad1e6501c69e589f080cb0d0c52b804915d60a245b482a322a207fc4f74049847e01c45d5800300e208fc19e8d2b176a012445b8a568093064c11f806500e22a9402f89ef16ce08f45b485f7067a0d4c0c387130f3e1ed49fd92830a0a189c8f68513176607a40708049096a162c74b8b8a80971eec3cf871d2182012c99c407196ce01be36a80f080cb0df45b380f1047e2d8200dc60306a647b400d8f450c920c6c16e406389de08b2030c58b0b1a075a02cc34f0e0a1c1c736872d0156466a028c3ad001d013e3d487330f3e1c749c18f5d291e4d32026c07500d21ea439987a50d0e03cc16a8e65256a49b4213843504da0d6c42c80c28097162c12640498c0211d4325404386a60a6438f87230f421c543de8edb23da1e4c25a90291715010633780a6807f08a419a813f065500e62fb834b052600e401ec2bb00771c143838e6d0e5a3c24324403988ce2b1201ac5f71ce6474c99d86850b2a00dc11886ea8053155c812401f8ac6003c2ab85f7003e2bec27a802903d21e0c94b8fbd15c61c7c39187a10e2a1ef43c9862680534a0c51187130b1611ca00fc557003e1e0c9418a230e2a16b4771401f9f7a3b6439185ad0f7a35f2002c64312a2277c558843f000a261c2c1801e800b298c4ef8afd0c8625442fb8029223a001412540298c86254457e89df1562298c21f802910da17dc1388277006a00146be8d730f6a08c4199400583d2190c4a88afd13be2ac45318029179a13d4591858b12f600145cc870509321d048254035944618b4218859b0ec20a9a014c5f70c420c9c003826f04ee00940148ff5012a4a0a00fca6310da2bf400f8327006a001e10683770a4e001a01ac5f70c4209bc012825b0052288c742862d086200ae050824e805307a42938397036a35ca012c6211f7a4d0438f81b50e2a4a141cb401f8bee2f3427a8009002e3ef43188ec90e3e1c8c38e87150f7a1cb494185050c923bb43c9837904ba041c0548431065d005e10f85770b1635cc7f38a22801317dc88e87a71db2447c218819b0de1001e3978715250500164ef8b9914c610fc20d40038bba18ec2f786350c7a17640018007002e00240368025081a48fc00f800900060094003840d247e00fc31d86350b8e01b400b85ef025e13a400282091956322c2d68ca8804b0024001806d002e001c2ed86350bde00949528039242500960048003000e00fc31a863b0b9201b401280170be217bc0148c9d1976333c66c8cab0b62507c1078bd30a0e31aa014c0090006001c01f86350c76172403680170be217bc014818f016600aa014c5d90012000c014803d0bba00d424580250822001c31d85db097e3abc2ba4035804a00240018029082201b42f991e507b900ae64d85af199900a60018009004a0f7c00b8007007e18f431a863b08ce04746168c23042a083c1048c19183641f406a402580060024003840b247e005c2ec863d0c6a17bc31d85dd00da009400fc48d08ce00f46168c2501aa507c00f4025800600240368007081648fc01f863b0c6a171c20780170bde04bc27480050412022c6544009804a002400380030be2176c2ec85ef005600a41e5402b8012000c85f80170c7a18d431d811e805308242a34009801e005c2f8800919420f8ca214009801e005c0048c9f07f632a200bc007007e18ec31a85c7002e001c00185f10bb617642f7802919a601b401e8ca7185208242a385ba8053001c00185f10bb617642f78028802f001c00185f10bb617642f78017004a00a666983cb0a8e08246534025800e00fca1d4017800e00fc31a863b0b8e005c012816918a500960038cd5007e325c1ef8c3d00a6000c0508025081a0d7c665402599a600fc64b800719aa17bc65f923f085e14949338b7f012631da00fc52516fd005e00f8003004a17642ee8c3d0916334400b840d07ad005e669800719aa32fc91f8016803f329c003803f0c7618d42e38025000604040948127003e335464b8c3d19a2314c26f80a904c2)))) (q (q (q (ReplayFast.packedGroup 6 0x14f4452407d858e17f4074834700fa157402f928f0c4a40744b8879f02f20d0c0c389e280fb0b1c5bd80e9068e029c16385fd22f64cf40da807d23de04dc6b58b5d053625c493682790e5e3eec3d081d90c4e3494452407d858e1c7c38e853d0e5a49b403e40e9858e2a7201ec5f7007a3b9a073c2c70c4a1eec2fe8a4a81c73f6485e40279a72009a06fd33109ca40cc757947481af1ac48ff40d584f2051c19b915d06ee05e41a28d391eed034e26a870c81a306fc288400380061532062c0032085030e00182188173000c0d740b780061e02059c003291902be00191428157000c9d040a9800634aa052c0032381028e0018ea0813f000c320409d800617b204cc60905bd02560708504806f0b1c0da9325006d01ee066911723e500de8fe91f3019a228a00fc05f00f6003c00f8621006e0ed424f83ad013900de04a800f00f6040401b80c9014a027c0518098813f158424f80991c1e13c4218809e814b01ec0078095006e035c0688f9b045e03242b080a90bee1eec3cf879d0e0e1c747368711014a3b3c8ed83ad0b1643e47e29015135502a603d8095001e0294051c2c7001e15842fe86250f3e1c1c76789e2806f029c0c88101058e1584051822f167a04dc05285fd0c4a1e7c3ce87a90e3a39b438891ef093e1274003803705662a72052c343058e158424f8629147e292c3cf899b05661c1c38e80791419028e0518099893e158404c91c68147029c0c885610bfa18943d487330f3a39b43cf871d0ed20b1c1d690f90a1e001c88c80a312364e444d540a38a1607fc4b8409f869e17f431287a90e661e743888e6d006e246c3fa90e106ee0284138839c8133266c2858928812b003c03d801f075a127c0538095038a02642b08621076a188c3cf8add0e9e02740c880a3159e112c23680c92232027a051c1c52112027e1b881df1c4d027618b8e18813317dc2fe8a30812b007c568408f9e66363c342407b803e003c03d805f011e2b52049d119000d023e08082c7011e1fec4d089ff069e127c9148ffd236a39c43d484310e664c4c05082610739023e08082c7093e018c3ce87a91cda1c4452182c716f600de89d91fd006e0a442fe87d90e6647a4707834f236a42e40ff93131d7210c4130852b03d60284160835d204d022e1bc837701420b1c2fe92830fb209741118ab51c1e01d48da40878566001a03dc01f001e127c038805f13b501c6163805d00f608bc03880630f521ccc3ce87111cda22843e289b3117e466c1739283262609741d5407b858e017403187a90e661e74736807111421f144d98881117e466c1bb8e711ffa09dc138807588620e72038c2c700e10176163807a803f003c00f805d00e901ee5328b2d121101d607888db093e01ce11e80f100e3018c3cf870725c2290a031cedb292d017659880a6803f03d407889da800f001c8338ad100be275c00f814b000d010e2ac800e803f029c00f8a3f000e19ac46b804300f50136148834f0e1101269848b5680870164970403b81420d8200fd053000f01ec00f804916ce00ec026805d045e018c5758a57069e01cc03887bb00862ecc2ad800f00be27bc0038bab04de3af2021cb67009a012401d805d045e007c031807314ae2a9414c8aeb069e15fc979859f200213d410f81ad063a010c99a40738006007c02e822f00c601342bf939317550176001804d003e01748a18bab267a0176026801f00c625f2026c003003e2d9c024857f0bee029c8a19393042601344a487df1276247c1d98ce312fd0136001804d003e2d9c024803b0afe029c109805d133e0a644dd9143272616a467189f12406013c7a3405d809a2d9c024801f014e19bc2bf85f7280e06fc91b856100ba003c0e68aec809b000c024803b003e029c2bf8213272619bc5088a75135e016490f403b96ce01a43d487330f3a39b43d287750f3e1c7407982d50bee007c2d48049009a01cc03a89490fbe24ec8598f5d010244bc13080a1086200ec16486e90d86004c0d28139271501d65b38069009a01cc00f806300e215fc053860b0426275a039c003003e15fc16740718f3e1c1c00f85a900922bac02f8aa513de3d2c149804e809b000c00f9143014d00ee1a5934d0642174c14f829d02721b2478b876104a202442cd80570a69007e5b2804915a22d9c01d801f009a501c03d87bb0f3a39b43d4808f03760b9c038892b0fbe036c4bf807312760aa40328e73068a021c9e240738f761ea4399879d1cda4754859912f1eba020413380a108621ba2038cb6700f6007c02687bb0f3e1c74383834300f201c42528a9080e3007c5b3807b0f761e7c38e8707009a0d0c03c808b0f521e7473682e70bee28448a683eb007d013600f8b6700f61eec3d487330f3a39b43cf871d0076022c02f8049137601341a1858300e6267c996920d22a2162c03889ae80e7007c01d807b009a017c02489bb16ce129406d89af13e20204032c1fb0b164fd2026c04900be26ec5b387bb0f521ccc3d286870bee247c13c81b9251e4c4c7ae89f1068a267c4d781fb0c3626c201dc003003e2d9c039805f00922bac4f7803b16d2013455280650686160c7cf8b6a80cb25f413c806514ae17f41a3868480cb185c13d8baa809b2da402f89ef00922bac5b38319051225f40518a570c2e09ec026403b80e6017c4f7804915d6007c5b387bb0f3a) (ReplayFast.packedGroup 6 0x2456a402580be0b1c4f18025000d012e99e8fd705fe074a012c0a70096162c012917b11de4cf47eb82c32131012e01280a700be00a425a80d9097e46bc34680f31fae12544ce82c3159e006c4d64029859607240e7917a804b017c00489da802f00245bd4013a43a3d2c4914009802608bc27f8621058e019400f80f1014e160c05780290aba154c2de8ead1b02291c5c28ad9165a13d446f806d00123aac159865d1d5e3a2c20a4009869e0a44004801704de0092014c0650026029c05780f1058e08bc0148d81148e2e144248ad90c4a0d3c3cf879d0f5239cc8a3871d0e221ccc218804b15324ee49c18e63033e3d72025c3430546023c4ef40298026021c03280f1005228841638add0026160c53893fb00962b5a014c06500260b1c2c18343045e00a452585fd0c4a1e7c3ce87a90ed21c74388873300de2a747e294b5241901be1598b688053004c04387bb0f521ccc3ce87111cda1e7c38e8065002603c40ef8d7d228e162c25a91bd005228349c18f5d02f209bc32b8a3e8053019407881df005217dc009822f05ce3f14077406580de0b1c04080650112027c2f580a71a52001a04fc0a3000e2a6406d8a9709ea186c04e80130686160c034879d1cda03cc310845b013e116433a81410156129c05c858b237a4c9a05cc01324ba09bc95c81988157400494d84ae8147021c0094089858e004c032808715390206032801309660a1454940658026160c03280a3014d0196034879f0e0e03cc163801300ca2da4053808111c6128c866808881030d0c17c81910382278a032c06f0026160c034879d1cda1e94343879f0e3a1c1c07980a7000e020456c834301b62b5c30d84f501561b04032821f044e44cc2c59001083a062405c89b91d4e40bc19140b985423baa055c1b51e9626e415081d103c602aa032c4b5002601940cc4081802601a43d487330f3a39b489793831eba020425a817904de162c8de86568113017c4f1406580d21e94343826f00ca4722037c013009f0d0c2c380c5014d00562558006802701bc02f8089002a029c027801301e601a4a0387a50f52277c3438733256a49b42c5834501ce19948824013802a013c05c908f002603a61638b848027022400a80a7009e02e48478d81037e035421f82b90e1e1ea431387050e2248dc54c8013148d022604480a7009e039c02f81c5137502e602780a7058e039a044c015009e423c56c4015928e013c05382c701ce0b1c00a897080fb09d41a44015809e01f407980690f3a39b406a879f0e3a1c1c0538079127e036c49e801500ca497200ac0d5009e029c03e80f300d21e7c383871d0f3a39b403c893f01b624f42fb801500ca191a00ac04f01aa029c03e80f300d21e7c383871d0f3a39b403c893f01b624f400a80650a6d005602780d5014e01f407980690f3e1c1c38e879d1cda0bec03c893f04ea09f406d893d03f61f440dd81c30f4a1a1c3b482d50c8a140c1bf84250e8e098c1648015060622ac06682bb052e0c041d4843680f342cc03c912f02f218e49ca407d81aa0b1c02784ff00fa1574044893f003624ba03ec2c700fa029c02780e701aa249417d81bb0c4a4074342879f0f3a1ea405087070e3a39b42eb82b70172451c739843104c203a449187cf211503a6173801b127d02e6163897080fb17dc2fe8932809f029c2bf821300fa01a407980f501aa02e4074850b128e24e438385a905263d2c02789708173071430b80b880fb13fc03e801e81eb035427f879f0f6a01a400f80a721aa10f40e6866f058e49e407584db240612d480289350c9503ae034830681d303544dc89ab13c603a40ab90f919c62772074c34b21aa10f444680e9094603cc2a988931335039e06a80e700d21ea4399805f13be246c4dc89ab241e278a073c5bd0c42039c18b80d506e2017c4ef800701ea077c70b40e780be03544ef855d01ce246c3d2879d0f52001c3438e6d0e6603ac31b80f503be49b401489a7132e012c4ee40f5938a011c4d240eb83224c7c26f8433096a39944d3899723da271206ac0a701aa001a013c191099e001c19b81470c5e0abc01340e99ea6485c8a3407d912a029a00dc5fd00361c543d08edb00fa004a00dc01b000d01f60038299069e17f400d87a10e2a3b6c31293b905ba148c2938779261a00cc238810b0d89006e1a7871f0e5e1edc18f933906f23bb46be8137043e05e425a858b095a179ca09878d0aed004e14c834f27720b7400d8f5d06f2028412e810b02fe1b3c36686df0d8607c436d914900263d647ad401b85321cb4395871d1cda106c00d8398808f029c03e834f0052011c07481371ad603d477684b5095a179c075858b01fa087c2bb863711de0d3c01480f51dda12d414c80a70bfa224c07c928f233e170207ec5fd1cc63b6438f85ad230d03e610f87830aee3a1431b905081eb17f43da87b70f7a1c7438a873324da3f12075c299069e00a42fe86490476288c3da87832351011e053807d01aa0d3c2fe80eb0c92011c69387b704f22a5402f933d0a7a245a075c5fd0b1603ac2d686250f3a1ea473682e701df017c4d540eb8bfa4c4c88f872f096a1e846ba86250aba2a549be836e81d317f40198f450e3e1c743d0872d0c4a16b47ae40d589860cdc0c484c880fb029c16385fd00fa017c15990890c5e25c406a872f0f421894313855d2482)) (q (ReplayFast.packedGroup 6 0x17600388c08097001c4e14049800e26fa023c007138901160038996807f001c4a5403d800e21e201cc007129d00de0038832806b001c53e4031800641e402440298006083c07b40278006081410583ec804b0c540014023800e2654999401fa0f2000a00dc5bf000500668298002802b055c4ed40038006001e26080a6800b112c300867e80070064011805f0052001403d805d0032009400d8037003e00e41a583430b06000c33a802702f2061c39687b51eba4cdc13780450c3613d4018806700d2018c27b8015013a01fc0039362806300d49fb8601219d009e1a58f2b25b604dc06480cd2736011a002c029004a09e403c80d5003e1e9c0da81bf22f60012012c05d004d006e06a805d004e017403c801f0032006c01e8029056a008c301803900c251fc11d8005043e1604025401b8052006401f805d003e01e400d8027007a0d0c0538023004a020406480cd0196011c0c8939b030e04dc389872d0062035c019938500fa09f42c9830c8103180c1178ea70e0a39b43888f35266e3f1202ec0a700be00dc014805d011e1c2c382876d1cda3cd404680ff000a02bc0408039037e14342bf84d8811f023407f80051e9606fc0578038811b035400f405d805201e402780d500ba0aac00282c70046029c0288ebd04de1e9c00f405d874e06d494c805d00090196032800881170a443018e84811303340684061804e00a401b80610caa00f2043c189027e1e32040c2c7004501ee043803880f3017c01b4077811a3b1203ad0850f6d016e02f89c0801f016c00740738942003a038c49b001d01be1e1800e80db157c0074007883a001a034c4bf000d01960a3800680c7114c003400d80a60032018c34f0061006e14982910035018601b805d837e00e2002c00516f1012e00280608033001400c4047800a2382022c00516fd00fe0028abc807b00145244039800a25ba01bc00513c100d60028b5a8053001456d4027800a2e0a012c0051099008e0028b86803f001454d401b800a286a009c555001d00262568006800b002499e80048013004c00488db058e00245bd8007000a0acc01285f71b0601ba009c005267a004c00d80f305d5006e0798005004a0b1c004849f092a003c1bd8b8f248212cc03684a5269200d454f4013800a009400480130036007c01182b316c1007e00491fd1485006e0028343014e06440098101004a0b1c004801b00c61e7c3ce87a90e0e1c743888733010e25448fa8187019e0adc50a808b14f1006e002801f014e06441a188f1002600941638009092a008c01f813f1a5e006c1a28b3d051e2b8c92090c9019200f2011c49508ce0014117802500122a5452186b715a9006e159813f01bd005e050826100e9004e0028b1b014d0016053800501b2005c002802500361eec3cf87070a32001c0028013096a00a2009c013002e006c3dd879f0e0e001401282c7228e46bc2c5937d22f613840da933b05720afc14780cd08b60d149e39159028a283c28088aa8027005c00d8005004a11bc0138013008a001c0148039096a473c8bd80230012253401a893c8027009c24a801700361eec3cf87070bee0014012917b036a0afc03d80c9006e004c43b8191012500de8bd81b507762882013c0170036001401b8026807300a4063913e806f0014973800508de01142258495002e006c3dd879f0e0e160427782cb01fe0094163933b057e01ec0648007005212d477987551eda22d455b81a3060609ca013c4950f761e7c38385f701fe009402f917b006e06d48f98191011201da00dc00522f606d47eb80f3002e009402582c3005212d411c81df0f61005e002917b036a0b1c0128005002e47f407f917b01d2292c0118970802f0b1c24a8b5d000a127c0078fd7058e03fc8bd81b50b0249241d88cdb09de0b2c00b80251786029406185f517022e142ab86250f3e1c1c90e8a4a802f001401282c7002e45ec0da801b004e28748fe8f33093e12542ab800f15462ae488081d2804f006c002801722f607840e781b5004a0b1c02f8f4b0e1e1ea4013862701d618a452980b70ac617ac0d58f8d001d009e0028581058e127c24a800f19b6074c8ac8b5c8037001406c8005002e45ec0da8025058e03fc535921d0e0a3cd455d8b0923fa47bc24a8137174e35ac0e94017858e2a7400280690f3e1c1c2668024800b009400480a7002e007c002801b0326131c0ca85c1004e00e403988a080733b6c3cf870701123b3a013c025058e00244848a650b3a2e7200dc2c700122dec0538005004e00940048017014e00145218291058e2cb419b80a900e226cc45f890508ce00f2002c017004a0024032805d000a01c425188ab1142006c45f400580ba005c032801f014e009400490d5000a28545318a29007200d2002c0a7002e007c86a819100ba0b1c004806512a2009400287bb22821e740648711012a4692002c05d002e0024032805f000a001c0238ad480bb005c163800900ca007c053802500ba299458090d517aa011c0034065814e0024168814116c1005e05388b700ca02040378025014e0b1c00b80690f3e1c1c3ce8e6d0e3a03cc03c4081804a029c04080cd019201a43d4873301e60b1c02f90fb011e06442a489f5000d023e04080898192024a040c0690f3e1c1c0128ea705760a3c00380dd00df002454a406d801243545d28b9880cb) (ReplayFast.packedGroup 6 0x5e4023402b80220d3c2c580410afe171402d84408023000402f858d0b1600940148011003b15fc90c80a68023029c05c85e3001f190c16a888d014e027c4f580e5069e125c2259301096a2e5c032800d80f23672004c46108be181415d4001800200342938009001e139c14885ff246a3c0c382846b1d9d002600680550012000427382910b2e16342cc85ff069e03d49c2802b01e61cb43ca847b0052015a006c00105221664006834f1d72022c38987150e0e1cbc90e809106ed003600084e7052217fc00682db0e261e54007c44b00690036000800909ce0a442c685ff0c86162c00680af011a112c3ca87130132031c012803c801b0d1401c8b3301b50026000921f0e161c143b682cd246900062c6851f0b1600240068069008215fc2e3802501de03ac03080010a4e14bc00e80c50016020c7288645036605c40b38db905c1002e82d83d9073e15d2000c00d0012162c2c68069004a0184020857f0b8e03ac07780e90b2e16642ff80011b8233fc00586451bee05a40b98daf048e365a005c56b1be203240b8816707c1000600680090b1600042c68069004a0184020857f0b8e03ac077800b0b2e16642908011037a06dc00e800f006b0234014c01f014d003e14885ff0a3e11bc04c83db0e26020c3ca800f089e11441ac401d80d215fc90c806680230a4415c87050e220264057808c801b00242c682ab0b161604477821f0a321c1479a9339006a007438884ef20620a441d18257004a0174006808d013a0292006c51f0b1611bc85e80e5013225a432285270a5e368c0b98e528013002428c82910e0a3b04388807f1d71002600082910b2e16342cc85ff0b16004402a852b03d600a49c2807f1d821de490e81bd0012447c970847b0162113400640098002162c2ff85990b1a165c004801100fe3b0490e81bd00aa14ac0f58029270a0a443bc84491d9e020457284b500c902067a7835d030501fe2ff85990b2e000402a852b03d600a49c2834f0e5e1edc1bc8377233609dc148807f1d9e0204382407f82060e72014c34f05221c4c34587150e0e1e543de872f243a3b3c056919b06ee06f413b833106b21d7c22784b880230d3c1488eb9011618b438a8179096a1cbc1bb826f0022011c5df4011808215fc2e34009869e0004148858d0b16002475c871500fe1cbc5588377008215fc9104009869e0a442cb85990bfe14ac004871f0e3a3b0438a872d270a0de47a78010801317fc2cc8597000201542958085004a00a44559339001208c488f40298bfe16642cb800100aa14ac042834f052216342c580292336002455880ab008215fc91080e2801312d41488f45272204dc396879508920022055cab1015e2a7a042c29105724dec94592430e0a09dc040c67f08f60d82008c34f05221c7c391871d1d821de43de872d1d9e02b48cd837900220dda03fc7130e2a1c1c38e872f01d900fe80a82290bd25252000c58d0b16000403f8069018e00fa03fc2ab267a00e2005c07f05560202000c2910b1a16642ff834f0156014c000800b010a1f649bd8715038e1cbc36b813506ed02ae2c5858d017e02ac04e834f0522165c2cc85ff01ea3ae49c2852b01c200ac25a80f30e5a1e54224848a817f0a442cb858d0b32162c05f80dc80572b94015911e817f0aac1a78025018e22043f280be81bb0d3c01280dd267a22143f480be81bb00941a7886d120a02fe07a90bc815702ac4bc933d173102ae15580c712ed015e148808d069e165c2c685990bfe162c05f80570a4e0b6c07a8857018e1f7202bc08d069e0a442c6858b00ae0ddc39687070576037406680aa81bb009406688ec80af165c04685ff069e02fc2cc858d00ae015407a938500562b9414883790e5a1c1c15d84e70f2a037402640f58e2a1cbc079c37900560dda02bc4e705220d3c2ff808b05b61c5c38a87750e5e14d41bb8057005502fe2738291243e02fc3828527241102ae1558041011a009402f80c7111a23a443e857f037e171c137924280b7147c21e83db003202ac2f0858b0afe15dc730805b036500a614887b50f6e1ef438387150e660aec9df9384804700a40114027804e008a078c209004503be108802281d7081401140e98416008a073c20f0045037e6f88d5f1b92386c7064025804a008a06ec43108f602b43b481c3037644ac25c838d06021d72054c1ed04c2288a048c4e701ba06ec0e180a1015206fc1a782910c06024402a87d90ad61c4c230879481230284148824f0122454436887b50f6e05fc383871525fd02a614886030862476c3da87b70e0e1e5438a8ecf270a040c05440dd89ce0d3c14886032516466c76290af15ca06ec0e187b501421c1c7678f4f01530d747b34017809a4a2c9bd8cc32486014c00b4047813e137a011c0a9014d008601189b5008d0076010801d1f3608ac2bb4095812a028c04f80a680b7027c1a04007800e016a001c1550005036e003817681b3145c00140d7800e26ca06ac007137903463158002818f350400140c58486000a061ce7b000502e683b8002816f4c2400140afa45e000a055cedd000502a6319800281473b1c001409f8cd6000a04ec60f000502563068002811f001c510408d800e2b3a040c007105d01fe003883080fb001c4dc407b800e2b5a03cc00706e101a60038afc80cf001c5784063800e22e2030c007117d))) (q (q (ReplayFast.packedGroup 5 0x3600382c7000a017c446801900c6029c47188db11320d3c92880c310f5001e46f800580be001c0668004800f029c00382c7001a006400e8044801b0b1c00382d500420d1405c85e52609001e0028467000d002e24b808c800f001c0b380a7000e00e4014816502f20b1c6ce80e5001627b44f58f690061001e05380050192027c0038b970a9d001e003806b013e001406484df02de4a9a003c00f014e01cc0038039058e001401580e500e60b5406480930019003e053801f00e6001c01c82d5000a032416389ed13d6003c0158b57011a004403689e7004614ec01380b504f22472008c10107c203bc07380f1220e057c06f833700f1003e04682d50202010c1f4891d0686057c06083e0800f029c00f803902ca02541638007140a27b4072800e800f0b1c01c80a7003e025401d80110002001c0618036802302540bc80112616001a008c16502f200447b4808c80230394008403b941228044f5800100de039403a909a807300644cd401da67e278a002c0a701860012005c05f00320114072808c800b017c002807d000a00644cd801d000a002c05380b7006f00dc13c891a806f03ec4ee401d800a0b1c4f140118a3e003e03783db1b41002e0538019000a007c08082c70172178c02f82211412003c02540058032002c002808e8017029c00c80c3003a002c0028037002224a201bca0d010e000a015c09f172d00760028019148d0046865920e80170b1c00280191495001616382910016001401b8029011a0394304844b092e13e435d87130eae045c08c90bd01321204241809b04d210b4169876309750016002870525c10016301800b05221c447618011014e007c046800501ca42f404c844b09f212041aa81a109061aec25b852d022e046404d82a48023002c24b803480173b3c38287070e221cb4008801d058e004424b800a803b4e141a7830880233b3c38687510e0a1c4414882c7014e007c008846d0b9e112c3ec8b5d00373b3c383872d0e0a39b405e919b23b60d3c218826b06ee00ec1bc4011858e117c053809f1d9e1c3435e87051d861c441488059172e028c2fa800b01ca494c85e80991b4e120c08b8119069a10b40bd86788017029c00f8b5c8003162c005801d003200042c68a468017000400c858d148e006428f86430b1601042bf80c50b8e002c0758df30c8a06cc03c83370035000602f8011000216342c5804b0afe00ac90c80d480570044000858d00960aac024857f0082147c2c58013004a031444685c7001603bc0758df30c8a06cc0b381710b6d0046014800100be00944468011069e163401589eb014e0394038806f00ee421425a872f06f2) (ReplayFast.packedGroup 4 0x4c14880088003004400182c70082001400c8025001a0054068800b0002005c5ce800f0119005e06686070522112c07284f90d761c4c3ab8119022e42f404c848301360f141928f39253a00b401780d3057900063038291121201843e280d711d2000492b91db144602a422587b50f6e1ef40f592f50e0e1d6439984eb0a5a3b3c1bc847f019e032c05084b706b1002e1488003058e002c484806101ae23a420d88f90e5623f2005c00b001e125c5ce4015802e01cc00a4017801a004414882c7000a0064012890900c2035c0008cc324ae476c51181b504de1ed43de81e90e0e1ccc10b8ecf06f2441c064817902b204dc0199499115500560068011058e001400a801700522e7200bc00d002200540078034802b181c148844b01ca01bc27c8096802300640028a4300060b1c00c800d002206fc525808f0bfe00046b980a701662832008c0030022006405388f1125100460018019004a00340288011009e24a2008c08911310026970875300a20024236400f80025012006c0a7000602cc00182ab000e00541da8025111a01cc00c82c7004201e47134007814e225400140058556000e0128005058e238c00380a7001e0034002805f111a004400c801d036a160400b887704f21e9c00188aa803b45ec0064011a67a0032007c00500c5)) (q (ReplayFast.packedGroup 2 0x1c14153876d0e221d8475c8fc30a1d003e0068001037e25ac0da800f15ea169c01f400f876a000c005834f00a2009400080791c4e01cc46e4009819a0022005c0011701002605d801a8007029c00080b700f500060008007002200340048001000e004c006801100a20c3c001802501b2029a004c0cd00e6) (q (ReplayFast.packedGroup 1 0xb1c00c8025001a000c000800b001e21ac481800914c1003e0008a4500a2002c00680030522003c9459243198601349bd921d0862098405080530e16) (ReplayFast.packedGroup 0 0x1c02f8005012a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29201 : (runProg 6 (evenMask 217) (s29201,get4 s29201 0) p29201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h79 h84 h102 h106 h108 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29201 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4311,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z998 84),Z5409,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1835,Z6026,Z1835,Z1835⟩,⟨(R u57 Z3030 57),(R (R Z7683 u108 108) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4778,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1205 u20 20),Z5520,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2212,Z6462,Z2212,Z2212⟩,Z3325⟩,⟨⟨Z546,(R Z4888 u48 48),Z546,Z546⟩,⟨Z1427,Z5642,Z1427,Z1427⟩,⟨Z2563,Z6817,Z2563,Z2563⟩,Z3548⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u48 48),(R Z5289 u45 45),(R (R (R Z782 u14 14) u15 15) u48 48),(R (R (R Z782 u14 14) u15 15) u48 48)⟩,⟨Z1655,(R (R Z5746 u38 38) u102 102),Z1655,Z1655⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z7133 u28 28) u108 108),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4399,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,(R (R Z5432 u38 38) u102 102),Z1044,Z1044⟩,⟨(R u7 Z1981 7),(R Z6130 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,(R Z7762 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),Z4807,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1265 121),Z5556,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u42 Z2257 42),(R Z6542 u28 28),(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3378⟩,⟨⟨Z580,Z5207,Z580,Z580⟩,⟨(R (R Z1471 u30 30) u61 61),Z5677,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2614,(R (R Z6879 u108 108) u116 116),Z2614,Z2614⟩,Z3594⟩,⟨⟨(R u1 Z825 1),Z5321,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),Z5809,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2853 117),(R Z7274 u108 108),(R u117 Z2853 117),(R u117 Z2853 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4521 u38 38) u45 45) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,(R (R (R Z5457 u38 38) u48 48) u102 102),Z1103,Z1103⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R Z6286 u116 116),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z7808 u108 108),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4835,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1316,(R Z5590 u45 45),Z1316,Z1316⟩,⟨Z2430,(R Z6646 u116 116),Z2430,Z2430⟩,Z3441⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z5233,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5696,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2658,Z6898,Z2658,Z2658⟩,Z3649⟩,⟨⟨Z883,Z5347,Z883,Z883⟩,⟨Z1765,(R Z5841 u48 48),Z1765,Z1765⟩,⟨Z2913,(R Z7499 u116 116),Z2913,Z2913⟩,Z3995⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4651 u48 48),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1139 7),Z5494,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6374,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,(R u126 Z3291 126)⟩,⟨⟨Z493,(R (R Z4857 u38 38) u102 102),Z493,Z493⟩,⟨(R Z1366 u28 28),(R Z5618 u48 48),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2504 u110 110),Z6737,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3503⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5257,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1583,(R (R (R Z5726 u38 38) u45 45) u102 102),Z1583,Z1583⟩,⟨Z2680,Z7016,Z2680,Z2680⟩,Z3756⟩,⟨⟨(R u84 Z906 84),(R (R Z5371 u38 38) u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1819,Z5954,Z1819,Z1819⟩,⟨(R u121 Z2955 121),(R Z7591 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4225 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4341 u48 48),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1004 84),Z5416,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1845,(R Z6062 u28 28),Z1845,Z1845⟩,⟨(R u57 Z3034 57),(R Z7696 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4783,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1223,Z5527,Z1223,Z1223⟩,⟨(R Z2237 u108 108),(R Z6486 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3337⟩,⟨⟨Z551,Z4893,Z551,Z551⟩,⟨Z1432,Z5651,Z1432,Z1432⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6852 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3566⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z5301,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u1 Z1663 1),(R (R Z5789 u45 45) u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2816 126),(R Z7163 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4421,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u117 Z1058 117),Z5437,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1990 7),(R Z6154 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7774 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4813,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1274 121),(R Z5569 u48 48),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2336,(R (R Z6562 u28 28) u116 116),Z2336,Z2336⟩,Z3386⟩,⟨⟨Z589,(R (R Z5211 u38 38) u102 102),Z589,Z589⟩,⟨(R Z1496 u125 125),(R Z5681 u45 45),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2623,Z6886,Z2623,Z2623⟩,Z3613⟩,⟨⟨(R u65 Z843 65),Z5328,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1715,Z5816,Z1715,Z1715⟩,⟨Z2878,(R Z7310 u28 28),Z2878,Z2878⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4541 u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1108,(R (R Z5462 u38 38) u102 102),Z1108,Z1108⟩,⟨Z2083,(R Z6310 u28 28),Z2083,Z2083⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7817 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z440,Z4840,Z440,Z440⟩,⟨Z1328,Z5595,Z1328,Z1328⟩,⟨(R u79 Z2437 79),(R Z6666 u116 116),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3447⟩,⟨⟨(R u79 Z638 79),(R Z5239 u45 45),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1555,Z5701,Z1555,Z1555⟩,⟨(R Z2662 u116 116),Z6920,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3690⟩,⟨⟨Z889,(R Z5355 u45 45),Z889,Z889⟩,⟨Z1788,(R Z5851 u48 48),Z1788,Z1788⟩,⟨Z2928,(R Z7537 u116 116),Z2928,Z2928⟩,Z4039⟩⟩,⟨⟨⟨Z182,(R Z4671 u48 48),Z182,Z182⟩,⟨(R u7 Z1146 7),Z5502,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u42 Z2151 42),(R Z6394 u116 116),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z515 u15 15),Z4870,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1388,Z5624,Z1388,Z1388⟩,⟨(R u57 Z2515 57),Z6749,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3519⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5262 u38 38) u102 102),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u79 Z1591 79),(R (R (R Z5731 u38 38) u45 45) u102 102),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2691 u20 20),Z7042,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3776⟩,⟨⟨Z917,Z5385,Z917,Z917⟩,⟨Z1823,Z5974,Z1823,Z1823⟩,⟨(R u121 Z2962 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4241⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4357,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1013 84),(R Z5423 u45 45),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6086 u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u121 Z3048 121),(R (R Z7728 u108 108) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4798,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u57 Z1239 57),(R (R (R Z5534 u38 38) u45 45) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,Z6506,Z2241,Z2241⟩,Z3352⟩,⟨⟨Z559,Z4901,Z559,Z559⟩,⟨(R u84 Z1437 84),(R (R (R Z5656 u38 38) u48 48) u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2596,(R Z6859 u108 108),Z2596,Z2596⟩,Z3572⟩,⟨⟨(R u78 Z797 78),Z5310,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u1 Z1672 1),(R Z5797 u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2832,(R Z7200 u116 116),Z2832,Z2832⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4457,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1077,Z5442,Z1077,Z1077⟩,⟨(R u7 Z1997 7),Z6178,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7787 u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4819 u48 48),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1280 121),Z5574,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6594 u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3424⟩,⟨⟨(R Z596 u108 108),Z5220,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u126 Z1530 126),(R Z5686 u45 45),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2634,Z6890,Z2634,Z2634⟩,Z3617⟩,⟨⟨(R u65 Z856 65),Z5334,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1741,(R (R Z5821 u45 45) u48 48),Z1741,Z1741⟩,⟨Z2897,(R Z7444 u28 28),Z2897,Z2897⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4551 u38 38) u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,Z5479,Z1121,Z1121⟩,⟨(R u57 Z2099 57),Z6330,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3245,(R Z7830 u116 116),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z467 78),Z4847,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1339,(R (R (R Z5600 u38 38) u45 45) u102 102),Z1339,Z1339⟩,⟨(R u79 Z2446 79),(R Z6690 u108 108),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3472⟩,⟨⟨(R u78 Z684 78),Z5246,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1562,(R (R (R Z5717 u38 38) u45 45) u102 102),Z1562,Z1562⟩,⟨Z2667,(R Z6955 u108 108),Z2667,Z2667⟩,Z3713⟩,⟨⟨Z895,Z5360,Z895,Z895⟩,⟨Z1794,Z5856,Z1794,Z1794⟩,⟨(R u57 Z2941 57),(R Z7564 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4197⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4691,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1184,(R (R Z5510 u38 38) u102 102),Z1184,Z1184⟩,⟨Z2193,(R Z6410 u28 28),Z2193,Z2193⟩,(R u126 Z3305 126)⟩,⟨⟨Z523,Z4875,Z523,Z523⟩,⟨Z1392,(R Z5632 u48 48),Z1392,Z1392⟩,⟨(R u121 Z2541 121),(R Z6762 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3525⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5267 u38 38) u102 102),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R Z1601 u87 87),(R (R (R Z5736 u38 38) u48 48) u102 102),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u117 Z2758 117),Z7071,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3784⟩,⟨⟨(R Z940 u20 20),(R Z5392 u45 45),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1827,Z5994,Z1827,Z1827⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7603 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4379 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5428,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6114,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u121 Z3058 121),(R (R Z7744 u28 28) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4802 u38 38) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R (R Z5539 u38 38) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2250,Z6522,Z2250,Z2250⟩,Z3359⟩,⟨⟨(R Z570 u28 28),Z5196,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1447,(R (R Z5661 u38 38) u102 102),Z1447,Z1447⟩,⟨(R Z2610 u116 116),(R Z6867 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3579⟩,⟨⟨(R u1 Z814 1),Z5315,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),Z5804,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2843,(R Z7248 u28 28),Z2843,Z2843⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4485 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5451,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2053 u38 38),(R Z6194 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 Z3203 126),(R Z7793 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4827 u38 38) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5580,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2423 u15 15) u45 45) u48 48),(R Z6622 u116 116),(R (R (R Z2423 u15 15) u45 45) u48 48),(R (R (R Z2423 u15 15) u45 45) u48 48)⟩,Z3430⟩,⟨⟨(R (R (R Z621 u14 14) u15 15) u45 45),(R (R Z5224 u38 38) u102 102),(R (R (R Z621 u14 14) u15 15) u45 45),(R (R (R Z621 u14 14) u15 15) u45 45)⟩,⟨(R u126 Z1539 126),(R Z5691 u48 48),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2652,Z6894,Z2652,Z2652⟩,Z3635⟩,⟨⟨Z871,(R (R Z5341 u38 38) u102 102),Z871,Z871⟩,⟨(R Z1761 u102 102),(R Z5829 u45 45),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7472 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z3884⟩⟩,⟨⟨⟨Z141,(R (R Z4621 u45 45) u48 48),Z141,Z141⟩,⟨Z1128,(R Z5483 u45 45),Z1128,Z1128⟩,⟨(R u121 Z2126 121),Z6358,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3259 u125 125),(R Z7845 u108 108),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4852 u38 38) u48 48) u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1362 u28 28),(R (R Z5605 u38 38) u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2490,(R Z6710 u116 116),Z2490,Z2490⟩,Z3495⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5252,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1578 u15 15),(R (R Z5722 u38 38) u102 102),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2672,(R Z6980 u116 116),Z2672,Z2672⟩,Z3719⟩,⟨⟨(R u84 Z902 84),(R (R (R Z5366 u38 38) u48 48) u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5866,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u121 Z2949 121),(R Z7578 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4209 u38 38) u102 102)⟩⟩,⟨⟨⟨Z247,Z4771,Z247,Z247⟩,⟨Z1197,Z5515,Z1197,Z1197⟩,⟨Z2200,(R Z6442 u116 116),Z2200,Z2200⟩,Z3318⟩,⟨⟨(R u79 Z531 79),(R Z4883 u48 48),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1423,(R Z5637 u48 48),Z1423,Z1423⟩,⟨(R u121 Z2548 121),(R Z6791 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3534⟩,⟨⟨Z758,Z5282,Z758,Z758⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5741 u38 38) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7091 u108 108),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z3795⟩,⟨⟨(R u84 Z947 84),Z5403,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1831,Z6010,Z1831,Z1831⟩,⟨(R u57 Z3020 57),Z7631,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4283 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4315,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z999 84),Z5410,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1836,Z6046,Z1836,Z1836⟩,⟨(R u57 Z3031 57),(R Z7692 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4779,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1207 u20 20),(R (R Z5521 u38 38) u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2213,Z6474,Z2213,Z2213⟩,Z3326⟩,⟨⟨Z547,Z4889,Z547,Z547⟩,⟨(R u84 Z1428 84),Z5644,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2564,(R (R Z6844 u28 28) u108 108),Z2564,Z2564⟩,Z3550⟩,⟨⟨(R (R Z783 u15 15) u48 48),(R Z5290 u45 45),(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨Z1656,(R (R Z5750 u38 38) u102 102),Z1656,Z1656⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7137,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4409,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1046 u53 53),Z5434,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1984 7),Z6138,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R (R Z7764 u28 28) u108 108) u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4810,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1268 121),Z5558,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u42 Z2258 42),(R Z6546 u28 28),(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3382⟩,⟨⟨Z583,Z5208,Z583,Z583⟩,⟨(R (R Z1472 u30 30) u61 61),Z5678,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2617,(R Z6883 u116 116),Z2617,Z2617⟩,Z3596⟩,⟨⟨(R u1 Z827 1),Z5324,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1704 65),Z5810,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2856,(R Z7276 u116 116),Z2856,Z2856⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4523 u38 38) u45 45) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1104,(R (R Z5458 u38 38) u102 102),Z1104,Z1104⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z6294,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨Z3211,(R Z7810 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z428 65),Z4836,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1317,(R Z5591 u48 48),Z1317,Z1317⟩,⟨(R u79 Z2431 79),Z6650,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3443⟩,⟨⟨(R u78 Z631 78),Z5234,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5697,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2659,(R Z6899 u116 116),Z2659,Z2659⟩,Z3651⟩,⟨⟨Z884,Z5349,Z884,Z884⟩,⟨Z1773,(R Z5844 u48 48),Z1773,Z1773⟩,⟨Z2914,(R Z7508 u108 108),Z2914,Z2914⟩,Z3999⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4663 u48 48),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1141 7),Z5496,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u42 Z2145 42),Z6378,(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u126 Z3292 126)⟩,⟨⟨Z496,(R (R Z4858 u38 38) u102 102),Z496,Z496⟩,⟨Z1372,Z5619,Z1372,Z1372⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z6738 u28 28),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3505⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5259 u38 38) u102 102),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u79 Z1585 79),(R (R (R Z5727 u38 38) u45 45) u102 102),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2683,(R Z7025 u116 116),Z2683,Z2683⟩,Z3757⟩,⟨⟨Z907,(R (R Z5372 u38 38) u102 102),Z907,Z907⟩,⟨Z1820,Z5958,Z1820,Z1820⟩,⟨(R u121 Z2956 121),(R Z7592 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4227 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4343 u48 48),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1007 84),Z5419,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1848,Z6074,Z1848,Z1848⟩,⟨(R u121 Z3045 121),(R Z7701 u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4786,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1226 84),Z5529,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2238 u108 108),(R Z6494 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3339⟩,⟨⟨Z553,Z4895,Z553,Z553⟩,⟨Z1433,Z5652,Z1433,Z1433⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6854 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3568⟩,⟨⟨(R u79 Z790 79),Z5302,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u1 Z1666 1),(R Z5790 u45 45),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2825,Z7191,Z2825,Z2825⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4423,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u117 Z1067 117),Z5438,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1992 7),(R Z6162 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7778 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4815 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R Z5570 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6566 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3388⟩,⟨⟨Z593,(R Z5214 u45 45),Z593,Z593⟩,⟨(R Z1497 u125 125),(R Z5682 u45 45),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2626,Z6887,Z2626,Z2626⟩,Z3614⟩,⟨⟨(R u65 Z845 65),(R (R Z5329 u38 38) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u42 Z1720 42),(R (R Z5817 u45 45) u48 48),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2884,(R Z7322 u28 28),Z2884,Z2884⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4543 u38 38) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1112,(R (R Z5463 u38 38) u102 102),Z1112,Z1112⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6318,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7823 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4842 u48 48),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1336,Z5596,Z1336,Z1336⟩,⟨Z2439,(R Z6674 u108 108),Z2439,Z2439⟩,Z3469⟩,⟨⟨Z644,Z5241,Z644,Z644⟩,⟨Z1557,Z5705,Z1557,Z1557⟩,⟨(R Z2663 u116 116),Z6926,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3691⟩,⟨⟨(R u84 Z891 84),(R Z5356 u48 48),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1789,(R Z5852 u48 48),Z1789,Z1789⟩,⟨(R Z2930 u116 116),Z7541,(R Z2930 u116 116),(R Z2930 u116 116)⟩,Z4047⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4673,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1148 7),Z5507,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6398,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z518 u15 15),Z4871,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1389,(R Z5626 u45 45),Z1389,Z1389⟩,⟨(R u57 Z2521 57),Z6753,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3521⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5263 u38 38) u102 102),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1592,(R (R (R Z5732 u38 38) u48 48) u102 102),Z1592,Z1592⟩,⟨(R Z2692 u20 20),(R Z7043 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3778⟩,⟨⟨Z932,Z5387,Z932,Z932⟩,⟨Z1824,Z5978,Z1824,Z1824⟩,⟨(R u121 Z2963 121),(R Z7596 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4359,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1017 84),(R Z5424 u48 48),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1867 u116 116),(R Z6094 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z3055 121),(R Z7729 u108 108),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4799,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5535 u38 38) u48 48) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u42 Z2244 42),Z6510,(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3353⟩,⟨⟨Z561,Z4902,Z561,Z561⟩,⟨(R u84 Z1438 84),(R (R Z5657 u38 38) u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2605,(R Z6861 u116 116),Z2605,Z2605⟩,Z3574⟩,⟨⟨(R u78 Z800 78),Z5311,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u65 Z1689 65),(R Z5799 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2833,(R Z7217 u28 28),Z2833,Z2833⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4465,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,(R (R Z5443 u38 38) u102 102),Z1079,Z1079⟩,⟨Z2030,Z6182,Z2030,Z2030⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7789 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z404 1),Z4820,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1282,Z5575,Z1282,Z1282⟩,⟨(R Z2347 u125 125),Z6602,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3425⟩,⟨⟨(R Z597 u108 108),Z5221,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u126 Z1533 126),(R Z5687 u48 48),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2635,(R Z6891 u28 28),Z2635,Z2635⟩,Z3619⟩,⟨⟨Z859,Z5337,Z859,Z859⟩,⟨Z1754,(R Z5823 u45 45),Z1754,Z1754⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z7449 u28 28) u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4591 u45 45),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1124,Z5480,Z1124,Z1124⟩,⟨(R u121 Z2121 121),(R Z6334 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3246,Z7831,Z3246,Z3246⟩⟩,⟨⟨Z469,Z4848,Z469,Z469⟩,⟨Z1340,(R (R (R Z5601 u38 38) u48 48) u102 102),Z1340,Z1340⟩,⟨(R Z2448 u103 103),(R (R Z6694 u108 108) u116 116),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3488⟩,⟨⟨(R u78 Z689 78),(R (R Z5247 u38 38) u102 102),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1566,(R (R (R Z5718 u38 38) u48 48) u102 102),Z1566,Z1566⟩,⟨Z2668,(R Z6961 u28 28),Z2668,Z2668⟩,Z3715⟩,⟨⟨Z897,Z5361,Z897,Z897⟩,⟨Z1799,Z5860,Z1799,Z1799⟩,⟨(R u57 Z2946 57),(R Z7566 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4199⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4721,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1186,Z5512,Z1186,Z1186⟩,⟨Z2194,Z6414,Z2194,Z2194⟩,(R u126 Z3306 126)⟩,⟨⟨(R u79 Z525 79),(R Z4877 u45 45),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1393,(R Z5633 u48 48),Z1393,Z1393⟩,⟨(R u121 Z2542 121),Z6782,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3528⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5277 u45 45),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1606,(R (R (R Z5737 u38 38) u48 48) u102 102),Z1606,Z1606⟩,⟨(R u117 Z2761 117),(R Z7072 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3787⟩,⟨⟨(R Z942 u20 20),(R Z5394 u45 45),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1828,Z5998,Z1828,Z1828⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7615,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4391 u45 45),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5429,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6118,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z3059 121),(R (R Z7750 u28 28) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4804,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1251 57),(R (R Z5540 u38 38) u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2251,(R Z6526 u116 116),Z2251,Z2251⟩,Z3372⟩,⟨⟨(R Z572 u28 28),(R (R Z5197 u38 38) u102 102),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1461,(R (R Z5662 u38 38) u102 102),Z1461,Z1461⟩,⟨Z2611,Z6868,Z2611,Z2611⟩,Z3589⟩,⟨⟨(R u1 Z817 1),(R (R Z5316 u38 38) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5805,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2848 u53 53),(R (R Z7253 u28 28) u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4491,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5452,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2055 u48 48),Z6202,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u126 Z3204 126),Z7798,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4829,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5585,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2425 u15 15) u45 45) u48 48),Z6626,(R (R (R Z2425 u15 15) u45 45) u48 48),(R (R (R Z2425 u15 15) u45 45) u48 48)⟩,Z3433⟩,⟨⟨(R (R Z624 u14 14) u45 45),(R Z5227 u45 45),(R (R Z624 u14 14) u45 45),(R (R Z624 u14 14) u45 45)⟩,⟨(R u126 Z1541 126),(R Z5692 u48 48),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2655,Z6895,Z2655,Z2655⟩,Z3642⟩,⟨⟨Z873,(R Z5344 u45 45),Z873,Z873⟩,⟨(R Z1762 u106 106),(R Z5831 u45 45),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2907,(R (R Z7484 u108 108) u116 116),Z2907,Z2907⟩,Z3885⟩⟩,⟨⟨⟨Z159,(R Z4625 u45 45),Z159,Z159⟩,⟨(R u7 Z1132 7),(R Z5486 u45 45),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),(R Z6362 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3260 u125 125),(R (R Z7851 u108 108) u116 116),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z480,(R (R Z4853 u38 38) u102 102),Z480,Z480⟩,⟨(R Z1363 u28 28),(R (R Z5606 u38 38) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6713,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3498⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5253,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R Z1579 u15 15),(R (R Z5723 u38 38) u102 102),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2674,(R Z6988 u108 108),Z2674,Z2674⟩,Z3722⟩,⟨⟨(R u84 Z903 84),(R (R Z5367 u38 38) u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5867,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u121 Z2951 121),(R Z7588 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4211 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z4773 u38 38) u102 102),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1198,Z5516,Z1198,Z1198⟩,⟨Z2202,Z6446,Z2202,Z2202⟩,Z3319⟩,⟨⟨Z535,(R Z4884 u48 48),Z535,Z535⟩,⟨Z1424,Z5638,Z1424,Z1424⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6808 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3545⟩,⟨⟨Z775,Z5283,Z775,Z775⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5742 u38 38) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7097 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3799⟩,⟨⟨(R u84 Z952 84),Z5405,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1832,(R Z6014 u108 108),Z1832,Z1832⟩,⟨(R u57 Z3021 57),(R Z7639 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4289⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4327 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1001 84),Z5411,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1837,Z6054,Z1837,Z1837⟩,⟨(R u57 Z3032 57),(R (R Z7693 u28 28) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z303 7),Z4781,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1219 84),(R Z5525 u48 48),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2232,(R Z6478 u108 108),Z2232,Z2232⟩,Z3333⟩,⟨⟨Z548,Z4891,Z548,Z548⟩,⟨(R u84 Z1429 84),Z5646,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2570,Z6848,Z2570,Z2570⟩,Z3563⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z5297 u48 48),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1657,(R (R Z5751 u38 38) u102 102),Z1657,Z1657⟩,⟨(R u126 Z2809 126),(R Z7141 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4411,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1049 u53 53),(R Z5435 u45 45),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1986 7),Z6142,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7769,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4811,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1270 121),(R Z5560 u45 45),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2262,(R Z6550 u28 28),Z2262,Z2262⟩,Z3384⟩,⟨⟨Z584,Z5209,Z584,Z584⟩,⟨(R Z1473 u61 61),Z5679,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2619,Z6884,Z2619,Z2619⟩,Z3610⟩,⟨⟨(R u1 Z828 1),Z5326,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1706,Z5814,Z1706,Z1706⟩,⟨(R u117 Z2862 117),Z7277,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4531 u38 38) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1105,(R (R Z5459 u38 38) u102 102),Z1105,Z1105⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z6298,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨Z3231,(R (R Z7813 u108 108) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z430 65),Z4837,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,Z5592,Z1322,Z1322⟩,⟨Z2433,Z6654,Z2433,Z2433⟩,Z3445⟩,⟨⟨(R u78 Z632 78),Z5235,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1553,Z5699,Z1553,Z1553⟩,⟨(R Z2660 u116 116),Z6900,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3663⟩,⟨⟨(R Z885 u20 20),Z5351,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1782,(R Z5846 u48 48),Z1782,Z1782⟩,⟨(R Z2925 u116 116),(R Z7518 u108 108),(R Z2925 u116 116),(R Z2925 u116 116)⟩,Z4025⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4665 u48 48),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1143 7),Z5498,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6382,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,(R u126 Z3293 126)⟩,⟨⟨Z503,(R Z4868 u45 45),Z503,Z503⟩,⟨Z1375,Z5622,Z1375,Z1375⟩,⟨Z2507,(R Z6744 u108 108),Z2507,Z2507⟩,Z3506⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R (R Z5260 u38 38) u45 45) u102 102),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1586,(R (R (R Z5729 u38 38) u45 45) u102 102),Z1586,Z1586⟩,⟨(R Z2689 u20 20),(R (R Z7032 u108 108) u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3763⟩,⟨⟨Z910,(R Z5383 u48 48),Z910,Z910⟩,⟨Z1821,Z5962,Z1821,Z1821⟩,⟨(R u121 Z2957 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4229⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4347,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1008 84),(R (R Z5420 u38 38) u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1851,Z6078,Z1851,Z1851⟩,⟨(R u121 Z3046 121),(R Z7703 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4788 u38 38) u102 102),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5530,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R Z2239 u108 108),Z6498,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3341⟩,⟨⟨Z555,Z4896,Z555,Z555⟩,⟨(R u84 Z1434 84),(R (R Z5654 u38 38) u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6856,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3569⟩,⟨⟨(R u79 Z791 79),Z5305,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u1 Z1668 1),(R Z5791 u45 45),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2830,(R Z7192 u28 28),Z2830,Z2830⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4427 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5440,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1995 7),Z6166,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3119 u116 116),Z7779,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z396 1),Z4817,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1277 121),(R Z5571 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6582,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3390⟩,⟨⟨(R Z594 u108 108),Z5217,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1498 u125 125),(R Z5684 u45 45),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2629,Z6888,Z2629,Z2629⟩,Z3615⟩,⟨⟨(R u65 Z849 65),Z5331,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u42 Z1726 42),(R (R Z5818 u45 45) u48 48),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2885,(R Z7413 u28 28),Z2885,Z2885⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4545 u38 38) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R Z5473 u45 45),Z1114,Z1114⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6322,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨Z3243,(R Z7825 u116 116),Z3243,Z3243⟩⟩,⟨⟨(R u42 Z456 42),Z4843,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1337,Z5597,Z1337,Z1337⟩,⟨(R u79 Z2440 79),(R Z6682 u116 116),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3470⟩,⟨⟨(R u78 Z679 78),Z5242,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1558,Z5706,Z1558,Z1558⟩,⟨(R Z2664 u116 116),(R Z6930 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3696⟩,⟨⟨(R u84 Z892 84),Z5357,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1790,Z5854,Z1790,Z1790⟩,⟨(R u57 Z2939 57),Z7545,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4191⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4681,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u7 Z1149 7),Z5508,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6402,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z519 u15 15),Z4873,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1390,(R Z5627 u45 45),Z1390,Z1390⟩,⟨(R u121 Z2535 121),(R Z6754 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3522⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5265 u38 38) u102 102),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u79 Z1595 79),(R (R (R Z5733 u38 38) u48 48) u102 102),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u117 Z2749 117),(R Z7049 u108 108),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3780⟩,⟨⟨Z935,Z5389,Z935,Z935⟩,⟨Z1825,Z5986,Z1825,Z1825⟩,⟨(R (R u121 Z2964 121) u125 125),Z7598,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4251⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4367,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5425,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6102,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z3056 121),(R (R Z7737 u28 28) u108 108),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4800,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1244 57),(R (R Z5536 u38 38) u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u42 Z2245 42),Z6514,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3355⟩,⟨⟨Z564,Z4903,Z564,Z564⟩,⟨(R u84 Z1440 84),(R (R Z5658 u38 38) u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2607 u116 116),Z6864,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3575⟩,⟨⟨Z803,Z5313,Z803,Z803⟩,⟨(R u65 Z1692 65),(R Z5800 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2834,Z7220,Z2834,Z2834⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4471 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,(R Z5446 u45 45),Z1082,Z1082⟩,⟨Z2049,Z6186,Z2049,Z2049⟩,⟨(R u126 Z3200 126),(R Z7791 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4823,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1288,Z5576,Z1288,Z1288⟩,⟨Z2401,Z6610,Z2401,Z2401⟩,Z3427⟩,⟨⟨(R Z598 u108 108),Z5222,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u126 Z1535 126),(R Z5688 u48 48),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2637,Z6892,Z2637,Z2637⟩,Z3620⟩,⟨⟨Z864,Z5339,Z864,Z864⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5825 u45 45),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7457 u108 108),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4599,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1126,(R (R Z5481 u45 45) u48 48),Z1126,Z1126⟩,⟨(R u121 Z2123 121),(R Z6342 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3256,(R (R Z7838 u108 108) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4850 u38 38) u102 102),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1341,(R (R Z5602 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2488,(R Z6698 u108 108),Z2488,Z2488⟩,Z3489⟩,⟨⟨(R u78 Z690 78),(R Z5250 u45 45),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1571,(R (R Z5719 u38 38) u102 102),Z1571,Z1571⟩,⟨Z2669,Z6965,Z2669,Z2669⟩,Z3716⟩,⟨⟨Z899,Z5362,Z899,Z899⟩,⟨Z1805,Z5861,Z1805,Z1805⟩,⟨(R u57 Z2947 57),(R Z7568 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4205⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4727,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1191,(R Z5513 u45 45),Z1191,Z1191⟩,⟨Z2196,Z6422,Z2196,Z2196⟩,Z3315⟩,⟨⟨(R u79 Z526 79),(R Z4880 u45 45),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1421,(R Z5635 u48 48),Z1421,Z1421⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6783 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3530⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5278 u48 48),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1614,(R (R Z5738 u38 38) u102 102),Z1614,Z1614⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7078 u108 108),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z3789⟩,⟨⟨Z943,(R Z5400 u48 48),Z943,Z943⟩,⟨Z1829,Z6002,Z1829,Z1829⟩,⟨Z3018,(R (R Z7628 u108 108) u116 116),Z3018,Z3018⟩,(R (R Z4269 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4393 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5430,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u117 Z1914 117),Z6122,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z3060 121),(R Z7753 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4805 u45 45),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1253 57),(R (R Z5541 u38 38) u102 102),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2252,Z6530,Z2252,Z2252⟩,Z3373⟩,⟨⟨Z574,Z5199,Z574,Z574⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5673 u48 48),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2612 u116 116),(R Z6874 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3591⟩,⟨⟨(R u1 Z821 1),Z5318,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1700 65),Z5806,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2850,(R Z7261 u108 108),Z2850,Z2850⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4509,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5453,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2073,(R Z6218 u108 108),Z2073,Z2073⟩,⟨(R u126 Z3206 126),(R Z7799 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4831 u48 48),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5586,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6634,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3437⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z5230,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5693,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2656,Z6896,Z2656,Z2656⟩,Z3644⟩,⟨⟨Z881,(R Z5345 u48 48),Z881,Z881⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5835 u45 45),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2908,(R Z7488 u116 116),Z2908,Z2908⟩,Z3886⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4627 u45 45),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1135 7),(R Z5492 u48 48),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2131 u106 106),Z6366,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3261 u125 125),(R Z7852 u116 116),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u78 Z483 78),(R (R Z4854 u38 38) u102 102),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R Z1364 u28 28),(R (R Z5607 u38 38) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6731,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3500⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5255,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1580,(R (R Z5724 u38 38) u102 102),Z1580,Z1580⟩,⟨Z2677,(R Z7005 u108 108),Z2677,Z2677⟩,Z3752⟩,⟨⟨(R u84 Z904 84),(R (R Z5368 u38 38) u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5868,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 Z2952 121),(R Z7589 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4217⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),Z4775,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1202,Z5518,Z1202,Z1202⟩,⟨Z2207,Z6450,Z2207,Z2207⟩,Z3321⟩,⟨⟨(R u79 Z538 79),(R Z4886 u48 48),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u84 Z1425 84),Z5640,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6811,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3546⟩,⟨⟨(R (R Z779 u14 14) u15 15),(R Z5286 u45 45),(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨Z1653,(R (R Z5744 u38 38) u102 102),Z1653,Z1653⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7124 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3800⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5406,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1833,Z6018,Z1833,Z1833⟩,⟨(R u57 Z3022 57),(R (R Z7650 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4339 u45 45),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1002 84),Z5415,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1838,Z6058,Z1838,Z1838⟩,⟨(R u57 Z3033 57),(R (R Z7695 u28 28) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4782,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1221 84),Z5526,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2236 u108 108),Z6482,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3335⟩,⟨⟨Z550,Z4892,Z550,Z550⟩,⟨(R u84 Z1431 84),Z5650,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2576,Z6849,Z2576,Z2576⟩,Z3564⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z5300,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1658,(R (R Z5752 u38 38) u102 102),Z1658,Z1658⟩,⟨(R u126 Z2813 126),(R Z7143 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3826⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4419,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u117 Z1056 117),(R Z5436 u48 48),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1987 7),Z6150,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7772 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z387,Z4812,Z387,Z387⟩,⟨(R u121 Z1271 121),(R Z5564 u45 45),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2332,(R (R Z6554 u28 28) u108 108),Z2332,Z2332⟩,Z3385⟩,⟨⟨Z586,Z5210,Z586,Z586⟩,⟨(R Z1495 u125 125),(R (R Z5680 u45 45) u48 48),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2620,Z6885,Z2620,Z2620⟩,Z3611⟩,⟨⟨(R u65 Z840 65),Z5327,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5815,Z1712,Z1712⟩,⟨(R (R Z2876 u87 87) u103 103),(R (R Z7288 u108 108) u116 116),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4535 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1107,(R (R Z5461 u38 38) u102 102),Z1107,Z1107⟩,⟨(R (R Z2081 u72 72) u103 103),Z6306,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7815 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z436,(R (R Z4838 u38 38) u102 102),Z436,Z436⟩,⟨Z1326,Z5593,Z1326,Z1326⟩,⟨(R u79 Z2434 79),(R Z6658 u108 108),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3446⟩,⟨⟨(R u78 Z635 78),(R (R Z5236 u38 38) u102 102),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1554,Z5700,Z1554,Z1554⟩,⟨(R Z2661 u116 116),Z6919,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3689⟩,⟨⟨(R Z887 u20 20),(R (R Z5352 u38 38) u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1787,(R Z5850 u48 48),Z1787,Z1787⟩,⟨(R Z2926 u116 116),(R Z7535 u108 108),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4027⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4667 u48 48),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1145 7),Z5500,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z6386 u108 108),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,(R u126 Z3294 126)⟩,⟨⟨(R Z514 u15 15),(R Z4869 u48 48),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1378,Z5623,Z1378,Z1378⟩,⟨(R u57 Z2509 57),(R Z6746 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3517⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R (R Z5261 u38 38) u48 48) u102 102),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u79 Z1589 79),(R (R (R Z5730 u38 38) u45 45) u102 102),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R Z2690 u20 20),Z7038,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3775⟩,⟨⟨Z915,Z5384,Z915,Z915⟩,⟨Z1822,Z5970,Z1822,Z1822⟩,⟨(R u121 Z2961 121),(R Z7594 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4349,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1010 84),Z5422,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1857,Z6082,Z1857,Z1857⟩,⟨(R u121 Z3047 121),(R Z7723 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4796,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,Z5531,Z1235,Z1235⟩,⟨(R Z2240 u108 108),Z6502,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3351⟩,⟨⟨Z557,Z4897,Z557,Z557⟩,⟨(R u84 Z1435 84),(R (R (R Z5655 u38 38) u45 45) u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6858,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3570⟩,⟨⟨(R u78 Z796 78),Z5306,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u1 Z1669 1),(R Z5796 u48 48),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2831,(R Z7198 u108 108),Z2831,Z2831⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4445,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z5441,Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z6174,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3120 u108 108),(R Z7780 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4818 u45 45),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5572,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6586 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3422⟩,⟨⟨(R Z595 u108 108),Z5219,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1499 u125 125),(R Z5685 u45 45),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2632,Z6889,Z2632,Z2632⟩,Z3616⟩,⟨⟨(R u65 Z854 65),(R Z5332 u45 45),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1735 u38 38),(R (R Z5820 u45 45) u48 48),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2888,(R Z7421 u116 116),Z2888,Z2888⟩,Z3875⟩⟩,⟨⟨⟨Z87,(R (R Z4547 u38 38) u102 102),Z87,Z87⟩,⟨Z1118,Z5476,Z1118,Z1118⟩,⟨(R u57 Z2097 57),Z6326,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3244,(R (R Z7828 u108 108) u116 116),Z3244,Z3244⟩⟩,⟨⟨(R u42 Z460 42),Z4846,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨Z1338,(R (R Z5599 u38 38) u102 102),Z1338,Z1338⟩,⟨(R u79 Z2443 79),Z6686,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3471⟩,⟨⟨(R u78 Z683 78),Z5244,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1560,Z5707,Z1560,Z1560⟩,⟨Z2665,Z6931,Z2665,Z2665⟩,Z3708⟩,⟨⟨(R u84 Z894 84),Z5358,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1793,Z5855,Z1793,Z1793⟩,⟨(R u57 Z2940 57),(R (R Z7562 u108 108) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4193⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4683,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1182,Z5509,Z1182,Z1182⟩,⟨Z2189,Z6406,Z2189,Z2189⟩,(R u126 Z3304 126)⟩,⟨⟨Z522,Z4874,Z522,Z522⟩,⟨Z1391,(R Z5630 u45 45),Z1391,Z1391⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6760 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3524⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5266 u38 38) u102 102),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u79 Z1598 79),(R (R (R Z5735 u38 38) u48 48) u102 102),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u117 Z2757 117),(R Z7051 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3783⟩,⟨⟨(R Z938 u20 20),(R Z5391 u45 45),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1826,(R Z5990 u28 28),Z1826,Z1826⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7601 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4255⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4375,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5426,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6110,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u121 Z3057 121),(R (R Z7739 u28 28) u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4801,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),(R (R Z5537 u38 38) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u42 Z2246 42),(R Z6518 u108 108),(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3357⟩,⟨⟨(R Z569 u28 28),Z5194,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1443,(R (R Z5660 u38 38) u102 102),Z1443,Z1443⟩,⟨(R Z2608 u116 116),(R Z6865 u108 108),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3577⟩,⟨⟨Z811,Z5314,Z811,Z811⟩,⟨(R u65 Z1694 65),Z5802,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2842,(R Z7225 u116 116),Z2842,Z2842⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4483 u45 45),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1088,Z5448,Z1088,Z1088⟩,⟨(R (R Z2052 u38 38) u48 48),Z6190,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u126 Z3201 126),(R (R Z7792 u108 108) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4825,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1296,Z5578,Z1296,Z1296⟩,⟨Z2418,(R Z6614 u108 108),Z2418,Z2418⟩,Z3428⟩,⟨⟨Z599,Z5223,Z599,Z599⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5690 u48 48),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2651,Z6893,Z2651,Z2651⟩,Z3633⟩,⟨⟨Z869,Z5340,Z869,Z869⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5826 u45 45),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7459 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4609,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1127,(R Z5482 u45 45),Z1127,Z1127⟩,⟨(R u121 Z2125 121),Z6354,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3258 u125 125),(R (R Z7844 u108 108) u116 116),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u78 Z477 78),(R (R (R Z4851 u38 38) u45 45) u102 102),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1358,(R (R Z5603 u38 38) u102 102),Z1358,Z1358⟩,⟨Z2489,(R Z6702 u116 116),Z2489,Z2489⟩,Z3491⟩,⟨⟨(R u78 Z695 78),(R Z5251 u48 48),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1574 u15 15),(R (R Z5720 u38 38) u102 102),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2671,(R Z6978 u108 108),Z2671,Z2671⟩,Z3718⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5365 u38 38) u45 45) u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5862,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7576 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4207⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4769,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1196,(R Z5514 u48 48),Z1196,Z1196⟩,⟨Z2198,(R Z6434 u108 108),Z2198,Z2198⟩,Z3317⟩,⟨⟨Z529,(R Z4881 u45 45),Z529,Z529⟩,⟨(R u84 Z1422 84),(R Z5636 u48 48),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2547 121),(R Z6789 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3531⟩,⟨⟨(R u79 Z754 79),Z5279,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5740 u38 38) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7080 u116 116),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z3793⟩,⟨⟨(R u84 Z945 84),(R Z5401 u48 48),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1830,Z6006,Z1830,Z1830⟩,⟨(R u57 Z3019 57),(R Z7630 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4271 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4395 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z5431,Z1023,Z1023⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z6126,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨Z3069,(R (R Z7759 u28 28) u108 108),Z3069,Z3069⟩⟩,⟨⟨(R u7 Z341 7),(R Z4806 u48 48),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1254 57),Z5553,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u42 Z2256 42),(R Z6538 u28 28),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3375⟩,⟨⟨Z575,(R Z5200 u45 45),Z575,Z575⟩,⟨(R (R Z1470 u30 30) u61 61),Z5674,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2613,(R Z6876 u116 116),Z2613,Z2613⟩,Z3593⟩,⟨⟨(R u1 Z823 1),(R Z5319 u45 45),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),Z5808,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u117 Z2852 117),(R Z7263 u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4511,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z5456 u38 38) u45 45) u102 102),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z6226 u116 116),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u126 Z3208 126),(R Z7801 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4832,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5587 u38 38) u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2428,(R Z6638 u108 108),Z2428,Z2428⟩,Z3439⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z5232,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u126 Z1544 126),Z5695,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2657,(R Z6897 u108 108),Z2657,Z2657⟩,Z3645⟩,⟨⟨Z882,Z5346,Z882,Z882⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5840 u48 48),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2912,(R Z7491 u28 28),Z2912,Z2912⟩,Z3983⟩⟩,⟨⟨⟨Z163,(R Z4637 u45 45),Z163,Z163⟩,⟨(R u7 Z1137 7),(R Z5493 u48 48),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6370,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z490 u106 106),(R (R Z4856 u38 38) u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1365 u28 28),(R Z5617 u45 45),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6733,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3501⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5256,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u79 Z1582 79),(R (R (R (R Z5725 u38 38) u45 45) u48 48) u102 102),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2678,(R Z7007 u116 116),Z2678,Z2678⟩,Z3754⟩,⟨⟨(R u84 Z905 84),(R (R Z5370 u38 38) u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1818,Z5872,Z1818,Z1818⟩,⟨(R u121 Z2953 121),(R Z7590 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4221 u45 45)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z4777 u48 48),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1203 u20 20),Z5519,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2210,Z6458,Z2210,Z2210⟩,Z3323⟩,⟨⟨(R Z543 u67 67),(R Z4887 u48 48),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1426,Z5641,Z1426,Z1426⟩,⟨Z2560,(R Z6816 u116 116),Z2560,Z2560⟩,Z3547⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z5287 u45 45),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1654,(R (R Z5745 u38 38) u102 102),Z1654,Z1654⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7128 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z3821⟩,⟨⟨(R u84 Z997 84),Z5407,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1834,(R Z6022 u116 116),Z1834,Z1834⟩,⟨(R u57 Z3029 57),(R Z7656 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4303⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29201 ok29201)
