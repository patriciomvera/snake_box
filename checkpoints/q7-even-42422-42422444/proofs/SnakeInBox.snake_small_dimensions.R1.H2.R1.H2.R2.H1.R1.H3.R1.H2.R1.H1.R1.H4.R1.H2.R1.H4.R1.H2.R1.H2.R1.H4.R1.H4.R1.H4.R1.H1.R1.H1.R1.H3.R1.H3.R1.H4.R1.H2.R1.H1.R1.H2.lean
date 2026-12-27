import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s37915 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162395) (lf 7674737329858134196246) (lf 57349)) (node (lf 103914386186381) (lf 125351036928011) (lf 103914386186381) (lf 103914386186381)) (node (lf 11437512780695877238806) (lf 819749696624312364) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798001593970114710) (lf 8855473093253559795784) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 13490135177) (lf 3342661) (lf 891800694129475616) (lf 13490135177)) (node (lf 2617548835) (lf 125351037239303) (lf 2617548835) (lf 2617548835)) (node (lf 106115691372719) (lf 1026919677798334516) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007363) (lf 8855491123045232099428) (lf 15504007363) (lf 15504007363))) (node (node (lf 10805715085) (lf 100064618266635) (lf 104465953521726) (lf 10805715085)) (node (lf 12416491657) (lf 8486367048604578218008) (lf 12416491657) (lf 12416491657)) (node (lf 127007486189767) (lf 963870381587398710) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175161575) (lf 7674512144379207122956) (lf 16175161575) (lf 16175161575))) (node (node (lf 118209782161559) (lf 1053936877918584843) (lf 118209782161559) (lf 118209782161559)) (node (lf 1433771) (lf 900805692213379100) (lf 1433771) (lf 1433771)) (node (lf 1695947) (lf 136347495694394) (lf 1695947) (lf 1695947)) (node (lf 17249018041) (lf 6051252713483388846100) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1335429) (lf 3211559) (lf 6272640667264605274138) (lf 1335429)) (node (lf 4228112411) (lf 1035933474257108999) (lf 4228112411) (lf 4228112411)) (node (lf 9076653869361651925142) (lf 900814488574951468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 1117012562409111628) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 81000834017453136398098442) (lf 3342673) (lf 936849888569327652) (lf 81000834017453136398098442)) (node (lf 1351717) (lf 1035953267681312868) (lf 1351717) (lf 1351717)) (node (lf 106115691389105) (lf 8855337974269622157364) (lf 106115691389105) (lf 106115691389105)) (node (lf 129757741858980) (lf 7674521149379438624776) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 5570256915) (lf 83567984181255) (lf 891817186803892286) (lf 5570256915)) (node (lf 90068884478223274941366282) (lf 1080947480969445400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 8486484158687564480566) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454063665) (lf 7305604284502109274124) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1261025489527685128) (lf 98965375254580) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 106114751783085) (lf 9150449837458353291292) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178595529) (lf 1026926274868248640) (lf 132505178595529) (lf 132505178595529)) (node (lf 2105537) (lf 101165002719252) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630585349) (lf 3211569) (lf 7453376403172240179226) (lf 4630585349)) (node (lf 8191210140627843104918) (lf 1117002667811340360) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184565) (lf 8412679162496524402732) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034775) (lf 8634058128869695373398) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 385031) (lf 3506533) (lf 891813892429758502) (lf 385031)) (node (lf 15369347237) (lf 8633778871607937433624) (lf 15369347237) (lf 15369347237)) (node (lf 9445602263833815416992) (lf 8412697181293080428596) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805189808295) (lf 828752500516749320) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 29138736029701) (lf 819740903148535836) (lf 29138736029701) (lf 29138736029701)) (node (lf 1351104630041640972) (lf 8486529178191163850776) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99740291233317385788735498) (lf 1026926274868150330) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 747674510937079820) (lf 811059) (lf 811059))) (node (node (lf 12416393353) (lf 1080962875944468532) (lf 12416393353) (lf 12416393353)) (node (lf 1466419) (lf 1116978477548535836) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 1080969471202164800) (lf 1728659) (lf 1728659)) (node (lf 3383707) (lf 6272631657866327261206) (lf 3383707) (lf 3383707)))) (node (node (node (lf 188423) (lf 3440955) (lf 765699904562872352) (lf 188423)) (node (lf 87046201075363972919820304) (lf 136348770959436) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12685058221) (lf 8634112148975479734316) (lf 12685058221) (lf 12685058221)) (node (lf 6510338129) (lf 9150612001129799385178) (lf 6510338129) (lf 6510338129))) (node (node (lf 1433759) (lf 3391859) (lf 7453340383171314171946) (lf 1433759)) (node (lf 88859811120685952352403462) (lf 810731500911099928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 1026920777309962294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 199018785882154) (lf 8191246156226359771144) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 12147925125) (lf 1080949681536499740) (lf 12147925125) (lf 12147925125)) (node (lf 8707709976289488486540) (lf 810733698726395932) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 131948912148538) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986667575) (lf 936825693676273676) (lf 7986667575) (lf 7986667575))) (node (node (lf 981870491076804746) (lf 1026920779927552054) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 169328347742228) (lf 8855464061865049227292) (lf 169328347742228) (lf 169328347742228)) (node (lf 12618104422856248672326) (lf 8412679177889687191624) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260687) (lf 828759098526138390) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548869) (lf 3293467) (lf 999881587628425238) (lf 548869)) (node (lf 103914386137229) (lf 131948912001035) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015777091751) (lf 94563100737580) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711868617) (lf 9150666034429723279432) (lf 16711868617) (lf 16711868617))) (node (node (lf 221195) (lf 3260743) (lf 747687705076613156) (lf 221195)) (node (lf 3422871587) (lf 126452897726560) (lf 3422871587) (lf 3422871587)) (node (lf 12953575583) (lf 864790089602433076) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 9150666053121420951658) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 11879456905) (lf 136348502523915) (lf 12348883012) (lf 11879456905)) (node (lf 96768164659336) (lf 900803493458673688) (lf 96768164659336) (lf 96768164659336)) (node (lf 7896134315035445444742) (lf 1035927976699068470) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974503) (lf 6124994649384040972300) (lf 1974503) (lf 1974503))) (node (node (lf 6715326495144419672198) (lf 819754097288069172) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1450033) (lf 1026906483658801180) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1117018059967332410) (lf 1712209) (lf 1712209)) (node (lf 1941693) (lf 720657308803399700) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1597575) (lf 3326247) (lf 828755800259641370) (lf 1597575)) (node (lf 6375858207) (lf 1080969473014235200) (lf 6375858207) (lf 6375858207)) (node (lf 106115288719541) (lf 8412616112101741101100) (lf 106115288719541) (lf 106115288719541)) (node (lf 122060489244826) (lf 131948912312396) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 95118293049477) (lf 3178845) (lf 90166933356580) (lf 95118293049477)) (node (lf 55528894341157) (lf 1080992562758418538) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557171377) (lf 98962489573428) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892455) (lf 828747002958528520) (lf 1892455) (lf 1892455))) (node (node (lf 14161191059) (lf 981868290979348504) (lf 114356189265988) (lf 14161191059)) (node (lf 783720904639398026) (lf 8486466127796380549144) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12101532530700077023300) (lf 1026920777310273590) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1657386792259289136) (lf 6272613637970259607564) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 88520954929289) (lf 981883684142137396) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607919) (lf 900805693824106524) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080978823360086160) (lf 1116998268757835840) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3162371) (lf 6272586621870053474326) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3375413) (lf 738678306798600224) (lf 2483200005)) (node (lf 53328528793625) (lf 9328918604) (lf 53328528793625) (lf 53328528793625)) (node (lf 16711688377) (lf 8412697176895033917484) (lf 16711688377) (lf 16711688377)) (node (lf 52232909938767) (lf 1080981565830070358) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 81605370723245044590002182) (lf 3457383) (lf 101166210678822) (lf 81605370723245044590002182)) (node (lf 99517413499013) (lf 7084324427007554584600) (lf 99517413499013) (lf 99517413499013)) (node (lf 5570601027) (lf 1035926877187604532) (lf 5570601027) (lf 5570601027)) (node (lf 57731273498697) (lf 828755799051681800) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 99516071190675) (lf 900805696441352220) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915460059301) (lf 8855473066865280729112) (lf 103915460059301) (lf 103915460059301)) (node (lf 981897982089117834) (lf 109957605818426) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023635) (lf 7305676342096147333132) (lf 2023635) (lf 2023635))) (node (node (lf 32437539397651) (lf 864791193073483830) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959873587) (lf 981870487116922908) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 8855464081656258527296) (lf 14698569923) (lf 14698569923)) (node (lf 3260681) (lf 6272640665065582018582) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1237127) (lf 3277119) (lf 101165807730720) (lf 1237127)) (node (lf 106113677910169) (lf 1035945571099918422) (lf 106113677910169) (lf 106113677910169)) (node (lf 1564735) (lf 819754093328646196) (lf 1564735) (lf 1564735)) (node (lf 1585320401457250336) (lf 1035953265466703968) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1187857) (lf 3375481) (lf 909820590197129258) (lf 1187857)) (node (lf 15503581351) (lf 7379517368183718068248) (lf 15503581351) (lf 15503581351)) (node (lf 47834058006599) (lf 864791190456238134) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772442827) (lf 5534689831825006821388) (lf 15772442827) (lf 15772442827))) (node (node (lf 30238650343447) (lf 810742494416699403) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719403) (lf 8043591149838238384156) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 1026938369496236090) (lf 5436465227) (lf 5436465227)) (node (lf 16712130743) (lf 909804097522712588) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236557) (lf 1080963975456096310) (lf 18143888236557) (lf 18143888236557)) (node (lf 101716973625493) (lf 7379508371979579588652) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134471) (lf 8634058121173113978952) (lf 14430134471) (lf 14430134471)) (node (lf 3195157) (lf 855785094336987158) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548875) (lf 3244321) (lf 720660607338283034) (lf 548875)) (node (lf 846763051944411276) (lf 105558217064455) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 105015642841239) (lf 1035922479140782124) (lf 105015642841239) (lf 105015642841239)) (node (lf 2039961) (lf 1035945568885194828) (lf 2039961) (lf 2039961))) (node (node (lf 1269899) (lf 3162443) (lf 7305676355290286866468) (lf 1269899)) (node (lf 12013838499) (lf 128652189450336) (lf 12013838499) (lf 12013838499)) (node (lf 1581121) (lf 8412580087702768582708) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 7453115184498247565320) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14027202705) (lf 774702708119928856) (lf 936859785516154954) (lf 14027202705)) (node (lf 1400875) (lf 8486403077401597247512) (lf 1400875) (lf 1400875)) (node (lf 8486466157489704943750) (lf 8043744286519220420662) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925351) (lf 7674521151578461880332) (lf 1925351) (lf 1925351))) (node (node (lf 7896026205551422750854) (lf 98959939239947) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62125695672337) (lf 864776895462899740) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418185) (lf 8043681241621995257920) (lf 62127843418185) (lf 62127843418185)) (node (lf 17248805055) (lf 828752501322055700) (lf 17248805055) (lf 17248805055)))) (node (node (node (lf 1335443) (lf 3260715) (lf 7674611231267590848538) (lf 1335443)) (node (lf 12819112095) (lf 963880280480464968) (lf 12819112095) (lf 12819112095)) (node (lf 12953526455) (lf 981879282807177260) (lf 12953526455) (lf 12953526455)) (node (lf 794715) (lf 1080989262411497548) (lf 794715) (lf 794715))) (node (node (lf 774704907479523466) (lf 3318163) (lf 6494019617145101828134) (lf 774704907479523466)) (node (lf 11611185315) (lf 6715317487938654404632) (lf 11611185315) (lf 11611185315)) (node (lf 141300197695665) (lf 1080962874132234292) (lf 141300197695665) (lf 141300197695665)) (node (lf 13208400238713586335782) (lf 828750301493461000) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 12013756563) (lf 1026904286984699928) (lf 12013756563) (lf 12013756563)) (node (lf 1053937981793255562) (lf 981868288093667352) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14027399305) (lf 1116992771199860790) (lf 14027399305) (lf 14027399305)) (node (lf 17248952497) (lf 7674566187574735667212) (lf 17248952497) (lf 17248952497))) (node (node (lf 10268893321) (lf 1026919680147488820) (lf 10268893321) (lf 10268893321)) (node (lf 106114751766673) (lf 9150485866255372320796) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728595) (lf 8486466149786613104704) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 6272613643467817746454) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000343173) (lf 3506485) (lf 7305658338692754096160) (lf 10000343173)) (node (lf 53328528777241) (lf 126452897726540) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576050203) (lf 9150566939844758159404) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245099727) (lf 1026940568519573594) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1433745) (lf 3457387) (lf 936839988938145830) (lf 1433745)) (node (lf 8412526040113556504708) (lf 774702705234247704) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161600707) (lf 8486529193584326639668) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642341) (lf 909828288926007304) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12147925139) (lf 963856091493089308) (lf 12147925139) (lf 12147925139)) (node (lf 97318390243469) (lf 7379472334386467536924) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478159274122) (lf 1080973869248479290) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1728691) (lf 7010555458514021908492) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897477251082) (lf 100064618446902) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12282388643) (lf 8855419025868775440412) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 109957605851208) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 747680006079299606) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9739988966106397196292) (lf 3408193) (lf 999900283084193824) (lf 9739988966106397196292)) (node (lf 106113677861009) (lf 119853210615819) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738356211759) (lf 8412535051706494795828) (lf 35738356211759) (lf 35738356211759)) (node (lf 6778806339) (lf 1053968763756265568) (lf 6778806339) (lf 6778806339))) (node (node (lf 5435957261) (lf 3473785) (lf 891809487940780080) (lf 5435957261)) (node (lf 11879637157) (lf 900803493190123544) (lf 11879637157) (lf 11879637157)) (node (lf 98530627489893313900199942) (lf 7896107283534492270646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1062978719843958954) (lf 6124985642184786214924) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 47832447049751) (lf 900814492534374444) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243499) (lf 7084369465202851627036) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 1035947767908483130) (lf 6375989323) (lf 6375989323)) (node (lf 16577781975) (lf 828744804740546580) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214830101) (lf 109960223064122) (lf 2214830101) (lf 2214830101)) (node (lf 846776247694688404) (lf 810742497369554988) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16577650887) (lf 1053952271081799752) (lf 16577650887) (lf 16577650887)) (node (lf 3211543) (lf 936849887629803542) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 6272631660065350516762) (lf 77978150488493595035746308)) (node (lf 2214846487) (lf 105562176749632) (lf 2214846487) (lf 2214846487)) (node (lf 135802505322647) (lf 864785692898099244) (lf 135802505322647) (lf 135802505322647)) (node (lf 6107586635) (lf 1026940568519524428) (lf 6107586635) (lf 6107586635))) (node (node (lf 42334217805837) (lf 3178833) (lf 7010555471708161441828) (lf 42334217805837)) (node (lf 15235080355) (lf 136347495694343) (lf 15235080355) (lf 15235080355)) (node (lf 1441187619047604256) (lf 8043681235024925491252) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1603336999258325028) (lf 6124994647185017716744) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1812111379) (lf 83571943882776) (lf 891817184522174526) (lf 1812111379)) (node (lf 32438747488291) (lf 83569326784536) (lf 32438747488291) (lf 32438747488291)) (node (lf 40136939708425) (lf 8634040096878999814198) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892559) (lf 6272586616372495335436) (lf 1892559) (lf 1892559))) (node (node (lf 18143619768329) (lf 900818890580885556) (lf 18143619768329) (lf 18143619768329)) (node (lf 91882494649641645491191824) (lf 8412580074508629049372) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 62128917192721) (lf 8633977051981774651456) (lf 62128917192721) (lf 62128917192721)) (node (lf 1827007) (lf 855785094202769428) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1089541) (lf 3440941) (lf 936849887898239002) (lf 1089541)) (node (lf 14966579355) (lf 1026930675263766600) (lf 14966579355) (lf 14966579355)) (node (lf 16711622839) (lf 1053936877918847020) (lf 16711622839) (lf 16711622839)) (node (lf 794653) (lf 1080992560946430028) (lf 794653) (lf 794653))) (node (node (lf 385041) (lf 3375461) (lf 7305703377987562766374) (lf 385041)) (node (lf 125905692565667) (lf 7895909108658213191704) (lf 125905692565667) (lf 125905692565667)) (node (lf 9445602264933595545776) (lf 8412679166894570913844) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 127008828350631) (lf 7674566185375712411656) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 15944596496403) (lf 1080947482513244184) (lf 15944596496403) (lf 15944596496403)) (node (lf 24741897609229) (lf 1035911484024815640) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829040083011) (lf 900825483422728250) (lf 58829040083011) (lf 58829040083011)) (node (lf 1153054011597390000) (lf 7674584201973245181964) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10268876937) (lf 1035926879670681652) (lf 10268876937) (lf 10268876937)) (node (lf 16174817457) (lf 1026906483658948636) (lf 16174817457) (lf 16174817457)) (node (lf 12470404365078690807826) (lf 9150566950839874437184) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3449251) (lf 7305631311597431685142) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 765699902146953248) (lf 11074183301)) (node (lf 53330676293657) (lf 131950724382796) (lf 53330676293657) (lf 53330676293657)) (node (lf 1414162721943142426) (lf 1116987273641721900) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14967070879) (lf 1117012562409160794) (lf 14967070879) (lf 14967070879))) (node (node (lf 1695883) (lf 3457393) (lf 7453277332776530870314) (lf 1695883)) (node (lf 10846928735012479320070) (lf 6715425574329711493144) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1017928978064261315) (lf 900819985864540214) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1925227) (lf 891787497708224520) (lf 1925227) (lf 1925227))) (node (node (lf 10268876933) (lf 1026906486007955484) (lf 10268876933) (lf 10268876933)) (node (lf 130303739076749) (lf 774704904257503260) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996997) (lf 6443073594) (lf 5167996997) (lf 5167996997)) (node (lf 8121147479) (lf 909828289194442764) (lf 8121147479) (lf 8121147479))) (node (node (lf 120407060603027) (lf 100064618610742) (lf 120407060603027) (lf 120407060603027)) (node (lf 29140480991253) (lf 1053928081825988636) (lf 29140480991253) (lf 29140480991253)) (node (lf 65427317907527) (lf 1080973869248512072) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326221) (lf 6494019608349008805910) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205143287027277830) (lf 3178821) (lf 999887084515262496) (lf 9740205143287027277830)) (node (lf 864779649745649808) (lf 1053962168901124186) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 96111964126363120197550110) (lf 98961147248692) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15772459235) (lf 1117021358502264928) (lf 15772459235) (lf 15772459235))) (node (node (lf 3288604689) (lf 3219847) (lf 891809490222497840) (lf 3288604689)) (node (lf 11879637129) (lf 1080947480969297944) (lf 11879637129) (lf 11879637129)) (node (lf 98531217821735768159698950) (lf 8486403093894271664182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177957) (lf 7010429357724455305228) (lf 16175177957) (lf 16175177957))) (node (node (lf 84023517546408279781031942) (lf 981879286095626284) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819243183) (lf 819740900531290140) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 125351037239354) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161192) (lf 6493947549655459119124) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 88521223397517) (lf 119856096297018) (lf 88521223397517) (lf 88521223397517)) (node (lf 30239992635415) (lf 7379517379178834346028) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 8634103157169387765832) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326231) (lf 891795194289618966) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 90117) (lf 3195163) (lf 8191246163922941165590) (lf 90117)) (node (lf 88521223348365) (lf 125353654517818) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015777091763) (lf 8486322023603420708908) (lf 105015777091763) (lf 105015777091763)) (node (lf 1761481) (lf 9150620998433449492552) (lf 1761481) (lf 1761481))) (node (node (lf 7379382255801213173892) (lf 3162439) (lf 936836690403262496) (lf 7379382255801213173892)) (node (lf 2885984291) (lf 125353386082400) (lf 2885984291) (lf 2885984291)) (node (lf 106115691372703) (lf 1035926877187293236) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007331) (lf 9150639028225121796196) (lf 15504007331) (lf 15504007331))) (node (node (lf 11879456909) (lf 9060171787) (lf 108863999754308) (lf 11879456909)) (node (lf 12416589961) (lf 8633941001194523066392) (lf 12416589961) (lf 12416589961)) (node (lf 127008023060679) (lf 981884780365316150) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974507) (lf 8191020978444014092300) (lf 1974507) (lf 1974507))) (node (node (lf 100615985488019) (lf 1080958476085461003) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226791) (lf 85767007715356) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 1035953265466703930) (lf 14966972615) (lf 14966972615)) (node (lf 140754200477880) (lf 6125039689778361270292) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 1597573) (lf 3227943) (lf 828753601236353050) (lf 1597573)) (node (lf 6375596059) (lf 1035933476472012864) (lf 6375596059) (lf 6375596059)) (node (lf 9076626847213796245654) (lf 7896107278036934131756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 125351037239372) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 81000834017453136196747268) (lf 3342675) (lf 101166076461092) (lf 81000834017453136196747268)) (node (lf 29140078338083) (lf 1080989263955099748) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115691389089) (lf 9150485879449511854132) (lf 106115691389089) (lf 106115691389089)) (node (lf 15369781412) (lf 8191029983444245594120) (lf 15369781412) (lf 15369781412))) (node (node (lf 10134659219) (lf 83571944030232) (lf 936853183077679166) (lf 10134659219)) (node (lf 90068884532267569981440010) (lf 1116976278525280280) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120437257) (lf 8634058111277509328950) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317723664464) (lf 7453178237092054122508) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 1261025489527668744) (lf 963869285364187188) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 132503030849709) (lf 900805692481929244) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178546321) (lf 1035933474257207360) (lf 132505178546321) (lf 132505178546321)) (node (lf 17249018097) (lf 891794097059708948) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409392645) (lf 3244337) (lf 909811794104107034) (lf 1409392645)) (node (lf 1318945) (lf 117656804573260) (lf 1318945) (lf 1318945)) (node (lf 12416622745) (lf 8486466138791496826924) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034719) (lf 1026938369496318038) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 385055) (lf 3539301) (lf 909828290939273254) (lf 385055)) (node (lf 12148056197) (lf 8855139800492854706200) (lf 12148056197) (lf 12148056197)) (node (lf 1597507) (lf 8486484157588052852788) (lf 1597507) (lf 1597507)) (node (lf 1108012517094375590) (lf 828753600028393480) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 29139004465157) (lf 819740903416971292) (lf 29139004465157) (lf 29139004465157)) (node (lf 1351106279510409228) (lf 8634103130781108699160) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120410416439491) (lf 109956263641146) (lf 120410416439491) (lf 120410416439491)) (node (lf 679987) (lf 6494019602851450667020) (lf 679987) (lf 679987))) (node (node (lf 6789122479188201341064) (lf 1116991672695062580) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3691421747) (lf 963856088607408156) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 1116998268757999680) (lf 14698602707) (lf 14698602707)) (node (lf 3178761) (lf 828752501456273430) (lf 3178761) (lf 3178761)))) (node (node (node (lf 319495) (lf 3473723) (lf 792721499911225376) (lf 319495)) (node (lf 87046201075363972919787536) (lf 117656804655190) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12685058205) (lf 819754092120686644) (lf 12685058205) (lf 12685058205)) (node (lf 6510338081) (lf 8634112174264247173210) (lf 6510338081) (lf 6510338081))) (node (node (lf 1695903) (lf 3424627) (lf 936842186350690346) (lf 1695903)) (node (lf 12282290339) (lf 810731502253277208) (lf 12282290339) (lf 12282290339)) (node (lf 11953940559313576148996) (lf 1053942375476838454) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1630361895557480490) (lf 891787499989942280) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 6641530511650192507012) (lf 1080949681804935196) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8707709974640019669132) (lf 7084360458003596869660) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448781) (lf 136347495530554) (lf 5436448781) (lf 5436448781)) (node (lf 2040055) (lf 76972793823244) (lf 2040055) (lf 2040055))) (node (node (lf 981871590588432522) (lf 1035927978913873974) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 101716973740181) (lf 8855473069064303984668) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856248672278) (lf 981894676372734024) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293455) (lf 7305703369191469744150) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548871) (lf 3490079) (lf 6051252716781923729434) (lf 548871)) (node (lf 720662262378037388) (lf 131950724382778) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015777091735) (lf 981879282807029804) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430052505) (lf 981902372551442508) (lf 14430052505) (lf 14430052505))) (node (node (lf 352267) (lf 3293511) (lf 6494019616045590200356) (lf 352267)) (node (lf 6644097059) (lf 126450683084811) (lf 6644097059) (lf 6644097059)) (node (lf 12819292335) (lf 7896071253637961613364) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 5460866824533992112136) (lf 1876069) (lf 1876069))) (node (node (lf 14026940553) (lf 702645113813434392) (lf 936857586492899398) (lf 14026940553)) (node (lf 101166211170440) (lf 8043681219631762702360) (lf 101166211170440) (lf 101166211170440)) (node (lf 8486430125394151096454) (lf 1053942375476985910) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175128751) (lf 6272568601973985820684) (lf 16175128751) (lf 16175128751))) (node (node (lf 7895918115861830975622) (lf 819754091852234763) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416622125) (lf 1053928081825677340) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843434569) (lf 1053968763756265530) (lf 62127843434569) (lf 62127843434569)) (node (lf 17181802684) (lf 7305631310497920057364) (lf 17181802684) (lf 17181802684)))) (node (node (node (lf 1204363) (lf 3162411) (lf 7010528444612839030810) (lf 1204363)) (node (lf 86441664369572614550798358) (lf 1116998269764829248) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416639157) (lf 8486403088396713525292) (lf 12416639157) (lf 12416639157)) (node (lf 122060489179290) (lf 136347495694412) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 6346382602072256233604) (lf 3342685) (lf 7674737337554715590692) (lf 6346382602072256233604)) (node (lf 55528894275589) (lf 1117024658043895920) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115557171361) (lf 1026919677798481972) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731273252903) (lf 693629113969360904) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403111059) (lf 83571944194072) (lf 936857581124190278) (lf 10403111059)) (node (lf 8633859947400709554314) (lf 8634040080386325397528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399367) (lf 1035927976699232310) (lf 14027399367) (lf 14027399367)) (node (lf 16175177937) (lf 720652910756888588) (lf 16175177937) (lf 16175177937))) (node (node (lf 101715631349911) (lf 98965106982964) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953460909) (lf 8412616103305648078876) (lf 12953460909) (lf 12953460909)) (node (lf 131955422773392) (lf 8043744292016778559552) (lf 131955422773392) (lf 131955422773392)) (node (lf 3187075) (lf 828747003898052630) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 6494001599448057430048) (lf 4630683653)) (node (lf 53330676293663) (lf 125351037075463) (lf 53330676293663) (lf 53330676293663)) (node (lf 16711622809) (lf 8486484153190006341676) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 1117010363385905238) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1187979) (lf 3359083) (lf 891803990382641190) (lf 1187979)) (node (lf 125906229502117) (lf 7379472332187444281368) (lf 125906229502117) (lf 125906229502117)) (node (lf 5033746499) (lf 1053941275965521972) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642343) (lf 855785093397463048) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10268876947) (lf 85767007469579) (lf 10268876947) (lf 10268876947)) (node (lf 95119232770189) (lf 9150638986443679940632) (lf 95119232770189) (lf 95119232770189)) (node (lf 1053955576127045770) (lf 1026930672914726970) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023603) (lf 7453250294686092181516) (lf 2023603) (lf 2023603))) (node (node (lf 50031738724379) (lf 864791188308672523) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282405043) (lf 8412697168098940895260) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 8634112159970596012096) (lf 14698569875) (lf 14698569875)) (node (lf 3293449) (lf 6494001593950499291158) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1368199) (lf 3309887) (lf 891813892027105312) (lf 1368199)) (node (lf 88521223381137) (lf 1080981567373705302) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738356244535) (lf 7896026217641687826484) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 1053967664244621408) (lf 1859683) (lf 1859683))) (node (node (lf 1140957193) (lf 3408249) (lf 936842187961401386) (lf 1140957193)) (node (lf 15503646887) (lf 819738700165857304) (lf 15503646887) (lf 15503646887)) (node (lf 56630687899719) (lf 8412580088802280210486) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772442795) (lf 5682263784414951669772) (lf 15772442795) (lf 15772442795))) (node (node (lf 47830836387863) (lf 94561892663307) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719399) (lf 810733701276532764) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 1053959967663112250) (lf 5436465223) (lf 5436465223)) (node (lf 2023655) (lf 936825695286984716) (lf 2023655) (lf 2023655))) (node (node (lf 2214830107) (lf 1116992772206690358) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163571364) (lf 810742496027377708) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430134423) (lf 9150566955237920948296) (lf 14430134423) (lf 14430134423)) (node (lf 3227925) (lf 101165136642070) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286739) (lf 3277089) (lf 7305631313796454940698) (lf 286739)) (node (lf 846764701413179532) (lf 105562176585792) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 100617327796375) (lf 1053936877918699564) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711753881) (lf 1080981565829988428) (lf 16711753881) (lf 16711753881))) (node (node (lf 1400971) (lf 3195211) (lf 7453250307880231714852) (lf 1400971)) (node (lf 15235063971) (lf 131950455947360) (lf 15235063971) (lf 15235063971)) (node (lf 35738356162593) (lf 8855301945472603127860) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603338648727339076) (lf 828743704423596040) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 7674638256168252833928) (lf 810731504870522904) (lf 111063023288394) (lf 7674638256168252833928)) (node (lf 32438613270563) (lf 8855337958876459368472) (lf 32438613270563) (lf 32438613270563)) (node (lf 1646665) (lf 963870382258569270) (lf 1646665) (lf 1646665)) (node (lf 15772475599) (lf 675616916899020812) (lf 15772475599) (lf 15772475599))) (node (node (lf 1253401) (lf 98965375107124) (lf 1253401) (lf 1253401)) (node (lf 62126769446929) (lf 7896071240443822080028) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192781) (lf 900825485033406528) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023647) (lf 828753600833699860) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597587) (lf 3309867) (lf 8191120065332397817882) (lf 1597587)) (node (lf 14966595743) (lf 981894678989979720) (lf 14966595743) (lf 14966595743)) (node (lf 106115288719513) (lf 94564443062316) (lf 106115288719513) (lf 106115288719513)) (node (lf 745549) (lf 1117018059967332428) (lf 745549) (lf 745549))) (node (node (lf 774704907278172292) (lf 3342687) (lf 828755801064947750) (lf 774704907278172292)) (node (lf 12148056227) (lf 7084252369413516525592) (lf 12148056227) (lf 12148056227)) (node (lf 141300197695649) (lf 1116991671688069172) (lf 141300197695649) (lf 141300197695649)) (node (lf 108203214755541699262988326) (lf 7010483398720960593928) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14161240211) (lf 1026904287253135384) (lf 14161240211) (lf 14161240211)) (node (lf 1417261) (lf 8855419023669752184856) (lf 1417261) (lf 1417261)) (node (lf 114362699792520) (lf 8486529194683838267446) (lf 114362699792520) (lf 114362699792520)) (node (lf 16174948529) (lf 720652913172807692) (lf 16174948529) (lf 16174948529))) (node (node (lf 12416393367) (lf 1026919677798285323) (lf 12416393367) (lf 12416393367)) (node (lf 132504104607917) (lf 963856087936237596) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107619411) (lf 8634040102376557953088) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 6493974572352735019030) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3522869) (lf 7674593220167616217120) (lf 11074084997)) (node (lf 53330676293661) (lf 126450682920971) (lf 53330676293661) (lf 53330676293661)) (node (lf 1414164371814629418) (lf 1026915279752134700) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14967070935) (lf 1035947767908532314) (lf 14967070935) (lf 14967070935))) (node (node (lf 1695889) (lf 3285391) (lf 828759099868315690) (lf 1695889)) (node (lf 1368103) (lf 8412490000317058220056) (lf 1368103) (lf 1368103)) (node (lf 15235342531) (lf 8634112153373526245428) (lf 15235342531) (lf 15235342531)) (node (lf 62129454227529) (lf 936849886690279432) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 99516339658901) (lf 981870490002604060) (lf 99516339658901) (lf 99516339658901)) (node (lf 130304007577765) (lf 774704902915325980) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921925) (lf 1117002666804314170) (lf 44535388921925) (lf 44535388921925)) (node (lf 135255098540210) (lf 7305703363693911605260) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 85232590957989897410068490) (lf 963870384875814966) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12282388627) (lf 9150566931048665137180) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470535) (lf 1026930672914759752) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244301) (lf 7305658333195195957270) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79791760533807327459983364) (lf 3440961) (lf 101165808025632) (lf 79791760533807327459983364)) (node (lf 7084274890716363292816) (lf 119856096346202) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738356211743) (lf 8855256909476329340980) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181492323) (lf 1080990361923141728) (lf 7181492323) (lf 7181492323))) (node (node (lf 2214731785) (lf 3506553) (lf 936845484885573680) (lf 2214731785)) (node (lf 12416508069) (lf 83567984459800) (lf 12416508069) (lf 12416508069)) (node (lf 98531217785703672605851654) (lf 8043681236124437119030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177963) (lf 6272559594774731063308) (lf 16175177963) (lf 16175177963))) (node (node (lf 84022336846697872777953286) (lf 900814492802809900) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228243495) (lf 7379517370382741323804) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 1053962166686400570) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 8191029990041315360788) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214830093) (lf 9060319290) (lf 2214830093) (lf 2214830093)) (node (lf 846777897163456660) (lf 8486313016404165951532) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14430036119) (lf 1080973869248675912) (lf 14430036119) (lf 14430036119)) (node (lf 3227927) (lf 999900282413105174) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 6493992588950267789338) (lf 1106053)) (node (lf 4228128799) (lf 105559559241739) (lf 4228128799) (lf 4228128799)) (node (lf 135801968320663) (lf 8412580083304722071596) (lf 135801968320663) (lf 135801968320663)) (node (lf 6107586587) (lf 1035947767908483148) (lf 6107586587) (lf 6107586587))) (node (node (lf 80999653353768227677749252) (lf 3211601) (lf 7305703376888051138596) (lf 80999653353768227677749252)) (node (lf 12013887651) (lf 136348502524000) (lf 12013887651) (lf 12013887651)) (node (lf 175926222913568) (lf 900818887963639860) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603338648727093284) (lf 6272568599774962565128) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 5570207763) (lf 83572212318232) (lf 936853181466968126) (lf 5570207763)) (node (lf 58827831894059) (lf 1026904284635693080) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729796874311) (lf 8855401025763917086774) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892527) (lf 6493947545257412608012) (lf 1892527) (lf 1892527))) (node (node (lf 18143619751945) (lf 98961147199495) (lf 18143619751945) (lf 18143619751945)) (node (lf 11216124835161333678096) (lf 8486367050803601473564) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553310987325458780586000) (lf 963875879145537600) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140753998954686) (lf 909828289731313684) (lf 140753998954686) (lf 140753998954686)))) (node (node (node (lf 872488965) (lf 3457325) (lf 101165405372442) (lf 872488965)) (node (lf 12819095703) (lf 1026930672914726923) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297241) (lf 1080958476085723180) (lf 136901614297241) (lf 136901614297241)) (node (lf 630813) (lf 1117021358502264908) (lf 630813) (lf 630813))) (node (node (lf 647185) (lf 3391845) (lf 792724800862027814) (lf 647185)) (node (lf 125906229436579) (lf 702645111196188696) (lf 125906229436579) (lf 125906229436579)) (node (lf 9445602264933595545760) (lf 8486466143189543338036) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781959) (lf 8191075019440519381000) (lf 16577781959) (lf 16577781959))) (node (node (lf 29138736029715) (lf 1080947482781679640) (lf 29138736029715) (lf 29138736029715)) (node (lf 26941055082509) (lf 1053925882802733080) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979623499) (lf 105558217064506) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 738667311682322444) (lf 974947) (lf 974947))) (node (node (lf 12416393365) (lf 1053941278180196404) (lf 12416393365) (lf 12416393365)) (node (lf 16174686353) (lf 1035913683047907356) (lf 16174686353) (lf 16174686353)) (node (lf 1761491) (lf 1026926274868412480) (lf 1761491) (lf 1761491)) (node (lf 3482023) (lf 7674566193072293806102) (lf 3482023) (lf 3482023)))) (node (node (node (lf 738671712145571973) (lf 3522871) (lf 7305676353091263610912) (lf 738671712145571973)) (node (lf 53330676293649) (lf 136347495530503) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953559221) (lf 8634103141776224976940) (lf 12953559221) (lf 12953559221)) (node (lf 14967038159) (lf 8486529214475047567450) (lf 14967038159) (lf 14967038159))) (node (node (lf 1302663) (lf 3482023) (lf 792726999885283370) (lf 1302663)) (node (lf 10847144907794593103878) (lf 810731499703140376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55530236715075) (lf 100060658876470) (lf 55530236715075) (lf 55530236715075)) (node (lf 58830516477995) (lf 936823494653018120) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 12147957909) (lf 1026906486276390940) (lf 12147957909) (lf 12147957909)) (node (lf 6936768500368374268044) (lf 8412490002516081475612) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 125351037075514) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 936849886958714892) (lf 8121147447) (lf 8121147447))) (node (node (lf 711654513434574986) (lf 100062001020939) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 169328347856932) (lf 1080949679992864796) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641372183) (lf 1117002666804346952) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 828755799991205910) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13490004101) (lf 3195205) (lf 87967910101024) (lf 13490004101)) (node (lf 864779649745617040) (lf 1080983766665396314) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 11732417495893935505438) (lf 963869282075623476) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15369789635) (lf 1117024657037197408) (lf 15369789635) (lf 15369789635))) (node (node (lf 5436088337) (lf 3416479) (lf 936845486496284720) (lf 5436088337)) (node (lf 12416508041) (lf 7896071238244798824472) (lf 12416508041) (lf 12416508041)) (node (lf 113812943986883) (lf 8633977046484216512566) (lf 113812943986883) (lf 113812943986883)) (node (lf 16175177901) (lf 666609715228344332) (lf 16175177901) (lf 16175177901))) (node (node (lf 100615582834835) (lf 94567060471852) (lf 100615582834835) (lf 100615582834835)) (node (lf 1450159) (lf 8412535038512355262492) (lf 1450159) (lf 1450159)) (node (lf 1712335) (lf 126450683084858) (lf 1712335) (lf 1712335)) (node (lf 206716307161192) (lf 693635711039127572) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 103914654638235) (lf 9060483130) (lf 103914654638235) (lf 103914654638235)) (node (lf 34638307581975) (lf 819749695282135084) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 8855464086054305038408) (lf 135804653068487) (lf 135804653068487)) (node (lf 3408153) (lf 936831191234412566) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 891795196571336726) (lf 155653)) (node (lf 103914654638229) (lf 128649974464523) (lf 103914654638229) (lf 103914654638229)) (node (lf 101717107957927) (lf 8633895976193365557292) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040023) (lf 8855491107652069310536) (lf 2040023) (lf 2040023))) (node (node (lf 1138699) (lf 3211591) (lf 6272640672762163413028) (lf 1138699)) (node (lf 3422855203) (lf 125351037239307) (lf 3422855203) (lf 3422855203)) (node (lf 12953575607) (lf 1080962874132086836) (lf 12953575607) (lf 12953575607)) (node (lf 15772442819) (lf 9150666049822886068324) (lf 15772442819) (lf 15772442819))) (node (node (lf 14026940557) (lf 109960223064075) (lf 111063023042628) (lf 14026940557)) (node (lf 828759099600830600) (lf 8855301930079440338968) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 118211393151171) (lf 100062001201206) (lf 118211393151171) (lf 118211393151171)) (node (lf 16175161551) (lf 666609717644263436) (lf 16175161551) (lf 16175161551))) (node (node (lf 118209782145171) (lf 1080958477897957420) (lf 118209782145171) (lf 118209782145171)) (node (lf 1433767) (lf 981870486714007580) (lf 1433767) (lf 1433767)) (node (lf 1695943) (lf 1053967664244621370) (lf 1695943) (lf 1695943)) (node (lf 2105581) (lf 6272613642368306118676) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1204359) (lf 3260711) (lf 7453232287984164061210) (lf 1204359)) (node (lf 4228112407) (lf 1053947875249963072) (lf 4228112407) (lf 4228112407)) (node (lf 9076653869361651826838) (lf 8043681230626878980140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 126450683084876) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 86321394720901) (lf 3359063) (lf 891802890871013412) (lf 86321394720901)) (node (lf 55528894275619) (lf 1080990363466727526) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691323553) (lf 963869282075770932) (lf 106115691323553) (lf 106115691323553)) (node (lf 129757741858980) (lf 675614717875765256) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 10403094675) (lf 963853892201398296) (lf 936857579513495620) (lf 10403094675)) (node (lf 129204361732267) (lf 963853889584152600) (lf 129204361732267) (lf 129204361732267)) (node (lf 57729259970569) (lf 8855419040162426601526) (lf 57729259970569) (lf 57729259970569)) (node (lf 202317723664432) (lf 693631315408535564) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 101715094462613) (lf 963869282075574283) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953460911) (lf 7896107269240841109532) (lf 12953460911) (lf 12953460911)) (node (lf 131955422773448) (lf 1053947873035124800) (lf 131955422773448) (lf 131955422773448)) (node (lf 17249018049) (lf 7674755343157132083220) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483134469) (lf 3260721) (lf 738678304382681120) (lf 2483134469)) (node (lf 18144022470681) (lf 119856096297036) (lf 18144022470681) (lf 18144022470681)) (node (lf 16711622837) (lf 8634040091381441675308) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001999) (lf 1035945568885276758) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 647199) (lf 3359079) (lf 936849888703545382) (lf 647199)) (node (lf 15369412773) (lf 9150287705672744402968) (lf 15369412773) (lf 15369412773)) (node (lf 4765294659) (lf 8855419039062914973748) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 7305658325498614562824) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10182728842672787832836) (lf 85770967138332) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 97318390292645) (lf 8855464059666025971736) (lf 97318390292645) (lf 97318390292645)) (node (lf 129206509461699) (lf 963880277192015930) (lf 129206509461699) (lf 129206509461699)) (node (lf 1666396739890462770) (lf 828755799320117260) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1269787) (lf 100059450884107) (lf 1269787) (lf 1269787)) (node (lf 3959857203) (lf 8486466129995403804700) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 8486529200181396406336) (lf 14430134467) (lf 14430134467)) (node (lf 3211529) (lf 7674584207470803320854) (lf 3211529) (lf 3211529)))) (node (node (node (lf 581639) (lf 3211583) (lf 7674638256163890004000) (lf 581639)) (node (lf 88521357631641) (lf 117654187327499) (lf 88521357631641) (lf 88521357631641)) (node (lf 12684992669) (lf 7084369478396991160372) (lf 12684992669) (lf 12684992669)) (node (lf 53332689952801) (lf 9150639022727563657306) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1695919) (lf 3539315) (lf 93465468239914) (lf 1695919)) (node (lf 15503515811) (lf 8412526029114077249560) (lf 15503515811) (lf 15503515811)) (node (lf 11953940561512800755716) (lf 7379562420672666271798) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15906726091) (lf 936823496263729160) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 1116978478555529244) (lf 1237015) (lf 1237015)) (node (lf 8707709976289488437388) (lf 7379508363183486566428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5167947789) (lf 981902372551442490) (lf 5167947789) (lf 5167947789)) (node (lf 16712130791) (lf 7674737324360576057356) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 1053942377691824182) (lf 1286173) (lf 1286173)) (node (lf 99517816152213) (lf 8855491083462813499420) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419007622332438) (lf 8412697192288196706376) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3326223) (lf 7674638250666331865110) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 155659) (lf 3178785) (lf 6272613645666841002010) (lf 155659)) (node (lf 846764701413228692) (lf 136348502523962) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 101717107859607) (lf 94564442914860) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040009) (lf 117654187327564) (lf 2040009) (lf 2040009))) (node (node (lf 614411) (lf 3342663) (lf 828755800930730020) (lf 614411)) (node (lf 11208532131) (lf 128651921014880) (lf 11208532131) (lf 11208532131)) (node (lf 12819292319) (lf 8043645206227906461748) (lf 12819292319) (lf 12819292319)) (node (lf 57731139264549) (lf 6272523563778688778248) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 11879587985) (lf 702645114081869848) (lf 999907981276201030) (lf 11879587985)) (node (lf 101166882275464) (lf 900803494800850968) (lf 101166882275464) (lf 101166882275464)) (node (lf 8486466154191170060422) (lf 1080963973643862070) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974479) (lf 828744804203675660) (lf 1974479) (lf 1974479))) (node (node (lf 7896026202252887867526) (lf 819754097556504628) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 62126769446959) (lf 1080949679992553500) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192783) (lf 900825483691229248) (lf 62128917192783) (lf 62128917192783)) (node (lf 2105567) (lf 8191075026037589147668) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335435) (lf 3195179) (lf 765696603612069914) (lf 1335435)) (node (lf 10805829787) (lf 109960223096904) (lf 10805829787) (lf 10805829787)) (node (lf 101717107974297) (lf 9150485875051465343020) (lf 101717107974297) (lf 101717107974297)) (node (lf 120410617757850) (lf 1035953265466703948) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 702640716170477700) (lf 3162463) (lf 891802893152731172) (lf 702640716170477700)) (node (lf 10773132750418740527108) (lf 6346382606463792283672) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115557105825) (lf 1035926877187440692) (lf 106115557105825) (lf 106115557105825)) (node (lf 56631493189671) (lf 6125039683181291503624) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 12013723795) (lf 83569326358539) (lf 999907975907491910) (lf 12013723795)) (node (lf 1053937981860438154) (lf 8855401009271242670104) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 114912455614601) (lf 1053942375477149750) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175177905) (lf 7305631306099873546252) (lf 16175177905) (lf 16175177905))) (node (node (lf 10805780631) (lf 98962489376779) (lf 10805780631) (lf 10805780631)) (node (lf 11879686289) (lf 8486403079600620503068) (lf 11879686289) (lf 11879686289)) (node (lf 1080978823360086160) (lf 963875879816708160) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3195139) (lf 6051252714582900473878) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 828753601639006240) (lf 4630814725)) (node (lf 18143888220177) (lf 125351037075467) (lf 18143888220177) (lf 18143888220177)) (node (lf 9150449853405433594008) (lf 8634058105779951190060) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12913153249393756454942) (lf 8486529212276024311894) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1187975) (lf 3391851) (lf 936839987327434790) (lf 1187975)) (node (lf 125905692565637) (lf 774702703892070424) (lf 125905692565637) (lf 125905692565637)) (node (lf 6644359235) (lf 1080962874132398132) (lf 6644359235) (lf 6644359235)) (node (lf 62129454243913) (lf 101164197117960) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 99516339626131) (lf 85771235721244) (lf 99516339626131) (lf 99516339626131)) (node (lf 130303739125925) (lf 6641602571436743295004) (lf 130303739125925) (lf 130303739125925)) (node (lf 1053962173398212746) (lf 1035937872303685690) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1859795) (lf 8191120057635816423436) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 900819990092513334) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12148170915) (lf 8486484144393913319452) (lf 12148170915) (lf 12148170915)) (node (lf 1728661) (lf 963880277192048712) (lf 1728661) (lf 1728661)) (node (lf 3326217) (lf 828753600967917590) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1630343) (lf 3350935) (lf 909828290536620064) (lf 1630343)) (node (lf 106113677893785) (lf 1117010364392734806) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738356244527) (lf 8043600170231632674868) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913040483) (lf 1080989262411497568) (lf 6913040483) (lf 6913040483))) (node (node (lf 2214731789) (lf 3424633) (lf 936849889374634032) (lf 2214731789)) (node (lf 127005875364007) (lf 819738701508034584) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687883331) (lf 8633941017687197483062) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772246187) (lf 5903624713299868942348) (lf 15772246187) (lf 15772246187))) (node (node (lf 47832447000599) (lf 94567328596012) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228259887) (lf 8412526031313100505116) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 119853210615866) (lf 6376005711) (lf 6376005711)) (node (lf 2023639) (lf 5903633724897170210836) (lf 2023639) (lf 2023639))) (node (node (lf 15944730714125) (lf 105562176487482) (lf 15944730714125) (lf 15944730714125)) (node (lf 846777897163571348) (lf 7896017206044386557996) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14967038151) (lf 1026930672914923592) (lf 14967038151) (lf 14967038151)) (node (lf 3277077) (lf 891813891356016662) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548883) (lf 3326241) (lf 7453205266386399789082) (lf 548883)) (node (lf 1302559) (lf 963875882433953856) (lf 1302559) (lf 1302559)) (node (lf 105015642742935) (lf 7379562415175108132908) (lf 105015642742935) (lf 105015642742935)) (node (lf 136353804779672) (lf 1117010363385823308) (lf 136353804779672) (lf 136353804779672))) (node (node (lf 1663115) (lf 3244363) (lf 7674611236765148987428) (lf 1663115)) (node (lf 11476983971) (lf 131948912312331) (lf 11476983971) (lf 11476983971)) (node (lf 175926223028272) (lf 900818886621462580) (lf 175926223028272) (lf 175926223028272)) (node (lf 1603338648727339044) (lf 8191020976244990836744) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1204243) (lf 810731505138958360) (lf 114361558171728) (lf 1204243)) (node (lf 58826892337187) (lf 963853888912982040) (lf 58826892337187) (lf 58826892337187)) (node (lf 44535120453701) (lf 8412679167994082541622) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925327) (lf 5903651734897633214476) (lf 1925327) (lf 1925327))) (node (node (lf 18143619768341) (lf 864790093561856052) (lf 18143619768341) (lf 18143619768341)) (node (lf 11215908654132681342992) (lf 8043645193033766928412) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62128917192777) (lf 8412616123096857378880) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023615) (lf 828755799856988180) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597603) (lf 3375405) (lf 7453277323980437848090) (lf 1597603)) (node (lf 10671579287) (lf 109960223260744) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184567) (lf 1026915279751970860) (lf 136902151184567) (lf 136902151184567)) (node (lf 745501) (lf 1080990361923141708) (lf 745501) (lf 745501))) (node (node (lf 139275) (lf 3490145) (lf 7453250308979743342630) (lf 139275)) (node (lf 15369281699) (lf 7379400274593406222360) (lf 15369281699) (lf 15369281699)) (node (lf 141300197630113) (lf 8043744285419708792884) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007367) (lf 7305631303900850290696) (lf 15504007367) (lf 15504007367))) (node (node (lf 7748434236364146507923) (lf 1035911486239457304) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941055131685) (lf 9150566928849641881624) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 8855464076158700388406) (lf 1663051) (lf 1663051)) (node (lf 132507057660081) (lf 7010501415318493364236) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88520954912905) (lf 1026919680415924276) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030833297) (lf 981870486714155036) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839151171) (lf 981890278326222912) (lf 5839151171) (lf 5839151171)) (node (lf 3326211) (lf 828750302432985110) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 8191102054232423186464) (lf 10000375941)) (node (lf 35736342700049) (lf 128649974611979) (lf 35736342700049) (lf 35736342700049)) (node (lf 1414164371814629402) (lf 1035922479141093420) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245099679) (lf 1053962166686449754) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1302667) (lf 3408241) (lf 7010555475006696325162) (lf 1302667)) (node (lf 56628540137507) (lf 8486276976612030644248) (lf 56628540137507) (lf 56628540137507)) (node (lf 14161633475) (lf 8855473082258443518004) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738633) (lf 999900281473581064) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10537345173) (lf 85770967449628) (lf 10537345173) (lf 10537345173)) (node (lf 130304007577741) (lf 7895981168451274506268) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436448843) (lf 117653516156986) (lf 5436448843) (lf 5436448843)) (node (lf 2023543) (lf 792710507210866700) (lf 2023543) (lf 2023543))) (node (node (lf 87421711769747) (lf 981884783385329718) (lf 87421711769747) (lf 87421711769747)) (node (lf 819754100241744018) (lf 1026906483659112476) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232641470487) (lf 1035937872303718472) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260685) (lf 8191102048734865047574) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9740205138888510980100) (lf 3522881) (lf 891800691847757856) (lf 9740205138888510980100)) (node (lf 725166411895472272) (lf 1026940571136852058) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 34638576148527) (lf 864790088797077556) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181459523) (lf 1117019159478976608) (lf 7181459523) (lf 7181459523))) (node (node (lf 3288473609) (lf 3539321) (lf 96764003123248) (lf 3288473609)) (node (lf 11208532105) (lf 83569326637080) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821732469624815622) (lf 900819987475267638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726117) (lf 6493920523659648335884) (lf 15906726117) (lf 15906726117))) (node (node (lf 84023517438318590189256710) (lf 94563100622855) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702699) (lf 819740899189112860) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 1080983764853276730) (lf 14027448523) (lf 14027448523)) (node (lf 16577650871) (lf 6051225691885624573972) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946329101) (lf 5100748811) (lf 1946329101) (lf 1946329101)) (node (lf 1499191) (lf 8855247897879028072492) (lf 1499191) (lf 1499191)) (node (lf 16577650839) (lf 1117002666804510792) (lf 16577650839) (lf 16577650839)) (node (lf 3277079) (lf 101165136936982) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 738675005847797786) (lf 1138821)) (node (lf 6375612447) (lf 1026926277217255488) (lf 6375612447) (lf 6375612447)) (node (lf 7010591510958326464662) (lf 8486367059599694495788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107521051) (lf 1053962166686400588) (lf 6107521051) (lf 6107521051))) (node (node (lf 81000833945388945089052676) (lf 3244369) (lf 7674638258362913259556) (lf 81000833945388945089052676)) (node (lf 15235113123) (lf 136347495694347) (lf 15235113123) (lf 15235113123)) (node (lf 106115691421881) (lf 8412616116499787612212) (lf 106115691421881) (lf 106115691421881)) (node (lf 130307497681061) (lf 828744803935240200) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1812127763) (lf 864774700399067160) (lf 104460584517694) (lf 1812127763)) (node (lf 58827831861283) (lf 1035911484024651800) (lf 58827831861283) (lf 58827831861283)) (node (lf 44535120453641) (lf 981884780768084022) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080992568866095278) (lf 828747003226963980) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 1261025489527685140) (lf 98965106819124) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11216124835161333661712) (lf 8633941003393546321948) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553901283135817486237712) (lf 981890277923455040) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2105593) (lf 936849887495585812) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1409359877) (lf 3522861) (lf 7453340374375221149722) (lf 1409359877)) (node (lf 14966579351) (lf 1035937874518523976) (lf 14966579351) (lf 14966579351)) (node (lf 12953526453) (lf 1116987273641558060) (lf 12953526453) (lf 12953526453)) (node (lf 1567305452923486236) (lf 1117024657037197388) (lf 1567305452923486236) (lf 1567305452923486236))) (node (node (lf 253963) (lf 3424613) (lf 855785095410728998) (lf 253963)) (node (lf 12148121765) (lf 8412417942723020161048) (lf 12148121765) (lf 12148121765)) (node (lf 9445602264933595480224) (lf 8855401024664405458996) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16577781927) (lf 720650714149552136) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004465171) (lf 1116976279532273688) (lf 29139004465171) (lf 29139004465171)) (node (lf 1351106279510458404) (lf 1080947480969609240) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99739700883462732043010058) (lf 981890277923356730) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974899) (lf 6272640659568023879692) (lf 974899) (lf 974899))) (node (node (lf 10805780617) (lf 1080962875676033076) (lf 10805780617) (lf 10805780617)) (node (lf 132504104607889) (lf 1053928081825824796) (lf 132504104607889) (lf 132504104607889)) (node (lf 1794259) (lf 1035933474257371200) (lf 1794259) (lf 1794259)) (node (lf 3514795) (lf 8191075027137100775446) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 3359035) (lf 7453250305681208459296) (lf 1105927)) (node (lf 87045020344130017658339344) (lf 136348502523980) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12953559213) (lf 8855464070661142249516) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 8634103167064992415834) (lf 14967038111) (lf 14967038111))) (node (node (lf 1433735) (lf 3539313) (lf 936849888971980842) (lf 1433735)) (node (lf 10847144912192639614982) (lf 7084360455804573614104) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 55530505183301) (lf 981884780365168694) (lf 55530505183301) (lf 55530505183301)) (node (lf 199018786078794) (lf 74773770567688) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 10537312389) (lf 1035913685531148316) (lf 10537312389) (lf 10537312389)) (node (lf 8707709976289488486564) (lf 8855211860285916020764) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167996941) (lf 126450682921018) (lf 5167996941) (lf 5167996941)) (node (lf 7986798679) (lf 101164465848332) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043492070650799079562) (lf 100064887046198) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 169328347856916) (lf 1116978477548699676) (lf 169328347856916) (lf 169328347856916)) (node (lf 65427317907479) (lf 8043744296414825070664) (lf 65427317907479) (lf 65427317907479)) (node (lf 3211535) (lf 7453250300183650320406) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10268844169) (lf 3227973) (lf 7674737335355692335136) (lf 10268844169)) (node (lf 864779649611399312) (lf 1117012563415990362) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 11732417495893667069982) (lf 981883680853540916) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789603) (lf 8855473108646722584676) (lf 15369789603) (lf 15369789603))) (node (node (lf 5436219409) (lf 3383707) (lf 891817192172601406) (lf 5436219409)) (node (lf 12416589989) (lf 864774697781821464) (lf 12416589989) (lf 12416589989)) (node (lf 118210990497987) (lf 8855337975369133785142) (lf 118210990497987) (lf 118210990497987)) (node (lf 15906676909) (lf 7305577262904345001996) (lf 15906676909) (lf 15906676909))) (node (node (lf 100615985504407) (lf 94564442800139) (lf 100615985504407) (lf 100615985504407)) (node (lf 11745452199) (lf 8633895967397272535068) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 128649974775866) (lf 13893198023) (lf 13893198023)) (node (lf 25233924214) (lf 7305604288900155785236) (lf 25233924214) (lf 25233924214))) (node (node (lf 86322065875085) (lf 9328918586) (lf 86322065875085) (lf 86322065875085)) (node (lf 11437512784544503578662) (lf 7896026213243641315372) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976533143) (lf 9150611991234194735176) (lf 122609976533143) (lf 122609976533143)) (node (lf 3424537) (lf 82470351962134) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 936831192845123606) (lf 286725)) (node (lf 103914654638221) (lf 131950455947322) (lf 103914654638221) (lf 103914654638221)) (node (lf 101717107957911) (lf 900814488306401324) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761433) (lf 9150639012831959007304) (lf 1761433) (lf 1761433))) (node (node (lf 106507) (lf 3227975) (lf 828753601907441700) (lf 106507)) (node (lf 2886000675) (lf 125353654517856) (lf 2886000675) (lf 2886000675)) (node (lf 12953575599) (lf 7379562419573154644020) (lf 12953575599) (lf 12953575599)) (node (lf 15772442787) (lf 9150666050922397696102) (lf 15772442787) (lf 15772442787))) (node (node (lf 10805715081) (lf 9060483083) (lf 114361557975108) (lf 10805715081)) (node (lf 101166882275492) (lf 9150449835259330035736) (lf 101166882275492) (lf 101166882275492)) (node (lf 127008023044291) (lf 1026920777310109750) (lf 127008023044291) (lf 127008023044291)) (node (lf 16175161519) (lf 5682272791614206427148) (lf 16175161519) (lf 16175161519))) (node (node (lf 118209782210711) (lf 1116987274648551468) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564847) (lf 85768349892636) (lf 1564847) (lf 1564847)) (node (lf 1827023) (lf 1080989262411497530) (lf 1827023) (lf 1827023)) (node (lf 2105533) (lf 828750302298767380) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1335431) (lf 3309863) (lf 6494019610548032061466) (lf 1335431)) (node (lf 6375596055) (lf 1080969472745799744) (lf 6375596055) (lf 6375596055)) (node (lf 9076653868811560468630) (lf 900814489917128748) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244874) (lf 128649974775884) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 95118293082253) (lf 3408215) (lf 936838887815807012) (lf 95118293082253)) (node (lf 29140078338053) (lf 1117019160485757030) (lf 29140078338053) (lf 29140078338053)) (node (lf 141300197744801) (lf 981883680853688372) (lf 141300197744801) (lf 141300197744801)) (node (lf 15839568036) (lf 6272586614173472079880) (lf 15839568036) (lf 15839568036))) (node (node (lf 12013707411) (lf 981868290710913048) (lf 108858631045188) (lf 12013707411)) (node (lf 129204227498147) (lf 8412679151501408124952) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729796874249) (lf 9150566945342316298294) (lf 57729796874249) (lf 57729796874249)) (node (lf 202317723467824) (lf 6125039685380314759180) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10268893333) (lf 981883683873701940) (lf 10268893333) (lf 10268893333)) (node (lf 16174686383) (lf 8043681221830785957916) (lf 16174686383) (lf 16174686383)) (node (lf 114912791167120) (lf 1080969471202000960) (lf 114912791167120) (lf 114912791167120)) (node (lf 17248952513) (lf 6051225692985136201750) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630618117) (lf 3309873) (lf 7674584212968361459744) (lf 4630618117)) (node (lf 35736342749209) (lf 6443073547) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953526425) (lf 981879283209945132) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 1053959967663194198) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 647215) (lf 3408231) (lf 999900283486847014) (lf 647215)) (node (lf 15369281669) (lf 6641602569237720039448) (lf 15369281669) (lf 15369281669)) (node (lf 5033730115) (lf 1026919677798645812) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755045) (lf 6494019600652427411464) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10182836931262867980292) (lf 85771235573788) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 97318390292621) (lf 8634112137980363456536) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314768067) (lf 981894675969933370) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023651) (lf 7010528436916257636364) (lf 2023651) (lf 2023651))) (node (node (lf 32437673631771) (lf 100064886734902) (lf 32437673631771) (lf 32437673631771)) (node (lf 3557187603) (lf 8634040082585348653084) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 8634103152771341254720) (lf 14430134419) (lf 14430134419)) (node (lf 3227913) (lf 738672809240461334) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122439) (lf 3244351) (lf 792721502327144480) (lf 1122439)) (node (lf 106113677910173) (lf 1026938371845161046) (lf 106113677910173) (lf 106113677910173)) (node (lf 864795044384964764) (lf 7379517383576880857140) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510223393) (lf 9150666044325327929434) (lf 6510223393) (lf 6510223393))) (node (node (lf 7600842271574581133446) (lf 3252619) (lf 7674755355251759988778) (lf 7600842271574581133446)) (node (lf 12282355879) (lf 7084369463003828371480) (lf 12282355879) (lf 12282355879)) (node (lf 1630279) (lf 8043645207327418089526) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 999873891047030792) (lf 15906726059) (lf 15906726059))) (node (node (lf 47830433718291) (lf 810742499986800684) (lf 47830433718291) (lf 47830433718291)) (node (lf 1433647) (lf 810733699934355484) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 117654187327546) (lf 1695823) (lf 1695823)) (node (lf 16712130775) (lf 891789699013197836) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888236565) (lf 1080963975187660854) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916265447589) (lf 7084360466799689891884) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248573974) (lf 8486484168583169130568) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3178773) (lf 792716004769005590) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286731) (lf 3211553) (lf 6493974574551758274586) (lf 286731)) (node (lf 846764701413228684) (lf 900825487650652224) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 105015642841255) (lf 1026915279751823404) (lf 105015642841255) (lf 105015642841255)) (node (lf 1646745) (lf 1026938369496236108) (lf 1646745) (lf 1646745))) (node (node (lf 1155211) (lf 3490121) (lf 7010528450110397169700) (lf 1155211)) (node (lf 11476967587) (lf 128649974775819) (lf 11476967587) (lf 11476967587)) (node (lf 864796144030826654) (lf 864790090944610356) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 55531981545509) (lf 828739306377019400) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 14027071633) (lf 774702707851493400) (lf 108864000032838) (lf 14027071633)) (node (lf 101166882259080) (lf 8412616101106624823320) (lf 101166882259080) (lf 101166882259080)) (node (lf 8486466157489772093574) (lf 1116992771199696950) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1974447) (lf 675616914483101708) (lf 1974447) (lf 1974447))) (node (node (lf 7896026205551489900678) (lf 98965106671668) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62126769446957) (lf 7379562406379015110684) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 7896107289032050409536) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105535) (lf 720657311219318804) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597579) (lf 3244331) (lf 7453250302382673575962) (lf 1597579)) (node (lf 10805829783) (lf 963880277192015879) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297269) (lf 963864884029259820) (lf 136901614297269) (lf 136901614297269)) (node (lf 999919527894007962) (lf 1053967664244621388) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 774698310208405636) (lf 3277151) (lf 936838889426518052) (lf 774698310208405636)) (node (lf 10773348923200854310916) (lf 6641530511643681980440) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115288670369) (lf 1053941275965358132) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400238713586335814) (lf 6272613635771236352008) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 14161207443) (lf 83572212629528) (lf 999913473465630800) (lf 14161207443)) (node (lf 1053936882281627786) (lf 9150548914451132366872) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13490512009) (lf 1080963973644025910) (lf 13490512009) (lf 13490512009)) (node (lf 17248952529) (lf 7453205258689818394636) (lf 17248952529) (lf 17248952529))) (node (node (lf 101715094462601) (lf 98965375418420) (lf 101715094462601) (lf 101715094462601)) (node (lf 16174686381) (lf 8633977032190565351452) (lf 16174686381) (lf 16174686381)) (node (lf 131955422724240) (lf 8412679173491640680512) (lf 131955422724240) (lf 131955422724240)) (node (lf 3252619) (lf 6125039690877872898070) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 3473717) (lf 747685503637438496) (lf 9463472261)) (node (lf 35736342732825) (lf 125353654517836) (lf 35736342732825) (lf 35736342732825)) (node (lf 34638576115755) (lf 8855419034664868462636) (lf 34638576115755) (lf 34638576115755)) (node (lf 12913148743045081579550) (lf 8634112172065223917654) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1302673) (lf 3441003) (lf 91266444984358) (lf 1302673)) (node (lf 125906229436549) (lf 8043555118842196099096) (lf 125906229436549) (lf 125906229436549)) (node (lf 13624729795) (lf 1116991671688233012) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755017) (lf 891813890416492552) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10537312403) (lf 963856091224653852) (lf 10537312403) (lf 10537312403)) (node (lf 130303739125901) (lf 7084324429206577840156) (lf 130303739125901) (lf 130303739125901)) (node (lf 1053962173196812426) (lf 1053952271081603130) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1859763) (lf 765688909446594572) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 900819990360948790) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12148170899) (lf 8634058096983858167836) (lf 12148170899) (lf 12148170899)) (node (lf 1720468) (lf 981894675969966152) (lf 1720468) (lf 1720468)) (node (lf 3178765) (lf 7010510428015306260502) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3375425) (lf 936849888300892192) (lf 1122313)) (node (lf 106113677893777) (lf 119855827910746) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356244511) (lf 819754094670823476) (lf 35738356244511) (lf 35738356244511)) (node (lf 7181475939) (lf 1117018059967332448) (lf 7181475939) (lf 7181475939))) (node (node (lf 3288473613) (lf 3449251) (lf 101166881767472) (lf 3288473613)) (node (lf 8486322024707295297670) (lf 8633895965198249279512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687948871) (lf 900819986133090358) (lf 56630687948871) (lf 56630687948871)) (node (lf 129207851638955) (lf 6051198665889813790732) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 47832446984211) (lf 864785690750451723) (lf 47832446984211) (lf 47832446984211)) (node (lf 3154468903) (lf 8486313007608072929308) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 1026940568519524410) (lf 5302214727) (lf 5302214727)) (node (lf 2023607) (lf 6124994653782087483412) (lf 2023607) (lf 2023607))) (node (node (lf 18143888187405) (lf 105557411708939) (lf 18143888187405) (lf 18143888187405)) (node (lf 828761849185206420) (lf 8043591158634331406380) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14967038103) (lf 1035937872303882312) (lf 14967038103) (lf 14967038103)) (node (lf 3162391) (lf 909828289865531414) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548899) (lf 3178789) (lf 720660609754202138) (lf 548899)) (node (lf 2214846491) (lf 981890280943468608) (lf 2214846491) (lf 2214846491)) (node (lf 135802505322663) (lf 864785691555921964) (lf 135802505322663) (lf 135802505322663)) (node (lf 1794139) (lf 119853210615884) (lf 1794139) (lf 1794139))) (node (node (lf 1155085) (lf 3342667) (lf 765702103586127908) (lf 1155085)) (node (lf 12013854883) (lf 131950724382816) (lf 12013854883) (lf 12013854883)) (node (lf 175926223028256) (lf 7896107282434980642868) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134550210374361710628) (lf 5903633718300100444168) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1543675923) (lf 819738704125280280) (lf 122058139566174) (lf 1543675923)) (node (lf 58827831877675) (lf 981868287690899480) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259987013) (lf 8486466144289054965814) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925295) (lf 6051225687487578062860) (lf 1925295) (lf 1925295))) (node (node (lf 13745439023113) (lf 864790088797028363) (lf 13745439023113) (lf 13745439023113)) (node (lf 11216124826914795126800) (lf 864776896805077020) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843385361) (lf 8486403099391829803072) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577716415) (lf 828759098391920660) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 909828290133966874) (lf 7158066364012550996100)) (node (lf 12819095707) (lf 109957605818379) (lf 12819095707) (lf 12819095707)) (node (lf 12416639129) (lf 1035922479140929580) (lf 12416639129) (lf 12416639129)) (node (lf 794701) (lf 1117019159478976588) (lf 794701) (lf 794701))) (node (node (lf 253969) (lf 3514795) (lf 828759099599880230) (lf 253969)) (node (lf 99517413499043) (lf 702645109854011416) (lf 99517413499043) (lf 99517413499043)) (node (lf 7121298999747529801888) (lf 963869282746941492) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504007335) (lf 7453205256490795139080) (lf 15504007335) (lf 15504007335))) (node (node (lf 1220629) (lf 1053925885017407512) (lf 1220629) (lf 1220629)) (node (lf 26941055131661) (lf 1026904284635856920) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829174317131) (lf 8855491097756464660534) (lf 58829174317131) (lf 58829174317131)) (node (lf 141303419117745) (lf 7305649320498383061004) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805780629) (lf 1035926879402246196) (lf 10805780629) (lf 10805780629)) (node (lf 12953460881) (lf 85768350040092) (lf 12953460881) (lf 12953460881)) (node (lf 5839151123) (lf 8412697187890150195264) (lf 5839151123) (lf 5839151123)) (node (lf 3350935) (lf 7010483406417541988374) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 747685506053357600) (lf 11074117765)) (node (lf 53328528744465) (lf 131948912148487) (lf 53328528744465) (lf 53328528744465)) (node (lf 1414164371814563866) (lf 1080958476085887020) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14967070927) (lf 1080983764853325914) (lf 14967070927) (lf 14967070927))) (node (node (lf 1433739) (lf 3441009) (lf 7305703380186586021930) (lf 1433739)) (node (lf 56628540203047) (lf 8633850929201975492632) (lf 56628540203047) (lf 56628540203047)) (node (lf 15235375299) (lf 9150666023434607001652) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642313) (lf 101164197412872) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 99516071190661) (lf 85768349646859) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915460010125) (lf 8043555121041219354652) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921869) (lf 119852807847994) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147495) (lf 101164465553420) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407194837147) (lf 981884783653765174) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 1035913683048071196) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 1053952271081635912) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293453) (lf 747680008495218710) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205143286557491204) (lf 3547567) (lf 936836688792551456) (lf 9740205143286557491204)) (node (lf 864779649745649816) (lf 1035947770391609434) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 34638576148511) (lf 900818886352912436) (lf 34638576148511) (lf 34638576148511)) (node (lf 15504023779) (lf 1080992560946430048) (lf 15504023779) (lf 15504023779))) (node (node (lf 5435957257) (lf 3187075) (lf 7674737344151785357360) (lf 5435957257)) (node (lf 12416589991) (lf 1026904284635545624) (lf 12416589991) (lf 12416589991)) (node (lf 98531217821735768226848774) (lf 8412616117599299239990) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906726061) (lf 828743704692031500) (lf 15906726061) (lf 15906726061))) (node (node (lf 84023517546408279848181766) (lf 94563100622859) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879702695) (lf 8043600157037493141532) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 1117012562409111610) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 6272586620770541846548) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397525) (lf 117653516009483) (lf 88521223397525) (lf 88521223397525)) (node (lf 34638307680295) (lf 819749694074175532) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976631495) (lf 8486529204579442917448) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293463) (lf 855766399552307222) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 7453223280784909303834) (lf 1204357)) (node (lf 2080595991) (lf 1026926274868150283) (lf 2080595991) (lf 2080595991)) (node (lf 9076653869361651925158) (lf 8633941012189639344172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 1080983764853276748) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 81000834017446539126980612) (lf 3260753) (lf 792723701350400036) (lf 81000834017446539126980612)) (node (lf 8338730055520019054755) (lf 136348770959456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691421857) (lf 8486403092794760036404) (lf 106115691421857) (lf 106115691421857)) (node (lf 15839568098) (lf 7305586267904576503816) (lf 15839568098) (lf 15839568098))) (node (node (lf 5570224147) (lf 900803497418096664) (lf 7674737351848366751806) (lf 5570224147)) (node (lf 90067113590792198824411146) (lf 1053925882802569240) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259986953) (lf 8412697182392592056374) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974385) (lf 693631312992616460) (lf 1974385) (lf 1974385))) (node (node (lf 1261021641035644936) (lf 98961147199499) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11879702701) (lf 8855301932278463594524) (lf 11879702701) (lf 11879702701)) (node (lf 101553901350691461298454544) (lf 105559559340096) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2105585) (lf 999900282278887444) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 936833390257668122) (lf 2483101701)) (node (lf 14966841503) (lf 1080973870792310856) (lf 14966841503) (lf 14966841503)) (node (lf 106115288703129) (lf 8043744281021662281772) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826911) (lf 981902372954128470) (lf 1826911) (lf 1826911))) (node (node (lf 385035) (lf 3457381) (lf 101166210383910) (lf 385035)) (node (lf 11611185285) (lf 8486204919017992585240) (lf 11611185285) (lf 11611185285)) (node (lf 9445602264933327044768) (lf 981883681256456244) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15503777959) (lf 6272631650169745866760) (lf 15503777959) (lf 15503777959))) (node (node (lf 29139004497941) (lf 810733704162213916) (lf 29139004497941) (lf 29139004497941)) (node (lf 1351106279510458380) (lf 1116976278525444120) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 99740291179273090748661770) (lf 105559559241786) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 828753600296828940) (lf 811091) (lf 811091))) (node (node (lf 12416458905) (lf 1080962874132037643) (lf 12416458905) (lf 12416458905)) (node (lf 8855301943827497320592) (lf 1080949679992700956) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728707) (lf 1053947873035288640) (lf 1728707) (lf 1728707)) (node (lf 3547567) (lf 720658410730946582) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3391803) (lf 7674611234566125731872) (lf 73735)) (node (lf 87046200935750735069642768) (lf 136347495530507) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12953559197) (lf 9150611975841031946284) (lf 12953559197) (lf 12953559197)) (node (lf 1004422578034032798) (lf 8855464095949909688410) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1695879) (lf 3359091) (lf 101166479114282) (lf 1695879)) (node (lf 10847144912193109417990) (lf 7379508360984463310872) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11953832472922519257092) (lf 100062001053750) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 199018786078762) (lf 7674737322161552801800) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 12147990677) (lf 1053928084040663068) (lf 12147990677) (lf 12147990677)) (node (lf 8707655931444491223180) (lf 6715425576528734748700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436448837) (lf 128649974612026) (lf 5436448837) (lf 5436448837)) (node (lf 7986798647) (lf 891789696731480076) (lf 7986798647) (lf 7986798647))) (node (node (lf 981871590655615114) (lf 1026920777309929483) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1387137825643986964) (lf 8486529180390187106332) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 65426780905495) (lf 963880277863219272) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244303) (lf 8191120063133374562326) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13490069641) (lf 3293509) (lf 8191246169420499304480) (lf 13490069641)) (node (lf 1335331) (lf 1117012563684425818) (lf 1335331) (lf 1335331)) (node (lf 11732412989545260630046) (lf 98962489425972) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772475619) (lf 9150621013826612281444) (lf 15772475619) (lf 15772475619))) (node (node (lf 9731940489) (lf 98965106622475) (lf 936853188446388286) (lf 9731940489)) (node (lf 11879620745) (lf 8412580072309605793816) (lf 11879620745) (lf 11879620745)) (node (lf 127007083520195) (lf 9150485880549023481910) (lf 127007083520195) (lf 127007083520195)) (node (lf 1080994218402152620) (lf 7453151215494289850380) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 118208171548823) (lf 94567328907308) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226795) (lf 8855256896282189807644) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 131948912312378) (lf 14966972619) (lf 14966972619)) (node (lf 25233924200) (lf 693635713455046676) (lf 25233924200) (lf 25233924200))) (node (node (lf 103914386186389) (lf 125353386082362) (lf 103914386186389) (lf 103914386186389)) (node (lf 11437512784544503578646) (lf 8043600165833586163756) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116066455) (lf 8634112164368642523208) (lf 135804116066455) (lf 135804116066455)) (node (lf 3490073) (lf 7453376400973216923670) (lf 3490073) (lf 3490073)))))))
set_option maxRecDepth 524288 in
private def p37915 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x322953c36f23994a9608891fe912723e444951ff81260dd407347db80be03243ed88f70f8601d400391d0876b0ed40734887819247fc0ba47df81921f6c3ef88f711ce1f0c4438073001213c22a8c0950aa14a8e035837701cd4a86291859aa53b0884044929c8a9b02542bf854ca53f0fec8ef529d823a0fec917529b8076027a94cc0f50ade4a1a94ac56900be132c94a529780be4a5628e84f2a52703d42b986ab250d4a4644c859c8fcb1f94064528f81921f6c47b87c300e94a3602f819902e94a2e3329158a5131f1c44e52878a3e1ebe02f87aea4b3066492c52858fb603228e8d1d105b521a643480c8a507057c2e748e191f623843a2527b80be49ea940c7c7108549fe079807980be01e293ec1bb041949ee01f8070a4f30664079836b23bd49de02f91f0a4eb017c020852500e549ce249839aa4e319942cf51df80be4834458882705b2004c00391dea41b017c3e587f7241947f68fe82de90d31f844698868a4df480440251e3803203248f187ac906722c4419526d80d208f42f7818a90fb239c43e526b851e0d82934c12324792236436888ca4cf22c44045219a4320322932c7dd0191479622880c923ca07328acc0c90b3e45643ed5263a352126a930d23304b9497e02f80eb013601cc92ec7c70fa50c7e228831ea4b7022c18f485f91f6217a92cc05f01e6086412e81732402204292bc8d310614956450886d0fb1494e41988b10fad46a6476887290bb46a442e48ed91de23b23f1c7e3019145c61e283dc905720ac8b88394a4a310c425c51ad892a46b442e524f85e2107a926c8a507b5492e1e283daa493214c43b924791ea44fa922c3db10a621dc47a877ca4871b1c8a451f5820247d2920c3c508aa217447e88e90ef548fe2bd80e6903f03fc40f51c5819e03548e2523d80d208ec2058188a45b0f14916523b864248e606491e3105948de04580c923fa473291ac8e7104548ce40887c791ce1f1a918c19904b948be03080c923fe05e2916c3db23421152915c8fd10b948a61ed9227914a1dea0dac051036946e68dc877a8fa323e43e851c9a3920e5a057c08f015d47563a291d5117148460458063050e484419092259042488e47c882ca3fb47f44115221811e015c057c105015d487e0319210a43b02542a6521b842e07a4064809d24331f6c47b87cea3f303bc19d8396903f023c02780aa8f6f02542ba854c8f67223406487b70fc91eae40f88270f561ecc3e1888b23f1485e3ef80c88f5f03243ed87df0f561ebc3e1888723f347e403a521591ce221a909c8271162222a908c28705b5483e087827aa41b01c40028172a417026c1ca87d1241323e44205207812a48162ba80e6a40747fc06451fba3f60322900c8e70fe547fe3f991fd91ce1f7a8fdc7e122d205ca423c7b3108d47e600484f2a3ef023c05751f5811e080c8e247ef91ee1fba8f9c061007e03cc0cc91f180e2471e06491c70f8547be4698806a2e745cc1ca51ed811e02b28edd1db103d47ae10f8172a3d323dc40f480391f2200a441c8f71105479e06491e59006478e47c87dca3c3203412f41df8122077a3fac7f511a620928efc17300e247763f791db91ee1f0a407c80f23b323e43f451d7809e457a8eac8fd11bd473e04991cea2c302548b051d38f66209a466c8fb1199474641380c90f661f8a8e7c37f0659078e04881e2a39b0a1c16c41e38256078a8e5c3952393032441f91c791ee1f6a8e2c0550155236621c87828f771eec46c51c3858a45e242dc09103c51efe3df885aa343468442e51c1852e0a643a951bf8eae1b3c3bc5193a32621728dec3c523771df48dcc3dd114b23ac425c8fb10951ee647687b910e612523e0c8a50f8223a43be51b7871212528dac3cb07d946ce09b83dca3631e8c3c151afa2ca00da8d6c7c110dd46ae12c8496a3531f044378496a34f125c8d2c3ff234721bc42ac8fd10a909ae13581550419213642684970f7221ca8d0c8fd1091467e1e183dca33b05b41ff519b98a618dc61a51998c722d6a471c8e30e89465e099919582621d4a3ffc10f09811ef63de87fea32723f4474519191fa22928c7d18b0ea54636477884c87530ef41d480e6a31700c40198688a3130a741c0832aa30f1d840b685e2a30b0dfc19451838726095424d518186fa0caa2d7c4df003221e447b87a88b4b169406985aea2ff1e743c14349851e0d24194517d8b0645f28abc4cf22ad45f62f688aca2f702542be84cf0aa145e621e917788b60faa8bad17522ee1b143688e36a2ef38f43638e34a2eb38cc71886cb1c5945ce40f917191ee20fa8b7c7a108ba1e2a8b6c0d301c609d20dac067020e06d4041516b911245a646987f4a2cf036406f8036a2cb0a441498752a2c701b42be8508a2c315fc2a8515f80ce043c0de8531010545762c380e6915b08cc32f427d91ee22b213bc27d019e09da8adc5790b59456647b8898a2af02542be8548a2ab0b14353452d80ce15dc296850aa2a70b3c15d8036a2a311943c5514f88be1e2a373c6e7229b0e04196514b852a0ca28a4c77b0d2a451e47588bb91f622ea8a2c7510e9208d411b8420a2871afc89a51418eb21df289fc75b0ef944f62df85c1006d44ee3be873d07b544e61c78728a26f0f242358452a26b0a541be82ee8a53163c2945133871e0cf2898c5910b2a38aa294c4eb0a51) (ReplayFast.packedGroup 6 0x4aac03a53538466043c95a5351808203d4292807488f30db424987e310d611e2797c0410a3213cc75bd2ab00e53a467488eb701d63cba748c0f301da3a42904c12b24111946328934f8b86189a9a6c2350256076a9a5c13103b54d262f58626a68f124c10d9260a68b08941fd8172a687049411681f703b54d0607880470ac2027a97cc6f525f14cfe3e18074a67b08c413d52c98d0e4b2299dc6b50d761d4a99cc5bd0c594cde3448752a66b1444299533389a613443a95331911a13c28f2c08b06e24792997c46307d548e6045837108a248e2996d1db05b54cae0df827aa65304640a244ad896a12b43c553278a6216b2992c79f0f154c8e2958508a643190412f531f8be6063298ec7470f05484e90982dca6370f2c1f553198a5e020a98bc56d11214c56034823b01cd4c4e02a91f6895312a43c553118076148c2b0807324ba0272987c4a1091d4c3640b82aca61719e434f52c38756207a39bc06925851cd639b87350f154c26081805706a247da983c45104420732982c4650df60d8a8aec23f22b94c0e33f86f0a603131427847058e0a039a967c23b00d24b3a97fc4c50f594bf616d801709e5106620c84110ea545761c3915ca5f7160c2fe850ea5f319e43785213a42613da97bc7f505bd4bd637986f0a5e748cc12f52f1878a114a977c56101394bb62bb8508a5d70f6c425887109291ec60ba91690f614ba62bb85a686af0d641ab878aa5cf17b428452e58bb605e28f0c89123c14a464489290829b05341598036a5c71e443c5526f82ea49bc0e752e187ea123a96fc631039d4b762e886a90a214b6e8b282d0a5b31f1c03a52d79016212290dc6ab2436487a96ac4c90d254b4e35584c509e54b16072848ea5771bdc1ae52a1824606221afc58501cd0d6e1af878906b54a7608091f6a5370e1c24752998fde47aa94bc491091d4a4e37b8360a51b022c19a828310554a161118890a4f301c48ee91eaa41703bc022833b241549ce08785a6a4e318cc0e7525f833247aa056c055015910963ba841e883b10743a58424a4830b7c90dd21309e5032611380c8a2e7018c8b9482b86d220aa905c087241548660439218a3a3018c8e851fd80c647f2908c75b248147ce076921a91fb023494c48fb86d64a4a3d5c0650f5523e610c91f29047018c411431f81160c7a47bc0f7254123be2b6927091cf0db493948e586e64a72471c08724bd237e10c92c491b701b495d48d384324a32468c21924f1232e2b592969193021c94d48c586de484203ac05f00e901c602f807080ef017c03b407380be01ca0e6c08903990b6603182d8813f021c04f40a3810e028a190c08b0641073e04481ce83a702240e944f580ca13d2279c06509e5026e043809a8a7f023429f44f180ca13c227cc06509f113de03284f683a302240e842dd80c60b72170c06305c10b7e03182de82f301840bc417580c205d20bbc06102ed05ce03081728a7b023429e409d810e0272050c08701410c8e04583228a8302342a048bd91de238a42cc8ef10b11ff647787fc916f23bc45e483791f620da3f5c8e70fd5224647b92848f5323dc3d4487791ee224243ac87710e9214e43b8852907b21dc41e422b916e08aa45ac8b71169223e45b888e917f236c46848b391b62322457c8db117d202e47e880a915723f4465486d91fa23123dac86d0f6916e643685b8915321b445948a190da2282440c86d1101228e46988ae9027234c40947ad91f21eb243dc8f910f5206647c88188e8b23943a2480b91be1d1231ec8a90c791ed6455863c8b73228c2dc422b901608aa00cc7b500311ec63d880188f5b1eb400c47a98f520062930c0f300be4982968c45104420dc423c52a780c64a9a8f5c11d00c247aa965c217259546260499188a303024c8c05185812646121a4c0930691456e087915a8a9302542a440b3811e02ca8a1c06b2285152e04a854a8a9f02542a742ef80d60bba198c09306610ca604983288657024c195432d81260cb28a5c09322950cbe049832e8dcf024c373450b80da142a0c4c0690311063e034818e832301a40c8408380ce020a055c08f015502c604780b0831b01a40c6418b80d2062a0eec09103b9076e04881da83c302440f0450d80da1432287c06d0a1d14260368508a4d306949345163899e458a89ac06b226902b610180aca59f0e1c91f482b90560c823f4c7c511f21fa40a252cd80d208bc0d58188a4c3498403852cb811204640f381cca5931a1401b52678682213c41dc8db1075495e02a91eca41b11741ae520980d208bc0d48188905b0db407c849307291fce904882c8fbb013c07f91ec815b023c08080ac819320bc41688e711f21fcc3ee80c902e921a6324886908fd473611982748a2301b428840c98c920322403d257100d22c6906886b916221aa413d267104d208e1b9822108a2473425fc47f1046239c43344b7897e1e1c25b489790da225a400c8f7100145ce8e6831722e54b1e04380ef0676011404d52c5822e06540b952c3845e039a91cd23906454536049914c85b7018c16d47e18fc20322960c333257f013c07f91f6a57b018c1fd91fca577044495cc57701cd4ade08892b58af2039a959c5db1c15486690c809ea5630e9407352af874e039a3f6c8d30fd94ab62958738a557220c3e152a991ba21dc43a849a918f238446351fda3fa)) (q (ReplayFast.packedGroup 6 0xa8421e896d0efa23ac45d884b249626eca1c89b492db1cec3ad898d13c2492c36889478d2a24ce457884e9237072c224944d011e024c4e3896d0eb6275c505891b11d61dec36883ab14060b041ad491b839625b4224944d138e24cc4a3884b1235275e22e808f01260ecca21491b888e10f448d8993127f0f0c09f83dc9267512c1508933026e0fa44c983c324920f7a499c45d121b023c048821083971124a2681cb138e111c21e891b13260f0c4868947027e49241ee490d93260f0c047809108be44fc475884b26720f720e5c449289a50d40478093012210f40e5845f285212bc251890d13ae24fc49949d793ba257e870863113ad24fe21e845f285212bc251890d01ae02540478093005a24fc746895f1d360cec78583fb1e793a6e7ec83fb2161257e17782fb12bd3a36047809321aa0cec7a3495f8d52088423a895f1e963d0c7a78e8d11fa1afc7a4495f8d520cec0228ec721b6436407593590d7e435a49fc43d08be50a425784a3121a035c04a8093005a24fc8478fc12126422c110847505de0bec84b86a91d7e23f435f9090927f24fc9238853249618dc4d0493f812a024c199801d005a0b4497c82f308be50a42518a4921c24212486c333012a023c00e8093005a0c5c49f84511ea2243479a493f862e0ccc04a801d012600b478d901b121b0b4497c89e512a226ea0e5c447121a072a499cf191f52409c81583fb067640841799018922b4634925490d81aa032c13a41cb8056111c00e843d02c61124a269435012a024c0e58943127e243448a8933062e257c97c895b05522546924924a926724fc4998937a49245c2499c90d01b203540658095003a024c870895312663ec40b6819712a23abc3018082926706540cd8fdd1d36187c0418fdf1253180c32f4915812a024c048891525f2257c18b8fa91eee06548064915927e0ccc00e802d01220b444ad82a91eea402c0ca8fa6839700ac223801d087a058c1999435012a023c049802d01223e1418b81cb1ef2403c7838f15032a24dc48a92f905a224cc1548f168397111c21e81cb21c226a40e5802b003a058c7c28317066602540478093005a42d449492f9027e0b4453a82a91f0207a4777500f866e0ce40f7900f05fa402a7bcc08f01223bac19b83391ef20bf47ba4f5186720cd47a8509991d6212c9254f1b811e024419c83351e353cd679a8337213150ee33786949f0b024ca1e943b03d207b47c2543ba87a023c0498ef303ce3ca285ad43b12bd421604a809313ba29cc85a8a909f83423c7e083fb21094ce609b8210a33b1d848ce50e1812a024499c50b5862e14ec8708fdd07f642d2a26c09501222a7c318944ca89f19bc18b853b0dc5406e047809301223c5c80c83372035513699c8a7ea897117c047809301220d6c257820ea8931e843cd543788c250daa23c7bb0e45511637b916ea8871bec1b05441862e116436f943f917e218aa1ec08f0126024478c900d03de3dda9acc56f26b11efe1ff87bf0ef550ee0e58a78a87319bc3688694a86f0af41b1543581aa00ac0c88607031150c63ad9430a867217c42b543187fe50be3be87bf8f7e23d2a16c0950122170c316542b8eb60f2423591a6a853023c048820e8f671ecc2785427a4ea50968ee81728e7f1cec39f85e0a8470a6c14e8752a843022c1b487e2815f02bc23291eca83f04442d5541d80c60a043d4541b823a221aa0cd3a90aa1505e04685711121505602a941382060d1c8fb5411846e076aa07c10d281b08c4073540b821a502611980e6a80f1614287540586ea0d14a01c28f06515006252848ea7ff125c89dc87110e6212c476913aa7fb014c04153fb8daa1b4470053f98d961b3c3638dfaa7ef19bc8a453f58da21a6c9f9d1470ef54fc615e8308a7df19bc34c53eda26a0c229f5c75b0ef14fa62ab85531df54f9e39293e58f7623c29f1d375227d3ade75b84f0a7c3043c0808f00a7bf15ac28e935509ed4f7626986b50a154f6e30f853ca7b30cdc04d925324b54f5e35f82eea7ab47bc3ea809ca7a7087c08e81cca7a3024c1bf80e6a79f045c08e8eeaa79b47dc37d85aaa79704c442d53c98a26169a9e3c7ad0f89221e0308886a78b041c0de8082a7871a049e0c7730ea51fce1b483950fe6496a9dfc36905060cd419053bd846a04ac0c853bb8bda4ee62c1850ea74315f49d052038432480c0bb53b78796118c1f653b5846e0dfc24753b386aa040c8fb53b1a31a21ca9d7c66d0d294eb615e83eaa757056c21f83eca753170c31453a7824a076a9d2c6f30f154e8e08285aaa743133c285539f8d2622dc467539d8f461e2a9cdc6f90e714e6642983daa72f16f42e75395887e0fca9c9c7750c014e4615a8036a71f116c3c5538d87960fba9c5c45b07d94e26430918d22e14e1e1e083dca70b1e9c1dc84c0a70723ac3be537da6fa0f729c0c15d0b9d4dfe33e867b006d4df639e877ca6f716f431343b5811a022c37043a387460ed29bcc70f01cd4dde3be9375a352125a9b9c15f07e12a2e1c7833e94a7294c54553718da21de29b7c6790d414db61e28458a6d70a3c1955369811a022c9b04a538c6e294a9b3c43d07e54d9647688cea6c70eac25c53618cde1b8a9afc063111648548e99217001e0b6a9aec08f0202039a463c8c70d6111fe228847ea6b71f4444253598996147c9abc4f326ab) (q (ReplayFast.packedGroup 6 0xf84a4ec9330d35487e1b7921ea93703cc01d9278a93320644204209819a006c10454978eb65256913919e8e7f1cfc35754938dda0cc2a48c527224d523e8b889fa851723ac425919e85130a2c144880aa91b1ab4a45c779101623a2a44c5171db5521e33b86a0a3e702248f9529f86e64a7aa42c63912c9520e28980df019a01b42d3912a9d2b3a54894548190960f82995c0db019a4caaa3fcfeb033241a2a3ec519220d51ee2898e94a8f3004427c4209841202aaa3bc735061951d69cb865e9e433c8480981ed1e593c860f781e71e4151ce3f78172a8e3065c7c5546f8cde3de43bf520387f60dcc901546d85024f62a2cc51b0a3a145476e545781be00a47db541b899614f28bfc21f2835246e48d877ea25f036c066819304f63a4a7dbc6f30a953b868818ece8f5718143d54eb98a363b5a3d5cee11d7245fc3d54a158872514a3d5d4571d72036ca2e80cd1dc2064c13d8a15225e03dc036806b00d23ef47df8fb91f5e15ac35587ab26ae3edc16d5357802e001c9ab4fb786e61e647db54579d72036ca2e80cd1dc2064c13d806900ce515c8978e96a8af3ae4770917fa2fe05b43068a30a2ff3ae43b1917f28a310e430689cca25f1834a2b4eb981b651740668ee1032609ec50a876322fe5164a28912f28da05b421c8eb8a8db01b403480671d4a146c74f545980da01a4293851d200a0664840545180da019c75e851b1d693b86a29844b28a62854a36851328ba036c066892b04f6516c384860528a23b8403684390cce51642939080a8db514c225946b8c1a247aa34c6f90d3d519e020807309c2519643d87c4a8c711741d984c09d2701a40338e92a20714742919102a8c31f0c44184f0a25b4d6c04e4ee78dfa45ba3d2c769086a1e92770c06d00ce3b9c89685271dc13b9e28e851b1dcd517e37e878aa8bb1d8c78a545b9256165449c5455a4f61f0c16b8890a5d70f0c9754f2f898a3cba868c9c7275d3e1e94083969ee321ec26f4e939ee23e1c749806900ce065474e4f8780d23dc40338eb09ee33e1c0cc819b1ee13e1e7c381971f693ace17087f502f13a860cc90709d2b037c06685a6944f01a40338ea31d76065474a4a2380da4432493c631124d28563088a15124724ac31b8922942b3acc868945308721d8c78a8eb9142a096406f80cd00da01a403386050c1a298c51a816d1d423a7c2d684eb143b1c245444a158ec6514c78a84391d663ae48688a1d144601b403480670c0a183450a8a0f02da515250ed4530ec63c5421c8eb31d72510c3848a1d144e037c06680690c0a183450a8a0f0b5a05b436990069d73276412c89c89d67434406d8611019a1d8ca298f1504f610e406f806d00d6019c7568ebd1d723ad43558eb313c61c2430685ac9d671d8c30880db019a3c5413d90d100ce3aec0358ead00d23acc74b545980ce01ac75680691d2e245c759c3fb0f323acaa24d41d28922242a2bca35123e096450750d18c2203343b194531e2a10e406f86050c1a169c868512f94c6096450a50d181b6033413d806921a2515c51a891f141e2734518825902da3eea868c06b00d244bc86890072106066448b83fb0f32448aa2bc06d0a3e1494892545589d63a7aa29c76322fd41ae036806900ce3fb4767819920d5514649a891f09d62492a26c06b00d20f2c211544b80d2019c7f88ed3033241baa24c47107f9510e036806b287b19dc361543980d601a4242841ca86b1f24444851d09e2002403953d986d647429cfc7ab05b5469e10f8221234d468e8d18496a7331d343a8829ea67308d4996c5f30362062a989c59b26074b6444e526f809e03fc04152498ad2154c29e84df248f21f444a50d98b0a142a85ac62310b5202622883371012073400280132169202640491ef10661f5418f80070135435630f81d2a16b0da49ec50b1843e04740bc509380c2089c3f1508f89ae1d4a845c62522ad42161b782e08bf304bc2fc8190a03707f49d35019844a05e2807c21f023a079c0ca926ea01709647efd3750efd3f763a98fd98b021ba426b854a9f8322ac4244fb1838a11527d3c5350db93e06034818b0056039a7bcc8eb11761a4a7bbc7570ef13dd62dd8f518eea1d4a7a3c66f0d253d0e21693b69e7b1dbc24294489e6b170c31393a10c013c6e26e86d50d251cee3688f1b115e1a5439d87410ef622941ef4f1b909e23c41ef873d0ef53c5e11893d09e2b11243d24f118f12083c989820c9e1f19dc34f4f078cde4e7c36e4ec7879e05441f84ebf8ce61b72757c09501264c0a74dcec31d1b42fc28c90c0940722dc46b49e98eca1e963d2878293c319bc34a89c7a732230a4e0c08f01261bf4165836293770af41ad49a9857a0fca4a6c94d135227f24dad32d00e926a631890e113f1254686f8f5d066e43ba4a6c94d12a251324b6c33b1e89257e04a80910c55254e4a98f110aa63c3a4a9c5570ab63fea4a8c1cb0f4a1d8c3c1494d92a2257c4a690e112d9253687089530c6625324afc95f13b9263637c878a92bf1d6c22f808f0122084409b815f237a26ba4a8c63912be43844a8863112a52546870808f0122117c108813702be18c449b89a8923723ac425917083971124a2681cb1236254487089790c6225fa4a8c3ab12a125b631d8635148925464eb845d011e024c1b0835b0dee1bf4150896d13d210f44a889c092db) (ReplayFast.packedGroup 6 0x311c3198c32abd734743198d049c0b1b5ca7f48a79096229a6fcce050da21b5c6fc4e059d021b5470248a5914a0f82af4c0550155579e0c48600abc7578caf2c6370c623872af1ce550c66389a5e7d5e30c722f3aaf1ce550c6a2f625decbbd17b15776aef95dcabc318dc6eb55df8c722ef631b8bbcabbb389c31d8bd8874f0e9c1824e598c6e18c470c4e219c4218cc3188e2a9c43396431b8e20abb7055430a55d98ee6575e341875297a72f4c72c863517b92f4e318863917a557566548633197d574e6608631198d2da65b48b6b0c6a32fa5b4c6310c722da2ae8c3c32375367e6ce8d9f0c6636d26cec6310c6e3672ae7ce230c663942ae6cb950c622e5aae5d18d2b9357041ef55c78cfa0ad435055418efa0a84aa055c58ee21d4aae1c73d2a95570609b85ceab7f251c1f04b6396c618e464755bdab7a2f0431b8bdcab7b18ec31c8e2aab7756ec31b863917712e465c88d9f0c762e5a5c8c6370c722e42addce230c762f52adcd5b9195218ec5b555b98c6e18e45b355b78b7a56d602c85ceab671be4aab55b1a31a565a3dcc7b90ef54fce9f98f46979f18c45e755af878623849c155ad8bb63c0a921c66d0eae490aad5c3c30ebe202aad4c3b90971569e3b98422a7230b1c9c855a581c209caad1c2a9249b493489f524587864912ad0c7a32b394abe1dd92aeab3f094c1278ae2ab3b1da446c559b80ae02caaccc2a92b2f0f0c1ed508f89aa423aacac5650681564e02b91ecab0f0f0cac3559192660f7aac7c38906b956363638f76ab17008c8f6558989ae1a22ac3c2a107b5561618795838fba0d92ac0c5810a9555fe1d78738aafb133c2be854aaaf70b041ae524d87864932abcc76d0ea555de8b883dd07863382abac253049e2cdaa98c45d2a6155ceaa0877caae31d0437148a5914a1dfaab7c6d10daa3282a91d52317312b061298ac0aadb1b443698e06aad710c420e5569919e22dc7a35567824a058aab2c46b27c5558e3ce951e948312c45204a0f8962283aab0c34b068e0c12aafc1c5041d55761e183deaab7498c3be5559875e0d92a45c6730eae522a8d0d1a125e1554e2c083812aa5555e26b869eaaab0a7414786a0aaa70cc401a8550aa131d5ca848ebeaaa31b2c7bb554f8dae1de2aa6c10f0b59552e926877eaa931b44392554791da1dfaaa2c8eb0efd550e46688d50e4546a68d4849aaa835204475553f8b8e1d4aa9ec5c7030a4e4aa9dd3b1093554e63689148aa6f038413d5535a6da4684925553389d61aba45ec8bd119e1b8aa98c3ab06c90a2e145913eaa5f0b34352552d845a039aa95c6cf1cd154a62588998aa4f0b04353552585821a82a91c25115fd25262588948955f09645575521852a0df4198551f8ec61e6a868c6c521a14c4e07b931290130db4404414d858605328f2c22123c948e611092389057022c41554e58b0253927bcc6c71ef150d607b9434a493131c92453df81ee4f7a23fc37108fd53ce2c494f2a95f0114a5754b980c652e2a41c51f2905435611190d4a79b04149e653fb8d8e4fea977c0f125dd503e1bc940ea62303c4988431f86e20c7a477c0fb11dd239e07c88e691c700ec47154e78ad2539aa8ec239284152de02194b6a8c71e9ca31533982564ce29d5c45b2755546e36293aea7af0e149eb40af820a02ba9b7c6f926dd237e03088de919303ac46450b5847242d21a4c37f0691270623089c09e87054c7a151898dd646228a5c37d229554664ab95178c76291aa8ad3972439544e50095118112022c9b6550f8b0e54361c080e6aa170aa41a053718eb24dc24d6c7590ef1267e4cf863713591f7e3ef800300223adaa84d3650ef9541e3b984232a0b1d3c36155038cf21bd4350550183324a7aa7fc72929fb4f943bf54fb81ea4d5aa7cd1dd00e54cf6251933c8163041405854f7866a20b29cfc58107021bb438e5357a6ae4e7a842c287210953d632993a89cff1b4c36686d71cfd53ce28e9490a7f31b1436986d11c0537de6fe93f91bed42d609990b4a9e314c493754ef85020dcc16c54ed8b7a18a2a75c239274d53a63418036a9cf131c2a9853ca9cb1bb4a0c5181852a4602a71c04d0a421a4427054e1825648f2209c09500d2106c20991c10ea6135c01b54df851a0bbaa6ec26d08be1e8425d515986da03f439091589ef31d5c3368f790ef5536e33686c7291553663148550a9af208416c54d590420b6aa69c1f104bd53463848a92a99f185c32f54218c4a077292dd25b10665082a66c3f52769532e4d184eb136d532611394c78bb605d28d4d1a90efd5316251848ea987128c99554c1871e126aa48d4910a46149489554bf840e1e2aa5ec06d00d240123e0c7590f821782a5dc7d1013552de0f794b6a973022c14387aca96f03b404e54b58fd62012a59c74d0b9d12c628980df019a169c25854b18d560dac07c935f09f2004400b93d8a9471854a44c5bb0b9d12c6258806d00ce528ca448ed8a947520c76e85151dc9522676f85211dc50826a518208a907146ca44547b87f62342258d47b0a4a148c2589482a95f0cec04f547b896201b4a3d9491a9224492a56c6f91e1d3a56478877e8963147c28e85190a263a52254c4b1095152ae14082d8a95307e48f654a7862e44daa52c0f506d6224444387c3000a01c2a51c025003611842328162a9430a1c8e8549f8552)))) (q (q (ReplayFast.packedGroup 6 0x2a6c48380db019a0174a1789d90862286413d8faf2ae646ec12a8285078e4f1e9e38074a85f0f0ca178400aed712c43068a34aed3176c75b5767879211ac1fe5765acf60a84188835caec747b41b2576180da01ac03487732e4a1d3c213575fa9661a92baec5890a655d6e37d87870e620d92bacc3812eaf508c198447f844211fabaac1952ea9054e2318152ad6f116cb5b55538dda554aa93c6fd2a4d52be07794aeaa3f1e74a8f545580c65152901c063240547ee03091faa34f085c8d34479843611e2064c061019145ce18d9172aeab0864b7e57538a4601040395435904a1f24038800705b53ade0cc94350a3a45a44698015000a3adaa9dd53b22e15d461d883a101cd547e1c3951eae9f014404153ad88c24eb2ba6c4610f155d2e087923eae931be43505375a6ea1dea24cc38f09315d1e09f91baa6f31c349bc574586f6502aba1c489090e039ab04c773288619dcb4c96092db95d063c38738ae7f10841798426ae7b37ac3188df4ae7705ec211573988d61252b9bc77305d657cab9ac67b0d3d20260778808ae671be4b1d573185ee109ab97c41d05e21a84b96c74f0e8e1082b95c2e3053d5ca640187c4ae4f1af43a946518c4e18b4328823901cd5c963b986c2ae4754a452084b1249a2732b90c10b06195c7e2de85c110b55c7648681552c2d54de0689536ae3708b442d542da85a5bcc01b57198462082ab8bc38106615c562e284d8ae270f2c9e1433d862e0cf27e0cfc10dbd5c4619a8494ae1f16fc2e7570dae1a35b43198d58ae1b18c431b8d56aa7f302431b8c0ca1a71dc4a9f508d8f0e084a4b6d0d312da4232a9cc1d92a710cb61ba832cae170c5c2295709819e596ab83c23503154bbe02392eeae0b0a3c1975703846a04ac0c45701846e216ab7fc54f0cf61a92b7ec11702e95bee1d98364adf3161430056f78846107cb2cc23b03153d467a896e72cb1213642683da83ab0754106822f026945fe2ed917e9ea30f2c7a856f38b960764b7996f5ac9218b2b79c6270c52152c0ec9166ade3075c31456efadbe1ce2b76c7732dba1d4ab75c4232dd304bc3a956e78eea54fab72c70706515b8e1e683cf006d5b761e896dcadc3101c3a956df8af6169ab6ec3d3006d5b6e2bc85a6a17342e42ed8fcaa94b018ca5256c9ad92583ab6cc15f07e55b5e3ba85c707a61d4ab6ac2130422099442d4181830210720a9c15307e55b4e1ea87528fbf01943ef56d1830e4e4ab67c12702521d4ab66c0d301c609eab65c3d3083d5b26119820cad8f0f141e18cdea4730a1c91c56c5814e083aa9cc5cb0c5132c6658858f19412786368866f055254e439e89e0ab7f0aa4adf56c38daa1b4467e56c191763d1aa4ed49d07b536ce6768b0302da36cab5fcc210c6630926f4cdd70c6637a264ccc990c66325278dc66f1e355af62a9931299af335c3698ca2ad7719bc36e56b9861a4ff41834e878d923a1ab5bc43d27095ad615496b3aa961d0474a56b1ad360faab57c44909815ab6449889aab2318dc65553ef855256449f756ab8c6259fab54c5bf2be55a9e3b8875329d31a04a7456478d06591ab52c53b19515766aec80369d2b3a5434a55a98f4e56a24e3c9c727dd5a8e1c791390cce126ab50d18d2b820f8296bc2a907864b5ab4fc25902da3ed2b4ec76d0c295a6e15982c3006d5a663b982eb0d0213fc3615697888e4e12b4ac5c527855a4e3198e32ad2349542cd568f8da258e23e7c8770f9d3a564578e94a61b5074140930cad1b0cd4b3d5569aad259eab45d68b0efd496e1b4925aab5f1d6cad7568ba28e50eab41c70f075257e4073442f885e5a0a453c3dd114e178ab44c7e11146192ab43c60d19354b5e3b092d72b2d5a163ce951f2ce2197aae5c5b12b9556c615495b091830714106488f911e23024f4c44913d15a0e0af83ecad0304dc0ce567f8c6e30c2b3ec38f2c79499e1549266acf719bc36f5679ab2e24cca1d567785522782954d2a90e5159d65018728a76346ac9d883dcace7212c3fd56718f3a161ca8f566f8afe197a1afc06d06bd59b631b8e2eacd718dc6e956698896514ab33c25915a559962229452acc71ce417f8532acc34ccc288565f8dfe1e2ab2ec59529fd596e07185a6acb317148a956578b0e197ab2ac12f0319594e2e29578aca3171427e84d8ac9f0b14351564d8b6619048c3564b871e1c9293ec1bf24f959262bf854aac8f0b943615645851e582ab21c6770d45590637c9486ac7f1be4353563d84b2126a94ec20d253a08429e0c677278158ee16386a6ac730e3c3dc5267a4ce0f6ab1bc3c30eb60ff2b1ac4b12c6728b431b8a34ac63164c2ca8c94ac5f053c2e7562d8b024872b15c6730dbd58a6aed85ce995f18dc65756278c6e32c2b11c06700da033406f9622ac4b12ec17e84bcac4716ac29955d5ac365752b10c2310419587e36b8c9eac3b326c36b8cccac3718dc3188ca6ac33161c45656178196035413d9428ac2b034c32f56138c6e18c458b56118c6e2c52b07c20d0422040413d560d8c6e18c4681560b86ea0caab04c2c70d45581e26c8036ac0b039432f480f828a203c12f56038df24c92b00c6371c7957fe31b8e3aabfb0bcc3c155fb8c6e387aafcc26f097957de2d88743236557d637c939ca88f23c42c886d7288d57ce36195f18b0a1422af7c137237546ce8d985ceabdb) (ReplayFast.packedGroup 6 0x51227e8c2d70d613f3e30789409edb25041fb8ea18c1e283a4fdc9410eda27ea555cff31d423b524a0c77707ee25043b7844d155644bc3b68924955725043b78755026e1db44d195d113a525063b782850eee0fdc22680cd01b609ec3b58aab1282244a555c76b0eee113454d89418f26250254dc069132a5a7c4c4494180da01ac03480671fe644348638ed520e2175c0cc89351282245a549c7a727492a26376854a946b217c4ce49f384da05540e143f7850a28d44f983f6948718dc4e849f38eaa1df44758a430c6e27ca521c84b22e204dc511c7490b9d27ee258860f1461279e1e19746933b0f1422a49998c6e290a4a0c6ad2b5d24ae4f3859313a1175631c894087ef0a14495874901be0334036806913461e844cc863f0c82269c1fb85d50ba6189c31489fb28ae26f44ce85ab0b2640021fbc92b1346266451a87550efa23ac47888e91166215451183f70ede26243b589b70eaa1d1c20087410d621b1c36589b128d226f21fbd1910eaa17943b789890ed626dc03486ad0d560fda511c76f131218fc2ed8a230f2a2a22511c16d1226111c7fb49998ede262451a892b134601b40358069144626647e9816d1226183ca944999925628d4511876f1312268c3aa877d11d221544cc87430bae10024ccc92b0ed6532c4cc892b13461d5451a876f13121df44749191230e183c4894a238ede26243b589b713461d540348a230d5a1aac3bc88eb11d20fdc2eb83f91015288e3b789890f26288a544c06d02da0fec489844721f9288e03680692006288c0b68447122528d651a8763138529f6079825d246601ca528ca511555298e28c9128946b1d8c4958a6d00d6019c00d8027146a10c422389eb127a05b453187a707720c24541845f0f161bec53e4a83927a0a1406d80cd00d2009400d896502c609d4128813f1ed929f637c82d094c724ac5368a35050a1dac55387a1086227ac223893d02da1d2406f80dd0e3a1e4c531864114fa189c31486e513f5298e036806b00d23f5480186ab201129462c98a5c946b28643b789eb15560a1406f80cd00d601a452e85ab0b2643147f883fb0f2a43fa50cc06b00ce0ee4186430587560c124fdc0db004a1e2c22f81da93b318dc52e49ab8c6e2942495c4b10c0658ca34bc637133918663b6806d00d2170c30c4285896228d4142860314c518663298600850b5dac54d806b00ce1d64142861915121a5c4d589fb13b205b44958443061a0c2c1c482c5150628645498a1d8da255249f2877a9433186450e49fb8ee610aca2646978c322a244fd89d9050a5dac54d875900da01acb9297610d2e3f3c234892b086228643be8fd111ea46ec43a8195092d3fde036806b12f743042ed90c68c330a144bd861913b125ee142976b15361d64035806900ce3fdc21b8431085624ac50c89ab228223d443a933f12f61b1c54194690e9e1d1c2138469092a125c1c481952a820c224bdd33f1fee5dac54d84371256450447a887511d6212c2188a19085626ac06680db04f60a143ac806b00d2019c8a3932b08d222941ee82a107820c2421383af0e8e25eca3482a915054cfe7fb976b153610dc495914111d6212c218842b1356033406d827b050a019c54986cb291e4cae0cb81951d79451e03580670f72125c1c48195061242e615088a49fef5dac54d875900d601a4033830d083a0e24234943914323fdc54986cb0f713fde7e7806b00ce0c2c150976b153651a49218a829f9f01ac034874f0e8e108a74cc3c510152a36035806908560f2c3b7842294df212c1e295f7101527ee142861982da2a344954285850a27ec5444285aed62a6c3ac877d11d2464430c82850d8e1b2c3558a83152617942f394690b6216cc31f8fd914dd27ee3b589fb0c3129be3138a6e951b12c43078a3493f75dac54d944315061b44a68469780da01ac03484372a0d18662588a350c1e186434b83c913f51a5e5468a89297a13b414286ad0c320b54bb5892b15361d643bc88f30f7a23ac42588bb11c216c42db8e990d2e03cc483d5c103391a5e258890700d201747b793c7007a01041ef869713562a0c1628fc69edf00fca0e933e9d3301a40338ea487ef1e543c98ff720120fdc2e988e0951b5dac54d87590ef223c43dd88eb119a22ec036806900ce4014752876b2ed62a6c3848a9300d612c403694430d862a0c335867f151a3a5434987232d7600fc2b596bc8c335dac54d87590ef223c43dd88eb119a212c258806d00d601a44ec8e9915121c243b997251fea2a4ca21866b0cfe10ac5418a8d13563f448a493f32d761c8c47083dd009218649244e9993b25dac54d87590ef223ac47482851d3252f43568f6f1f9e10ac4d588e11fa30f144fd4fcf80d601a421183c110153dbea5e806b00d2174c7b7841d0f323fca7b7d76b15361d643bc88eb109610acafb89aa9d331dbc4ec4955a75e451c7bb428580d601a47e682852ed62a6c3ac843708862764a1789aa850b01a4035976b15361d642e880df01b618542898fcd050a255409b94751fa92556034806d00d63f4c2b985d12ed62a6c49586150a26019c74c8759120e0174142803d03363ebc99584a3095e3f3c85c822901ea0db4947428580d601a4495806d1fa6019c74c80db019a3dbc7e884c500820a144d5843d02be286413d8955049e3eba142c92b00d2019c0358e992ed6)) (q (ReplayFast.packedGroup 6 0x2766162963e93ab057c9db44d78e9a18a431684d72c9127262c884dd0e46280c349442f879610ba4e1c483096d262622d8988936f16445db49998a8e189a4cac3c5062e271c2b29266931f10a48da498988524c6a4b3c0fd0ada472a493c66f115e22fcbb28694924711741d987a709792426aa186dc920b194c9a749018c3e408a47fc36b29f5237e1168091021e481245ac05f251d1ff6679863119e91eae01e811903ce03cc0e7972900e51a5e2a994e28cd3042c033823f2569191e2b784cb09e1177608c8217039d127e253849f0f1513b611392e4899b14c408596da88e71bdc33c9524878f10cca1c424b946a21c2115c06900ce27ca02ec99904960174115860d2a5108ae46f816d0f3a08ac3d5863f0f3611a414286410ec212c41e183ff10ae217c3068a330b7a18a40e2899d13e1017602e893d04961d841e3892705090f1e489866912310a2637d916e80bb18541258289078e270c0b6914111d246444e184b1045601b4035806900ce006c013847300ba3fd475290051ffa1314266916f09520b4418444cd9ffa010434586a709c60bf44408fe70f9a0b5607a807480bb0374066806b00d2006c01382d51362510c353869f0cf226dc160832b0d96259c4de83b9143201748fb8f091f960cdc7e442d58da21b1c4de8709136d017647f876100da01a4033805d28861a9c4db82fd0d560b542f28e9f1ff23f8c2db85b5008203d49e343c784960a243d08615078e05b4541845f0f1611ce033806d0a661cacb1143c784960f0c14487a102da08ac8a0943111d623a4234884b23221e6c31f95f7230d0a260b683f509620a1406d80cd00d601a4033827b089a3a4c54d8fb51d3a3f3409b83c304b2092412b8feb14560104a18890306e611ec96c8866849712c414280db019a01ac0348067051218fc3d583c704f6248c2398989120211344e489eb1d2641ac12c91410eb204dc7da8eb1209a092cab9906902ce22d2239c923051218fc3d58285078e08ac12d869700d601a403389d904b245043ac88eb11ea556c4258875071246ac2348427078211cc1ed43c7878e10c4a1c43c794860a12144c22b050a009401383c70c820a2479e89d507aa16f47ee862685130f1c1428663050a08ac1e38923019a036c13d89050512283c4f6860d050a190450b8a2b0eb219a2144c3c7019a036c13d8909050a08ac49189050c82191c258806d00ce009400d82890bba176c0b38eb520d6065c7c5816320ea0104a2884cd01ea556ca9d8a0c899b079403680671d6a037401380750f861f1440091e90fa2073c953901320b607f41948f2d0666026a144c3c7019a036c13d806d00d23ee42e985d900ce3a5c7da82850456248c48289090c8a12c402e898f235621cc43787fd051206740a0813b099a01d43e191e905b20b7405f84ed278d1336034828900ce3a5c0368fb900ba02e405a80f505b23ecc41082fd0f5a3eb426683d91015263e0338069019a036c13d8e9700da3ee4258822b01be11a41b9879b0f3e24749ab80f70b563eea48ec6ab1f7d241e3de8906920b191432384b100da01ac034806711fe26244ca8259131e242448e8fb91d2e24142ec85d3092e126c234846d11f603d4ab1842726ae270c1e0948c923b096447f86450c8e12c4036806700ba176c75a8905092e126c23680f520ea485c02092d8921301b403580691f5e176c8284905aa5221cc47691410c1a270a481c7592379237e258946a8cd346f42efc137272d0f1e258828501b6033403480670f560f1c49e8913122e1d648a08f3d11d623a413d891d1232212c8c8824b237a492c31c8ec5009205143f387ed0fde1f240398ebb11be3a8a2ebc46d09290f1e3d584b1050a036c066806d00d601a4033805d0cd20f1c4f589091e7a28ac13d8905141a096409b953b1f7a3aec82a907f20f245c407a85d702ce177c02084c510920a249e343c78cd20a148a08759148623ac42582850962036c066806d00d6019c79e827b128204dc8de89ed1206096412583dd07c23aec82a907f20f20f1c45ac4c51edd19a614287ab01b60334036806b00d2019c02e89c311fe26248a087591e7a23a447988f5132a09ec4c788b510ea0964aad84971f7a19a475d905520fe0db407a846f0bae059c2b5907924ca0a2402092fe93a3117c54949a78dfa3c3a4d1c7c900e526664cc8284928301a451389411f1a06647b94941832e066c7de490583260a1406d80cd00d209ec5158a2704b23e340cb8fbc8bc318c414243f78c720a12115c22b07ee1d8c536860314810fde1fb822b0bc20a1406d80cd00d21d8c3b789eb120a24f413d844d2d3d24163b1822b0c1e29022f0c763145508ae1fb822b0bc224744ca87770eaa1dbc4e4844d078657bc89745e187ee3a84115c2850c6e08ac3b789d0845708ac3aa8749078657048dd447385420c22115c22b0c7e0a143a4876f131244fc475885f0eda268c32089a708e611ac4c74473931e18a41e48fb084571dbc115425b8c6e284a115c76b050a1d543be88f31eda18e44fd88e923222154475884b096225040c98fcf2a52273451e89050786565c8dd8ec504561784125c8f510ea23cc45a825b0cd203f424d422b849605c423991a704553b1608b85b70bc5178602484b100da01ac033805d028a1f9c3f687c900e63f4c2f08ec50b6a50727e9c4ef09da) (q (ReplayFast.packedGroup 6 0x12644578f470d2a0a8402683eb10de45bc57e486f87921d6c235877b11d623a447a885f11c2215443a913708aa1324bb392b506d20a1c41ac121142d12663ad88dd166e1c2459e86d111e21dea0f9d37111ba2cdc3378709167a1b443b5892f050a2bd418b93830e7a1d6c3ac8aed164a4c7445c883510de1a5415082a915c60bac98d83cb251a118c20f8afd157611a41c7849903e60cfa98ed22b11564c729c1c8dd166e19bc3848b3d0da21de447588cd0dc6156458c537191ba2cdc3848b3d0da251ba98ec31708b21b8c0e2861d29ea2cc280bc62d29d6189a49bcb19202e24da947c2a11d2924de38488dd166e1dac2e78137251e1a0c3a983cd07a22b8c5768af5126e4dc459f528f8b9e2c6438488dd166e4dc498e814f251d4dc658c8b3d0c1a2c342d284dd0da64e0a98ec5cf163224bc142931d006e0574947531d91ba2cdc3848b3d167e1b443b5931d0dee2cec58c9371161a169426e93838b2244a29b8c68111ba2cdc3848b3d0da213fc30184d9164a14d43ac877911d62334b5d531d8b9e04dc59e8b3715a21bfc33f875307824c740af815d15c60b4415483df10a623d49c1860d0c062cfc9b88b24a7072c6459e8b0d0b4a13742c890a6a63b2c64947c63b157543ae1509148a02f18cc2de8b3091bb19dc46e964f15c5237646e8677202e2cfc5768a0d0d45237633b8285125e2374b049699278217049c886a2a02f183446ed0170e122cf458c8b0d0b2243ac36b8b3f0f3a27a4ace8afd15da1c9c46e8875251d4b9617e9642a1d7405c58c8709167a2c342c885a521f619dc7588ad10e222bd41968b3b062e43aa80bd017125e1c2459e8677263a2bf43b58f15167e1b5c586964f25ca2b8c576875b07864f949c150178cee24bc3848b3d263a2bf43b59017161a3c5459f964f15c64b94576932b078623ac9f2c84b07b64cfe1509642a5cb1dac218848505d6582420f50178cee1c2459e931d15fa1dac97288d511ae212c4768b190cee3c5459f901705420b145718633166216f43a983c12b91405e1c4901726574fac576531d871e3ac456852ff8dfa1a82972c70916322cf42c88722a5b3041c13a52b587962bb4947d73915e94a3622d87a1090a3cf4940c4bb0972499e2c39744a48f59d434d52458eda19743cd5241860e0c24040844ca4671b34a994e9f80be3a7a669cbf319060c5c6694e9f80c2019474f4ec581ea1c84762520d8cca0982905c49306da482a902c789041d3ef67de927a901f045c10c880ea397131c29f924709c146b631d94ae825304940948628a34b10ac98d518781260e04ba5514786e60b7a897c6ab147944363558373248143fe3b8964713e200da87ec6ed065541fe19c855b0d1941e60758074a0e31c74834c5870f35416e2bb850ea0ab44dc23591aca02f10c4809c2eb060d40463d097430f353e3e26e86929f171d0c2f24f899f1207b40f38f2a9f133c7c0f790109efb3df477e4f7b9ef607a47c44f7d9f1607a47be4f7f9f1e3c140f48f7ea01307bc0f69016a00700fc0394ff78062058a7f5c03b01352d5e3198b569fc704740ba4fddad9e058a7eac11d039d3f4e22f820e9f9f508c1944fcb8432066453e4fc9866e0da41ca4fbda5020e527ddc6ab26ad3ec601d807299e31d6c3ac8cf08b53033c07185a89f1b04bc0c84455879211527c3c23903b53dce11e818e9e33022c0448f188fe70a0c19a87f29edf0dbc50b4f6d9dea3bbc9468ef296ef2ddc3198b749e5b065477b4f0981160da419a91ca9d8b0da41cd4ebb91021f62758c6fd0d3d3a8e5eb8abf04b22e6a5f1cbad0da62f8a750c107045e09ea57dd60f045e083255cc12b2e0d2a6e083827a9507063c0c680cf003e020a521c57d099e144251ed35f09e628d6008801723a128ae515825904a62ae2515cafb04a22e4a513c4d70d45286603080630801285ea5c94d4941f1bec90641a5834a27ce091818c93db08ec0c7497582b60fca346c9f3187a1a3461d86d10d9630d461b86770d460a844ba468d93e630f45078c2f0eb227b45f5868d18421b543678c35186e1be433b9641054249145fd97352e6d1a36619860f0d1a25d44f98c3d141e30bc5668c17228223d443a88f30f7a144c38f82592356126c1b68a170b9e04dc0d1803f01ea3e1c03a4a178b7a285a4bac9f3187a283c61789ed12ea2faa50bc63118611a364f68beb13e630f45078c2f0d1a30d437c86a7054225d68a088eb109625d2346c3b913da2fac4f98c3d0c1e2b345078c2f0d8e30dc8a088eb10961a345fd843105d60c1c1508975a4963022346c9f3187a1b1c4f68beb142e0aac152868d141e30bc0b689ed17d60f0c4f98c3d0eb225dc4ba9141286223a442a840106e60b6c41095af0b6a16dc3d64a1793da2fac4f9924d1879284e136845f2d2d283e30189f3187a308436b8c3b0d9e1c2461b4a0d85424932501c5690b3927ce4f98c3328a6280c21c8bfa94071844566945313da2fac3b0816d0892305c501846b1811280e1e191a5235527ce3028c2e93db27b461e89f3186a28343d18c3b0da6280a506c9ed187a27cc61a84450f061d9461b86c91407183461049f3888a0b144f983eb0f121e1c98e86a093e71d2c3a787830f0a1a824f6c9ed13e627ee162964293db27b461b49f3986a1b443848c3a93e31a0428386c293db1b1c3658c351876) (ReplayFast.packedGroup 6 0x39c78081071d16149c8378eff20da4dc2837c08d0ad21f6a836cf051e02041c74585270d7e3bc435482330f323be42fc8ee907f63bec8a391db26a117e627f850314921ad4354806d0bf20fd48a391e90f8601e403a81930072062c09796eca07f02dc1128ee90bfa2ae40c981a900f23a2a2fcc1910bf204b499d503983563bda80ec2f31ded3fbe0d98ef6835708547f78eed259a06ac0958eeb04423be4251933d01a2123a7f7c2171dd606ccb814f1fa712267278ec465014e084a40dc3bb0e72042c18744fd8d7e0e142c2881b09fa3c7428844fd89fa206c35f83850b0a142c78ec035091a0bba764c6351c3113f627e881b047e08ec35f876d1d8316ec98e4eab8df60ebca9945fba3ee082a2f4c5f10bd21d4a2fbc5f70bf64702748d4df061d206e35f881b2742180c5214e8f81e648c24a9c5ff0ea5206e35f85852e8a144426992f50f3e5d1435f94070c1e033cba286bf0b0a1444ba38023280e206c95683af23ed206eba286bf2e8e501c40d82f12559206eba286bf0b0a0e14288803505de1dbc3cd9747280e4ab435f83850b0a5d14288803505de08cc11e876f07ea501c2699469004600cc289871f0e660bdc1d782f908420f041e59765026e058c0f2881b12a63a3c0208e91033241b4981906e9d233f6c7fa8f0d1f8641fc7f74e8f84723b447478ea892a751fc766481b847208f428982151d223aac882881b12a604748f587f1100649c2755cb1f16362b849f78acc903740b480e8eab207e3c7c01f833910353a4611c8233047a144c7488e8f20723c749888ea89d1f5dac76b8ec11d9241fc747576b846608f402093031eb63fc4a4d906e9d233a4481b8ed11fde010493c576589a2173a7d2d7651f4a156c78057658ac2154c77f57478d7e0e142c28511006a0bbc3b7940709a651a401186fb0e5a598420283cb05a214bc18757458f3e4912b9cc36d11694c0e07b930314055c960cc8176903703c42ab85692e4a026a3f6c7ed1035280e2a98a02a643087c8b491ef102605d499081ceae4b49542ce5707802a13c2255c10f037e12ac119827aad7b042cba7569f961218dc586569799de18ec5b9549b8332526aae2c5bb2b893e161778308930b0c5c1c7905492c7023c048820b12c626147c25193a27e464c89b5437811e024ca1b4a73811e02447e94a49a1c229165398a490c622912539c6330c6e29ca982c08f01264c127c8cf9d1f223e5c7ca80fd0fe529d6231815f1219256e53a863512b54a4e047809325254aae01d92ab20f159de18b90549f33065c7cc54918a3e5242b3ac0d901aa43840e4c6050cbd071e0e381c923c53df63a786a29e433c847be56478cee1dac361564181ae03544a6848eaa0b1d2ca825633866a3bd2b11ceef0d223bea505c77314154d8e22e936294170bac361874f083d26164c28aa9062e282ab04c03500660f520a9c2bd02a54e7637d939cabdf117cb0155d788b63b1aae6c76b2bad57263168f870c4d2e16ae48d6d0c722e12ae4c6350c622e1a6dad5cd0c7218d46da558f98f2358c9268cdaaa8b18dc31d8b86aa87024c04a92f8aa5f1bf4a97554186c6040c8f6553388c20af41ae49c98da62722a92c10727f9541e16986b0a9f732f42ca8c96a9ab1b443658b40a9a3160431354cb822e089c0ba54bd8cb65be2a5cc6251159523e14082dca91b1d6c9139596a8eb1d041ed417182e22ce2a37c07728d74aac32345b98b7200628ead1d50d25515e1b582daa8a3290c3165449844a5bf2a17c0f72ea54dd63ad9374a83b062401882eea7d7168c39c53838ee6109a98ec6010c06436249bc3c511bb0c5c22c486fa1923fd41fd910083e710f4ad44171a63a237459b8709167a05c459f86d103e621bc3d08afd270610ac576875b0ef64fcc47887bb126e2b4489c855f163124de437878711ba2cdc3378709167a05c459f86d103e64e0c2158aed0eb6452415089370f422bf43bd88eb10be23d443a8af527cb11ac89b84950622563a9c1c8dd166e19bc3848b3d02e22cfc3688ae315ea1dfc47588e9109645c409b8a6f0b9e1d642dd8b2493c3029c1b2486f91ba2cdc3848b3d02e22cfc36881f313c210c421e886f15c5278646e8b370e122cf40b88b3f0da207cc49b938308562b8c4f08ad115c61e2c2328af515764eb43ac8b252a8a212c31a9171166204dc2e185cea75b19bc9c8c92f0ef54e0e57e8b3f15da11343ad877b0f1623ac230885f15a2529c57a41718e122cf446e8b3702e21b4c3068b0c82e34c7457a81f3088a2b8c4f48afd0f3a567457689370e122cf446e8171166d4ad6297850882e30f0cb3b8ad12cf20a9423586a9125a1e2c2328abb0c6a2cc430686050b7a2c3459292b50ec2215c43888d507fe5d9c24a872302e20e341c9858b23a107ce0f99453167d4dc62f69162a6571354310855083e707cc98ec71116754c6eb678036a56b212c946d5c122e121be3378aed26561d6c1e188eb11d2202c42595f683e7237459b866f0e122cf43688af503e62b8c4378aed26561d6c497c8eb14de23a2437c1f315c62bd446e8b370e122cf43b582eb125e1b4450b874d10dd285e20f842304765bac7ba818a925f1b4457a875110df173c09b891a89331e8422e848526c507ce0f98ad109322bb41e593ac893307cc568846115ea237459b866f0e122cf436889370d52))))) (q (q (q (ReplayFast.packedGroup 6 0x3a2cbe687cb108e3c14be18f030f8e017ca3f82f31dde5f3c40087ef11623bb41168471279e0e54a6483351dfa450c7794027af9e1fbca3f8215047608dca638ee9279e3bf40ba802727ad11c610a822f045a08c48f58ee91dd64f3c77c847108d605d404481d30c92485aa63c215047608dc11f8ee9279e531c78157cf8f865ef4be6cf052f765f2e9a88efaa8ff4074777947f2f7547ae117822d1dd247ac775547f85ba3a2c01f83f501ea01c43e187ef2f723bdc2068f051dd249e4458947f1dd55ee6118823b046e3bb4bdc8ee8af934cf477c57c78a4e03dcbe2c56d11695f0e11e823f04663ba44588eecaf835d9428457bf8bb613dabdec2dd1d155eeebda8ef491635ed445857b9a4be3baa458ce8b1df208540708ef506da3ef41fa88b09f7b3a2c77c849306da03cc80e8eef007e3ef419983351de60a548a1913506563bf435486ed26b23bfabdbd27b1ddd5ed617b8ef6916303cc24988b108f956b6bc29276804f0a54779828d1dde00b401397b50d7e400cad68efcaf6b174401a97b32f523bf2bd9c5850a210a5e1b48ef520060a5abbdc23b032158ce1b68ef5022215ec95153c58b2618ec12f52f7821a1cda90dc569098e14fa858c03905bb0bec77b40399e0a041c77881bd05ba3bf429790b1278a4ff4779802300723bbcb11828725ed0b7690d8f031df63bc47828a49020e019c3558517098a15cc279888b242a474c44e921f1de60e0416e8ee9045e1cdcba585811e023bfcbb58ef501fa54ce3908a0285bb3bc478286ab1df6145c262921b1e0615cc279888b23a6487c779888922d20b741fd8ef71df20c0418182311dde5dec77a42dd85ba004c2765499850e0dbc77d8eef2c46013419a953329320aba97bd0d90d52487c41088191dee0abc181963282ef4bdc0bb57b18a4a3beabd7c4c70d2d42c62c2810700ce024c78b83811df2039c39b8373045a3ba477583fb21621fdc8e994ab2f2942c685885d10a5e4f1401195f0aef70e04049810700ce461c780977b01cd5eb622881d285c3089403083fb1d66485c917923500260b82759c00d001e3aca9ecc08b050e4f62bd5c5ed1e055e9e10c821b2f4b3ba4bc0c4151df1400e04586bf1dfa019478280e901a6033c06880cb20063a2c08581072f223c047768ef50ad61c841b4833523920874bc08f02a0070a0c15086bf1dfa3c14074803f0a3e01d43e187c52006206477a83352c460aba801c1111e02400c2b593df8d7e3bf2801c10d1dda044478080e9019e00fc354808b20063bf49ef85d12f4a0dc477c86b70d7a5e9c77497a98bb65e8abd3c41503225ba609696e8af4b017c47c88911dd2085c10d8eeb1df210549de500382223c0401f8f050a4e5dbc35487c323d2400cb92c6bf1de1400e141836f05b517de8ed8074852f0424745803f021a3bb40888f0101d2034410c81992f4a3bc414b85690ad617dc77f8efd05de290c1fa85d100e24774b92429781d2042474581111e02043477697a51de2066410c803f0116034c06890031dfa0a5c17783f500e223e43e183710fde3be40bb840f082e1744b305003821a3bb40848e8b0332086402f81111e0203a428e8eb70bb6400c78187c72f160a663cc8ef8852f03a40848e8b02223c040868eed2f4a3bc414b8299006a034c2f485108bef15a42b5856d1dfe3bf478185f714855e96045819904320dbc47c929f0ada3be4bd1c7991e055e860c981992eeb0624774529786d20cd494b8fbca83b17442ed9774a413089c111821d1dd23bac7769209283a3a2abcfc883267a450c89a8efd0d5213dcbcec51f1e094a2e2b6928aaf3714ac78057999dee0bcc77757978db20cc2bcad07f1ddd5e4e00982daaf23019c08480e6af1f07940ed578d84360db4448578b81160dc490b5789817603142b585690ada3bf477f8f03012a290c933906d1de94a961b5836f1dea4a94779578780e25e160208efaaf073bdc2068ee8a437019c08381bd04663bec54d9783099a3bf478084c50ad614547828a490b0e039c1b38381070a3bcc90d8ef0af0714bc9dd85ed13d21852bc0c2150432085c7748eeb036217bc095818aaeff06c4936577d847a062abbdc28106d615ac07e85870b023c0c77f808d2ef63bb410e973927b15dee046856b00ca5d1cbbd888b242a474c90b82d9044e088c1fa8ee924123baabbdc4cb09e65ce63558f04a83b5d1c0328ef501fa00fc03a87c3110647a4a0e8ef106d60a0416c83f50b0e16047818eff282e191c11382230ba23ba49de8eeaa83b5d1c77a80fd007e01d43e188830ace5dec35485870b023c0c77f808d0c8e17442ed8ee9035a507455c84151dd63be41109738aef74a542c08efeaef3041c9f08e8b2e8e5dde01f976eaeeb064477455ada2ba56b2334c5730cd23c0abb9c4af1ded5dc600f93c4aedf03dc03a576d9dea5dae1818ef68b3f03f4390859eae8f145477d5533866a0e5aa50c40d1ded51fe1168eeca7df05f4210533d88123bda97ac0630fca474444b80170a814b3604594a0a55b3bcc9da8eeaa4e3070477b46698ade15ac77f8f01012a19a2918c62522f541fe1808ef68bf33c04354836b136a292403783890fb615ac2b68efd1e0601b48368eed0226457477c947b1dd208f42fe85f922c526d6001800f136941b635482330b0601b435f8ef11e0a0dac524871b26a6) (ReplayFast.packedGroup 6 0x50620d5c2290356102c77c4a3d843a4a2a433c041262511f6776821907ea03a40658ef5002e01bc0cc81131dee102477c9633092611f443387c705e65eda416c1990432045400293cf2f1e498234bc3711de51926112806105ae1f0c006889106e60db4bdd8ef08c5f1aa435f88cb1df916a601f852d85e23bba266c36b21623bb407c85850432018c29783950d52142c9d093bb09863bfc7818efb282e4fa443c94e31e090e561b580f904320a0416d8821104a474c43d88a3072a3c0c2b690930cca4b340468ef31dfe1bb48b1917b0ba2185c32543958b0a17b49b885091dfe3bec26186971e090b861bd923e82ff06b490740bf81160cd48e440279e0a009c2678efb099a3c047d2852124e22c22013c58325cd005e01380171e023bec2908f048073149c7824027802e3c0416b80270ada3c0c01c86491d1500e600b8f01004e15a477f856d1e0614b477e852f26e1009e1ca8e8b24e20e54745852d1dfa14bc00b8f0100723bb41708ef9047e3c0c33282d702fe02fc0138ef1042a038c06793fd01063bbc01182810a123bec8e88f050c5e16a2170c0171e020b5c0bf83951d1602fc01c8eed0a5a3bf40138ef100c6085407180cf06e61f8440982e11dd208f47818665105a098c0c9852f0be6142451dc023010520b6249976c85c3009c77880171e020b5c05f821506e64af205fc0171e020b5c2968efd004e3bc4071808d011202fc77f8eeb099e08d411b8ee91df20b842e892b4872b00e477680171e020b5c0138ef1072a0224001800d1dd608d411b8ee91df20664a7c9344872b00e477680171e020b5c0bf80271de2085432487db1e060dcc77c823b046e51fc7748eeb279e01e43e481eb264100e600b8f0105ae05fc0138ef1042a00e411682311d163bac77c808906e61f6a16bc0f701f60e520bfc6a90a5a3bf416b8e8b0a5e05fa317c52d1dfa133c0138ef106e60dbc77c8ef3046e08fca7245a9802e3c040138ef100c608540708eff1f4a131c2cd889d1136226443e889311221a5c29f836f06d63bbc36c8ef31dea0a3c1a2832a82ff42c4776852d1dfa005c78080271de2038c067850b0a1e4e8401184d10ba23bfc041808d27d2064c0bf8ee924063be411b823f1dd618bc781861f1b9d0b5e2d480271de20dcc16b8ef928fe4774bdc45a98d5214b477e82151df6010445a808b011a02247798eff1dd6290c9cf82372e8914b600b8f010a5a3ba41178eed01f615ac11a8eeb011208540138ef104763be41b985a91d161474bc288b48b53009c7788063002e3c042968ee9045e3bb407d856b046a3bac044821504763be41b99217246a48542d481b1105a0fd45418efb0ba222c628a93008b53005c780856b0a5a3ba411a8eeb011208540138ef100c608bc77680fb04763be41b99217242a22c2296c0171e0215ac0138ef100c608542968eed01f616a42ed8f03047e08e477c8eeb279e0dcc1fd8089242e47ec90a923503260664745882d1163144c78292d31df520b60138ef1019e4ff445845a9802e3c042968eed01f615ac0138ef100c608544168ef9046e3bac0448a3b0b52485c90a974709ed16a60138ef106d63bd400b8f010a5a3bb42b580fb1d6e16a251dc0272e723bc2416c0171e0214b4776856b01f6009c77883732e720b82296c0171e0215ac0138ef1007208b411982311d163bac7818ef901ee176c47240178a5a3bd400b85a9aed63a2a296c0171d1614c42d480171d1642c477680f9004e3bc41b58f0500c60854067871f20fe3bbc51e828121fa020cb11963f004628ec587910d108620fc91a889105b620b4354852d1df9443677680f9004e3bc41b588e707363be4127823704162eaa87ec027002e3a2c83f838903820c1a51ec71f1e0a588c0138ef11dde0a041c48307002e3a2c8588eed01f20dac78280cf1df6526402685171de63bf40e080830042008c29686a905b6208491a881910860abc4738333230a3be2458d4ef1ddd005e78280271de243f445880f31dda08bc77482331e0608c477c80171dfa03d477a80e3019e14ac8f5401787f61aac28f85db221a005c90948b1a1fa009c778821511623bf4355851f147a0dcc77c947f298e47768ee8078a8ff08c411d8eed03323ba2a02d4051de547ae39985aca1fb02ec3248f030ae63bf4458c52b2e1119260138ef1042a08f411f82331dd2192477c482d818e009c77886ab0ae60b7c781823d047e3ba41fd8ef88f5f14ac8b14649aa023bb2013c215004e3bb4858822d046608c47458eeb1e063be40448ef705ee0bcc7828ef51dde03d41b6803f0c923c04bd888b50ae615c477e8eff0d7e14ac9d046498a4e5f12013d7bd004e08540cc80f31dd23bdc11d8235047a0bcc17b8ef91dd63c0c7828eef1dea0db4044803f0c921ebc780882d1dfa147c2b988b4905b1afc29585f320b51ebe02f85270ada4562324c02703323ba477b840d05e63bbc01f82351dd6022417b8ef504763be41b6823d1e0603cc10a80e3019e1994780864929ee239c779871f226a450c2d686a91dfa144c2b987ae8c93210c3e380750a265c22013d7bb004e11c607c80f5072b3bb48588e8a804f5f3c10a80e11dee0bec1798e8b1e0a3bbc02f97cd2f861f2c7818847004e3be41b694171dfe0e54774822f1dda53dc4168ef306660a5487e43959dee0bec0138ef906da)) (q (ReplayFast.packedGroup 6 0x209e01985850a16144c0bb83f5025e3ba400b81991dee3bb477d804106ea1b0677883fb0bff3be4251929a86eb105489a8ef3011622d20bccefb2ea63a2a0bbc585025e3ba420a8033003e005c1ba85090a16174435485ff1e0205e474590b10d2e042c776808304320ba40c981771de105e63608ef50bfe3c0401983750a121744285812f1dd204542f68f03044e05e48b4882703323bb49f085a6904f11c435484150feb50d4b9246c18bfe3c04012802b002e1ae608882e08bff00cc1ba85092f560b5c01983750a161aa428485c70ba204bc7748415022a089c2b6922f01123acc7758ef102621ae21bac6c122d21f242978e8b0fea3bc41ba8ef50bfe3bea1bbc12f006215b478193d720060f4c918932b02690dd6015801706ea0ddc95188db104e3c023fac52f1d161b048b487c90fee474c289841511461fd477a80bb06e91fd628984150fea01d2451c2d50feb001c16c46c1825e3ba401986c1044e087c7818eeb026204cc2f6933b0a211b06289812f1dd2105408a8033004a05e40b985d10a221aa42978e8b033214ac7768f012f120b5cb9289b523f90dd60978ee900c2105408a803311460ddc1bc83751de23be4779822501161b0490b82d71e0214ac284850b0ba21aa480c87f52109228e0978ee9082a0454012802b002e039c46d979101d204347808e8b1dda066410c817323f645a400187c9007201ca41fd7b51de1209e2b48eff0d7e400c8ee4805821a3bb40cc91de8d83480491a817925ba42122ffd3511e090e6e4029235050e0c8e1fd82d8825f105408a8033025604b40978eeb01120e6c2ff837b070e0e041c28ef51df23bcc778847108a2018c41383231dfa49c478189531dfe43542b891e686470e6c1c28ef106460e047798287082a5ce416d432387360e14778806302563bac1c38ef907023bcc228828706f63bd423885ff01ca022420a81150066208491a92231006485c19181d30ade1b64360482787360e1477883811de60a1c1bd8ef508e20e1c77c80e502563bac097812d082a1aa499d8efd22c2209c16d46c18c2e154477f45ff873603440958eeb004a00ac11182211e06457477c439b8056009400b8eb701ce03a42ff8ef90d823bc4031812b1dd60224097812d082a00cc01887950f321d4c7818223221a3bfc2b894170c3e1f843f187e5107e228c8e988970c9e174490183311de64b3495386a907ea1c74247871f09220ea41cd8ef4a4071b6433f85412f66132c77e510d8dd2536275bceb70b0a3bf275bc6c11de249842b3806302563bac0448415022a161c2c08f031dfe088c30f84cb0fc21f948f78897039e18ec29e48458ace00c42c285870b023bf47818eff0c3e132c88645ff8d823bc4031812b1dd6022420a811500620884930884523de17fc2b385850b0e16043f28efd1e063bfc44b861f21aa132c22892030a8117fe42291ef24c204ac77582210d823bc4044812f025a105401885ff0d524cec77e91611de60cc475b86d90dda3c0c77f85730c3e4bd28b0c221082a0454019828708a24b3490f81d30ade208430b8eff2446154436c83229d6f0cc437592a48bff21148f7926102563bac11086c11de204bc0968115006600c475b85ff24723bfc945833122c23bcc30b97aca47300cc2ff926102563bac11086c11de204b40978eb7108a47bc08a803124720cc477984510c3a074a91cc0630db21e4c3a986eb247117fe930812b1dd6022420a82210d823bc40318033025a04bc75b87e5112e21148f7811500623c0c95a8eff0c3e43542288ef306621bac36c87530a82132c77e85ff2f654ad677594d92517018c36c86ed247348e47794eb7a5163c0c2b985711dfa3bfc4a9d7b31d6e254a945d2711dfa4a2c2b78efea5174ad43819648a4e317f4bd94845a4c204ac77582210d823bc40318089025e04b420a80330fc24a2c78188450ad615a477e8eff0bfa4cec5214845806604b4097812b1dd6088404484150d823bc403192610fc200ac01280170ace039c9458f03108a20940188f0127c24adc7768ef509260e6c38f92711dfa15bc77f92b50d52487ca498ef2a56b1c7437492a58f261d4a945c56d0ae63bf4938d33b2f364362930c0250056005c07482d701ce15ec78052038db20cc477946c1a942480a35cc6b90d821d4a901c12f025a00c435b82eea21b5e5c2a0441586ce1054018910d24061c44177523d9e024f840858eed1d16066428f8078a4074434bda8ef506da5f22801c03300624f5c35f86e907a65b9cbd94697804a00ac08592b88837106c0bc4415a21a0d9c08a8031200615ec2c285870b023c0477e8f031dfe480c17783f52e8e105477485db09da106e8b58646882b00c4886836724060bbc097841b082a3be4bac8696a4071c64801d10d06ce00940158031002e039c1988ef306d23bd48ee90032f3147761dd871c8d6f1adcb93510d9de20dac77a801700560d9c88697911d160dcc77c8025281e3bb407390fd1e020dbc77980c7017200cc0188331230a1bac1d8848f07a65b9c3cc90930e223c0c09797b31dd25da477e510d9de20dbc779836700621c5419850fd802e15ec95250938f2a1bac3a94fa58ada18fc00b94e1081648f4775818f025a171c2e885f30bea3bf43a9851d1f4a3bfc30f86471112228c3274fa5a47a00cc00b840b031e538475bc5810dd2) (q (ReplayFast.packedGroup 6 0xb8478181771dd600cc0468eff0afe0e6e312854886ff01848fd87e524ee0fd4446800905de1aa4465437d85c23c0c1ba81771dd6009c77e812f1dd2018420a80250056005c78093530af23bb4073821902163a2c0cc837d0ba2197c3128eff011a22443e1923d1e090df60138efd082a5e743ef4375804a00ac00b80e905ae039c2bc8f0085c305dc77582e106ea0fd4018837f1de20e0c177813302621ada1bac37f1de20b841c1812f1dd2089c0138efd0bb605dc77581330262105408a803109da1fe44469261245e022c04680111de63bfc27c86a92a420bbc37784170ea50b86012802b002e0b8477c839b004e3bf408a812f1dd20dd427687f9111a48041bf8ef1044e176c0bb8eeb0262018420a8031245e5e2c0088ef309f20df435482ef0ede10821cdc375004e3bf408a812f1dd213b43fc888d06fe3bc411385db082a0bdc1cd8ef509e211c4008922e86eb0dfc778812f1dd2089c0138efd0bb610541fa97b51dea3bdc23882fb05e60e6c7458eef007e01d43e68375116a2234354947887370bec782851f1d150dfe1bf8ef5025e3ba411380271dfa176c20a8115002e0dec9308479245e0e6c1fa83fb1dda500477c44798062022c0468ef329263bfa1cdc37f1dea0dec930812f1dd2089c0138efd0bb6105408a888703323cb41818e8a86ff04bc7748227004e3bf42ed837f1d1642c477694b11e090dfe238803106fe022c0468ef31dfe0e561c0949286ff04bc7748415044e3bdc0138efd0bb6045400b8887245e06641fa83fb0bfe3bb2174d35f146a13e20bbc2e902ee3bc40978ee9043e02240138efd082a0454012802b002e0dec930837f01ce5e4408681111d163bb478081990ad645fc8fd88db1e050dfe0978ee9043e02240138efd00c210542b385810b0e15ec3f28eff1e063c04446839485d304bc774821f0112009c77e8061082a3bd4238837f0fca223417485810b0e15ec77f8f031e020e5626585db2e8e13c2174cef508e204bc774821f082a0224030837f0fca22a40bb8ef105d23bdc1fd8ef907ea0e543cc8f03004e3bf40978ee90bb6087c01980170f1e193c30b861f1dfe1544372848f093a1e2a1bfc12f1dd205dc77882e907f63be4013837f1df90ba677a839502ee3bc40138efd025e3ba4012802b002e0ba477c839b0ace15ac33480e727c23a2c4688eec87373bd41748ef908e204bc774821f0112009c77e8415022a5ea491742e9872a11c40bb8ef1025e3ba410f8089004e3bf403084150062005c1cd926511ca0ba444985d10bb63bcc781884506621b643768eff0996533c2a0439b804e3bf40978ee9004a00ac00b85670ad6039c780810b27c23a2ca3d8eec872b11c40bb8ef1025e3ba410f80271dfa105408a803301ca0e1c1c08ef91de60fec228839b05d2074c2b786171dfe1c5c2a84177804a00ac00b817705c303a416b84711e020b8477a43798af2197a0bbc089025e3ba410f841500c207140bb83790fc245a40138efd022a00c400b838505de0fd41e9922f09da04d42e88f030b96595a1bcc0271dfa04bc7748025005600c400b85670ae615ac7818f01070a5d2c95b82ef01ce042c23e8e8a82ef0de47808177070649840978ee9043e02240138efd00c21054012802b002e15ec78280e7247a1f0c448837f8ae65e8a1bcc17707064984354812f1dd2087c04480271dfa018420a856b0fca2234782851b06ef5efcbd1417782ee3c12174c12f1dd2022410f8115082a47ec0c980610fc621ac9328803260e114496881e508f2124413b8eec82ef009c77e812f1dd200940158017070a49840bb85670ad6039c78093e1247a04440858eed0f863bd474587ef24be06641fa8fbc82ef0e1493086a9025e3ba410f8089004e3bf420a8ef705f64a1c74540278a165c941748e8b0a161aa40bb83f5025e3ba401983fb004e3be477b80b7044e086410f81691e063bb4775858309464ed4779921f23d21f0c03c851325cd009e0978ee902ee0fec77c84150a161aa4013837707ea005c77b8379261e3bd21bcc12f1dd205dc77b83fb1df20ba474580270a161aa420a8115006611c42c2837909463bb40cc943522d205d42e885090a2626d43ed43798a16105401386a9025e3ba40bb83fb1df20ddc1fa8017091d0dde1bc837f1dea3bcc23892cc85d305dc0978ee90a220b7400b850b004e04bc77490b11dda086417486971e020b5c3548ef706060c0477a8eef28da022477586bb0d6a465a174c6a906f20ba41bf8ef51de23bcc23893d8804f0ddc7458177025e3ba41ca80270a233be41fd82dd85ba3bc2013c3771d16159c012802b002e009c1c380e6804f01fc08580271e0215b4781439586ee3a2c8588eed0a161aa40978ee9003e064c2978f2d01060c0c17d830102163bd47788eef072a3c021bbc17707ea04bc7748031002e0ddc0cc8ef71dda4f5c360437786ee02ec06285670a161aa40978ee9082a045401980790a2614242e8817522d21fd21bbc56702ee04bc77485111e0215a42b68eff1e060ddc77888db87f60a62288c0330ace0454062812f1dd21f0c3f781750ba24c8a285c0330b0a142c288979a904f45a43e480768a2300cc2c285112f560b5c01985850a1604bc77482270ada209c2978e8a904f00cc2c2850b0a2614442e8812f1dd2105408a882702ea221c8b480031345) (ReplayFast.packedGroup 6 0x3a2c2388027002e10347798efb0082148c1be88b5136a1f0c046800f0d5247a477f93a114860b642be83f527a23be41fd8ee90c160622206c2d51e0200a416b80bf1de20dac0d78e8b08e2017c04592170f8e0e7677d837d8082148cbb742d58052001477e806d05ae02fc778836b035e3a2c238805f002e15dc7828a4901ce0e04779808b05aa0e7490b42d5800a3bf40368577002e292407383871df20e0477980bf1de20b541148221043610342898f031dd63bb495391db207d0b5677c82250452086c7748f031dda4bec384915a8053159c0028efd00da005c0148f030ada15c47808eff0a56481c9d0870b0b5900a60148ee9018a001477e82d708e206bc2f68efb05aa3c04295812f20da501a16ac1af1d1603140028efd05ae02fc77885690a463bfc1be8a428053001477e8027002e3fbc2f9818a800b009c00b82d5018a001401485d105bb3fbc0c5416987ea009c00b819302d25dd216ac1af1d160b5c23880bf1de20dacb9c82dd1e0900a6002806905aa15bc2b98eff00523c0a16ac2d7017e3bc41b5847105d100a620a8f010af2005c90393c905ae02fc77881af1d163c141c086ab1de6487c41491e9111a1f0c27a800905a9001620a8f0105ae02fc778836b035e3a2c2388ee91dee00a43548f051492147c16e88fd0ae63bfc781812f0836001477c94c322b900161fd9147104a47a48b487c32032001416a441b882a3c042e8849d095606fc10891cc80533ba420a8f0105ae02fc778836b035e3a2c00b8f050d56147c52988ff11fa23ec77f8f03025e00a4779921f23d21f0cbe54029a30e1bb40149648882b0b5c05f8ef106d606bc74584710a3a15acb9c9356881b089477483f5207102fe1c280be873b1f1cbe540bf817e3c040358017149248fa0d5c1ab1ded02fe03582d7035e3a2c00b8f051492149c073839d0b0a3bf405f85870b020bbc7818eff07ea1034bc185db0836191c002888d0f9a0d7a1cecf0527be1aa40d78e8b0a4e0b5c3908471002e161c2c087131e063bfc94a888b242a2234423889d0f9a23bc03c8eed032609ec2488ec5073a3bcc1999180835706ac1138ee886ef0104291930285af0b5c77a435f8a3a5dba16bc2d71e090b86bd08eec85af20fc16b8a49002e1aac77e837b06bd0b5e0d78e8b05ae01a4035806d1dd20b847788efd0a3e105422789e307f63be477b82fd1dde0a0401f80750f86220c8f482db018e0dda227c2d7035e3a2c0368efd0a3e01ac77882e107ea113c77782fd1ded10560d78e8b05ae01b477e851f00d63bc403482e12a0a10541fa877308460bf4777844fa91e00fc2fb44159dee0b5c20a80dd002e4c3a20ac1af1d1601ac778806d1dfa01a41708ee9004e005c77c976106e6089416e929f0ad6064cbd08ef71e023bb4257920e85bb147c9ab42d7949206bc74580170d720dec78080e705ae16142c08efd1dfe4a5444591d326b200fc77782f11de2487ca0241afaeda292403382dd1e02042c00b84150aee039c238838921623bb4013838507020e1c7788ef31df2124c83f8eef060e3db43f9917307ea0fec77481af0311105616e8f01021629248588eed00ce005c77e84150af6039c1c28381070e3bc47798ef9243e48d442194f72f2910560858f051492019c00b86ab1de20e1491f42dd85ba3c140138017089e3ba420a8479265a3bf223cc36b0ad6146c355859f113a485491a92fc889f0dac2388f0521623bb410c844f1dfa15ac28d912e889f3bdc18084cd1ddd105e2c0837b2f2110568588eed004e1994bbf8f02851b087477640bf8712160477f85871e065d1c265808d04fe019416b8567004e005c169828d052a3bbc7798369066a105405f87e3242e496c3908833242a4efc27884f30db650742ec85d30bb6231c774844f2f01105607280172412103611382292f490e6e01c85ed1df6290c0208eff1e0a5ed477a872126050dfe1bf97a707ea3bd42388017267a3be42498ef7081a3ba4bc3882d28490dfe0cc978286fb16241b584710d5241bc2fc8efe836706cc0c581890bd617d4b704375a8223baa17bc1ad03150b860798eed05c206fc77b42e185ae3c0400b80f31dda483c2388ef501e65dcc77642998dee0d92097ceed1d1606640978299017603140358177a53e3bc2097ca49002e04bc1bd92b6825f3bb47458ef5025e159c00b80e702ee3bc43cc847d1d1604bc0cc8fbd1e0905dea3d8298825f0e141c38ef128f63be2013c033004e3bf40bb8eeb025e159c2b9856f05c23c0a174d73905d10b861cd8efe825f0b84781812f08e20dd41bd8ef4825f04bc77482e11e0613b417b8ef905c25e8a17bc0271dfa04bc77482f71de20fec1be84792e72105417b91fd1de10df61be808b07023bca1bec2f71de204bc7748061082a485c91a8381254e3bca17bc38505c23c0c0bb8eeb026604c40978ee9082a0454018837505ee1adc23c82ef07ea13b491742f7825e3ba41bf816b06fa16241708f0306ea05dc77581330262009c77e8061082a00940158031002e1adc23c858705de224407387c30f321dbcb9f84211dde0bdc17d977902250dfe1708f0306ea05dc7758133026204bc7748415022a00c41bf8e8b21623bb410c86b708f20bbc1fa91fa86ff009c77e812f1dd20df41708f0306ea105408a8031082e0dfc276c225053112762bf94b8882f)))) (q (q (ReplayFast.packedGroup 6 0x16a493c40bd800a044478080291de2002477481af1d16005c7768199000e031c06180e90b5201c43e1864928e500e6a088f1d230900a677b800706e63be400280cd21fa3c040048ee9035e3a2c00b8eed0332031c06180e900523bbc01f927b0f921f3440988a11e0a149c3cc8f030cca23bc9e293128053001c1b582fd1de9005e0038005021a3bd41b68ef906d23bcc1b58ef1018e002477481af1d16003477e80170f865ea4bcf4017800a043477a800d1dfa001c1b58ef12ef25e62006c00706da3be41b48ef306d63bc499e9142800f0014066800700523bf400693e12f1215b4bd5400d800e06bc01c80050226003477f8eed00523bf40048ee91d16005c77880bd0f861fbc8f4852b22c64e842e886a92f26234a006c0091dd206bc2b8800c817b02f40c84017af32002477481af1d16066401c8ef5017a001407480d1002e49ec3e58847017e3bcca7b92971df102fe05e80070052450c77e4039800e03140048ee9000a03a40d78e8b022204347808eed0ada00e40cc8f031de21e6494f8ef8817b001c06280091dd2001407481af1d160fd405e8ef1100a001c1fa80bd1de202fc2b68f030b1200a477e8005019a06bc08985ed2f1102fe0048ee9000a06bc7458f0127c2044477688d11de902f600281af1d1600e478093e102220dfc776403980523bf40d78e8b0ada3c0c35f839a805300247748005035e15ac2b98f0127c200360978f02800f001c778802900123ba400280d1035e3a2c00b800d03323bdc7768409298900361468029000e3bc400680bf000900360048ee9000a03a406881af1d16009c00b808b011202f4001800d1de63bac038829528221f0c8c295210fde1bdc0b98f1d093e4b82003c02900123ba40d78e8b004e001c77780390f92204c77b81690922128c77682191d1e23e40f2808906e905a60d78e8b002e001c7778281000a03a4068802900721f0c8f482d907ea05a40bb8ef5252e3bcc16d80091dd206ac9da9455043e3baa0b4c0091dd2001c777828100721f0c8f482d91dee00a400280e9035e3a2c02f819902d23bb444884a302f100e60038eef035e3a2c01f80091dd20014074807100ea0664776803927c1001e0048ee9000a06bc745800703323bb49f082d50f860e7216ac029035e3a2c0048ee9000e3bdc0cc8eed09460014074805f23d205e44488169044e0b649538f0304fe3bcc8c28349069a4b8a0bcc08b0112003c7798eeb299a0b62003c02900123ba400280e9035e3a2c16a8491000e1f2416b88131dda0864747863904c5001e00280e9035e3a2c03881790006001a16bc4a31ded0b5601480091dd206ac00382272f450a360048ee9044e3c0c3cc802882f300140048ee904323bb49f080e9035e05e2003c1771dea0024774800501d2034c0d78e8b00be224490b91f1294a1f0c91a80070ba201e416d851309d61aa42878efc83570024774800501d206bc745808b011202f47798eeb299a477a0bbc02900123ba400280e9035e3a2c0868eed0432477c77b83f5094205dc0458089255905de0048ee9000a04347768219017f03a40d795ad1d1500a60048ee9000a03a40d78e8b1df208940148ef5021a3bb40cc81772f7600a600280e9035e3a2c02f80091dd23be411280bf11221f0c01481919df606bc7458041032102fe0148ef900123ba4001800f017e3bbc77d81910f8647a4191901d1de1064600280e9035e3a2c013801706fa01c49f082e0817f0e240d782a10612001477c8029017e3bb49f081af1d16022c7798011000603a489a8f050a4e01d43e188830c5d02fe0d78e8b01123bac00180091dd2009c00b81992f1e4d1a014cef900523bc477d80bf001a000c1fa80091dd2089400280e9035e3a2c0c88ef5022204347808eed0a460664a128072832302fc0448eeb01163bcc00683f500123ba400281af1d16009c00b819127c23bb4249978f24b1064600280e903221f2c4238f050e420e5c199914a832306bc1be8e8a817f0fd40048ee9044a001407481af1d16017c44892170f862034900839d00123ba41128005035e3a2c01380171e024f840888eed1dea497c2498eeb2f1e3a3a014c0091dd23be4112800501d206bc745929f07ea00247748ef9044a001407481af1d16066477693e11df601041be8523116a1f0c00791e905b10026004883f00520b5c05f8883000a00240888f01005217440d78e8b0a3a15acb9c84f6817f002441f87c3000a00240868eed02223c0401485d101d206bc74585f30bde3bf4781851d0ad6087403c81ab03260dcc77b8fa51df1002601482d700121f0c77a81911de20dac01485d12e7217bc05f8f028013009c00b80091fde0622004cef503223bc401485d107ea00242f78f0280130dac0d78e8b000a15cc0d5821d1dda4f84ba3835f1146002499888288357001407482e88323009c00b8fef2942062205fc5731106001407481af1d16017c27b84f90a3a00449f0828d112100a6013801705b900160028efd005202fc2c181ab1e0502fe0028efd005202fc77482251df2087c775809100da089c8ae8f02817f10340028efd00da02fc7788027002e06441fa82d50f8647a49538ef30126543216ac2d51e0206bc1ce8e8a881b00a40028efd081a3ba411397aa881b001416bc5f31df900a616a8f010052001477e806d05ae02fc778836b035e) (q (ReplayFast.packedGroup 6 0x18c431b8bb4a28f18dc5dd51438c7244be81c8465225e2cc431a8abaa25f119481c813f179244363198bb6a1fb40e42328b84a1b74be486ac5810a9142c6047835aa13f00ac0b1509785620afc01b5085892e21c4439884b11da4df283fd545170541e66bf86cb1af541beaa28d5920db18e45c1503f8c0a1194ade503988ca3fba810c6370c762f6a80ec46b08a9335eab78cd6a0335acc92696c29f534d2c8c781da9d4f1d3c34f48d1a04e40348108fa911a23a9a7f7c5c30f0e194c80c8fee97b354841ad4b0586e60dc4859488f911e36fc5ec824f16752b0e59e8b0504a62b0a80ccfd90c4d400e160963e9fdf170c32994f50eda1e6cabc8feb846e4d2a7f1cf351f9317bc9a693a89f7b170c32994f50eda4dec9a686011e6a1c44abe4fb18e961d44bab4fa5825a5dea7bec74b0ea25d627b7c60f0c0e57c21cbc595072d05663a885ce8297052c0ac8036931f043c4c7442d858a10b23a2c2170e890c8e1b983229edb03bc7e44f5588be57e277bc0311ded202611088089ea315bca0d4ef38a563bca79dc55324353cb6293977691a7044446948b18ad622c201cc1b90071105e04a841682ff08bc0bf42f7845e0bda0a9c44302a512662188498941f03ac7d843b38766283a78cc03b20f13a860d48ea093e31dc44f84f118aea4e8a2eec1e70bb93bd637d8ef49e0b14c427a4f038dea4c2a780c0871e31078e11a81e29dff1e9cb414efd851e5c5a328c5c30ca13bee1e996ea9df31d5ca6d4ef7803e5bca77ac45d2df53bce2bb92729d233a441864625820252a2146c62505193bc602c91ae9ddf087c7f14eed8ae2154c33294e72d5a23da775c3371fd53ba614791849dc30e04376936a9d8b14ac9744b039dc2442a560c15d029e53a2447c88f04a209645ce488f95822c0a322c645116914a644785289d771bec8a84eb788d628d2759c43110493a3e0b683749d17117c743c3b71d0b09bc26048258f4220921dec7a7077a39fe37c93ea9bef07143164ccb88ca4e72657ccaf199528d61e4919c944f0b9c175871c93c74f9c3bd48c1826e23024dac2eb2ad5268e3b28677290e57f4af9498f8af602f24a9c3892ab524cebb388c5918a44da47ec2b5099923ee33686c90d5d23e637e845d075655ea0bcc45d0f4e05e2472c757125e563246dc2a921a1211634a89331089234e2bd91ea919720843e891ad258d195632a96f0918f1dbcb7b48a3811648ea445c10d04f5221e0b6850a908b0f141ef483f984e18dc6104833a09a3f340cc8ec287070e0c177482d850e3dba217c463085d070e95f81c2905312141c348258d6a1e6a402c3cb1ea11fd613887da8fe70f2447047e38ad616723f0c04709be3aec04e47df855222ec42594750d290ea61d487a700f11af62f78ab88d6f0bac35e86b723820f523edc3b709811eae0ae96068f1f086412f47318e621cb43c5474583361eaa39fc5ef1ee51c4e3a794688e170b74344918b0042058a382c66d0eba1d12377c3c529391b6eba1974526f11b06363875724511afe3ae919110da1cfa35ac7a1250107860ed81e10472189a34bd3330a1119a606895a48c9f1dac3cd4649a5361e6a317c8850f8a13c405d80728c171a4403b946509c517fe2ba85488ba714642e945f98ae24f6a1afc35f0ad651822fbc20f00aa08322ecc05900ae08422e9d3550c8d16a606580d504f1060621b82e7090206022a0c6df287e114a296c3cb2e265762165d37f05964bfa288c12503b9142e09f819d2ce6467a27cd4fb196d001e0038e7f09f21b543678e7c89f339fc27c8e848a07020418744f98d1639fc74344f7808e03b40f493d5039d13d60dc96bc89db1bec78844cda6fe1a8a255c5930e45128637d82bf2ab1127e235824f26e911f62dd85bf2e6d11e634f963b26fd11c63d386fb07661ce2227c7070e0910b67be91c288371a8c353874f0f120fc220ac45b2729103622d898900b2263a0abc3cb085a055c1f7439d875a0c221cdc46504190dd63bf819d0f7a23ca174c461057a4692170c2e905c21c2472b83751bc653f439183978b22385a1c3c45b07962624214924f09710dfe5e4863b1c2d0dd63ac86031c7d0d36947830886930c5c86f42e98eae394a170c75705c2395c3848e5285c31d643ab875b0eaa1b4436b8e531bc638fc68e8e510a060baca1e42dd8066008c0b142d9812a15fca044027804e3d5479d83351e9d0b5e3c2878909710b567f88f9d032e3b4a14bc22d25b10a5659f863716450a3611c966e835f08e442d41ab961618c458641918e921d442104179876612e20bbc3c5055224dc18b950b03da0f7a0b9c46326e505a6a818a26825f521414240c58e9e1d1c20f40bf8ada08a444840bd870e503203cc45f097900e602893188053187c9594027804e436c19c909e804f0cec19b9096802f08dcb8c400d81f64c5a004c45b131d001e6fb93fb27f23822002c0291de25ed401383f500523bc40048ee9035e3a2c00b8eed0332001c063800501d23bd41b4800d1de63bf489a86a91e5e3bea013c0291de2002477481af1d16005c7768199000e00140748027017a3bd41b4836d001a3bcc77c8efd1e0a0a5428f807900721f0c94c8eea817b00a4778800700123ba400280bd1de60a5c29640bd817a3be40148ef100123ba40d78e8b002e3bb40cc800501d2009c14a80391dd6) (ReplayFast.packedGroup 6 0x564009806b00ce0c2418682a108625c8a12dc447002508263d3939a82b3004c0358067087a0c320a3c60f1d2503760098415058a0c1206dc15907e1031e0af8444817705b41e188a68027244c2ea825b01ba41ac00989350eae1df4475885f07ee036c05d84630856245c0af89192c1d02ee8358fb4802758d4301825b050a096406d906b019a09ec00983f701be017406385cf017608242de8146841301b403394711d6902ee05d80130baa244c12d842b24b2274a0a3c65f0bb6250205dc01307ee41ac258825b01b60334036806b00ce0a1413d825920a23ab40cb8f830176414c8278041098a0d7c2e880c782be017205dc0db20d6033413d806b00ce3ab40369051050a175406e84b120ae413c02084c501761f1443d89ab0d8e18dc27040bb81b641ac066827b00d6413c82b80671d5a12c406f8f1926a23c9c82582090e6a16aa009c06b00d2004c83580db019a243c13d8fae8027096c30c88ff0176031c48585e107ee0794258891d11d623cc42587bd033a00f403a87c30f8a47a48ec82df05b6004c1409597028d247606e85d52c6a45043018a6891ff242c2f085d520d6244c25880db019a01b4034890f04f63ee447f8fb305fa3eb4140891d228244fc909491da4c6096a487c61904b5242e12d861920d6036c066806900ce09ec74b45e184b6178430cc2590509178683580db019a01b403485e104f63ee22f0c6ab20d6036c066806904f63efa2ead63501ba41ac489825b01b60334036806b00d217542f0893d0c063a4c142827b14da10ac12c89eb02da3ebc48e8fb88bc358d42f089128bab178455343f7ac6a180cb1a860d025e41acb1a8e93122610ac14285d507ee096c142906b129e242c0b6825928562512222c15902e50d3637e915081bb41ac48980dd069a290422292548bc31114304434d850a180c06e906b1226017431b844514b9037606e870909621daca21834d1472180c533434d869a17843018a6a8bc31b443bf88f10f763c1a1a6c4b1146218642f08a3281bb12c4036806b00ce450447887bb01ba1c243b58a3f28861b0c51c866b2a921b441c4834c81bb244c8a088f510ea23c43dd88eb10961c243b59443121e11a406e8953054226c47838a070856492c4de49b193fe10ac92589b092a7096c035806712a53c1e03680670da25d7439140dd81ba036c2474953a36e0c22487c06b00da1dac361874d28861c24489825b228223c43dd877720d6019cbb0844d12a624e44989549071e0e249f8890e92a741ac4898777089a096c3ac806b00ce0a1412c85cf07d2254c184461b8aaa3c1a2dcc61b0b71496e2359711226d2aae232835c95431b2c5504925816e01ca489d6350c06036c83580cd04f62aaca29893d04b6249402e914107ae23ac489885f122e496c0af8463041a24660e2901d1231496e555906b050a18e4485506b8c1e58d2489c9130ede5132555caab03263ed6b1a8e938c060172555c19301b6033413d963528a6096c035806900ce3a4c835860302be0a1412c8fb524b629b40b685db13d62aac20e87972899496e034828504b23ed4033806b106649642ea841d289a11a43aa9376a4b30fec9f149498c722522309c15f08c6173c3a883ec8c13184c304805ca4ab181402e524f8df65d3291fc06b00d221ba4b8c66d0d8a1a4a12dc25b050920f613796c482ef22e4461922b107a214c0bb4305a47a111c033806b0c1e1844a1c84b12a5229044e68a39249a568c150830512e148f60ac93aaa4771d643ad89d2a473408436895baa46337d43698e7aa4535d0c41247f5888e1fd2531d2291dca298c895522f8de20e047e75229a9e651647715223a446350c2c98d50a447163c2ca8d60935318dc6a141c3a77a070a21fc15b087e26a2907c3c9078a31ba904c73f13da558a2c5c58b0e45470e8e18722a4071234ba24025806600948a1814d23493a261cd92be9bf337e4741956d1d1147f6048952c9e47021c0468f22a28b02448a291eb0a2147ee2b485570b36495404f51f18116021c0468f4a90cb44f42e7447f910a21ec27141d1844211fc2288865100607428f5c7530b97172c2e4803689ab1354b8951e7a97622128efc8bb119a3d1c2ac8ebe86430a1c1b78320a3bb089c4b34f999f323b2a4d4c4611351473e8a591cf083d40868108bbf0c7238a2544c5811511476e07e85212a65474e458935b26814276049950ea12b02249424f39a12a3ce419b909ca387154c36e51bfa1321de28ded55126ca58aa8d7c06700a24c6a8d6c23b0311461e933879aa2ff45ac7774071807a03cc0cd8070a2e7022c1b49216a2c304442d646c185521b0235acf3d090a10a435a514388564eda897c7510b7e1704b4d8172a1fb0a84925503f8d9219b47c75039864e1a1cb95429f8d0e0a7a5b4cb69207d2f3611c81de90bb11ac42e901c96d340e48978b6921fa2f3431c91bd0c6a0b825e6cb69225e43f48b8885311ea45842328bcd22861dfa5e6cb69225e43f48b8885311ea458481c84650efe46fc36b8631179a1c245e85161a07211948b0915b8c72456a8b0d03908ca4582886c635221945863018ba90c6a378a5b4d03908ca11845b4512fa0721184232912f16d14026b6e80370d0e3dd2792d0091e66079c79251438daa1b3c5ea89a717ad44be303912e8497092c24b512fa25e450c81c846522b7))) (q (ReplayFast.packedGroup 6 0xb966f786311bcd0996b358dec838337540aa8eb30e9216f42e082650b7e1d342d88607145a070400384af2be60b9448780a90e2237e4437866f19ae1114ad78e2084cb005cb6a82651d2d2616b458cae8d6b1c448a641c1945a1ad475985bd1932070471096b52d7d07065168eb30b7a1ad40e085bf0b8237540aa84652daa02a4487892788ca5b5405489ff05ca4e64a098327069e38843bf88f1124e37a20e0ca2d0d6a3acc0e08dd48ddf2a34b598d531c12380c1e290d0838316fc303850d0e9205540c985a50c5e1bbc0e0910f1f4244544c28ed7037a4afc00b498580961314a1787c510f6157c26f41c18e9205540df81c1002e261407080cf1bca47dc01080571f0926163a4971f1d3918be2e085bd02aa064c23296d50152243c13f8985041a49f481d81bd035a445c8878fa12212022408c8ed71fea3a7c26285db00961eb431749858b7e17042de874d0e925c7cb8080e101c61e6c2a487850e3a0c9c37844979bfa37ec6ca8de119ee32748a0846b11d623d442f8875092d21be6fd8d9519ee261461446ef8dde29ac7bc8d4d1c02365c67c8c2b193e11ac1c7886e94d729ac65146ef951a1bbcb598d529d673754756c1550b9d3a761068e978f0e1922749d1c11d0b0e141774de586f60efa35acd4b1bfa37ec6ca8cf70d6a327200bd08d0c92005c3cd4dd5ad3a37542dd86149bab173c0a7815d145a33f401b91c11462113457d4d5199325c3448d8e2095f70c2c57d830699fb05740a79609266658a430089cd12164a845b2c0e101c61c7257dc109010528b60af8a2c95835c0c57d4a2d945a173a257c4af1aa52a9e0af9142954b5c7c2e74aa39a96354cb458d4e9543582434b4a8d9946490c64f447d8e9a11f2536c3072f220c2a535c2a91859211674a8d53108a328a534d26f06aa0c22533c2372c41186653a815f05920adc0094497933a125c30c84948db71c3436d49998c62379247fc3b71331219647f8dd08027004c4324a5d80264272528c01323f929060099144947f004c9144a39802647aa2e5c0130b9528ce00990089463004c7784a2d802644ba503c013230d27fe00990968297004c0a549eb80262b024c7c013131d2096009882493c7004c95747ab80261eaa266c01309990b2e00982ca85b3004c16c49d3802653a24e6c0132d4d14b6009852c8753004c1d4444f8026113a36dc0130db526f600992068d73004c35c40bd802602f24d8c0132dd926ae009937e9333004c9584987802640424b2c01321fd2586009974292b3004cba548df8026237a4a9c01326f1253e009926688f3004c23c4949802650b2328c0130ca120160098804928b004cb71494180265b7249ec0131dfd24e6009969a926b004c78b4931802647fa495c0132815247e009940e8747004c1d1491d80264d7248cc01326a50536009814c922f004c8ae49138026454a073c01301cd00de0098036921f004c89e490b8d0a594a47fc6331bc523f6ad0966519ea4b5c64d48d78f3e4e92453c76d1fc521be24a87df10e120a6565959d071e0b7c2ea8ae88e6b19bc2a0c3170a811c16abe860089631dbc258463d879240742359431234e125c08e81eb039e200431e46b588d61d6c1e291b924221ee49ba81370c3307141c78243073630a2304c8530e0917863848dee8bab11ac97544b18026121475944af9a961b446a844a98ede20a2229c3172265111667e86d119fd105622d8414885b004c412848924525d44742441580261ad21fcc6371bc50fde31d86351b9d0f1e05980550b9d0c7e1bd8103077d0c1600985cb133200da16fcadf05522c3a16acb6505522eaa142c1590ea5096e31b8dd482b3004c964414780265ac206fc6f70f1503763b1879d2de21922066c01311f9026e327846908a61d0436f406dae36084a035c04506720a0c04d9253063d01a6a23954e80cf048c0c5405dadd2062a009c0132c6a5994304401b8ce648ca009c3050026006c21e814680370c140a3815900260eac00d80cd23ee017422f83b901be01b4035806900ce057c00483f32716084ca8284a5050a507c06e82d5125629440ac806b00d2096c43740dd81ba24f416f923f122d0c1602e8a410026117c0ac801b060a10f42578431095212c4a9489cd0eb60f0c8dd81372766084a182ca4102b2004c1dc80dd07120c1449c891f28b61b5c39488d711da1de43ad9439122d0c16258815901be004c1dc9161050a28fc1e384a5060a512a1e3ca4100ba01ac0348067083a27343ad83c71fd242f47658f9907f2065c0af91bb2a510f1e520806900d610744e6875b02b2004c1dc8a3f01be4584142838900da019c1e38fed1f9a3a747f8837301ee16347dd89e2878f0a14034806b083a27340ac8013077228fc06f916107f64314182c5931459017602e82850c062522097c6d12d69017606e805d151a04ba16fc0dd02b2004c1dc8939087a01ac03386d106160b14498412f81ba006c009843d019a05641d580ab00d204bc49e898712ca29b44f5816d1e1a026452e422b898a137a097d23b0efa23c43dd8013050a10b431c815900260ee41c489612a92256206ec013088e08ac06e812e84b70b1400983b904b60b7c550825b8d8e1b4455240dd84b6056c06e42df80260ee41628aa284b7183c12d801300d6019c2589529078e2734506830a82b30b7c0ac814685bf) (q (ReplayFast.packedGroup 6 0x30ac252860702b600a43cf8f4308c633c43c5877d11d6217c9cb970d0ffa4074ab281c5048609ac2764c2b95d22ad2125c24b094930a63b686530f35092e0c9802915d20994125886e98470c5cb3d424b974a1e7c75d824b0b76104c15492432d421c0c4678ba7120a1c2429a96bb1bfd2e9e38482e484971db460a8be9184e301c12c8631049630925d2c1930c29092e32994f504961e6a5d1c13712052ba60af94a2805300a4252488784a2221a56fd6310e452a8e2239362951b05b47fa4a4582b648f2503c5bb139924365d386331745229e3b589d30ea5211631c8df490572ea455a81c117491296252865b8c7618e46e84619ac0a123a257c6d1204112965d4863717450b2623085cf01b617042df82c9056e00da251c653114d0ec61cf83ad01cd09ce117818e8367034c071827281bb196c07340bb8f421294503402981ba06cc014845f017650a40a787a10f1617342518fd31056130425d87990ec61e8430c84af07621b9437f482b81ba11240d944a3805206cc05d815d01ba117c3d0878b27665aba05dc4a30c7e03742d281b30ec6181401480ad04de057c09b861108be59d4b4f8449104a28fc24285810cae20a46e68dcf19de32542d980ba905320a441585570aa63d5a415d1050ac23d62251c0dd0366558c251945290533d6c888855b220d1fa61b490b2805306cc06e845f0b9e16f42e08029041a42d4b809562805303740d9845f0b9e17042de806d0b7e2434302826f04ce0bdcb8d9685094612944b0879901ba184493785a50b02159c22f890d0f4218143c5849103ca161438a8e9f0dfe0ccc0548359069e00dc13f882900521fa407a80f721d91fa63f48f9b1f223e547cf8f971f3a0234415831b23b900a67698ed51d9e3b44766855300523aa23f4c117007a01d40cb87e890533a7c7f08ff31fe23f0c7d58fdb01fa088c78446198ec61e844c385810e2a1c64257918b232912be257879a887f1214b20896080db01b410841b381ba117c3d0878b03661bfc21f814f105221140e5876d08be1e845228619041e09bc1338a8d0f36196c38b80e6951b1c544b048458b761db40ae815f029e117c3d0878b011e02b49d9815900f21304abc848524d258243888799263920a606e95db087d18be22f84b0887f522430a8a2308be09b410687a10b9e16f42e0862e83971b9448241b3887e0554b4e843f02aa06cc06e845f0f421e2c37b81cb0b7a43844148653120a3cf467e95809053576c21f41cb887e17340e5462fae0242d43cd4355ac321e6a0e5c43f02aa06cc06e83550c2a0eac0e54619ae02491442d41cb829e03743d081cb1fa610b6b8080788397037424c80dd04ce09bc0a7815508be1e8495086190cb6072c4a6842c83970374133826f029e04dc22f87a10f161bdc0e580e707021c6c1ad8007054228c455196092ca619ac4228dfd1236327230cc6010b0a4f742f48987005a0f521aac43f01ba117c3d0878b011e02b40538355097a1304b149269297a2582257d37b2e0110fe06e845f0f421e2ca51826d0736084c1aa84bd09125c7c75641b381ba117c3d0878b0dee10fc0d9815f092f1854482842f8b0254520d9c15f01ba117c0d9821104265c6c30c95d6836703740af845f0f421e2c1ac9366835757dcad740dd8366184442e844503662854132842f03661bbc493860501ba06ac2de8999071e0aa42ea96a119ea2ba4439967c83571814493879d105218bc1c782a90baa1ff206ec1ab0ec61e7430285bd095e03720d5c60508ca249c0d58137151a125a317cc2717f2070461144af8b7a454437b84af038a135c31687532c125922257c62f095d26664cc8c26951b5b24533d0b50b9d06ae0d59171109221541e289a908d64ec48ce8dde935333d431b8cee93332fe461181c11595249e64d8c6715be07043028c968ddf26a46a440bb8ec202ea217c1b302be10bc30284630c22125cb6486ef10bb363431b8d928ddf071425789a90c5f18dc6778b0904b22172257cd49161a33d46ef846b203a50cc51a44978ec61e74ab18a670c9111f66a58d951bda33dc6f08b0f038311ac12c91a3146906ce52481b3145a07042578927000e18bc0aa8607092e11f42e7462f933237b20e0ca2d036609940e08ead0b7a42d4b9e85bd0dde16f40aa862f08ca0e6c6cf82431fbe11a493e81ad03211bbe3bf88e911d6181c67886ef193240643478a6f2e191bbe3bf88eb11763d1c34d82a10efe23d443a88eb10be1bbc2328c290c6e33bc6eb8d43151a3632614cd491b2633d46f88a8d8dee4f920e0c265145a06cc54685bd2e7a42d42de862f08ca5b2409b81c0951b28b40d985cf026e18543298d50933318543298998836706cc1328927924e48c431b8dda924f1b44222cdd90c6e37ca125c1c508d2092a0e0cc991236351c3188d48836728b40d98445038118be3bf88eb19321f7cb5f4445888a16f431786ef1c4118be2df85c10b7a055423296d50152243c49385bf0c0e143431744458c0e58a212dc25b1bdd07066fe8dfb1bda1dfc47887bb0956374a0d9ca2d04ca18542dd81c1088a06cc2e746ef88265ad441f41b3aa7218549a785bb2de204dc0ae81b3139a0f04377886f9bb618dc6fa46ef8efe23ac42583dd0827326c31b8c94836716ec3b786ef1e6a0a842098afb1fb206ca222c5bb19323884ae0891b2e19) (ReplayFast.packedGroup 6 0x1e2423c4b3396661e248d24c778d9e30d673986371c6930ae16382b5006d308652486a3083619ec33e882a845329241144c07894a2ee636b90208fff507c3ff85aa976304d409b95732b712ebea908308886719e4b6b417d8866120c0be841c9667571c524842b07960b1435083ef0cf620aa588cea3049e094c59c4aa78d9e263e5888b509227564c1b04805949226aca344471922619ec402417988e2263c0bc420987720822497c63b1959240e5cd87358c76368a012c735004a1e7c3818b3312062eb40bb8aa71d76180c4ca8e691cd6331c6bc8e430eae19cc4979140932b1b1c7388cc918aa35ec71282a913292eb636a952a92072ccc01287030e6a2eb455386030cb659b43cf8ebb0c6e39647078cab1ab630d438685bd2282240c475813710be54546fb89368cb71b1c3cf8ebb0c6e384461b8d5d0cb632b25d6c73502ee1b543678ba78c6e38b2599d5bb0d8e1cd45998b50971f462cb6b4b818c6e356a5b6c63916d92d465a88bd696e718dc58e4b518c763892599c735165b1b1c588c639228d2c2e2dd860095f353b42bf8af08cab1c2c7ee45f784ce117c0eb85f723ee3f4a2e1c5c30ca92bc62de901695d3243c3a942ed830e09020c1c773083e108417681831f012b4e137820c959712342458998956b16f43a94a6b8f125d024e6c90f136126662d085a301cd249e24580e6920f01541b248fd96d20d8a472c3cb0816062c09183ec9057058441548bd82a2274a39ac70900491b063608dba828316f439a4029ab22331a012c02500521b540bb40258c0600a436386d1004a050473948b78b0e3cf2443c4851e7a12dc40788718b0e0dec073402580521b54012817683431d449c08940804b183c01484af149218bc01486d10e2200946e086371b4d009601280290da20684422d6271999068601486d10342392473b8d7f0eb2450433783c5120623ac09b88e1272e16cc72b41a180521b4442281a110c718dc70946998d320c2a0d0c759228223ac47a884b10ea18c48d5846903420a84ab9924b026e4e5c6ba484595f22cb448181370c624e5c599482b82a200da407c431076e12da296cbcb0c662ee20a6c77305d610dc0a681570a5905361e9973a805300a42a086030052390cadd8e6d0d9639a40128cc7228223ac4258d7922e204dc9cb95ce804b1dcc7a18463079629248a1802508564694175814d083e108c4f89658805300a43fec6371c611d0e38d871901cd00a6add8aa7005256ec22f8a4909611cd6adb92da805300a40a0c7770c6e45d2014c7350d8256ec36b80290e320bac524814108d2123424580e72b2201fc3a182a106120e24081810d092a21c4439884b10be23b43be86370e7a0f7409b820b038a26746ad4743a7fe1ff41218259071e2bdc569922d08ca029caaf414182825642322c14f0025050636b80290c060502114ca310b9d05060a082290bc606868a088f30f7a1d64b4c82eb14920964aad8389061201bc03d81a1128205949c145e38c6e2c6a0a0c2eb0dae0a840a082298c6e383a0a0c759228255cc47588e911e623d442591910f7a21d41ed924b0e860f045008af7270609648c191ab02820594aad85e303420e3411486448ffb44ec24a47358dae183c01446c18c6e36821cec07f07391a6638c969905d61dcc03d807f1282107c211848b2629182609184228bc33becb7b41578586055a2a0cded0dae39b2285c5c5139911f6af08df087ef065440741f388b607ca125c1c529d905de0bb87631e2a092a16ad423065d09ae127850a8497092c01481772b425994b3487030c0a11f413582d50b7a150438483f68a83321c6c68d99182a0f141548317138e5a8441c88cf2a16156c9b043f78e06181413583f71332249c1e2863719de375c235873487ef309c6f78cf5241e37c4336838788d6150216ad5a12cca59a4381860504d61c2416a8d8f1b22321c6cb8ce5182a16cc1e286092b310b5630296692b420b5431887fd1bba070458542d5984e37bc6f18ddf0cda16cc47e426b9a7231dc6a48cd91a8a353c5788c070cde09640b6959925ae21442d8890684cb1964ab1823729d9092e014817704961e7c92785bd0df61c2475d87632cd20ebc38787030e725bbcbab9709020a3ea41ad939709ae56dc7ee424bab4259943cf8ebb0c0a092cb3483f7171e20ac5b9424b970231dc6a48cd91a8a221cb348af082ef05dc12588451761092e0bb8265185a354c6fe824b00521e7c22f93a51bb6381c1358ca314d60b544728cfe85ab0c5c16a87091c060f2422c81c50ebe0e1c6f585bd15690e1e18b866f289e14ec46795cb11790b56337886110c622dc41d88bf0d32542c2ad86e284cb092c144802882ef099412580290f3e1b043b78703090a12641c388e505aa18e46a48c270bc2326c6f8866d0d8e0aa40bb869485ab00a43cf824b0ede126424283870e121c0c5d78b51175a0b54363890d8eae4fda360c02904960994486828913521bbc36084130c6e568c6104ab5a9ea58a2486c24b148a2ba425248e5805212143cf845f0e624942360c3c90e12309c6f786c1193509ae5228ae8849721bc132824b04d600a43778413094a0b7c0aa9397174d196e1549099228113b61fb890c85bf19b4472424b84d6092c01482df15961e7c75d8ab50c762c2216fcb0f00520b7c9218709162109ae32d885d0496)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ac474885f10aa196c63b8cef132a390c59b8eb71b75196e38486db19c6009432d86370e261a346838da1294e38ba4c6c6db0f3e29248a7845f12c21cb449e46db8f3e1b6c59386f922aa2632593c709164e2cb4add4b27ab761b1c5a84865995e322c63d8bed294e31aa36dc09b0e1200945248c3517e61c3443286f928d20ef423c874d0e9e1d1cb1f86db12a6261c150825b04723dcc5d84aa78d8e2c9a432c0250e12026c5f98c35004a56ec49195b90d8e2a9c432472d8f3e1224133872d00f12636233898c99df35e43638d7a84b71d5c12d4ce38df22924a34963b0e9a58bc4d54ca1949228b264ec43d0c2531de0128d2b0d8e34a24e6c9cd124530d6040844717712fceb5b843d03e608c45dc808100fe09d25dcc3b9061e0c341c294de975b337c5d3c63719b52dd665782a9249a492c671492392462dd2576c24f15d92dd65ba863716f12196ad1868d0c6e2d62281c4470a0515066d0863b1731096e3ac875b1a2d026e04d854110ca096c36584448a8321945d38bad08ca15025d6cba7175a1be4af788652e6a58ec5dc8a490dde11f4ae380371dee367c11496be977300945248cef2b8e18cc01b8ef719e52eb64328176974f1294432c8650dae1b3c04d8c3490cb026c4328bad0d9e1b542329603174d2eb6432809b175a1be4af7963b2e6a1b3c0128a492b8e00dc77b8bb92bc62fcc62ec6330c6e394a5f9cc371b4608a46ae4bb9ac1a34aa5d6c6cf0daa026c5d3cba717592a9e3ad89e71671219604d8aa68a83580c0bb409b813605dc4fd854085770aec48745419772026c012854102ee19dc3b588650b7a2ad4b048ef707aa4704a8295f317a355f44824865994221920e1c44703851506a5685409773026c2524541813605da24bc497177e18cc5e844978c7618d470f42e59d0234d462e8d870452372204dc541134e1c2404d86d7004a0b9436b8709013600945fa8c770c6e38e461d82291b4d026e2a08c2117e6150438486d7004a29245dc84972c3a4cfc04d44978dae1c240128bf52c4e1d6c3bb95d1194204dc24b4c778c6e35825fac6371a192ee63848bb897e71c2436b8025088e40840e1c45f0c0e05541368213038608322a0c7090dae1b543fe854097031bfc8a74b7ba922520c76c85211dbd2b2e31d86351a05248e31c8922939b4934adc49238c76341246ecc1b1b8e0c5c6a04887acda39aa389cb811af11a9e69486371a0d19ee5bd863b1a0d0b9673b8dc11a5e315c1148d7e81371e846978c571cee35fcacb8317109e212441d88bf24560cf4978809b071211a438d80791eaa1c6411980e684530c5c8c941bb84ce248a094c1b7037612ea012c0251e060094a938025149219ec15a82c7121e04a42e7413585ea0c042114129804a0b9409a8a490cf60ad416386a7110e237461089cd1356053c23381370d3a08a438984690f161e440948aca939b292401282e50cf60ad416386a7184208a409a88dd091a122c2348887121e1dbc3a983c107a6250420784030b9e058c09b8bf32baa2734603877d11ea21d424a8389061a01fc29780e70a861eaa5f9c9cd2375237652480250cf60ad4163890f0ede23743a789ab2e7e048c2e748dd804a0b9409a8a490cf60ad416386a7110e243c61082290e261dbc34f87530f0a0f041e990710b9e058c06880e1026e09ec8fb9205038a0094114813505ca1c4c524867b056a0b1c3538c21110e0a844e691bb0efa32bc475883710be301c46e86cb17e6334c89948dd97ea23746424c07991e18dc64449cd8eb21d5c64c46a78cee5a644e6467b804a0b946108229026a1c4c52496430d46221c3a685cf026e1a9c234848b091a19ec03f807b01ce133433e812515f22b2eadc90211b3e1b2c58890848cf71a8c33d9643193a328a353c6a70f0a590c3b78c770f362016091977c8e271dbc52486f90e121e7c38787132c7e5cd4bd9966315962664b9f823d0f351f062d987c08cfb29240a784cc85cb04d4114817b8eee185209ac60f004a08a43bb8a49026a05ec16382b5121e58a4603417b8cfa009209ac76f14921be4b9982e52e6a571c4a08805121e052c0bd973f026a12349cb962903bd221e3b78a4908621e842428f3d110e41c41dc939b19e3246425b48878c5e10c406880e104ea221a66ad58306113276a9383bf01a6044499a42e58df21c34387879f086e1dbc524974910361d3c073848d27dd08a63018cd5004a1dbc11482e51666327266ac0250ede08a41728a490df21e7c901870d0e1e5ccc4f197352b8e039c01b8e7f030a2ccc66b95d485cb180c1724ca3861e10241844c778d461a9c3a7878518ed2ebe5d7835c994318dc3188dcf0dae387a63bc76f084e0b9c83842e5804a32842dd876f194633541508cf10f0a1a742e7813705ca194c66b84190f350b96ab9875705ca1b5c63b4cf1804a328465185bb19aa0b1c524869f1356173c0a78c0699af194c79a4cd5804a29242e78c07029e05742664ca38ede2924b1f94692e661d3c33d89ab21b20614a9e87992e7d32863b78025045319dcb6b85bb2c8608a417589f0993f332431b8cac96670b145994c9d993a1b2cb0f4c9d99421b3c66a4c21858a308264cce110c6e39125ebc6370c762f5a5ddcbbb0c72389264bce110c762f1259cc639167132560a784788cfb2924351874d0cf619f40a585ce990f) (ReplayFast.packedGroup 6 0xcb418340d78376291417281bb01ae3d0c0ad814d0b52258a172c1bb148a06ec06b82e50b42110c04d877911d623d442f88750726184c59643938c7218d431d83b285cb181c0ddc1bb177a06ec1e5877308560bac20f84230476035c17288e508c64082172c773079610ac175841f0846285c3408469013606141c9893b1452402c54b41bb9712035c0dd85a101361de447588e910be2154172861307d117964e98ae887d3179431c8b2c85cb06ec06b809b0b421de4474885511d6217c45d82e507d2179431c80c71659179659e8e491b82179469743e985420acc16183e928762aa448741bb8376035c488902108c65b62488c5bb01ae026c15082e51222250e1f285ce922357143358e94837706ec48843e987d2173a46ecb9d0c7236fa06bc9dd01ae23740bd8a49029b10ac0ad938d0566055c487814c91bb035c1e5969508560bac3b58423030a29241c9c9391285035e5c480d713ba0e4c49184430c250e4e0bb86a90886056c9cb83928b1718dc6dd43939b3e184c04d875b0ef223d443a88e910aa23c43dd88eb10be2e145e791932aca11ac80e97670b16022c18d831d092a085c1c991d081af035c4ee817a8e0b23c43dd964a81af181c06b876b087a253422d88250f421c6421f83b70982041c38248bd905624e41f94705929a22f41e785bb087a116c3b5830f1272141c5c640d781ae06ee2dd928281af27740bb809b122206ec00e80cb01ae03642d683bf01064454187859505422a1cb458a90837716ec3b581bb179e194c4828fc90e0906ee3b585bb05aa026c5ad874f079a23740dd866f0b761de447588cd0b9e20ac2838fa72e29237613b809b179619d486f907311ba0c5c12c8c5296b709dc2dd95c52b9a250c3358681054220ac1f68fef170a437c7d090731d2a0c5c0f88b5a928716ecae295cd07de1a0441549118b761dac4888bcf0ca63f245fa933b1615244604d8bf321c2250c6da8b85045211ac4bf900b12212fce2dd8bf317eb0f8c2e74bf38b765714ae686811056173a5f6c16d1f1646725f2c09b27e5277665089dc977b10f43b983cb05d6121420f48bd8ed6051c21e917927161d4c16188bc93bb27745c4c45b16a9051e21e845b0ea217042df814696ab1bfc506c7a10f152776307849f0ee60f2c175842b083e108c301823b00ba062c3a681510b9d250e4a1863913b9218e114901d08d655940f58b55146a2ab241acb891795127e04d877f11d623343548863124656ec5c888350b7a4e5c80b85352d76127a41ac75b01361dfc474885511d6217c5e7970d27ee19bcbb3901d232601343f9828706de132441a486381361dfc47588bb124656ec5c88f47093f577c5de8b3b093e35f20ddc75b124502963b587a1104a130438c83b7087d026e04d80a50d9600940dd86c39a5618dc68441bb8d86590c5f281bb0cee00945248a0d056a243c009814f10c52f9661086c3814a026c36880250d4d026e04d860f0d8528b672c95ce8d871b0c05286cb0da228b45f28a4b94962a062f18b3694971d6c3be88e9150218dc7078e2f195629345258bec95031d6c3be88e9198e2a045428e6b1c862fb61e1924d0516012409dc13b08012f96301809a945b292451680a50da21b0cadd4bcb966e18e455e4b8982da2f945ea8b990c6209645c48bca97cb18e431a8dbb1ca255d45c4d681272d19d65c486391af1100642a816d233a1004140837305b620843d686750b6a202a5c6c82509121e64af346c38d8630840dd9643054219dc012924d2baa16f49cb814f056a218e1ea87878ed61d4a36dc76b147117de06785f68d8702943658c2116fe327a052c09b0c1e0292273c7850f0e0d720a4c2c516a2110c1f783eb0292321a052c0a5004a2ec404d860309cd179675b8d7e89cf029436d884510c617942738b3d0d5b18dc59045e59cee18dc71c44e78eb61df44748855078605b420082d3051604dc8c888eb10962e3405295f70b9e56bc2f287490e9a1ab433784e70d8639f2431c8631c911b6e5248a2d0db52e360528025171a2ec65fa8d2e971b292436d8b5d014a21145bfc28b249a04dc15085cf0e9a1a8a5aec15f018e0aee2e782cf05752d463a7964e965b2dfc5f28b5d173e529c5c6452d8a5a18ec7644a0d858e590a0ddd5b90db61b2c50681ba964f1f749f64a0d931e0094b218a0d1245006600c888109c5244e3188bb68db70294810465b8eb21d6c68a45a18eb21d6c68d43b39a5e370431e8d7e837748e4052ca49014a06ec1d982c982be0b221d9c025014a1c2436d81bb814a1bec1d781bb0f3e1ce20ddc09b014a168c2d08913037611741d786fb0766196cb8b4913814a1bec489879f22a1244e04d85a3014a0ebc38486fb004a1ddc524900312260afc158890f15a6173c307918b0246049413b96cf0f261e5412083ba9227244c9209135070a0d6c1778021015d2b4e3078163002506ee52483bb12c206ea4cac75b0eae34ca4c6d24b2b2e3382489d241226a0d72250c4650152128236dc3af0df611847559135057a335232dc02105625d8a1d9c45d0df6244c1d943bb9492254a052c70d0db62924516809b131a01fc2d187090db6338c1dd86030c1e29ac067879f004a196c1378f5502261e5405289950b9a5c7c56949959d264b6c184498d8db6026c307898d0c06328432dc6db19c61c24012825b0efa)) (q (ReplayFast.packedGroup 6 0x3fd455e90de827304e4650813b048a026c36085a1180d091609d813902d6096c04d877911d6212c6e38245183e32845ba4245944a36cc04d877708ca0b244ee844d1fe904ee09c816b04b6026c3bc88eb10be1ddc122813b048e32842268ae90ce623a442a88eb10be026c56b89bb1d6e31fc5468631031a3dcca9c8c7c848f2bb46508af88277091409c817b02d6096c232971d05920924289809b0ef223cc3de88f1116623ac46688bb027619cc43186af15ae091c57295d3198e4e5c12c8ab0848f50ec7a39369009a57549cb8137048e0956571863715c104ee3bc88e90276168464f424d9c1e18dc721424981361de404d8adb0ce62b5c65b86371949091609c816b04b6026c3bc88f510ea23ac42f884b048a3284657893b2b2e28a462d4245827205ac12d809b0ef223ac425877708ca2774b8e824505921134657809b1fea05b45a38b4303563de2122cb2b1c8e0964ab28d6a827305ec0b5809b027209145c8825b0ef223c4459890304921abc24d867304ee23cc3de88f10f7623ac466877715ae093422685e520e509360b686730a260b1420d963f026e27cc8108e8f033e3ff439191c304b2219a124c2770eee2c44839844d058a2cb420d4245813604e43bb827707e2223c839844d058a106c09b88dd2aca10045c5413982f605ac12d809b0272095c12a88350a821de447888b30d5e218c28988f30f7a23a48c888eb119a22eca1d8f4726d20134124824d0ef223c445986af10c623cc3de8245026e4e5c6da424984922aca41acb930c76366a12ac257027205ec0b5825b01361de447987bd120620d412d877911e222cc35788630a2623cc3de88e910aa23ac46688bb28763d1c9b4804d04aa126e24d8abb0c6e2ada481c903178618dc5d9425791ba0fc444795651716100409b9397179d093631c8afc848b05b4747819f048a093445a424982da2e5cb268b95272e04dc747819f04ae092445a449b8c7618e458c42559d6e126c123c16d1d1e067c123825511691abe33984ef0d5d240e31d86391c19218e3398fd08803026c747863916750fc65e386391c8d04e60b5825b01361de44748855158e0fc409c89030ef223ac45d88cd11ea21d4200877911d22154475885f10c62afc24dc137272e2e12200cc431b622f145948e4d093650ea1f8c25b0ef223a41f8813b155e168449743f1978a32ec4058b28827305ac12d809b0ef223ac45d88e910aa2b1c5298461057a325c59c8b9b160228846e2943b1e8e01345ad813702720fc41e0840096b73a3c1288dbc9673026c0b58c97057a118406d8b2d826e2afe5888e8f16722afa57cc09b0b422192576cc41294e35a2574c09b0ef223a442a88eb10be2b6c09d85a113763adc641413b94a62d0409d8cd095cf1e7c75d4adb9976168472641d5831a063c09681d495b35cd42864ad791d6212c47495f72b5504ee926813b05152b1e7278b471b963adc6c5491392262ed255ec18d031e00c4070832a8937093cb46849a956304dc7474aaf96de16845ef4aa9973e09645ed47359d462c4439a42cb88c23b1c165816101b52a5e275910e8357493434781aa927324e4aba95231b75292e2c293dc907b117441e40eb81d63baa1bac0fb06e9279e53a8b5c93a708dc0ef49c18f4212a24bac0331ded258e0448f22927b10447d247ab8b9a1eaa0e3c089038d239602f93c68c17117c49e403f807e182a1afc51d06bd174e02085d290171d6c4f3478781f25e32006c21d00190dd610e920c85972704165401b8eba006a0b5c17b01ae1ddc226809b0efe23ac42588e512c607dc0b59643054225d4925958e82d7035c472817b12c607dc04d877f11d223ac0b583750d4e5ad43378bfd17ee0f663ac8a6e86eb1ddc22686a708ca5c743bf88eb117619bca1d877f11d6212c47495f706ea1d6440583c107b23e842e689eb0f0d0dd668086371a2505ae06b88e502f6258c3bb844d0136144c6768aef1a3234b412c863102d627ea0fbc777089a026c2898c6518d62b6463782590c6231b42de85cf02d741cc3bf88f30f7a079409b820303ee0dd40d18f5d2076059c0b58f192e52073a4b1c0d701361dfc475885f13a6269c5bf896310c9274e4e980d701361aa454b85a114952a5e1458a91826e27ea514d25b1b0924ee04d877f11d22154b5a893b183d27ee9cb95e293bb27cc56049d381ae274a4ddcac7294e2b6a4b1c777089a026caea9397026e27cc4b18ff50c6e26ea4e9c09b0eee1134aea9397026e27cc4b18ff50c6e32dc4ddc16d15c525d64d396432212157c2b2911524423d724b1c09b194a32245708e8f04b232a209dc04910aa0f0c50c813a92772b5c6028c451d6e304a26dc4db0ce21a4a49ccb99157a09645ea48e581ae026c3bb844d04ee41cc3bf88eb10962394b2182a12b72565c49148e5911e026c4728911ab7616844888ae716e209446744911922218e4576491196f2096455848e596c61796acf8aaf16d516863bf88eb1096127e33781aa85cb442488785152229035e06b82e508c7110c23082bd12e9108e1b28363073e0cc21f7c653120a0fa6abe8b0a8767578c7a38a2c87272bc42a580e3274e2be2196c76b0bc90b9606b82bd05ca10f48bc83ab193a0c3c7be87dd13750b9606b82bd018e269c174849e81af27ec06b41bb8ea217042df893907dd035e38480d6829b) (q (ReplayFast.packedGroup 6 0xbbe8bb830b079a0bba1e7c94d087a110422d89110a0e1a04ae283cf079a22f2488c94d07d610f4220845b0d0257141e783cd117a008c48882f112c9244621e84150b4a590c44743eb887a110422d8a4507d60fcc15989bb122127768b689d98f4213024ddc45b07e60b0c4a683ed128a141c1e7874b148a20943cc91ad16150fae1f5843d07ca0c3a1f5c15102c22534522843d0882116c1f58a070566244220ac3b9148a116c3d3843d097213041188275019610544ccc43d0e122ee2497c92f1d49259e37987388a17434c285803692b719fcae247edaa4a1fb22c9ce091bb6164c6fa493b96262c242c98b0c925f401c2918ffc92230c34748838311b9240e36d817690cf219c59e8591163105e60bc94628a87150c073486390c63b0a479c0ad06b5110652284410c2923763db84b6911f19a40bb46af928a1aba433c58f0b2a2c82432c5b902ed218e860851d218920d61c083288fdb06d41f9417993ae05e23edd0871e7e0ce485947b781a2038413a4345868a591237ec0d12ead1b6e5bd8a628b7316e436d85270a423b3236dced70a464422361c7b709b102ae8fa87db015519a6581866928fa3b4a140c2811196515a220c44128a51a063a786810d061abe41583ec8d331b345a046758b1e38f2334d1031d71043e08785aa8c7b0dec38e45b9a22a3b4c29291068aab05749cb446398ba386c3188e24880318741f3c913074718e431a8e168037100400d8e0c86c70d8c31d8b5686c72d4c31a8c30859f43844ad41f58ede07d2165c2eb0d3104861508340816702cc090892302aa0aee9cb824881670aec05995dc857702cc090815513f508a6049808f06c507d63cf879a83571bf423c4153a60a0e8c4f080e6818f19dc36d40b38356054c09085550136031c4f3815b05960aec16783e701663e847ae81f508c6551431b822916b1118e5c1822916a50aee09081ab018e056c0a987892ebd054e09081ab018e056c52482bb01b5031e04d8555035604840ad80c702a6118c33a82292332314a0a9c75b0ef623ac33793970b9e2e142d887f2818f026c3ad85550356031c2dc812102a606aa063c0c727ed187631d86330c6e2f221ffc0f700e506ae0d581212b721504aea41ab8aaa06ac09081930c3a1d6c04d877b11d623d443a885f07fe18e431d86350c7a35621ffc09b0d160ffc83f461d813604840c9855503561a2c0f283ff0c3a5c3232ecd550c6e359a1ffd48d0eb61dec475884b233e01241e188e910aa217c114846b203a464c1ff811d05060abc3f681448c3b026c2fdc75b0ef623ac42585e58bbe467a0d5c09b024206ac014809b024206ac3ad877b11d6212c8cf85a1826e4e5c51641ab8eb61dec475884b27e606acadc81550b4116e63898229233516862d093972ba9162e33791d48aab2e440908155272e367a2a7c5bd2dea53b2063c2a1018d15060aa93968937094460c441b8cee57121f8c24f155104e60ae814f135504860908923024204e41648249ac1a57aa0f8c36d12cd0486090824907e2223cab281f086bf13141af43f18272048416495e287d3462cabc4249824236fc31b8da483e32e2c31c8d7c8243048404d875b04921de447887bb03e2035c1f4813907e2180c81084a5131e5424b2587230aaa16546194121824207c4165c2c50595092609089d903e30fa409c809b0eee1134124875b0ef223ac42586030b4a56e42528277204244548cf90730b2a16440f88bb687e32e441f4c12118420fa4090813907e219dc3bb844d01361d6c3bc88eb10be212c2e895c507825824164854f2baa5c34889919f08d64074ab294310c3a403a1f8c3e901361d6c3bc88f510ea23ac42f884b03ca04e42e8860307e25c34aea83c908d64074ab29597233e50c424a80f90092403c31883f68803165439143e98272367c164c76d12ea170c482865303120fa2124d13f11d6212c3bb81390242113438486f92b8e1c3c17797330c060fc457d970d21fa5752090c1390492035c1648ca12b76026c3ad93f30c064fdc026913f11d623349b4866f117617440bb83f109b62e1489f88e910aa23ac42f875b079240748c9831d0fe6286409085b887e31db466b970329e90b266508b908493026c12482c907e22a0404d813904920b241f8875b0ef223ac425840104b218dcab28d5a880316ec66395c1233d0fc63ad877911d6212c45d8f47035605dc78d8ae119520964ab28c788593180c09c40dd8cba037212bd6bd0a323b5a124c1390136180c3ad877902ee092464485a11b41092647588bb1e36162a0fbc669123905ee05380e682d7266439c413b831e4ef44f980cf045e17ea09cc13902d6096c04d877911ea21d409d952702f627945778ced1a5a301412c86312982348c69b8639272e1be464a8b7c82f704e4491816b027204ec0bd8c2103ee096c361809b0ef223ac42595f711d219cca458a6f174e5b1a09dc139027634b431b8d0a827704ec09c8922848f2b2c5bb413b994204ec09c809b048e2d7c31c8c6e848f09dc3bb844d122241ca122cebf0aaa1c8a09dc1390d4e04e40b586c3013605ac12d877911d622ec7a38139119a04ec16f8ba71a0a1564b5d413b827207dc0bd413982d6096c04d877911d22154475885f0eee04e46109527089a2dfc6578865027626ec75b8c7f0c6e31e209dccaf15ba2f9c63a816d062e) (ReplayFast.packedGroup 6 0x5a448943a38fda540c0b483a2848b1fb4a81861d02d31e840b4843c83c309145eb41698b7a19dc3b58169156a3fac09881e10c9d10f60b4843d272d09a613482710c691fb6a8180b28fb3105492b80d106611efea81809a8f6b1b6c29981768d8726ac51c46af805a00bc34446818ede038424690708c6b550c24b45d9891a249a2e5c0cf2c29171e3b7842724da1e6a2a1d2a7244a0c82296d165266d12a62ec929c892f1c5c38a80e682a71bec0a944618eb60f243df443d96ca4e9a215cf0301350bb61c0940285cb039c06e848d05d9095e887910904ae0b921f4d51f0e390f8e0658082810332840404363a02e152cb2480e3274e18a21a4c4a91d050ba621e8036858b16544db42c38de21c5ca014081acca020215ec0dd2df10ace2e383e883bf1cfc32441619f123dec002415b8a763ffa0abc48f20e1020604095bc82a33dcc3cd40db83be08dc11c879a8103328404040d78cb25bc2040c0d705d2020405980db0dee50dc23082bd02c21054193882b0d020c442a140db81ae0af423080da8253219c49d40d781ae2ccc06b8081058a02ca06bc12902a21c0406b415187c60b0c0ab842b13aa22f40128151054214b4aee890d08c5055e16183e3079610ac0ab85cb05c61dbc8e789d5004a0544acd82f10c6a25441b1415188560f8c16183cb271a055c4ea8151092e1dbc8e780252bba5c341a4836282af0b0c1f1815b271a0acc0ab8a490025172e3b788c72316178221ec5cb087910ae3818128858704a404081bb8e0602ca094c12907960f8c161877305d6035c33f8753142e056c8da81bb0f123aba1e6c2590d850b3e04e87b50fb10b0e094876f07c6275401283cb079a10ac15082b3058618d43578025059d18d62de8ab5272e562480b442b879a0f8c09483cb13aa4e340a8815b092e0204012842a892f1dbc45e8ab515e2231c1719588879b125c1e682a102520f8c4ea80250fda0b3e167895512ba18d453b47ed8252009424b83cd05420b0c15983e313aa1dbc1e586af921e1d4c3358e950a59125e1e682a102521dbc1f189d5004a0f2c55a866b1d2a56ea1e6c1290ede0f8c4ea8025079602049c6816102a20f34215c77f11e21eec1b184972c9636d21e6d0e10d5d07ae33686b0825332842008ca10252056c9cb4129810202cc0f585bd025243843b5867f156a0f34415939683d702040f543e3810210ac059870319420f8a221c76d19ad0f8e21580810166110c43281eb0ed619fc55a83e3272d07ae05988bd172256ec12d877d0c2e1b6447a887511d22154475885f2042248c3f69565203a07ac3ff47edaa8a1fb245ec6030945219605987112b7622f44328db4917b1d5c231486586c6125c5c28865048d223e1e4846b28612196235968e8fff1d6cab283c9232611ac80e976728625a3c10b811d039e201c19047ed98123564b3e8af28d87093c5ac46518c6e366a1f6c3ed0ca209645ee46af82b22ad2328cb0707da2e822c9c1fd24ad150e5c8892323262e1227dc24107620c2226cd6931cc10efe1df8ac48977288c8d841e1aa3a0782162c2c52a0512a66c4831718bd121e99991672cc1116e4af85cb0c510cb673a86371c6d07ce19681f32232148488f432da2420cb4891443d8a8e136220ad54106b90fce898859287db09441278dc2877f2cfc1298b06865b145488e41f38a36145c88d41498c72385a0a3c0d1079d04a601984148157038406783be81031e8425481290a86253405582ef01021e8422d8149028e0af4b2f41478f42116c1f983ab2cbd04a622d843d0f4225340948e87028e56a43868960825310f4094845b0ed607cc15e80ab058a253417784bb17722d52094c43d03e60acc161894d08b61abc21e86130251051e22d87a103e60af405582c52cbd04a621e82ef08b625340f980ab09762094243814702520fb49cb874f0ca20cb44ee8bb90e390cb61db8a3f09f60cb2328c4ff065b1b0c2994129806610f422d894d05860b1415e82b30f420f941968bb92cbd02ae4a687a108b610f405587f50ca21d2c1f687950f4204a2055c43d0c2602aa328c715147d12ee3d0807f05fe27744b084b8815707cc15e845b0f4210f416186510e960fb405587ed058a0acc177894d15265994357876b0f421e548ba84bb097245b417f87ff0a66133c41447ed887a184c3f681f308b610f416186510e960fb4159894d2cca1abc3408bd28fdb07cc22d843d058619443a583ed058a0acc4a686af0d021dac3aa82a10ef223ac45d852d275e118a340c54715e1194621e845b129a07cc15982c30d5e051c34289430ea5150e1778081133110562a395c887e710f418743838b86150c32841f3887a26248bb83cd07e60ee40f983070e120e0a1f9c43d08b60fcc8bb874b1312253434082ef00fe2d443a884150f4220942438a3f09822774101938f079e1c5437f4681887a105418744418af6507a20ac43d08b60fcc0b083b7087a45dc3a7874b0ea226244a6845b05de251451f84fb0b021362177c43d05dd0f3e1ad83650dee5d5a177c3cf148a0bbc17f845b0fda27621f5cffd0a2a40121e7c2ef08b60fcc0da89d905de116c1f98051021206e404142ef993a270421e82ef082a0b142d2886485df110417783eb076e253421e845b07e645dc0b0874b128a141451f42ef887a0fac1d283cf082a0bbc16285a5111d)))) (q (q (ReplayFast.packedGroup 6 0x569c09196f68bf70c9c0e545f78126023c1b045b185d627c457d89410b6227fa2f2c0a90d4916c60c295a68a07024c858405b81520afc03d815d00b5132601883d105c65bda24fc84b10be1322182c2b1057e19144ff42bda4ba3c6208fc081023d072ea9c8304823f047c0e5835d01361bdc43241cb823e026c1ae89d1023e1b4442286d10396568c5d841cb83961a3212dc6912ab9070e3b685bb0579047e08f835d0386096c43286f70efe23ac42585030eb616c424f9171275a04dc9cb95e4893f1dfc475884b093e357a2d8cd59275a389a281c84b0a06336a12dc1c3023e096c1ae88650dee1dfc475884b0b621d6c2f286370bee45c49d68a908bef23c43dd88eb119a22ec6be866f23863d1a2f2c75b0bca4eb431b8e768bcb18dc6bf45b19096250c281d171057704dc15d44c9a2e223044ce41c38efe23ac08f87df0386212c604917107fb04dc9cb891083871dfc475811f0fbe070c3bf88eb0fbe212c31b85e52bd9072e31b8c56838718dc600411f8efe23ac45d835d10ca070c1d586f7195e19bca1d8f47039631a43ad804d0542219437b8333133e23a442a88eb0f42117c63c83c90fe616c426485cf02aa2b8428184bd08d211841fe811f2619140e09b8243015a3a3c1ad87ed1949072e12d835d10ca070c37b8caf0efe23ac45d8f470cde23c43dd88cd238621120e1c35d10ca096c34586ff0bf631a40e18ae1134221943bf88e910aa31e4aea85f70396140c65245fb84b61dfc493835d11d2215443281c30d161bfc433894d2baa18dc2fb81cb15c632dc281ca3508d2140c1db84968a071e847aa849689b718dc653420da4d25384106425b86ba117c1dc8ae710ca2a4c26d870d0a0610fc03f87090f321e5449b937b0c06096c3bc88eb11e222ec46688b30bf61f7c48845fb995e19bca1d967b0542334ca8383088a072194396894d0c15136e345835d08be2b9c5498a130eee05dc486870904921d6c3bc88eb117657543ef84db1e3630dc16f8c0889b7318481f8c38895f2da446b4247a91a091a21ecb61062e2d321aec081027a0a844e6413d827a0f9cadd41e18fb2108a0a4c2eb0d1104f604081e1027a0094adc906f1376050c0a4891283c3020409e80252b7241bc30e81438bbe246a09ec35d095e050c09e808101661b64adc96b512462e44b59875b03c1050e1ae84af027a0204adc86370c76248c5c896b30eb60aaca4a906f08d64dd43dc814308c10d761ae843d0d8e1c245dd443d92461d6c09e8b91010256e41ae80b30db25accb5a81e18ef623ac474885f03c221547bc893320dd0d7609e80b3010256e431b863b12462e441ae86c70e122f5a1aec75b0db25ad43bd88eb11d2217c42a8b872ece0b7c46241e190961a3c53795f711c20f0c66d414381f20fda09ec3e72b761e8421e845d027a037c04d413d93b210f409e84990c72248c2fd8912827b10f41d584990f420f9c0f086a913b20d745db8d050eb6525c4058779028604f40b888eb11d2140c55188bb10be21540bb846909b658dc6ac882d25e10d7621e89d90932248c2fd861c83c310f422e84990f4227641ae89d503c22c645db882b1a09275622389d483c31dfc47588f1119a1eec0f080df2bb927769cb8d6c86bb10f424c86fb06b910f621e809b0da21c0c810443d93b227744ec877f11d61f7c21e49dd8c6e27724eac3ab13aa0c3c18387dd17b1278647588f1119a1eec8e149dd93ba5ad461949dd8c725ad45a949d9810256e24eac45d07561bdcac249c188620bac4da96cb2ef90d761d5845d2a622c9c1ae4383876e0e944a680e6805f00bc1c149138c3a244a066c021019926ee318910c936f1d4452049ab8ec22fb20c1c3d303051eae0a787aa8d6f020435b4999810249021acc35914d1263e04092da92cb03ec51e460b8e1a182a33ec15d0cf90c164af8304819b00b4066403f8a4a00fa27bc21709ed257613884b692772a3c31b8a54926f3edc340d609211d0f9eb21801b8d02006a062c0f123f5006ea8180810f7e03143bf801b070a24ec1f3401b818a1efc3bf88f10f7622cc47588cd2a0622f449b95dd2042006c30784a4818b0314233c0812006119cb0147d980aa1f6245ec8bd07ce22f430e493b91d6233447887bb126f57740f0c1e12041006e00d898e925316cc74c40c5818a1a063518a4902731d3409c85ce8a171e8428540c5818a590cb1f950302d2020449b87a11e7a22dc3408385125124de30780c5aa0605a406287a1090a1dbc1bd83b92c8641c2352c01f02ba01b2285c76f20e10e161229396818b05a4062893b20250b5e28580370ea2141c30040c59276540c0b489370f4212143b7907105ae0e1406286a4926f24ec49b4955ad965df420e493b886205a249bc6f90f4e206cb7748258ca63cf2266c4850ede20920b4d50301663b9c26682490f7e0204266950302d224ec2aa80b308be2eb43bf88eb1096217c8b88137253a07144aa86371a1624dc5fd49559a5a24dc60049438c6e337a49dcc69124f18dc63744cdaa0613343df80810eb657541e1877b11d6578c42596432bee522c2314911ad5657b2266c1690aaa540c0598975129a1332486c2c90c29219e31b8c7e90cb117c506482b827e525a3ffc10906c91fb63b69758887b2d6431d8c3287471644b188c9a848b0b741c94169ac7e09143f695030746) (q (ReplayFast.packedGroup 6 0x1bc1218a690222431406792150f8e283c0c9883303363e4c03385d1116242fa062c7212191030e08180ff0619002e863800b018a430c26780c31e7e040c4e940c3a18e002c06290c3099e030c761810913a742dc1b48a3a8187030c08890c50ada29a40748a8f216e043482689d31f26066c0f792f3141d2a3e5348075113a2a0e3e38f1893a70444862856d14d203a44e987cd11422a0a4e9c06f14d2033c5478a0e818b0444862856d14d2033c062889d11361f1c44987d113a642dc081810d02123cfc8268ec30aae52dc5078f93151f064c41985f300cd274e08890c506da0da485e8a8f1e7e42fca7392ef0c2e187c0f289d320452a3e8598111218a03fc76190c91e5a421c1a58ee8818b29a408890c501d2166c2ab8f3f0206031485b400b82224314863856d14d2002c79f80ff0206040485b80c51d86017c8268111218a15b453480e911322a3c84a81931066408c2f98ab8951f017c44e88990f8e0034001807280eb29a408880c52189002e08890c5218e15b453480e9010e002c7e68061044e2244547400b82224314863856d14d203a406980d10196002c826810725ee3b0c85b803b00ea1f34517c8a1018b167c864400b810e044486290c70ada29a40688a2f0ba22a4443b800d00be00040058ec3021242dc55090c30aae031429f833306760cdc36c908726d642ca550c05f1d8601fc8b14a9194d2044486280e9151f2264541c59b14c7158485f4a2fa18e08740438111218a15b453480e9145e2244b4488990c2e166c2ab8a62945f29a402f8ec300fe17cc5174a8180c23f3253bcf931452430a534c111218a432429090be94c7455c8614a55a18a4304522c51b219129068118fcd03621af251ec1b11f9928ee54490b29473147c8644a358a4a4322514c1e503d2408c092942082230444b904a25843a086c8638a218f3242f2402c1931066066c2f788051f2524568268ec31066066c9508f9282fb10c40be433d867a245441c4a19804a5ad22fdd4ff0cce46a2054c6f708ca0d9495d80a90bf51efe15087be84a3094456145ad821616b2212c9410849285e31a871c8e5b1cb4305492f81e647823e7c4c70ab617e43e7809c87d724bc50b83eb200d285e28b851b1ff524be80290010a423fe2139c3f502da06960c98513034a2444286905b0066063449741a58326401413981a5150642047d1819b1dc5284e37d8aaa819b00c406647b9991e33341c78bf08bd317a449145fd996618dc66745c580423fda134c79904d110ce048891684d3111ca6e418189321bd433c95430102060417c87750866540c61585c5142648ba0c0c1810dea550c21885fd04d21ee20c0d54308620602509d5430dea540caab8c2a87530ea413780e68fb346848b84435886a1f62506c79d0699282e18b8fc122e10b0616083e6940f373431b8dde93ff0a841f349fb8d1605da4f3c3e702ed0f8e00e83e2859b0b3415c803693cb1d1c3a797312e5906660cc942e93ab0194046856f242d0fc61b594aa84a32aa412883f11b81077e3b1879d0e7e077cab14985ad6626124e6c9eb0b9d270608f80b293771be434f49b5851e5b94b82495d851e0204168495595421422057c09b0ef5015e02b80af020a4f3499285aa92870344067848e83bf08ec0ef48f78ad2154c47b47e38a2a1f8a07ec0fd2582472249bc87729cd15ce3f788830bb615ccb8394c889530104039942f01e6414a1abc3570951249e11882332ac5248e99997b290cf28ac5924213ad9a49ca108c21310ce08422a4d08f0a91244eb66954c9223143c28680d314750b8e1b582e28c130b740b189410c112436a29861490570f4c8c747a59836599c629414dae0a0532264c76f090a255479e42f980f60be4210c43109990be6218882a85c7232ca5540bba44e0f8203dc2f9017601ec218876f090a1f642648ad305c60f4c091842085c701ec00982e3032317842e740bb88621dbc2428f3d0fb222dc24c87a507ea24341db80bb11fe08e411e81910b9e57a448880251fea41cc76b903b29363d72488c4310fb256f2486c4310ede121479e84990fb222dc3d284b7115a050433445e18e921782334c13d2b790be6218876f090a3cf445b817712aa2704287890d05f2234c334490d88621dbc2428f3d12aa0b9c4e088b70a1e05dc3ec84b70466246496c866891af00c400f82d0918b43042b990c691830bc41b0469f82721a7a162cba9058a2f6a433c22d111520b64ff835a899b1c3c26684851e7a0ee46788a6a90571dbc2668485116e1e2423c85fd1d4e571c00f96cb147219e451347d988be13322fec8b71e7a12143ec88ad047a5cbc4e1417d9e7a12143b7817d0bf90ce619c90d68f07324412c8ae48d331a6458747698ed21e0c3c28f0e849f093c5e1480fab6a0b4230ec7730c39202e31c92de8fdb117426644838906061c20e45fd936a282c2fe89c08fbf061c119819127251ee624287b9101e125a3ecc8b70cbe3cf23dcc6591e790ac61e882b08dff57fc73c429f87a20b8c8b29423053d1a26b008e7a8bc31d343a885e085d34e5c0ae814f02b20ba2294c4dd0a5240fa33ac3d302461a22322c591248d05f6175817d090a19143a143f387e639ec33a8e08882b508c20a42b1856240e2352c65701cd1a2617595a68303060424288b70f42491447f895d01cd1916138880e8c3b) (ReplayFast.packedGroup 6 0x218a00ad0c121664794bc58015242a3a6c278400d846a408c044823b217a038402a808f218e087409183f507a20f2c4a0818702c6130c0f2845b001a42cc582845100ce359430f90c3099e43044628e9b0f65019e228808910d20742006d5610651002e02a808f0e9e1d2c06188330246064c48a805d08220f441e584250ba217cc85e81630986430446287ab1d3613c490a978b072a42ca000c0cb019e002c3a580d3209a000479f80ff1d8600340f280670326066c48a8f9307960154304406780023cfc07f8ec300be040c85b8067218e034c826821d0222431433280bf0ada002c53480e9019e49fc3e187c90f9a204c45093cb04c623bc811838d212900360008f3f020642dc03390c701a6413408890c50cca15b4534800d145e2052006c0011e7e031408190b701fe019c86380d3209a087408890c50cca002c07480cf06ea097c2498193217a104448a400180ce431c069904d02224314332856d14d203a404380750b36226c44c889f0fa2204c04b8375013a0004022803b001a421c76182ff216e0e2c0504097821a3e4c069904d017e033c0f281e9012d043608890c500ce431c069904d0cca15b453480e903de0432069c0cf01a2034c48e8f3f00ce431c15e853c817f019c00587510c2e18a405f81e50016033c9a540bf824e02fa098c12d0be60bda093c067057902fe0748111218a29a403390c70ada02fc79f810da17e04262b0969125dd041e13e864c817f04448628067218e15b400580e9019e03fc08181011d8642dc826805f0cca031408390bd096e124c1b68375101a286c05f4107825a087449e84110ba2062432581931152205412f40c58222431403390c70202413433280ff01d23f34419878f10221f1c1bb4067801629a408890c5018a019c8268563217e09747618107095201043e187c510021f44098902302124bbc53e83991e7d042606285cb02de3cfc033904d0262408c0f38f9300aa002c09390bf04ba041c0868a6902223b0c25487c310ee042486280cb0c2e539c86184cf128a3dbc0b14131a17e29a4088806704ba041c76184a90f8621dc084800b218a033c09881dd2a3a0d7a0b7d0bf14d20444033825d020e3b0c25487c310ee0424826800b218a033c0f4816f2046430c09881dd04c3185ca73425d8212019c826800b019e03fc79f825d03d24d2c8114109a17e019c8268a6902224314130902309ee042407f90b71e7e011c2b08799217a12dc249836d142236348f9856b0c4314bc86044f784c2408c0f290bf00160314033904d0ac629a408890c51d86041c254804126221f0c53e8f3f10020e6608190b70926172c85e8617127a073c08e8fcc84c3079485f800b018a019c82685630e961d445348111218a03a406882611d86041c02f84a926221f1c79f8103021a029c85b8fcf211642cc861856922e509860f2825da17e002c0628067209a158c3a7874b0222431407480cf021203fc85b8f3f008e158497784f70faa1f5c40988470f3242f4249836d04c209741cc81930b1a017454092188ac7086c10c90bd127a3f320b7c1ef02dd14463a29022820f019c062800b0e9e1d2c067819300ba20ca033d0bf019e0344069891d1e7e041c76180cb125642dc005806706660cec19b908721660a441944067822243142b0806686bf185c1af44f780161d2c3a880d106660cdc27b435fa9ce430a062c35f018a17b486040c5a17e03fc79f8047022243142b085d11162221444987d101890d7e2e890bf0222431476185ed218201041af44f79f9e42ca1bbcec314d249fa0b7ca291f25031607f8f3f020e4134a5b8f9301d2033c04e837703ca07a430b80978a22408a005c00b0222431404b90c100ca15ac0b78f3f09ee42fc2b08a21020e413408490b7010e29a408890c501d20db410d80c5252113864fd84e089ef05bc79f809721823b0c27b8111218a15ac53480e90ac63c622fcc5d11161158e01d87c50f9a1f44450809d0aaf18e42cd44f782de01d479f437781d2033ca5b809d1ea229da0b7c00b14d203fc0808ec3209a030c93f800b0202413408190b70f96211c0b788e7144105be08190b702220314862410d8202413407f8ec302224314860856b00ca29a407480d301a2010479780730d521f0c3e687c710ee2284086871f0f321c7485e86d904365e2c79d90b30dda430a086c111218a220c45885d10202413408190b70ad6019453480e91406430c146902301121e1c51040c3a09a20147614097812e030c79f409781a6002c2f68097216e0434826816f0f2659820b7d0bf022243142b090c90016033c99d86bb0b96514c38887990c2e188c04d841f204638547c68d0f09ee05bc7e64097801642fc08890c5012e034c86485ed07121c842ab852f1d86044c45683772186290c310933a8aaf4ee435d86968017002c15ec111218a431c332904d020e0434186406794d20af4464400ba18e002c86080c31e7e019c826853d820e3b0c01d8111218a15b4534931300eb044453190c480cf021c0328111218a15b453480e9043a01d44b2921700ce3b0c08480c5216d01d608890c50ada29a42b18ec3021242dc1b490b300ea227444d921511261f444e990c30996155c32385f90a7a176c811861703c63f324e9c111218a298ca579087051e0e522b1c111218a15b453480e900ce22742b1859a80cf))) (q (ReplayFast.packedGroup 6 0x1940068589001641340c9800103ca080c0fc8f93204604640508ec310c603dc0cb8fcd045e09ec05f90bf098a030c86380c509e217440c8818e818b022444292151006485c0e783670c3e24742c090c2818717bc264873e817f002c8268193000208bc13d82230442431c85e84850e7d02860c9805321820194006800b209a080c7c980bf01423f3485f84c5009e07e4811821f011249bc289856b0232006205fc00d009e002c826805301564ecc25640aba1924134860856b00ca42dc0fc90230112081c10187210156129c85e822106da03f2055c357060d02860058ea12099014e006819300a614bc9374053801a002c8268053013f02b47c94097960a5f1a029cec3001641340cb8fcd0be60bdc01997b30326002c8268ec3032e3f3411785f3031e42fc09882f70066014c006808f000214040c1806b923e0c32029c18f0bc2148c28693c102ed003685f800d002b1484864400d9e7e1584023801500a6003403580952186131c26f406b9d861584023800b209a00ac1be93130f8a1f4431c92ee801b00547618f3f11020032029c0151d8642dc79f8a830ac21f4c44a88c9295e0ccc19b908721660a3c77083810656430c36c921a802b3cfc00a805300a2421c7c990c90d221584023806b10fa1392035c00b209a064c3e992ef03ca07b414b902280770bdc7e64015801641348648a4903260004041801500563cfc17f90870ac200ec43e94e3098a188201dc56101e21f4c44e855725dd00ae2b6894f218d00568648f3f0ac203c4005904d0326000485b83070e420054811822d0056167444d87d125de079413a402b8ad615a42b690c12186422c86340158e4229242b080f1001641340c98001002a476c2ce90c30ace15b405e90c7217a0b643db838103ca202485940158ac2011c078889d113621f43e8809f06660cdc859895d0d161392005c1930002002c76180151f9a06547c9803900a23c1486090bf218a131428a808101f600ec811806b1e7e07a4015406b802a3f340c981951f26002c7618051000242fc78290c5007243042628515010203ec01d9023023a02242b5821900c20066864800123ee006486490b7060e1c8407e834b0fd1006617f9413210e42cc02686910506006201dc12502c607940fe8f3f005715843f04015a192064c00a82350122002c76180010056431429886b92d7100ae07d8ab90ba208d499c86bd218242fc86388c50a2e22c43329215113a167c2cd90b70aa6105c861401580163b0c0c98001204600547c981e7023200ec015801f010614c429790c501f60174033d0c100ca15ac000823d122e297485e91e521650176000803b003e020c29790c10a6243142b580fb0a2642fc8118f9303ce090c863866502123cfc74487dc807742fc8118f930232079c10b808924da431c01d85130a6214bc86290c92182231407d8665149201940848f3f0102180c0c5818d05f208ec85e915923ca42dc859834703ea02aa01dd26d218e3e4c00090bf0096408c0f3824327fa49bc0418f3f0416008c07687cf21864324843926d217e1a4401d818b031a458c07185e12182536428b9503175500ee02585d10be6430446284c50a2e11fc980401580163b0c0c9800100a2048c04180150c065df200ad0c70246064c0058ec300a200040408083026e0594301818d0c1a43242988025033e43143fd8665118e212c9c38cce8017090c0c9806f033620cc7c981230186431c00580150be64c7c0c58ab90c3a038c8118a430a1e42fc861852b0c3e3bb48624015801601bc12180c3218e066c7c98833024603cc0c990c10076408c02e801529da42fc74d8041098a02040b182dd00aa3cfc0f487cf0fc2158486185ff2189005611d81e501c20354863821d024603cc00a88c7031900560378e9b217e42f481188c52182048c02f85d10bd617d403a8f3f00aa0054142975680bb01bc12180c3118a43040cd8f931066048c07981930316174485f8e9b00824d54980403b80de090c06188c50016431c10e819b1f2620cc09180f30326000411a85931e7e5e3c55c85eb0ba25c0c11a90c1024601bc01d805d2186019c05f90bf0c8e156c89640678ba21dd404890c100ce0164238898f217e3a6c19991e72601017655c85eb2e061dd411a80910246423c518805d00cf4cbc0ed405d810e2ae42e8823500be000405f90bf2602221490a87d1242e4bbc1b389bd2189002e03782430186431c10e819b1f2620cc09180f300be064c00087510e961d3c0058f3f010e00ec05083f508220f441e590bd217e02fc03590c1118a017403390230122078c9a6823515724d3c01789bd0ba20e5451890c50fb6474a033c03b218e087407981e90f9e019c861405d81c20d9c02e92170ba248549804067a17a431c02f8097072a42cc582806680d7048c2f9818b1572035481181e90f9e430c2678a31210e0e5403590b2817f42fc01d806f0a263a6c29185f322c643149768ab921860b7481181e50f9d02860058f3f00de090c061819b1f2620cc091819313e64c7c2e890c1118a3a6c04bd0bf00eb131495584f0801b1f3478c400b80de090c06190c7043a066c7c98833024603cc02f819300020154005823b046a408c00689f3263e47b446290c10ba2022485e8055011e079400a829b006e130c03a84f1242a485c1b69415216d01d600085132cb6) (q (ReplayFast.packedGroup 6 0x3b0c95f87dd00be006401c828d0735019e02990c500324134333800b00a6431485f942f0f92204c2b5806500be006482680fb012a00e47c98001021a039c1b38067051a408a033c089042e079c497405f8032413402990c501f600e47c9800b218e087433294d300bb42fc0058811101a1f1c075942f1d860174860852f22c5017640680eb0056002c85f88110f8e50bc7619215218e006482680391162048c0888573007701747e6402ba17e144c28a91632181006600080771e7e00642ba85ab005603842ba80950e5e1cac22794bf2b16152a015c0190aea49cc2898ef3218242fc04a80391f26002c00082d911be1cdc86388c520463f342ed81190306532200cd0bf012a002c00090c5018a0064761805f01ee50bc3e188010076019c860857d099e432405b8fcd0056039c16c8a51042a08c48639023284e42f42b69095160a11d437681d30c2e1542015c00100160254862801900ce43042be80b71f9a42fc761942f0f8e03848628ec301ee017c000806b217a0894186802b12625e2c85940b782121cda033c00b217e0064761942f0f8e03dc02f80c50002019c7e681ad025608bc0c79023011202dc1118221218e42f424582d8816f15ac04a8001242e0d9c2c080e680cf15ac062803b001642fc00c8ec3285e1f0c3f787c701ee017c00094c9218e0a3416c902306ce022410f9216807700e47c98115022e00ea00cc1bd000201dc79f804f010614bc860856b217e13140328513012a00e47c991ed0c4a079481180890232006405b8223043e431c0338fcc81e3000402780391f2642fc025800b23da18940f293292045031685f800b01d61f0ca178ec3037a0312075c5d1217e220c3f788b1218217b409890c6818b174403b8f3f217e00e47c9800b009e49bc289852f21820194262856b0c4a408c0448119018a00647e682230bde431a03bc039291200e47c98077204607b40b2809f01d6144c8b18e9a81d700e47c98077204607b40b2809f1d86025400588e3066603aa04fc1bd0a62027c30a4077a17e00e47c9800b02563f3408b849d218e01dc3d790c1118a53242ed87f9111a4c0428b90c880ef04ac7e6849d218e089c01c8f93022e018404390bf0096002c00090c501e206342b690c10afa458c52885130a5e0d9c8e38076831b14542b5818ba992176c0c1c7f9111a4c02095c12b05ed05fe01c8f93045e08d4288904c82df51ac0394165a18a00e47c98043001642fc98892ef1d861f4c90a87eb028a00e47c9811702323f3481181b126722ae42fc90c0826300e47c9800b0ba217cca658fcc81d700e47c9902303da3b0c01e805f023202240058001217e4c4486285751d8a16ac8608e9b098a238c50787c30f8a20043d487d104fe03ac0e781cd0c2e0c4cb168707065242ca075c0391f2607b400082230442431c85e857f126a247c075412980024ba4b6d897a824f00e47c997550fe21f442ae94b680e300e40388f92824717442ed811115723f32088c5db1479043601c8f93001608f411982391f9a413481181e70f1d04261bd830c81fb07943ee40f5a85e4a2447b40ed8102058a075d0b301d642da020c57900822924030800b000203cc10c8fcb24ea1f0c40088910f320d9c85e80e708da08e49e9902280ef3b0c005807681ab161c07340d38b060a3411c90c304c2197a062d17f116101d60dc974e807f2c6c59186c7163900e603a803f218a02fc01f90c5217e00e400580c50c0e06e47618041285e1f1443d822b09be430426391632185031601f90c5217e00e400580012e9e3b0c020942f0f8a21ec4fd84e48073000428a8523218200e4761407580ea42fc01f90c50016183c301855f162901d601f90c50016174403a860f0c1a02fc59187590efa23ac425800b0c1a183c59190bf026e4324040809b004a2b847818aeb04b62c6a05fc55f217d01d685f803f218a002c0008075218200e48b18ec32186148c020942f0aa6131c05f4075a17e00fc86280010a2a131403a8155034e06dc0dc92571f9a41347618f3f008206642b080bf9ee21f1203ac00b00022c2430a81290ac23cfc02a9257199647da01fc0012dbe42fc02990c3098e002c782860f0c1a3b0c864803f210e02fc7818074817f430c005809b16462d2c2ad853b1e7e2cd49bd865700ad01d686490c30e061c448ba830d0ab64c2479f4053801600042ba85a7219216ac306860f0e06026c14a400d96522a9c597400b80a63cfc05f8ec3001a4314005904d032600040628275239a08bc8638fcd01a6144c29590c1118a42fc2ed807481a7002c82680010326003486280c52e1209d2062c00b209a003486280bf018a0814a3b844106190316005904d017e3b0c7c981971f9a08bc00690c5061a030e52486b8817f003486281930a623c14050d4a3013f12ec2d24053801a431400096df013e014c984830a80a70034862800b209a014c1018f93013e3b0c77985130326065c7e6817f018623140fc9023017e08bc01e8089011e42dc07a88b506ce256204fc00d218a064ca784053801641340c9800104ea1f74761800b209a08bc04f8fcc801b028402990c100ca0034005904d0326000413a8277042a08b411982310922408c86390bd0112031440f92c3066607c485b40c5801641340008193014209d41178fcd001a3b0c04fc197013d028602990c10ad6) (ReplayFast.packedGroup 6 0x42f432180968083005476190bf146a012c863804100723e4c00a8ec3007a00ec00588270261012e02085ed0075010601d8053217e0054761803b0032430c00585770b0643148638523285e03d450387c30c8224da00ac041218a00ec015904d0032002c29781bd24de42fc414801516110106015904d0072522404f403b8056413401c803b009601040d48531014101067618e8d00723e4c01e80410032430c860800b28dd012e02090c10032430c01c8f930016431452a8647111a1f340258ec3007a0ffa025c04b03ca059479f802b209a295400c90c300824304323888523b203c2025c02b209a00ec1178001035a09d2020c5d10056413401d822f035a063c015904d0002132413d403ba18200ac82680011f9a010401d85d10bb6431c11981bd239a09ec0f2804b011e013c8af90c5129e02aa025c02b209a00e479f809f02c900ee020803b00723e4c7e681170032430c86084cb0ade0194015904d011a015c323804b0fe2224c3e88f510a7e185c36c805d218e187c811805f03ca07e479f8043013a03bc05187ad216e0ccc13f83152c1642ca02fc02b209a08b4289977103b90176860801921863f3401d804b0fe2224c7a886170fee21ac3e8880300564134000823314ba42cc02f805d0f3242f40338bcd2045019e1b88491043e114423d405f83ca019c02f902280cf0794015904d00723e4c04881f9129e3cfc85b804301de027202fc02b209a08cc0008a5d216600e47c98117260e288202ec02b209a08cc0008278809743047e680391f26045c00580010095015e01c8f93022e002c000888922d2012ea648eef2892431c8118433217901067e690c10032430c01c8f9300163b0c01e804b1d360104323404b9d8600ec7e690c10ba2176c8638a390056413411980391f2600f400c90c32182002c02590c501ee01cc3e1887700d63d42025c02b209a08cc0008579077616aa01dc0391f263f3408b8019218643042b7802b209a002c00080bf218a42fc2ad8f3f011e00ec74d818b218e15e448c85ab00ae0e9a020c889111a45a43e689252df900ee01591d7209900ae85f803b00be3cfc01590c50cca00648618571043a002c2a980f51d86005407d859b113e204c07e825e807700ac10e8019218600e47c9800b217e012c01d80410a2614c42958ec3218203cc03987c713a9010601c8f93217e012c01580192186002c02e90230232079c30f804102890176b84803915490106a5a85dc8077017476180410a6200042e8803b21824bb40118083036204a47e6403b805618fc01c81230bb6044401d405d817200e47c990bf009600ac00580710a2601cc3e1852b218215cc7e6805d00ce030c85b4071a17e28d402085d1007242fc015807121825d949764071801600e47c9804b017201cc3e183670032430c2b880011e5e15cc3548fcd00ba42dc033857b0e66285c0bb40678032430c11a890102fd010605c80391f2642fc02580192186002c0208fcd00ce3b0c038807721823a6c0b740778be628d4503407180723e4c85f804b0032430c01585710016144c03987c311064c0429590c080cf14c40208fcd00ba234c85b405d80020db41b490bd2166024c96740418182006486190bf098e00e47c9804b00560874046800b022e5d543d880411d86049c79f8067216e0da402e90b3060e0d2c4da4067809e0bfc843828300cd0176000857b264d01068b487c900e100ae863802b218201740208a452189010602090c680bb01748634067a82642ca02fc0391f2607bc0b240418002010202ec00100ba01062bc80410b4d017600c90c3005643042b784cb008242fc02e889b0f8a017c27980650486023400590c5095203ec2a98a031d86019c932821704322902033c71f0d5200e47c9804b0032430c1b385870e3a1b640bb868b2395017e0208019218600ac86084cb110a017601c8f9300960064861800100ba5b6c862405d90f6154c27040418056430400c90c300723e4c28980410ba217bc32380671f9901062898019218600ac860856f00ca023401c8f930016000485f805d0af214c476190c901e649d452487c3144a22441b380e7047208f48118fcd03ce010202ec02b217e006486190c50aa603ec28990c1219214cc02e90230472017c3f1889b1126539c035c6172cad017e52480010e4221c485b405d9492006486190c50aa603ec01c8f930096132c2b78065011a002c000811903ce059479f805f23b6017485b908706f6245cbd78691217a21e48e591e50f521b64859827f068e0caa02fc1e7042e03ec44f88130cce097a02ec0192186476c17f90b680570064861808d00723e4c00585ed217e012c263802b218a03ec2b4855300ba144c2978ec3219250bca3387c30f9a1a4440088771142421c29f80d323b61b6481190b7068a046410b92cb24ee239418c90b280bb17b42c180538a12134401c85ce805717b42c1852b2f81006601c8f93003241340158f3f03de014c0b2402b8032413485f80391f26002c0008053218a03ec01580e30ace15fc863805d043a199412f81e503ce1f748f690231d86007ca1781dd0f86185c083402b80a6431400c904d217e00e47c9805f005617442f685ef21823f342b585152602019e8b597548057017c02990c50032413401c8f930056019c860915722c6422c30b852f20461d14761406780ce))))) (q (q (q (ReplayFast.packedGroup 6 0x6a060ccc90176333c0608ccd196e031c21c844b18de09540b680b72d0d031e05d9453199d0306060801a8187483c1c340c1995e02ec6678bf12b4231bca2e9669191e095400a8605196d02eeadc80c119922fc40618cc71ef2563447588cd017632bc00d831726c2156465440bb8182030c66380bb191e2fc43818cc9198e563447887bb1ef21b1c66691390abe32a2061c0c119921d5c5f889af01861bd44328c8f1376333436580c58e0a1dea061c0c119921d5c5f88caf013619cc3bd801b11d60c5c46686de817702ec08f40c18e12030466380c3023e31bc3ad8ccd0f722872061c7110e12333401280c1198e00ec65740c19e061c246668bf1135e32bc04d80c12b72006c18b83e7054218bc64791332a8e20e2060d5b90ed626bc1f380c112ea0ad416383d5018d03065f8801b0166117c4e08cc7195e0c5c0608cc9237a580c66640c1997e2fc400d89c1198e026c657831707ce5c1486f82f3287a45ecb5290e8817f060465740bb935e18bcadc40b98e5a219205bc6cd09d6069201dcca90cde272464d80b7199e00ec3ac8603196d00ee33786d90ef6278401d40b78cde2724b4340ab855219bc18b8fc12495028e3b68ec101435824485401b8142360400d8cdf010231fc6ac8633051604dc4ee40918036337c0408c7f0eb6026c3bd88eb1096561c0b4401b8ede020463f801b0c1a360404880a31af202ac475948110960f741e08741016e006c034860d1b02020463f80252d6a30341d782a1015623ac46688bb13fa04f42508a131ab218cc3498d6d0ab216f49cb86032d76508c0a78d7d090e0ba205bc70900d102ae034958d0e1235ea051c01b00d218346c08025010231fca56963f1af60a843ab80ba812304dc048406980d23604050c60d003501a66bf802500d2020463f80a11af242e41f340a18036180c034808118fe35640128d670eb226b48dd88eb11e21d0445d87bb0d26025e2af872281234e5cb8640698156356200dc0911b02027400d8cdf01022dfc63f401b810231fc0488d81013a3524012801b07ce356415087091afe570c034401b81223604012809d1a9235ec04b8d7f0df2006c6b38ad909d6443c04fc4370c29006e04e8d7b012e35fc0488d81004a1d5c3bc88eb1096006c150808118fe0f846ac86f92e6a571cb998f030c0e2bd4319813f1ada25245c34097812236043ab8d4900d23562048c09d1a92025c04f959d08721e143b4860515b235ec0488a971acd027e04b809d1afe352466f809f13d218444d38d3f15ea30346ac85a5071e16443028d6728a605b40ef92e51fc9027e04b8d7f0c0a028204bc09d0f461be430297352b42268c04b409d813e360404e84390c221814486409d813e36040408c7f1af2028c04e409f9a9235646bc86d509ba3de46bd877f11d622ec78d87111af902763088af5012e024430686050139025e04f80971af235ec302860d1a921b2404ecd671af6337c6a484eb0139025e3028097013d02466bd8d7f20f21b340488d80815704dc31989dc8147337c3068d490156028c15087112cf235f2055c6d30e1235fa051c61113d2144c57a8cdf1a7e077c3028d67010205b463f8fc704d60aa45c38c0d15ce35642d28d7f0b22401a050ccdf0c1a35246b38d7b09d61b3404e809f8c222bd204ec19302da0694887891120b616e204bcd670c1a35240c989fd0df21e8cad0973519be05b44d18d7b280e13ac04097332b8e31fc01b8097109224fc5c395871ab256843d186f926de1e2c6be897508ca35b4b7f813b02b5025e6b38cdf02da1d8442a91911356179c234863f2ac502463068d4880ef01dc5f18bde80ef1b243668be080e707e40fb40718cae16049bd406b8c1a3882032cc231cc9017e09f8bdc801b183c30682950c1e019400686ad00bd019e150813c80cb0194381809a80cb183c032963f054251a40408255114a04dca5940658c1e01942f1805e80cb017c30780810e12095431b8b1d05be2bca02fc60f0c062c9458c80650c662cc49cb8ba315e90036301860f001a2c943ac914111d623a402f8b3b02e2020433982550c1e29bc57a405f8c1e00347818b3702e2020412a82df15e90036301860d0c1e017c033806b1e06020400688eb1096535412a924b2d662bda006c77f22820032035c2a100d6183c1f385e280d7183c0338b730c1e020412a82df0c1e18dc57940678e22017e301860f2c22026c30787590ef223ac47888e91096217c46688b30f76017c31b808104aa18c439187250b1a16643308067076a248458e96132c563afc33986bf0b7a0da429a8f510d6218b444a889715e6071491a87e5078a267423b83f107b5019e3078b1e80cb020412a405f8c6e026c3ac877911d6017c307809b0ef223ac4748b1b163e19bc040825514de2bca02fc84b0c1e590c150808104aa492c579405d95ce04f202bc4eb04e5014e55c86bd2691013e1dc9385096e29ac244810b12a5012e4f68150808327ccb2a81d4807b49bcba7820a80772f946574039831204b4159402b80aa04940fe8162803300d401182d0802b3adca1994a680175c0c7b996550c510006020851300723e4c00a8ec3007a00ec015904d0032430c046800b000214ac86290c9217e03dca1780f50aa6292426394670f861f3434888771142421c79d94e723b61b6430b90b7068a45f42c280bd218e) (ReplayFast.packedGroup 6 0x3cc2e940c396d20b9c1148423014e0372036c0c300b21dd45b485bb00da0782061d52700b205742f98b6902960364056c5a50f69024e02a842280db008420a402f8e9e3ac430286030c0e024c573806d012652240ae83d107a60f2c5b49429006e030c0a3802f01a2020c173830d080e27c41508137078201643ba800707de0644710402f80da024ca44815d07a20f4c5b49429006e030c0a380591f6200bc06780a7041e0d8442d86fb17a2169408983010b6205dc00380ea805f024c06185bb00b201b4a44813702ba0f2c5b4942907a200bc01583d3006e020c57385a505ca14143da402f87a20f4c1e58b69285200dc01781471f620f041078361030a1bec056414796d20bf41788351073e0eb4107802f01ea078c20e40c3a912024c0ae83d107a601b45b49429006e01643ba85bb01b2051c1cf83ad005e030a0a3c0f124de051c04140f181e20c2206cc6fb075e052c5d740c3812616eca44815d07a20f4c1e5806d16d250a401b81370b4a030c937802b01b205da078c405061d03662dc86db080e101420185ed0a0a13ea061c3cb07822da41078185015b141c0ca4093879601641c2840080e70ebc77e836080db01b402c80230b76173c0ae8363080101b605686072a6e01cc05680c30df6024c30396cd00b216ec03683d307a21d3c3ba879b0e3a1064078406d87a2024c056860704ee2da4b6683d30e9e0164119891d0ca64874036917d0f55030e056807322a2181c13b40ad812610c43f6409396d2024c0b788f916d203640b789d7021e18141e585bb0b9e04dc04ac9d7012a023c1d584310a0620a41508a5914c2293c39d89a080e71e145b48073128217dc25a816e80e71e148b78607015a1e1402c8b6904ee01cc0b28203018603840c382311f62230420e41658c0e09dc056878500b22da42dd97650316041431280c384f6222c068816480e70f4430382770f0a01645b485bb00e502b63c283d307a201645b485bb096605bc01b8607018609dc039c423015a01ccbb2818a82df5c742d440c38966101c3c280590eea2da42dd860704ee030cbb2860103160bf4119862506c21bf413d40c389660f44303827704061e1402c8b6905fa5c5c1b04059810201641e883d3291204dc0c780c3012a00dc2a3860502de16ec0c7805907a60204a4483d10186025401b84cf0c0e058c2a381850a8a025437b8b690dda4aec47e837b015a029c17240c38c0e063c02c83d107a61bdc3a786f1012600dcb8a85072ca20204a448137078218142f6937b018611cc0cac0071c421dfc475884b07ba57520c8c77f11d623c442587bb07be00ec56f88448187020402c874f07a20f4ca44818f0dee1bc404980372ca2058c8a897150bda4dec2f986050a0a0c9409b8b690e62030c0b7c2a102de3882061c3d302c6052c061975b005602b46518240831f52240ae84010c061c44251418da1aa1bc20c5d6c92da2583a0c2c3d3035e5b4442d414ba4de1ffc0414059a9123dd4342868712b602043ba81850296180c303860507561a143438b69031201640ae8277027a060c33c83af000e16941f99082831300dcb0b816282972da42dd929302960a140ae8188830b2da430180df030a1e447ba868512b64364a9e418581023dd40a7818513ca1dd42dd860716d206240c2874f2e7e1bac95d41898dee4a4c16e8a31120e058a0c1c3ed077d05fe2188674812300ec925809082df00940b4c8a52ba905967d8836082b71e841db8f5481ab08cc06a4153803e008c2a595c882a30dcc11283fb097e0c8a09fd171003504ee040803a826330b43648c5e825b249c54d412b82562ab4564825315a104ae1e6849b169d04a63d186fb2afd049e26e81270c1a33d436486d31a5634bc3808d2d2d8e271a093c60d19ea049c34d84dd1a09049e46188532496006a091c63700750466657809b287501ce03981f90365045e23280de822b02042264111804a1dea086c75b0213463447695970f7e1dea083c6d309ba1912039c22d00e5041611887de81fb11942f240fb8d9214a207bc21f1fa903d611b93ca81e31dc416b40eb8a26095a069c6c523bd030e2328152818300943bf40bb8c6e006a04bc5a5200d00ee04b8cc90176269c01d80c3199a331c060803b198e030c6668ca90c1a326c1d185a509ba44a201dc097199203ac65780c3199a02ec667809b0076034a075c0970e223322069c9a7198d030e04b87091991025e04b80c3199e1b2c04d87031999030e04b80bb2a4e331c3649686812f025c666870301a65a1c0758c6f0ebe32bc3398ca9012e33343cf80c3198e3e3c45c886d1156144c05d86fb075e1ce4b7788fb2cf60414275831106c22da465b40c3812e030c66640eb81a6025cad08ccc81a7333c3ab8097199a02ec57380c3198e19b4875813c8187400c05d40978186025c64d866d139232a204bc60d199e030c7bc958d11e21eec04b8ca88187331ca9380bb8176333cb4380eb002b030c05d8ccf0ec61e7446c80bb199e144c0699407199232dc2758255002a33343668c6f241205b41398fec81df48247f640eb8176184466740158e060052069c7110029031e37a8f0e81831b4cb434015818632dc05d8ccf018227a46478caf17e259a450a825518de005400d40c38176181466740c18176333c66480c10ece3c546478a15195e19cc5f88c6f0186)) (q (ReplayFast.packedGroup 6 0x1063288dac807f180c020865d007e18dc020860313820d7408f87770c1e0454309803b05be1c447224041807e010431b8073012a0d7408f87770c1e0454309803b05be05c204ac16d111d01ce3ac835d023e1ddc30781150c26483c01d82bb2375010605d803f86ba180c08f80530eee00fc36380a100e6336c604860f08ca0454020809480e75634474885511d61b1c336875713821b641ae81e500a601cc04082df18d101ce42f846b226e4074bb387f308c20c842d9880701ed00fe301803f00e602867068d011aaa183c235900b162901ce01f89c10db2014c3ac877b11d623a442f885500e62fec4998c0880e70d7401f8603023e1ddc232860f022a01040398cdb012b2a3457940739382014c01f87590ef623a442a88eb10be1b6449987111a1100fe301868b0eee1b443078073007e1c246b08d0d1c520704590403f9aba342471281c1007d01ce70887091c2501b60548325014e1964352405380a601b4b5a809b004a1c0c36886372b463432029c08100a6026c36887031089014e03680810efe23ac47888f5117623343dd887513b2014cb5188452c3616f475682552c7a1c0c04a405380a602046034053823e00943bf811f004a5ad40408073108a014c47588f1117623343dd9549012a1c440509243137218bc5b740a18542047c04080252d6a23ac45d88cd00e6211447887bb2a92025438b8389090a3cf43d0813d00f23d5452480d4812b32bcb46811880e7047c01296b5090a02040298703195e1dfc47588cd18462d844c980b880db020401d806d1432047a036c081007601b4b5a80250da2568c697406d8376020450c803a80a707941ae80252d6a18e409d404f80a6013c37983b90f4e064ca2e8073030205e40368179077202843d38a4905f205ac2418095229613f2036c9670c2a01b43ba85bb061e0a7c40740a18902237204ac105138501ce0c9804f28ba1c041dc87a712ce2ee4036c5311e0a528a029c9d1009d007600e909e809f1c240278bb914921332027c3b9009e01fc386843f2b5214c4535404f82f2014ca2e83b90922064c1f1926f00e601b4a92804e80db064c937817900a651741dc84912c7e01b404d813112da0d243648d53062e381a036d0ef1eba437c4a88f6d10821f44851806d18be52bc61684dd221101ce196809b21de3d7486f895106d23db46088c611086210418e92350fa20b6c00082f500db428c96381e50279014e8c0814c807304fc01d402d8ffa39b2015c603005e2da401686f7007201b4303886500e6014cb81802b04220d1ca59871108860632015c05316d201b4303802d0dee2194b0b802f00721db404085bb02ba053c015818914620c9c47e405396d201b4303802d0dee21940178039010216ec9c094f5012a053c0298188812b181c040809480e72da40368607005a1bdc4329617005e00e404085bb00e64e04a7a8035006e053c04acac12d921c440514073805a1bdc03688650c0e00bc01c808116d216ec2e7815d029e00ac039818880db00bc301802d0c0a01b425780a1012a1db404085bb0c0e3f742e740a18cf219fc0038607022a09dc839835d03050256016802f0102008400f83d512b622f2036d445005900e604080a0805b1814301802d1f7a1004016c02f012a02cc30382c9007203f40164039805e025405987a1069a2b9c30382c910ca180c1a9803914e601b201cc9c10c0e02cc13782672a4a00e4049ca870c6e293a01cc5a502ee02cc3b687430072024c4c385ed0db500b601686070c0600bc1d5850300da09bc13380830e863a14184402d8eda16ec01691652846173c1d588f300d9025601795bd0c0e0b24710406d8f42181c5b48079098208343d085bb00f2173c0a7806d107a2584049c0e5038501ce935836480db5c6c2164035806a014e37b8687064e0632017c6032a4e00bc02c8b690126014c7ba86af0961014e0618775005e549c036805300e62da4a14830506024ccc48180c315ce1692039c0530186181c0369527005e1dd45b4971d2d9a0c14999830100e5014e049860700da549c01780590eea16ec7ba852d09a6173c02981b52d9a01ce939890280a7030c03695270b761dd4017860722ca01640498f752b12173c29684d3171e18145b485d100a602540128007065a1bec06585c309ae406c03940cb89b21b24b9e4053a4de04d417a820f083e014cb8040c38126181ca93802f00b216ec7ba80810e16173a04ad0731dae443c88980d92211024e03682bf0b7600bc9e1877500da459430395270c0a2da42e78137012628c48b380cb0b4e03b453a80952c2d024e2dd802f27860164092814f012501b630386030b7601b42e740938a9e1002036d5270c0a01b437d80930186037400385a502ee03ac17d86da8187030c06ec06d0df6549c2dd85a501261dd45b4871b0f6a0144041926f075a0f3a061c06d0df61694a93817700b200bc7ba877501260204385815d171e1e145b485bb15f60d642e386db09160c0c1e74093805e292c7ba406d80b22da40368021012501b6a93802f00b21dd42dd8f75018601b48e0814880db030c0368b69045200dc0a786050cd101b6036802f1eea030c34190d880db01b43ba802f084e2da49718b0a818700bc7ba806d16d21dd42698b0b0f16030c3c88426818700bc03687751eea134c585803500b2020406182dc81b3) (q (ReplayFast.packedGroup 6 0x44fc4e2400f810e000c42f800502221d640079511005627da007c08d00b22692001c081010e00c442f808d0012001404280890116264480e845913160f043b78003017a19e41f3952f0ea60ae448740038112022c42f800908ae407422c873d0e8200c44c58005004a02348a488bb0d2600ac4d2833311e222cc008800f00061c441568a53102e20748f4888129de1acc275812309bd021e0188837011a0024043808b010225a45458703137d00c642f8030811b24ec046800501364da4aa388ce811b028452980b511d6233442f8081011a022c06a86730dc5028605a88eb119a217c41b8081000a002424880b3010a02a438480a127820f9c2e085bf05420b3405180b91305028e002809b00120234043808b151625a44c095712a95028600280b511d6217c040809b0112022c1e080a907ce0a84aa58459132100ce37a80ae801302044cf8005014602c408f8009019600cc058800501421d6c06c8a092a22042443040d98012001405fc77b01361b2c3888a5281430014044808b01422712058c00500120302019c0d9014600cc37c87a7229e0014043808b05820824ae380bf0e060cbc0588f4e817f10ac0024033800a028c08f8033001205dc4ef875b017e026c367870114a50366002802500121c247bb8a528067028c0198085084100ce00480a3000a047c01980cba27e277a05fc77b000900ce3d38005010a0ef437c83e7229e564c23c803308560234043808b1ed22a247a7400981460024002811f017e2a1431b8a4c817f001416080bf12ee18dc4be40bf8196020405f40cb91d620dc045808706820a8442f9511000a047c1f38a00817f001408f88eb106e021c04589b302420f9c0024009800a028c05f805311d6028c05f885f019623ac42f800900635444018400991d622ec05f8009133d03566579511140900260028025010a02240468087081a10a41e5898900120adc15093af0d2a294c33587730ea6035481b8f5903fa26da06ac7732d9e135401b40cb8d160224043808b12d654444b4840d08522624004895d1e8a40a480d81fd238902fe04088eb0196035405f88eb01b2032a05cc005010e022c05c40d990be54440c08a0481ab23341da40cb90be02f604080a9aa2626ca051c0a3015102e64ff8340814302841f340a391d6217c04080a2816b001404d877e8153001489f877f004a272a051c9972a2227ba002c0050c72545c002c0050172255a050c2a12a69001605180a1000900c600d863713e9001601880850112022c04087630152160400280cb2ac6547c05a903301aa250c34080bd201a0364a6c85bd0aa10366780808901161c0c788831f2062409c3328a1b12fa0e3c54a40d5891a021407383f50112022c7809029123a03fc081840b08122342065c005015200c43ce87630112022c05a879901b2032c06a40d9811602248158f010dca1c0ca5f8f11063e403481890270926199c50d40d581021a04b2440cb887240a2002c0a90062001405ac6ed2299001606a80a901961e743b181e5016a000c043808b0f1607fc0fd80050c0a3ca414695631e9a005c33180d907ee3d14a708f0a81ab02a406580d50c0a0a3206ac763010e022cab1951f046e1b942478f450806423cac040cb8b021e7410081fd0f161b94a8a40a9806202a406580d503fa08dc55240d5811a0224045902f0062032c8c2829d0536452c81286b514a61d8c044808d0bd241043559042819700c4054879d01020224046808b019640bc81e914d106a1b9c381828f297e0c7c80f9015206a124c4b789970552555450f40cbaac600c405481fd14cd02a63b1808d010e022c7a58963229a02a4ab190b50dce462491740a9810e02340458f4b12c603549da4031811a021c04580a90196037406f8f4b12c6558ca8f970101ea00c409990930661037e2c080dd019602a406f8f010ec6558c07a854881bf032caa940dd8152119406e82390466083a06ec0cb0b0e072206cc087011610ec7a240d588723d62065c0a908ca18142de808701161d8c3ce826501be5d6478091f1051a56043cd8649211e100c7a240a988ca0224046808b019602043ce878b1996037c1a7899f205e3c442c090312a2a40b409b855f0151032e3ce81f903fa119408b8ccb0f160d3c306842f0b4a0234045905d21ce199c5238a950b2228da061d01d131502a606189f4814302a405040c3a7125442050c0a114e218cc52340b98c7218dc4a540a381462a72050c0a101535174051c63714bd028654e95190ec6020401d87a1010a117c21a878b13b618142de86110c1a2994005892d146e05b4050897d01461bd45498a8502822a542d28a47055216447e240a381160b542248fda8143183451b834d1996291c5428a9509ba1b4c7fe409d8d1e29ba039c03f0eee047c4e0809d06ba00ac039409d8142014c08f89c1007e1b6434580a318323004613875b0daa13743bd8f7911d623a442f885512660272051c6370143014c08f89c10db202845fd8c330d1a1d6c3bd88eb11d2217c42a875b182e30248c99767203a55944478321042e047441891ef101502861ae8777007e047c01589c100e71194b8e9629006b17042de85bf006a03f401b403f823e00fc4e0835d0eee183c08a8613180e01cc31b801b05be1c446de4073823e00fc1ae87770c1e04543098c07138234ec16f87111b45) (ReplayFast.packedGroup 6 0x7143be88eb10be127c06240078e2a257c4c3874901ae125a002c24b019603240238f3d023e026c03887490eaa1dac3bc88eb2b76233442f87a10186189c1448535017e26742348005000e54549a1807880e3032c064809b1e7a047c02387a10f3656ec038895f08d2047c023896104de029c78e81371e3e006c6708d5b0eb60f0c3bd88eb11e2212c3dd83df09560a8477a8d8681973cf408f80470053020401440c9808e1e8402e8b8100ba3cf404085bd0c4e253406181d71fb21604305854b0f2a582455a40c588aa31c2061c6290c561724ac0405d9e7a047cadd804787ce4e5c3bb80c31e0603140238615104a0b22023c0c30b7a0314301814f08be56dc02e90e101020ad4317804707aa0c0445386c30f2a1e840029625021e4d0ca288532818b030c78180810489030e307805d07ce15041508f030136111c2d280810efe445447580bd0119011e87087a105821a2c3bb84910186453c74585550c5e0f9c8fb86f505925c1421589750c2a30ac28984c321be44247ae804709c621fc44088470f9a3db478c90ef05fe3b5a061c2c101020f9c781842b019a4e5c150832f0efe437c09b88eb109600e41f08639087a32ba05fcd831d7e361205ec84b249656e205cc65903e902de85a820a80af174402b40b5807639e462c833d003502c6524805d1376119a02ec6f910ca1c0c02e85bd272e405cad98392815f25fc0298a8681530094b2e409d813a535a001c0030b5d028e00191e28143000c064409d80061eb204bc0030f510236911801a811338ec61e83171ac5021633b87731492590c1758efb287a13fc615403fac6232c200ac089010200fc0009669194e18dc00a403f80020214364809d011200fca2996692b4202341548605012d02360448001010a1b2401f87032b420234626967917fd023600080850d9200fcad0866d011a340c31b8126810b02740408cc3007e021404e95a11a410276384803e810b00fc1e18709007e1c0c04480011cc6312c1548085138d025e5678bff00ae30fa046c2a9128e565a045c2370472558a044c03f025200042899709007e00ac3ce876328ba56841bc8648810f1c342d3408589ba386a01fc611007e01ae5988637162d00fe04494530892181421c803f00620004369879d0ec6021c71f8dab1a220f0c042806b032e0d5423493b0810f000421c80310da602140b68248810b00040c9879d0ec6012c2898397012d00fe21c8193006200043698513089200fc937812d06020c0c17d8605241201ac042808702da347412c8ce6810f3f1c7eb8f131fce0a0435480b6810b3efc799904920ae419c0b682e280d7181400085131c7e36ac2ca82590b4a420a01fc4490326000401886d30a2618149048ea500d605b471f803f1b5501ae0c985131a3a339c01fc59504b23b944898ebc8003000401f806b1cce1834222406b800200fc042806b02ed0216043808513761002042c60d14fd0176af78400807f00c404380812baa5c3401f805d05420f9c008405d878a1c0c04d954a807f00fc040808518fa5ad4b598c0b05420172042c703007e0224b5a96b3054204f45738084807f009401f408981025752043c3f91b9d00ce6628c4f2d6a397a018d5fb1cad000600080310582000401880112e1a1b4402c803305c21dec47588e905be394c3888e5500cb19bc537403380b200cc03286d12d660a843bf8d9d11d617ec16f88cd0712118c2738711062259ecaf240658da25acc150813d0efe18dc47588e9005622ec08b8e0b07661d6404e40338582004424c811e806300c40358dea8003000401880590066021c0328c511cc235dc6dc82a9078a0e3c19e90d11cca1c441964087806201640198065010e04bc00840879892302c04382df0e22312a043c6d1010b3134618866f0c6e0b849c8406580ca0f9c0354065854201946288d771b720e3c19e8f031cc90196150808500ca302a042c0851e0634f41c7809b0bf6006a042c2a100cb492c42988f508561dfa019c03100b237ac6128d911a8e0e3c01982a10baa33cc01280c50bf60b82019c03113ce37aa000c059006200046f58d4709da0f140bb87a108be373c1f382a107b6214c31b88f50f160b84019400180ca000422f806b07ce0a84781842b291a021c044808512f218bc5ff408993f218bc66e40879a4629e4258408587ce0a8415a842b291a3c0c197831721ca492c86f884f086220ecaca8d02800301ac03283e7054210ac3d0871f291a091c3b788b7090a10c40c080db229a440486f8a272076208c00040658022019408f8d2707863144154959921a2213c19688bf0e2239946118d7680cb2924218808518a235dc15483c524964344427832d117e1c4403240858da25accb5a82a118160b2c16f8c4a80b3020426d803a806318346e7860d07f1004672886371c31003e2ca82592551002619b833b2121001e1d0871c800b195ca684003800a000c47580c1000e02340048703141100260028007138a000c475875b017d001e00188eb011a0014007875b0ef6001c04087030e2226fc3658a52800f022c0028009001e0224a9a82a1226e2184086800311d61d6c3bd90550712215cbb382d3011a12443bb87030e222664003400f800a02240458081131654d4150807307ce277a001c08110be0024044800f0006030c4c84003801e000c42f80052a22)))) (q (q (ReplayFast.packedGroup 6 0x1c402c85210a2a3d9c856833b21f1016602c80610a363d8c19d90a880e301c403b851721e6429c19d8f6080ef43ec857833b1ed501c67b290f7067642aa036c06d20fa420c28b907680db01b483d851b20e901b62908515210101ae2c2895480c3429419d8f5e80bf01dc03d4059a1ea146c87840338ec60204ace895480070a0c001401180223c0c02f401180e600143bb8081002233ac648875b078600cc6d78607237604dca514033800a00446758dbb017e00cc57f815500af18c4021d397000100ce2e887771749004635380050eee02cc36c807b017e1d6c0f280110e2611ac019877d2326223cab288eb11d223d4030821910be215443a84552ece125408e836b050e0c8407c882f1062228c90091ef01ee18540c98175014213a43e040338056181c3d293e28023001405987030eb60014040877d11ea21d4475885f109601ec019846b24b600444c68844806701ec199808d00da38146c34031ab6a263a00ac0bf0cf5004636b9638800300440008d9e8023517401940018102575400086110065003e366807a80030004008800f186200cc3ce834d0191003e000803300221e740648637069a311a000c0430002583468e4001800200440588031071e59dcb86400180661e7400a80c90002003c72e81171891003e000806b0066003c3028033019228346238c3f0382302a007c03300861e740648bff022e348a000c06b00660054021800100ae032c691838f0e223484366800f1a39015e02b801180660054008405780d602c4018838f00b21c4400080330c0a02a402b8e53038235c202bc513280e1b34275805700e102a664c8e3f0d9a003a02cc3c3006635cc235849510e621648ce86051c81010e50a8033819200cc6718a2d0002388402186cf0eae02043bd88eb117640fc6538043000238843ab86cf0ef623ac45d903f019200cc57396b51861010e06480331c422b9c040800100861b543848c4b2d6a330a021c0c90066338c3848e5a8067388401982c10086388406c80590166030447588bb010200046578cc11e36329a021c0590086387431b8e54808728b471080330056000406c80590166030447588bb11d219bc78d8e0b0eb229bc6ab403380b200cc06280430152313471080d90166030447588bb0136312433780011f1e30c2054ce2101b202cc06088f510ea23c43dd809b025e36dcb518e50808703141eb803300b2388406c80b3018223ac42580db0002010c06e924b1815010e0648e2101b202cc06088eb1096492c47887bb0136079439480a90b22165c605884b106e0d0c1f08043059d03761c780dc81b727fc71040c59c42036c15083e71c42020406240db8066388406c8059016603044758837010232346578bef08a631f2019c03301023312019ce2100b2026c1eb803313fe0364710805901660304475884b01bd016601880591c4203bc07696b50002144c06480eb01b6119437b8229005603f403982b1121e58a2077cf03145903b60768e2081d7388407580ed8dae0002075c2a101d63884781948d2d66347c06088eb1096492c6b740eb854203640408c8d1e0633047108ca70002041c26e838f27ea2fbc3ac802b1969037e9258d7481bb0364646924b1a79036eb3f8c4681b3001471040d58b2201ea065cd1f01623492064d15b06fd03165f780531981030e09e82a12b765accadc40bf87ea0d72057c6cd0dae0cb203dc07b28ba02bc03d81770f3a0d3425240af80f628542528177015e01ec04096692d3e031437783c9017e25cc5f48c1508d6030c4268259184d02fe04080c50dde21740bb80b1088a0e3c78180be818b02bc5fc8c67139e33940bb96970162111466c838f1e0633ec19e80c3854204e435040af815e2174061878500f656744d440c38f1205dc3c2945f107e01ec0bb87892bea111437a838f0dde02feb3b847c815f517403d40a7807e00ea03dc17710de01ec06088eb1096029c1f390fd0ddd029e040841280f701ec02f886e80f73c0c0bb407991960e34a55407187ea05b4077406d981e361c1c78d4080cf119495d806d0531017e00280b280bb1d449a596092de9011e02f803a800b011c16080050802017402383e7056a0b1c03384852c820204432890f0d3a173cb6796d280cf011c1f382b508be017400287770f421e6cb12826904ce09bc1aa86350a9a29243a188650c061a74a5193bb0f55017602e8747008e1bd400283e705860bb4aab90da80bb026c02380050102288c1f38137054205a2023c047023e00145164047818223c43dd8047090a009422f80050f42126421884b12b5212e405783890e4a18c453d4047800a100200cc0c111d6212c033924a800f492c9268ce0800b177c00286590cae438447f805d000e125c22382710f3212da003c007000a0204023813d0cae438402e807111ae3e1c00c854e80e3111c3d0845d15461fd43cb8a3e80bb001c0028653008e020403d811f0cb61df4475884b007255dc5b64007800a117c87084b10cb2195c1c187a1000e020422f90e1000a196413787430ca6017402384b1023e196c04d877911d6233442585bd272e04dc9a180390c5a18dc29a8e2f1d7e38b202ec00500ba1964870849680bb00143d0826f076e001e3cc8078800b020479e811f008e001402e8715000e09bc067895f08be1e84388899511fe01e4234871329da) (q (ReplayFast.packedGroup 6 0x248c3da405980161dbc040814121c2006406787030e1a1c3c3cc937b0a96423c207840314d90066386870f0031008e04f881a803f01d42e7400b81be181402e800b01be1d8c3cf801f06aa249c30c8648803f037c3b191b100ba037c30887090c1a002c00f96850116558c2e59407010e01ec09486db00da0c0c180926f007a016200fc0df0e06017430889430e121834a03807b0016039c18183e3060249bc0418021003e008cb8b882d2e0200f4043808c80b3016409540e781be01744a187090c1a501c05880870f690176a2e80de8017037c306870901be1d8c2de8e930e0603ac9bd879901da1c3c38690e1016218b47d483a903ca039c308890500160174018940713c601ec18492bf02162a6c02c83eb03e601b43d280ef07f603cc3648ad5183a096462a40f3a1763d04905908881df30045fe8bfb01f6300a076c26501bd03ae3b180810d02560202ec70301be1d8c058870901022b9c2de82651f52135c314805d1569037e06f8703000d037e06f80290c6e021206fc0bb017e02c406e80df000656c418b88cf2cf502ee05d8024817f020405f40df806a18dc03940dd8f3e3aec05440dba1223cdc19b909a81b301c4154807281af163c03d40c98c2e02ba061c5c1105501de0ec80008007000c03b40b5800602d2023c003008d022600180888183000c14a40bf800617f205ec0030d1102e6001832c8167000c1f940af80063882054c0032b79026e0018a60812f000c54c409580062a7a049c0031c9502460018dc2810b000c6874073800630f2038c003196501a60018e1480cf000c6d44065800638f2030c0031c55014e0018a5a809b000c5e0403f80062f7201ac00318b100b60018e7a8053000c69840258006358a00ac6c900f5001e00186fe800b0ee41d2843103020014042850a800b000c21883b907e6169488a8003077201ec524817d015e1a22001c007000a000c01280b31e060052012c007027a0a8406088eb010200d2009c629000100462de8000800f004c781800700221ddc02685bd2c510046009800700221dbc2dd829f009a194c2aa81ca8027004c0168007002200940018713028600a2016c01305820f9c0409397026e0a8467180070022030447887bb11d6212c012800501220f8401f8637108a301c89c8bea80270004026863107ce0a840038011018223ac42580810121001e00984652a4e180c0018a2d00ce1c4c01686f700a6196c3be88eb11ea212c42f88750052001c15093e50d4d00b60099527000a000c3bb80b3110e2b9c038802c80a7004c02d82b103961e3408b40138026000c030802d00a6019436580690c6e1c4471640698006004c030802d0c1e0194012871300ce2cdc69480950c06390a032c0030e26466c51685bd0efe23ac47888f510961eec43a95c100c9019e00280030d8101960028081000645c401c96a31921018638180528053000c01440538026013430780610006466c3898887062e019401685bd000a02cc029809b0c6e1dbc06b870f1b422c6c16a80310e1a096407389e320c2040401340658006466c00180050166030447a887511e21eec04d80610c6e5a8c6d04061800a02cc06088eb1096020405440538006024a009ca490102001478180b3018223c43dd88eb10960f9c16382b5054210ac6718013012204dc1f08637108a301cb258bea809b000c5164035817a41ba00cc5d90172039a001c003003216f4030401980e60304475884b0102000c2e781370c6e00e2001c00500321b44001868b0102030a001c07300321b4406088eb117600d43a883c1079601943bb8053005626144668067195e266c652866f1e8e1d64470804d0b6a16dcb148513000659ea033c0c111d6212c8d94065806a0f2c00c871f00ca000431880d900d20b7c3888e2480cb014c232971d006a0f2c3a880c111d6212c45d801901ae1c5438883b100ce0a84a8d80da806b0304475884b00a61194032971d012e00d4040876f0ea61a1434385cf1d5a05740a78188812f357c71380810c6232bc064800080cb030447588bb00a6119401580190da219bca1d8f47054201340b9971d018223ac47887bb119a1ddc3b780bf00ca575406c85bd009258a404b8cac80cb23a447583d900c902fe47887bb11d62334b8686170b7a0124b148d5d012f144c39192491d7d0196475884b1aaa38348b88631026e010a024c9cd0ea500660248053010200146448da715ce006469d40498092014c6b0801b15ce41b2024c0df0092006600c835c8093014c03280df078a037401581e515ce295c52c8e131c521d648a091b9237e23a447a804905420a9443a87111c6a19b477c80bf0b6a046c000809700ce1f9c1c4963d0289019606f83c509220374029802b01660304aa588eb11d20a8409e8ae71c2638e43ac806481bf014c040803b108a18e45738b6681bb009403940db9aba492c65640d98c6200ea050c6270001014e02980a081970e342eb40c58ce24b5474c40bf8eb224a2050c0a100e60304475884b010202fc31b80c500022fac064c5df22e1031631880bf80e60304475884b01020ff401c40a98bbe00e2050c0532a7d023602c812b00d901de71986371cdd01c6017824d0db202040388cab1c66388c6ad809b123604dc9cb8e5880e31b6438f80810c6e01a401d8e6f078a026c3ac85a123710186319800080b3) (ReplayFast.packedGroup 6 0x30400187a10176002c040845f000e019403883c5001a04dc8b8884f109221443dd88550f7a003c042816d233a067423482430cce12f41c48726801f026c2588002801b015c01040078c6e0082001c0210c6e008400180050c72013406480112c51000e05d808100e20f14033809b006200840128003001a02143b780a9000e434405c80c92d3200440d08048800f0094001808101b20a8405d802100e2019c00680850ede026c307846500b6030412c8057026e54ec06483890022053c0038299053e07f402e8036800f02ec0408071004200140348025000e000c06c860f0182015c09b9171109e22cc4578067078a4ec423680c910921a3c34882a505560a84006808500a6026c011800f0171008e3ae8e99018a008a012c081013602a4064860f0086030409b814f03560092003c0bb010201c41e2800500d2019c02980310042002c001800d0c1e03040038711017245d44b8866d21a21d7445c88c305560a948ea886d10ea16d42db80cb2356460c04e846f0d6613bc05140078042000c06480a9017600c4040807100ce003404283c5000a01a4029809b0016001c4e382a105560364152800f017245d44b8875d117255a42c5886d063616d4011c5b7013a07aa007c0112d320bac007839d01061d0a006c00500d2070400640218042002c01640218042001c04080bb00c2008ca938003005602e43378633002202a401d83c5012a00a4043805b005e1b74467918d251900be31980110a6a156400080a1138e020c03b806d0542229c1d88f7d06b61c6c04740298cde00a4391890911aa1564b60402b8d8a034c46a87230053157c30d40238042001c05d8081005200ec0308095012200d41e28023071e000c05a863b054200fc06480112c8602e4339944114161a7c9c081c5026e1e2494e40298042001c05d80810076025401a83c5019200bc05c817d005200e422f804708d25c2c430885900560304223826d014900ae8ce802a808f1e84327807d02b61d0a01cc021000e02ec01a80810076025401780b902fa00a40648317012e018401f8099008e00e43ec884f109211d441d88bf24560d0419f936d0dc20a9c15183910a7214dc0e34047806a018401f80990102002c02380c10022183c22383c7020900be0648021000e02ec01a808100760f143398a0b288204dc0e280112e1e003a015c0050125008e01d80ab0069008605d80210046024406480a9022e00442e780050126004404a8081007604dc0ae814f02aa45c40ac80c11092215475b8029020601fc3c680a080475114010c0bb017e0f1401a8f030006236c38880b8802741a4a67400f8002592400940058c0a003c0018603000a021c01840058056002c040800f0c0a001400186030b761694059880f0b9e0a4c148813700421814007800301c2571405c400580160014302860301650016002860301f9001685786070c0a003c0018603000a008600c9128800b180c0028605222a0454177800f000600ac06c400f8c0e003a00dc01b1dca44ac07791288037006c06180dd1db5006e76f80af2249003e30286032946002c30280230c06006c0178a490272008405c800f017900be30286030166169488a86050c0602cc2d285bb0036053c0af8023000a0c0406691291dca03bc52483d5225604e42f887528047181433e80a8804300142dd877108365b3c8b283e507a9006e30280a8800b181430380210046030400d80810b76001408386030b9e058c0bf81008047006c0c08022800b006c22f8023086212143d080050971008630180230036060407a9489005e01540288021065e006c2d280b3086201cc86e957d1052022207ad7330045006e00d948902ba02a200dc5bb0b9e006c0a780a880e701cc883401b8046006caa186f52e6a28ca039ced301de442a00dc00b026e001c01786070182180c04087750b7600942d280b3017a18dc04880350072006c16a884f062e438c41d85651515008e04086050c0602a4a44815d0b76292401180f513d60bac4f889b0804700bc0019489026e181c0608023004a006431b8035293e00ea012c07300e20094030806704b254ec1c78031801602f2011c6070182000c3ba802f0b76180c21880230b4a02cc88380310032036485041078862008a082c0b30b4a3d6a081c76f12821d4a02ec05d00fe0002047c08f02f5040621888b7090a1c7431e8a27083a034425b830d03525ae2070c66d00e656fc03840598f3a558cb38805901c2533a07fc939010e094207ec00b0b4903ee31b806881f31d342dd96a881ef326400a8d1481eb02e400a800280f713a403d40f38a2a01ea078c51b00f503be28c807a81db147403d40e78a4601ea06fc52700f5037628f807a81b7148403d40c38a2e01ea057c52500f5027e2ca807a811b13ac03d40878da601ea000c62d0001020e0eb800080ff151c000407d8cb20002036c657000101762e4800080b3002c838404f80160fa2011c081009d002606d80091e920cd47a9400980120ce200cc4dd00f5002e00595a1015e002c38690e10032033c05889e30f3e002c011802f00b230a2011c00b0e061dbc38480c30f3e16f4386808100463aecae481532a2a195430880dc8047002c87080190ede1e7c04081412b42017439585a30045017600595a10e12438400c876f0102050402e807f00fa185202ec76f01e2))) (q (ReplayFast.packedGroup 5 0x45c0378089006e49bc03383e3002600b400881370b9a053c0ae974f050a033c074808307820f5414d800f07ba09fc424885124561ef400b8015007e068c0cf821b02a20c8c1fd882101ee200c0b38009039e4db2004c06300e6150c03d8008802f002c2d29129004e0092008c02900b6173c05b8016800300d4002802f280e00a4005808100b601842d280110b9a007416e85c5009e006c8d7801f00a2033cab3800f0dd20002008c043005e00d40038029000a501c02d8061001e022c00585a500aa006c93781610046017c8944007806a001401794070052002c02d806101fa006c044926f000e003c067808b007a01d4015802300be420c895802100d1001e01a802f01fa0014a03801b0052020402d80610022010c00f8051019e01b400c94eb000e3f7200cc05b000a0184017940701fa006c008801f01a2010c0288137009e00d41f1926f00ce00dc0148117029e3f3c14283c107ba212442a80192336009c06180088033006402c8bfb159a3024617804508d6467202cc2a9004e036c79c404f800a501c07e801b0052002c02d8061009e0164008807d00ee007a02cc05b00c200a40278005001e08fc02c401385f6004a033c301002501761798012807f00fc06d80c3223d00fe88d80f1223100b686590cd01e2433a001c005002600bc0df8003011e004c0df8067007e022401987b4800700bc009802d00fe031c0018005002600b40408677007e0174007806b00220004b2391970d6d008604680908037008400d407386de48da034c04100e601a41274025804a025203bc0d100ed0256619809f1875013e03680e3009d008e16280d7013e2efa007c023001d024e01180fe800703ac001405980b2000a019c0330005005e01180168123008c39a408b8116000a047c02304250226011812d00050216011812a8107008c4a1404f809e000a03fc927000501de011815680e7008c433407180461e0a036c0230c9101a60118a2a80cf008cb664065ace2000a030c79d000501763b2800280b71d8c00140418046010202bc023091d0156011827680a7008c649404d80463242023c02318c901160118c16807f1e040014039808a0cec41092351032210c157808723f100de1818012806b184400140318b4a029c841402f8c1a000a016c439000500ae0b08f2101863c947bf4029942a000a00ac029168a00545a44029810e1a62012c0d701aa315a011d45d0005008601080df01b603c476c402180423b740798ee28043039c07691268027514c001400f8c92004c96294ce801b000c30680b10b49000e010800501f6000c05481550019000e00180a8800f3f6400040038042) (q (ReplayFast.packedGroup 4 0xa003c0672a06013a001c677287a01743514001805e0204000803b0052002c02d8061000a00d40258255000602249378007001e01c412c8041008e56e4029816d0022021c27a9006801f02040148035000602240008255000a016c030804b001600540078041008e01340098052802b31ec6318c851902004e0b680871f7d003e0028081001600a4000803504aa001c001801300ce49bc044800f18e231cc04392a91e66415c03c9048801f0014040800b000200d412a8003011200ec0e08cb9197a021c01840078076027c27c8c7300a607046424003800e000a004c02901ca038c02b8064800f01840028007280d000e07e801a800300d4005802f000600040568061000a001e38c803280070004040802900061aa4017800b00b6001401b926f00ce0f8c0098711000e03e40249759001e00242bd85ac801f0d6c01380851e66415c83382812091002602d8001010200a40098711005e03e4bac83e3000a001c024806724de00dc00186a90016003c04980db20a63cc483290470012417a007c00500b60204014802f0002004c003871107c6019c937803700061aa400580492eb2024c8279059208a418c7958009a43e0da41418038800f1d3cb0495f2800300bc014800b0102016c0308005280e00d4003800103ca1694027801b0db2) (ReplayFast.packedGroup 1 0x802f0006001c0008081001a00a4002805b001200bc4aa801a800700a4002805b01020024000802f12aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37915 : (runProg 6 (evenMask 217) (s37915,get4 s37915 0) p37915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h84 h93 h98 h102 h106 h108 h112 h116 h119 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37915 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3441,Z7273,(R u1 Z3 1)⟩,⟨Z686,(R Z4399 u93 93),Z686,Z686⟩,⟨(R Z1365 u28 28),(R Z5215 u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2241,Z5699,Z2241,Z2241⟩⟩,⟨⟨(R u84 Z187 84),Z3641,(R Z7472 u116 116),(R u84 Z187 84)⟩,⟨(R u1 Z814 1),(R Z4649 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1584,(R Z5334 u93 93),Z1584,Z1584⟩,⟨(R u121 Z2547 121),Z5857,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3915,(R (R Z7739 u28 28) u116 116),(R u71 Z362 71)⟩,⟨(R u84 Z1010 84),Z4833,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1797,(R Z5455 u102 102),Z1797,Z1797⟩,⟨(R u119 Z2852 119),Z6896,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z529,Z4239,Z529,Z529⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z4967 u93 93),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R (R Z5570 u93 93) u112 112),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u108 Z3116 108),Z7068,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3500,Z7320,(R u65 Z22 65)⟩,⟨(R u7 Z719 7),Z4449,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1390,(R Z5247 u102 102),Z1390,Z1390⟩,⟨Z2332,(R Z5730 u102 102),Z2332,Z2332⟩⟩,⟨⟨Z271,Z3696,(R Z7526 u28 28),Z271⟩,⟨Z864,Z4674,Z864,Z864⟩,⟨Z1637,Z5360,Z1637,Z1637⟩,⟨(R (R Z2608 u116 116) u122 122),Z6759,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4005 u102 102),(R Z7780 u116 116),(R u1 Z405 1)⟩,⟨Z1046,(R Z4856 u102 102),Z1046,Z1046⟩,⟨Z1830,Z5483,Z1830,Z1830⟩,⟨Z2897,Z6925,Z2897,Z2897⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4272 u102 102),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1210,Z4989,Z1210,Z1210⟩,⟨Z2062,(R Z5602 u102 102),Z2062,Z2062⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7135 u28 28) u116 116),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,Z7377,(R u1 Z39 1)⟩,⟨Z754,Z4506,Z754,Z754⟩,⟨Z1433,Z5279,Z1433,Z1433⟩,⟨Z2402,Z5792,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z312 7),Z3782,(R Z7590 u28 28),(R u7 Z312 7)⟩,⟨(R u84 Z903 84),Z4747,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1658,Z5391,Z1658,Z1658⟩,⟨Z2659,(R Z6796 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z454,Z4062,Z454,Z454⟩,⟨(R (R Z1101 u30 30) u54 54),Z4889,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1897,(R Z5515 u93 93),Z1897,Z1897⟩,⟨(R u57 Z2946 57),(R Z6969 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u108 Z592 108),Z4304,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1235,(R Z5010 u102 102),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5635 u112 112),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3341,Z7203,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3593,(R Z7432 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z782,(R Z4548 u102 102),Z782,Z782⟩,⟨(R u126 Z1544 126),Z5303,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u46 Z2456 46),Z5826,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u71 Z330 71),Z3835,Z7654,(R u71 Z330 71)⟩,⟨Z943,(R Z4788 u102 102),Z943,Z943⟩,⟨Z1735,(R Z5425 u93 93),Z1735,Z1735⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6866,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u106 Z486 106),Z4110,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1126,(R Z4938 u93 93),Z1126,Z1126⟩,⟨Z1937,(R (R Z5539 u93 93) u102 102),Z1937,Z1937⟩,⟨(R u57 Z3034 57),(R Z7011 u98 98),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z650 u93 93),Z4348,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5044,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2210 u44 44),Z5674,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3386,(R Z7238 u28 28),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3447,(R Z7290 u116 116),(R u1 Z7 1)⟩,⟨Z695,(R Z4411 u93 93),Z695,Z695⟩,⟨Z1372,(R (R Z5224 u93 93) u102 102),Z1372,Z1372⟩,⟨(R u108 Z2276 108),Z5705,(R u108 Z2276 108),(R u108 Z2276 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3647,(R Z7499 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u1 Z825 1),(R Z4654 u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u127 Z1589 127),(R Z5341 u102 102),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2556,Z5869,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z366 71),Z3967,(R (R (R Z7746 u28 28) u98 98) u116 116),(R u71 Z366 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4838 u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1813,(R Z5459 u102 102),Z1813,Z1813⟩,⟨(R u127 (R u119 Z2856 119) 127),Z6904,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨Z540,Z4254,Z540,Z540⟩,⟨Z1182,(R Z4973 u93 93),Z1182,Z1182⟩,⟨Z2030,(R Z5575 u93 93),Z2030,Z2030⟩,⟨(R u126 Z3208 126),(R Z7074 u98 98),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3506,(R Z7333 u28 28),(R u65 Z27 65)⟩,⟨(R u7 Z725 7),Z4460,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1421,Z5252,Z1421,Z1421⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5735 u102 102) u112 112),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨Z290,Z3742,(R (R Z7544 u98 98) u116 116),Z290⟩,⟨Z882,Z4712,Z882,Z882⟩,⟨Z1643,(R (R Z5366 u102 102) u112 112),Z1643,Z1643⟩,⟨Z2613,(R Z6769 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z422 65),Z4020,(R (R Z7810 u98 98) u116 116),(R u65 Z422 65)⟩,⟨(R Z1070 u93 93),Z4871,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1839 u44 44),(R Z5488 u112 112),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6934,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z577,Z4284,Z577,Z577⟩,⟨Z1217,(R Z4995 u112 112),Z1217,Z1217⟩,⟨(R Z2079 u102 102),(R Z5606 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3317,Z7176,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,(R Z7409 u116 116),(R u1 Z43 1)⟩,⟨Z765,(R (R Z4528 u102 102) u112 112),Z765,Z765⟩,⟨(R u84 Z1438 84),Z5286,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2412,(R Z5799 u112 112),Z2412,Z2412⟩⟩,⟨⟨(R u7 Z317 7),Z3789,(R (R Z7595 u28 28) u116 116),(R u7 Z317 7)⟩,⟨Z907,Z4771,Z907,Z907⟩,⟨(R u1 Z1668 1),(R Z5398 u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2669,(R Z6819 u28 28),Z2669,Z2669⟩⟩,⟨⟨Z469,Z4074,Z469,Z469⟩,⟨Z1107,Z4895,Z1107,Z1107⟩,⟨(R Z1919 u102 102),(R (R Z5525 u93 93) u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2956 121),Z6975,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z605,Z4318,Z605,Z605⟩,⟨(R u57 Z1248 57),(R Z5029 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z5640,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3355,Z7215,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3610,(R (R Z7445 u28 28) u98 98),(R u71 (R u65 Z125 65) 71)⟩,⟨Z790,Z4602,Z790,Z790⟩,⟨Z1553,(R Z5316 u102 102),Z1553,Z1553⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5838 u112 112),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨Z334,Z3858,(R Z7676 u116 116),Z334⟩,⟨(R u84 Z950 84),Z4801,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1770,(R Z5436 u112 112),Z1770,Z1770⟩,⟨(R u119 Z2757 119),Z6884,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨Z499,Z4191,Z499,Z499⟩,⟨(R u7 Z1132 7),Z4944,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),(R Z5553 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3048 121),(R Z7025 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z654,Z4360,Z654,Z654⟩,⟨Z1328,Z5196,Z1328,Z1328⟩,⟨(R u108 Z2217 108),Z5683,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3413,(R Z7248 u28 28),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3471,(R Z7299 u98 98),(R u1 Z14 1)⟩,⟨(R Z703 u110 110),(R Z4425 u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1379,(R Z5230 u93 93),Z1379,Z1379⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5720 u102 102),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3661,Z7505,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z845 65),(R Z4660 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1606,Z5346,Z1606,Z1606⟩,⟨Z2576,Z6725,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z370 71),Z3984,(R Z7754 u28 28),(R u71 Z370 71)⟩,⟨Z1023,Z4844,Z1023,Z1023⟩,⟨Z1817,Z5473,Z1817,Z1817⟩,⟨(R u127 (R u119 Z2862 119) 127),Z6912,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨Z545,(R Z4259 u93 93),Z545,Z545⟩,⟨Z1198,(R Z4980 u102 102),Z1198,Z1198⟩,⟨Z2042,Z5590,Z2042,Z2042⟩,⟨(R u127 Z3247 127),(R Z7085 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3522,Z7338,(R u65 Z31 65)⟩,⟨(R u71 Z739 71),Z4478,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u84 Z1425 84),(R Z5260 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5740 u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩⟩,⟨⟨(R Z297 u102 102),Z3756,Z7567,(R Z297 u102 102)⟩,⟨(R u84 Z891 84),Z4736,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1650,(R Z5370 u102 102),Z1650,Z1650⟩,⟨(R Z2635 u55 55),(R Z6783 u28 28),(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨(R u65 Z430 65),Z4026,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1075 u93 93),(R Z4876 u112 112),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u108 Z1862 108),(R Z5492 u112 112),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u119 Z2913 119),Z6941,(R u119 Z2913 119),(R u119 Z2913 119)⟩⟩,⟨⟨(R u108 Z581 108),Z4290,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1222,Z5000,Z1222,Z1222⟩,⟨Z2083,Z5620,Z2083,Z2083⟩,⟨Z3323,Z7190,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,Z7416,(R u65 Z63 65)⟩,⟨Z771,(R Z4534 u102 102),Z771,Z771⟩,⟨Z1461,Z5290,Z1461,Z1461⟩,⟨Z2438,(R Z5817 u112 112),Z2438,Z2438⟩⟩,⟨⟨(R u71 Z321 71),Z3806,(R Z7625 u116 116),(R u71 Z321 71)⟩,⟨Z915,(R Z4777 u112 112),Z915,Z915⟩,⟨(R u65 Z1700 65),Z5403,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2677,(R Z6842 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u106 Z476 106),Z4088,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1114,Z4925,Z1114,Z1114⟩,⟨Z1923,(R Z5529 u93 93),Z1923,Z1923⟩,⟨(R u121 Z2963 121),Z6983,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z623,(R Z4326 u102 102),Z623,Z623⟩,⟨(R u121 Z1276 121),Z5033,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R (R Z5656 u102 102) u112 112),Z2189,Z2189⟩,⟨Z3373,(R Z7219 u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3615,(R Z7450 u28 28),(R Z162 u20 20)⟩,⟨Z801,(R Z4623 u112 112),Z801,Z801⟩,⟨Z1558,Z5321,Z1558,Z1558⟩,⟨(R u57 Z2515 57),(R Z5843 u112 112),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z338 7),Z3862,(R Z7705 u98 98),(R u7 Z338 7)⟩,⟨(R u84 Z997 84),(R Z4814 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1787,Z5445,Z1787,Z1787⟩,⟨(R Z2770 u125 125),Z6888,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z512,Z4206,Z512,Z512⟩,⟨(R u7 Z1143 7),Z4953,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),(R Z5561 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3058 121),(R Z7043 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4374 u93 93),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1339 u122 122),(R Z5201 u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u108 Z2223 108),(R Z5689 u112 112),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3424,(R Z7252 u28 28),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z7308,(R u1 Z18 1)⟩,⟨(R u7 Z710 7),(R Z4442 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1386,(R Z5240 u112 112),Z1386,Z1386⟩,⟨(R u46 Z2300 46),(R Z5726 u102 102),(R u46 Z2300 46),(R u46 Z2300 46)⟩⟩,⟨⟨Z267,Z3689,Z7513,Z267⟩,⟨(R u65 Z853 65),(R Z4665 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5355,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6751,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z392 1),(R Z3994 u93 93),(R Z7769 u98 98),(R u1 Z392 1)⟩,⟨Z1034,(R (R Z4852 u102 102) u112 112),Z1034,Z1034⟩,⟨Z1822,Z5477,Z1822,Z1822⟩,⟨(R u127 (R u119 Z2868 119) 127),Z6920,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨Z551,Z4266,Z551,Z551⟩,⟨Z1206,Z4985,Z1206,Z1206⟩,⟨Z2050,Z5594,Z2050,Z2050⟩,⟨(R u127 (R u119 Z3257 119) 127),(R Z7128 u28 28),(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3530,(R Z7357 u28 28),Z35⟩,⟨(R u71 Z746 71),Z4490,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u84 Z1429 84),(R Z5264 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5747 u102 102),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩⟩,⟨⟨(R u7 Z305 7),Z3775,Z7581,(R u7 Z305 7)⟩,⟨Z897,Z4742,Z897,Z897⟩,⟨Z1654,Z5384,Z1654,Z1654⟩,⟨Z2655,Z6788,Z2655,Z2655⟩⟩,⟨⟨Z441,Z4038,Z441,Z441⟩,⟨Z1082,(R Z4884 u112 112),Z1082,Z1082⟩,⟨Z1877,(R Z5509 u93 93),Z1877,Z1877⟩,⟨(R Z2930 u116 116),Z6954,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u108 Z587 108),Z4296,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u84 Z1226 84),(R Z5006 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2105 u42 42),Z5630,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3333,Z7195,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R Z7426 u98 98),(R u65 Z69 65)⟩,⟨Z777,(R Z4544 u102 102),Z777,Z777⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5296 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u127 Z2443 127),(R Z5821 u112 112),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z326 71),Z3829,Z7637,(R u71 Z326 71)⟩,⟨(R Z938 u20 20),Z4784,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1706 u98 98),(R Z5419 u93 93),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2719,(R Z6856 u98 98),Z2719,Z2719⟩⟩,⟨⟨(R u106 Z481 106),Z4098,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1121,(R Z4930 u112 112),Z1121,Z1121⟩,⟨(R u46 Z1929 46),(R (R (R Z5535 u93 93) u102 102) u112 112),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u57 Z3021 57),(R Z6995 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z632,(R Z4342 u112 112),Z632,Z632⟩,⟨Z1296,(R Z5038 u112 112),Z1296,Z1296⟩,⟨Z2206,(R Z5660 u102 102),Z2206,Z2206⟩,⟨Z3380,Z7227,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3632,(R Z7465 u98 98),(R Z166 u20 20)⟩,⟨(R Z808 u112 112),Z4636,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1574,(R (R Z5329 u93 93) u102 102),Z1574,Z1574⟩,⟨(R u121 Z2538 121),(R Z5848 u112 112),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3868,(R Z7716 u116 116),(R u7 Z342 7)⟩,⟨(R u84 Z1002 84),(R Z4823 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1791,Z5449,Z1791,Z1791⟩,⟨(R u126 Z2809 126),Z6892,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z519,Z4224,Z519,Z519⟩,⟨(R u71 Z1163 71),(R Z4959 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),(R (R Z5566 u93 93) u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7057,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z680,(R Z4392 u93 93),Z680,Z680⟩,⟨Z1355,Z5210,Z1355,Z1355⟩,⟨Z2230,Z5694,Z2230,Z2230⟩,⟨Z3430,(R Z7265 u98 98),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3443,Z7275,(R u1 Z4 1)⟩,⟨Z689,(R Z4400 u93 93),Z689,Z689⟩,⟨Z1368,Z5217,Z1368,Z1368⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5700,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩⟩,⟨⟨Z189,Z3642,(R Z7481 u116 116),Z189⟩,⟨(R u1 Z817 1),(R Z4650 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1585,(R Z5335 u93 93),Z1585,Z1585⟩,⟨(R u121 Z2548 121),Z5858,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z3919 u93 93),(R (R Z7741 u28 28) u98 98),(R u71 Z363 71)⟩,⟨(R u84 Z1013 84),Z4834,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1799,(R Z5456 u102 102),Z1799,Z1799⟩,⟨(R u127 (R u119 Z2853 119) 127),Z6898,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨Z531,Z4243,Z531,Z531⟩,⟨(R u71 Z1172 71),(R (R Z4968 u93 93) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),(R Z5572 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7069,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3501,(R Z7322 u28 28),(R u65 Z23 65)⟩,⟨(R u7 Z720 7),Z4450,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1391,Z5249,Z1391,Z1391⟩,⟨Z2334,(R (R Z5732 u102 102) u112 112),Z2334,Z2334⟩⟩,⟨⟨Z272,Z3706,(R (R Z7529 u28 28) u116 116),Z272⟩,⟨Z869,Z4682,Z869,Z869⟩,⟨Z1638,Z5361,Z1638,Z1638⟩,⟨(R (R (R Z2610 u98 98) u116 116) u122 122),Z6761,(R (R (R Z2610 u98 98) u116 116) u122 122),(R (R (R Z2610 u98 98) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4006 u102 102),(R Z7789 u116 116),(R u65 Z415 65)⟩,⟨Z1049,(R Z4857 u102 102),Z1049,Z1049⟩,⟨Z1831,Z5484,Z1831,Z1831⟩,⟨(R (R (R Z2899 u54 54) u55 55) u64 64),Z6926,(R (R (R Z2899 u54 54) u55 55) u64 64),(R (R (R Z2899 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4278,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1212,(R Z4991 u102 102),Z1212,Z1212⟩,⟨Z2075,(R Z5603 u102 102),Z2075,Z2075⟩,⟨(R u126 Z3301 126),(R Z7156 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,(R Z7386 u116 116),(R u1 Z40 1)⟩,⟨Z758,(R Z4518 u102 102),Z758,Z758⟩,⟨(R u84 Z1434 84),Z5280,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2405,(R Z5796 u112 112),Z2405,Z2405⟩⟩,⟨⟨(R u7 Z314 7),Z3783,(R Z7591 u28 28),(R u7 Z314 7)⟩,⟨(R u84 Z904 84),Z4748,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1659,Z5392,Z1659,Z1659⟩,⟨(R Z2663 u116 116),(R Z6808 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z457,Z4064,Z457,Z457⟩,⟨(R (R Z1102 u30 30) u54 54),Z4890,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1908,(R (R Z5521 u93 93) u102 102),Z1908,Z1908⟩,⟨(R u57 Z2947 57),Z6971,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z593,Z4306,Z593,Z593⟩,⟨(R u57 Z1239 57),(R Z5022 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),(R Z5636 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3351,(R Z7205 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3594,(R Z7436 u98 98),(R u7 (R u1 Z100 1) 7)⟩,⟨Z783,(R Z4594 u112 112),Z783,Z783⟩,⟨(R u126 Z1545 126),(R Z5313 u93 93),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u46 Z2458 46),Z5828,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u71 Z331 71),Z3837,(R Z7662 u98 98),(R u71 Z331 71)⟩,⟨(R u84 Z945 84),(R Z4792 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1736 u42 42),(R Z5427 u93 93),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6867 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z487,Z4112,Z487,Z487⟩,⟨Z1127,Z4939,Z1127,Z1127⟩,⟨(R u46 Z1939 46),(R (R Z5540 u93 93) u102 102),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7014 u98 98) u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z651 u93 93),Z4350,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1317,Z5048,Z1317,Z1317⟩,⟨(R Z2212 u44 44),(R Z5680 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3388,Z7241,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3465,Z7293,(R u1 Z11 1)⟩,⟨(R Z700 u110 110),(R Z4412 u93 93),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1373,(R Z5227 u93 93),Z1373,Z1373⟩,⟨(R u108 Z2277 108),(R Z5717 u102 102),(R u108 Z2277 108),(R u108 Z2277 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3649,Z7501,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z827 1),(R Z4655 u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u127 Z1597 127),Z5343,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2560,Z6713,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z367 71),Z3974,(R Z7749 u28 28),(R u71 Z367 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4841,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1814,(R Z5460 u102 102),Z1814,Z1814⟩,⟨(R u119 Z2858 119),Z6905,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨Z541,Z4255,Z541,Z541⟩,⟨Z1184,(R Z4975 u93 93),Z1184,Z1184⟩,⟨Z2036,(R Z5577 u93 93),Z2036,Z2036⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7075,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3517,Z7334,(R u65 Z28 65)⟩,⟨Z728,Z4462,Z728,Z728⟩,⟨(R u84 Z1422 84),Z5253,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5736 u102 102) u112 112),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨Z294,Z3749,Z7547,Z294⟩,⟨Z884,Z4722,Z884,Z884⟩,⟨Z1644,(R Z5367 u102 102),Z1644,Z1644⟩,⟨Z2623,(R Z6771 u98 98),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z424 65),(R Z4022 u112 112),(R Z7825 u116 116),(R u65 Z424 65)⟩,⟨Z1072,Z4872,Z1072,Z1072⟩,⟨(R u108 Z1849 108),(R Z5489 u112 112),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u119 Z2907 119),(R Z6938 u98 98),(R u119 Z2907 119),(R u119 Z2907 119)⟩⟩,⟨⟨Z578,(R Z4286 u112 112),Z578,Z578⟩,⟨(R u84 Z1219 84),Z4996,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2080 u102 102) u112 112),Z5617,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3318,(R Z7178 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,Z7412,(R u1 Z44 1)⟩,⟨Z768,(R Z4529 u102 102),Z768,Z768⟩,⟨(R u84 Z1440 84),Z5287,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2423,(R Z5800 u112 112),Z2423,Z2423⟩⟩,⟨⟨(R u71 Z318 71),Z3801,(R Z7605 u98 98),(R u71 Z318 71)⟩,⟨Z908,Z4772,Z908,Z908⟩,⟨(R u1 Z1672 1),(R Z5399 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2671,(R Z6839 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u106 Z470 106),(R Z4079 u102 102),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1108,Z4899,Z1108,Z1108⟩,⟨(R Z1920 u102 102),(R Z5526 u93 93),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z2957 121),Z6976,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z609,Z4319,Z609,Z609⟩,⟨(R u121 Z1265 121),Z5030,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),Z5643,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3357,Z7216,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3611,(R Z7446 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z795,Z4610,Z795,Z795⟩,⟨Z1554,Z5318,Z1554,Z1554⟩,⟨Z2507,(R Z5839 u112 112),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z335 7),Z3859,(R Z7680 u116 116),(R u7 Z335 7)⟩,⟨(R u84 Z952 84),(R Z4802 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1773,Z5437,Z1773,Z1773⟩,⟨(R u119 Z2758 119),Z6885,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨Z500,(R Z4199 u93 93),Z500,Z500⟩,⟨(R u7 Z1135 7),(R Z4945 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),(R Z5555 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7029 u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u46 Z656 46),Z4362,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1336 u122 122),(R Z5197 u102 102),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u108 Z2219 108),Z5685,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3415,(R (R Z7249 u28 28) u98 98),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3472,Z7300,(R u1 Z15 1)⟩,⟨(R Z704 u110 110),(R Z4426 u102 102),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1381,(R Z5231 u93 93),Z1381,Z1381⟩,⟨(R u108 Z2288 108),(R Z5722 u102 102),(R u108 Z2288 108),(R u108 Z2288 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3663,Z7506,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z847 65),(R Z4662 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1614,Z5349,Z1614,Z1614⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6738 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z386,Z3986,(R (R Z7757 u28 28) u116 116),Z386⟩,⟨Z1028,Z4846,Z1028,Z1028⟩,⟨Z1818,(R Z5474 u112 112),Z1818,Z1818⟩,⟨(R u119 Z2863 119),(R Z6915 u116 116),(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨Z546,(R Z4260 u93 93),Z546,Z546⟩,⟨Z1202,Z4982,Z1202,Z1202⟩,⟨Z2044,(R Z5591 u112 112),Z2044,Z2044⟩,⟨(R u127 (R u119 Z3254 119) 127),(R Z7097 u28 28),(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,Z7340,(R u65 Z32 65)⟩,⟨(R u71 Z740 71),Z4482,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1426,(R (R Z5261 u102 102) u112 112),Z1426,Z1426⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5741 u102 102),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩⟩,⟨⟨(R Z298 u102 102),Z3757,(R Z7568 u28 28),(R Z298 u102 102)⟩,⟨(R u84 Z892 84),Z4738,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1651,(R Z5371 u102 102),Z1651,Z1651⟩,⟨Z2637,Z6784,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z431 65),Z4028,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1076,Z4880,Z1076,Z1076⟩,⟨(R (R Z1867 u98 98) u116 116),Z5494,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u119 Z2914 119),(R Z6944 u116 116),(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R u108 Z582 108),Z4291,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1223,(R Z5003 u102 102),Z1223,Z1223⟩,⟨(R u57 Z2095 57),Z5621,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,Z7191,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3570,Z7418,(R u65 Z64 65)⟩,⟨Z774,(R Z4535 u102 102),Z774,Z774⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5292 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u127 Z2439 127),(R Z5818 u112 112),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 Z322 71),Z3823,(R Z7633 u28 28),(R u71 Z322 71)⟩,⟨Z917,Z4778,Z917,Z917⟩,⟨(R u65 Z1701 65),Z5408,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2678,(R Z6843 u28 28),Z2678,Z2678⟩⟩,⟨⟨Z478,Z4092,Z478,Z478⟩,⟨Z1115,(R Z4926 u102 102),Z1115,Z1115⟩,⟨Z1925,(R Z5530 u93 93),Z1925,Z1925⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6985,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z625,Z4334,Z625,Z625⟩,⟨(R u121 Z1277 121),Z5034,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2200,(R Z5657 u102 102),Z2200,Z2200⟩,⟨Z3375,Z7220,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z163,Z3616,(R (R Z7451 u28 28) u116 116),Z163⟩,⟨Z805,(R Z4624 u112 112),Z805,Z805⟩,⟨Z1559,Z5324,Z1559,Z1559⟩,⟨(R u57 Z2518 57),(R Z5844 u112 112),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3863,(R Z7707 u98 98),(R u7 Z339 7)⟩,⟨(R u84 Z998 84),(R (R Z4815 u93 93) u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1788,Z5446,Z1788,Z1788⟩,⟨(R u126 Z2800 126),Z6889,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z514,Z4208,Z514,Z514⟩,⟨(R u7 Z1146 7),Z4954,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),(R Z5562 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),Z7050,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4378 u93 93) u102 102),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1340 u122 122),Z5203,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u108 Z2224 108),(R Z5690 u112 112),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3425,(R Z7254 u28 28),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,Z7309,(R u65 Z19 65)⟩,⟨(R u7 Z713 7),(R Z4443 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1387,Z5241,Z1387,Z1387⟩,⟨(R u46 Z2302 46),(R Z5727 u102 102),(R u46 Z2302 46),(R u46 Z2302 46)⟩⟩,⟨⟨Z268,Z3690,Z7515,Z268⟩,⟨(R u65 Z854 65),(R Z4666 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5356 u112 112),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6752,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z396 1),(R Z3996 u93 93),(R Z7771 u98 98),(R u1 Z396 1)⟩,⟨Z1038,(R Z4853 u102 102),Z1038,Z1038⟩,⟨Z1824,Z5478,Z1824,Z1824⟩,⟨(R u127 (R u119 Z2869 119) 127),Z6921,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨Z557,(R Z4269 u102 102),Z557,Z557⟩,⟨(R Z1207 u20 20),Z4986,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2052,(R Z5599 u102 102),Z2052,Z2052⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7131 u28 28),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3531,(R (R Z7360 u28 28) u116 116),(R u1 Z36 1)⟩,⟨(R u71 Z748 71),Z4491,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1430,(R Z5265 u102 102),Z1430,Z1430⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5748 u102 102),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩⟩,⟨⟨(R u7 Z306 7),Z3776,(R Z7586 u116 116),(R u7 Z306 7)⟩,⟨Z899,(R Z4744 u112 112),Z899,Z899⟩,⟨Z1655,Z5385,Z1655,Z1655⟩,⟨(R u119 Z2656 119),Z6790,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨Z443,Z4040,Z443,Z443⟩,⟨Z1088,(R Z4885 u112 112),Z1088,Z1088⟩,⟨Z1879,(R (R Z5510 u93 93) u102 102),Z1879,Z1879⟩,⟨(R u57 Z2939 57),(R Z6957 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u108 Z588 108),Z4300,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u84 Z1227 84),(R Z5007 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5632 u112 112),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3335,Z7197,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3579,Z7427,(R Z87 u98 98)⟩,⟨Z778,(R Z4545 u102 102),Z778,Z778⟩,⟨(R u126 Z1539 126),Z5299,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u127 Z2444 127),Z5823,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z327 71),Z3830,(R Z7641 u116 116),(R u71 Z327 71)⟩,⟨(R Z940 u20 20),(R Z4785 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1715,(R (R Z5420 u93 93) u102 102),Z1715,Z1715⟩,⟨Z2738,(R Z6858 u98 98),Z2738,Z2738⟩⟩,⟨⟨(R u106 Z482 106),Z4100,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1123,Z4931,Z1123,Z1123⟩,⟨Z1931,(R (R Z5536 u93 93) u102 102),Z1931,Z1931⟩,⟨(R u57 Z3022 57),(R Z6996 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4343 u112 112),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5039 u112 112),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2207,(R Z5661 u102 102),Z2207,Z2207⟩,⟨Z3382,(R Z7228 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3633,(R (R Z7466 u98 98) u116 116),(R u84 Z183 84)⟩,⟨(R Z809 u112 112),Z4640,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R Z1577 u63 63),(R Z5331 u93 93),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2541 121),(R Z5850 u112 112),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3875,(R Z7725 u116 116),(R u7 Z343 7)⟩,⟨(R u84 Z1004 84),Z4829,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1792,Z5450,Z1792,Z1792⟩,⟨(R u126 Z2813 126),(R Z6893 u98 98),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z522,(R Z4226 u112 112),Z522,Z522⟩,⟨(R u119 (R u71 Z1165 71) 119),Z4960,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R (R Z5567 u93 93) u112 112),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7060 u98 98),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z681,(R (R Z4394 u93 93) u112 112),Z681,Z681⟩,⟨Z1358,(R Z5211 u102 102),Z1358,Z1358⟩,⟨Z2232,Z5695,Z2232,Z2232⟩,⟨Z3433,(R Z7267 u98 98),Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R Z7276 u116 116),(R u1 Z5 1)⟩,⟨Z690,(R Z4407 u93 93),Z690,Z690⟩,⟨Z1369,Z5218,Z1369,Z1369⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5702,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩⟩,⟨⟨Z194,Z3644,Z7489,Z194⟩,⟨(R u1 Z819 1),(R Z4651 u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u127 Z1586 127),(R Z5337 u93 93),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 Z2550 121),Z5860,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3927,(R (R Z7742 u28 28) u98 98),(R u71 Z364 71)⟩,⟨(R u84 Z1017 84),Z4835,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1802,(R (R Z5457 u102 102) u112 112),Z1802,Z1802⟩,⟨(R u119 Z2854 119),(R Z6899 u116 116),(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨Z535,Z4244,Z535,Z535⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z4971 u93 93),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z5573 u93 93),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u126 Z3201 126),Z7070,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3503,Z7326,(R u65 Z25 65)⟩,⟨(R u7 Z722 7),Z4456,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1392,Z5250,Z1392,Z1392⟩,⟨Z2336,(R (R Z5733 u102 102) u112 112),Z2336,Z2336⟩⟩,⟨⟨Z284,Z3716,(R Z7539 u98 98),Z284⟩,⟨Z873,Z4698,Z873,Z873⟩,⟨Z1640,(R Z5364 u102 102),Z1640,Z1640⟩,⟨(R (R Z2611 u98 98) u122 122),(R Z6762 u116 116),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z4014,(R Z7798 u98 98),(R u65 Z418 65)⟩,⟨Z1053,(R Z4869 u112 112),Z1053,Z1053⟩,⟨Z1834,Z5485,Z1834,Z1834⟩,⟨(R (R (R Z2900 u54 54) u55 55) u64 64),(R Z6930 u116 116),(R (R (R Z2900 u54 54) u55 55) u64 64),(R (R (R Z2900 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z575,Z4279,Z575,Z575⟩,⟨(R u84 Z1213 84),Z4993,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z5604 u102 102),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u126 Z3303 126),Z7158,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3548,(R Z7403 u98 98),(R u1 Z41 1)⟩,⟨Z759,(R Z4524 u102 102),Z759,Z759⟩,⟨(R u84 Z1435 84),Z5281,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2406,(R Z5797 u112 112),Z2406,Z2406⟩⟩,⟨⟨(R u7 Z315 7),Z3784,(R Z7592 u28 28),(R u7 Z315 7)⟩,⟨(R u84 Z905 84),Z4749,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u1 Z1663 1),Z5394,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,Z6811,Z2667,Z2667⟩⟩,⟨⟨(R Z462 u42 42),(R Z4066 u93 93),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1103,Z4891,Z1103,Z1103⟩,⟨Z1909,(R Z5523 u93 93),Z1909,Z1909⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6972 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z599,(R Z4315 u93 93),Z599,Z599⟩,⟨(R u57 Z1242 57),Z5024,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z5638,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3352,Z7210,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3608,Z7439,(R u7 (R u1 Z101 1) 7)⟩,⟨Z785,(R Z4595 u112 112),Z785,Z785⟩,⟨(R u126 Z1546 126),Z5314,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2463,Z5833,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z332 71),Z3841,(R (R Z7665 u98 98) u116 116),(R u71 Z332 71)⟩,⟨(R u84 Z947 84),Z4793,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1738 u42 42),Z5431,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u119 Z2748 119),(R Z6876 u116 116),(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨Z493,Z4114,Z493,Z493⟩,⟨Z1128,Z4940,Z1128,Z1128⟩,⟨(R u46 Z1942 46),(R Z5551 u93 93),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z3046 121),Z7017,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z652,Z4356,Z652,Z652⟩,⟨Z1322,Z5051,Z1322,Z1322⟩,⟨(R Z2213 u44 44),Z5681,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3390,Z7243,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3469,Z7295,(R u1 Z12 1)⟩,⟨(R Z701 u110 110),(R Z4414 u93 93),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1375,(R (R Z5228 u93 93) u112 112),Z1375,Z1375⟩,⟨(R u108 (R u106 Z2282 106) 108),(R (R Z5718 u102 102) u112 112),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3651,(R Z7502 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z840 65),(R Z4658 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u127 Z1598 127),Z5344,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2564,Z6719,Z2564,Z2564⟩⟩,⟨⟨(R u71 Z368 71),Z3976,(R Z7751 u28 28),(R u71 Z368 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4842 u112 112),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1815,(R Z5461 u102 102),Z1815,Z1815⟩,⟨(R u127 (R u119 Z2859 119) 127),(R Z6907 u28 28),(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨Z543,Z4256,Z543,Z543⟩,⟨Z1191,(R Z4976 u93 93),Z1191,Z1191⟩,⟨Z2038,(R Z5587 u102 102),Z2038,Z2038⟩,⟨(R u127 (R u119 Z3245 119) 127),Z7079,(R u127 (R u119 Z3245 119) 127),(R u127 (R u119 Z3245 119) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3519,(R Z7335 u98 98),(R u65 Z29 65)⟩,⟨(R u71 Z733 71),(R Z4470 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1423,Z5256,Z1423,Z1423⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5738 u102 102),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨(R Z295 u102 102),Z3750,(R Z7550 u116 116),(R Z295 u102 102)⟩,⟨(R Z885 u20 20),Z4734,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1646,(R Z5368 u102 102),Z1646,Z1646⟩,⟨Z2629,Z6780,Z2629,Z2629⟩⟩,⟨⟨(R u65 Z427 65),(R Z4023 u112 112),(R Z7830 u116 116),(R u65 Z427 65)⟩,⟨(R Z1073 u93 93),Z4873,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1851,(R Z5490 u112 112),Z1851,Z1851⟩,⟨(R u119 Z2908 119),Z6939,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨(R u108 Z579 108),(R Z4287 u112 112),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u84 Z1220 84),Z4997,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2081 u112 112),(R Z5618 u112 112),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3319,Z7188,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R Z7413 u28 28),(R u1 Z45 1)⟩,⟨Z769,(R Z4531 u102 102),Z769,Z769⟩,⟨Z1443,Z5288,Z1443,Z1443⟩,⟨(R Z2425 u63 63),Z5802,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u71 Z319 71),Z3803,(R Z7607 u98 98),(R u71 Z319 71)⟩,⟨Z909,(R Z4773 u102 102),Z909,Z909⟩,⟨(R u1 Z1675 1),(R Z5400 u112 112),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2672,(R (R Z6840 u28 28) u98 98),Z2672,Z2672⟩⟩,⟨⟨Z472,(R Z4080 u102 102),Z472,Z472⟩,⟨Z1109,Z4921,Z1109,Z1109⟩,⟨(R Z1921 u102 102),(R Z5527 u93 93),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z2961 121),Z6979,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z620,Z4322,Z620,Z620⟩,⟨(R u121 Z1270 121),Z5031,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5654 u102 102),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3359,(R Z7217 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3613,(R Z7447 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z796,Z4614,Z796,Z796⟩,⟨Z1555,Z5319,Z1555,Z1555⟩,⟨(R u57 Z2509 57),(R Z5840 u112 112),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z336 7),Z3860,(R Z7692 u28 28),(R u7 Z336 7)⟩,⟨Z961,(R Z4806 u112 112),Z961,Z961⟩,⟨Z1779,Z5439,Z1779,Z1779⟩,⟨(R u119 Z2761 119),Z6886,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨Z503,(R Z4200 u93 93),Z503,Z503⟩,⟨(R u7 Z1137 7),Z4946,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),(R (R Z5559 u93 93) u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7038,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z657,(R Z4370 u93 93),Z657,Z657⟩,⟨(R Z1337 u122 122),Z5199,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u108 Z2220 108),(R Z5687 u112 112),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3417,(R Z7250 u28 28),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3475,Z7301,(R u1 Z16 1)⟩,⟨Z705,Z4434,Z705,Z705⟩,⟨Z1384,Z5235,Z1384,Z1384⟩,⟨(R (R u108 Z2293 108) u112 112),(R Z5723 u102 102),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3665,Z7507,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z849 65),(R Z4663 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5352 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6745,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z387,Z3988,(R (R Z7761 u28 28) u116 116),Z387⟩,⟨Z1030,(R Z4850 u102 102),Z1030,Z1030⟩,⟨Z1819,Z5475,Z1819,Z1819⟩,⟨(R u127 (R u119 Z2865 119) 127),Z6917,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨Z547,Z4262,Z547,Z547⟩,⟨(R Z1203 u20 20),Z4983,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2047,Z5592,Z2047,Z2047⟩,⟨(R u127 (R u119 Z3255 119) 127),(R Z7108 u28 28),(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3527,Z7347,(R u65 Z33 65)⟩,⟨(R u71 Z742 71),(R Z4486 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1427,(R Z5262 u102 102),Z1427,Z1427⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5744 u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨(R u7 Z302 7),Z3762,Z7572,(R u7 Z302 7)⟩,⟨(R u84 Z894 84),Z4739,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1652,Z5382,Z1652,Z1652⟩,⟨(R u119 Z2651 119),Z6786,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨Z436,Z4030,Z436,Z436⟩,⟨Z1077,Z4881,Z1077,Z1077⟩,⟨Z1871,Z5496,Z1871,Z1871⟩,⟨Z2920,Z6950,Z2920,Z2920⟩⟩,⟨⟨Z583,Z4292,Z583,Z583⟩,⟨Z1224,(R Z5004 u102 102),Z1224,Z1224⟩,⟨(R u57 Z2097 57),(R Z5625 u112 112),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3327,(R Z7192 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,Z7420,(R u65 Z66 65)⟩,⟨Z775,(R Z4539 u102 102),Z775,Z775⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5293 u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2440,(R Z5819 u112 112),Z2440,Z2440⟩⟩,⟨⟨(R u71 Z324 71),Z3827,Z7634,(R u71 Z324 71)⟩,⟨Z932,Z4779,Z932,Z932⟩,⟨(R u65 Z1703 65),Z5409,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2680,(R Z6845 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u106 Z479 106),(R Z4094 u112 112),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1118,Z4928,Z1118,Z1118⟩,⟨(R u46 Z1926 46),(R (R Z5533 u93 93) u102 102),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3018,(R Z6990 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z626,Z4338,Z626,Z626⟩,⟨(R Z1282 u93 93),(R Z5036 u112 112),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2202,(R Z5658 u102 102),Z2202,Z2202⟩,⟨Z3376,Z7224,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3619,(R Z7461 u98 98),(R Z164 u20 20)⟩,⟨(R Z806 u112 112),Z4628,(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1564,(R Z5327 u93 93),Z1564,Z1564⟩,⟨(R u57 Z2524 57),(R Z5845 u112 112),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3864,(R (R Z7710 u98 98) u116 116),(R u7 Z340 7)⟩,⟨(R u84 Z999 84),(R (R Z4819 u93 93) u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1789,(R Z5447 u112 112),Z1789,Z1789⟩,⟨(R u126 Z2803 126),Z6890,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z515,(R Z4209 u102 102),Z515,Z515⟩,⟨(R u71 Z1158 71),(R Z4955 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),(R Z5563 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3060 121),Z7054,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4379 u93 93) u102 102),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1341,Z5205,Z1341,Z1341⟩,⟨(R u108 Z2225 108),(R Z5691 u112 112),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3427,(R (R Z7255 u28 28) u116 116),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R Z7312 u98 98),(R u65 Z20 65)⟩,⟨(R u7 Z714 7),Z4446,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1388,Z5242,Z1388,Z1388⟩,⟨(R u46 Z2304 46),(R Z5728 u102 102),(R u46 Z2304 46),(R u46 Z2304 46)⟩⟩,⟨⟨Z269,Z3691,Z7517,Z269⟩,⟨(R u65 Z856 65),(R Z4667 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1633,Z5357,Z1633,Z1633⟩,⟨Z2593,(R Z6754 u28 28),Z2593,Z2593⟩⟩,⟨⟨(R u1 Z398 1),Z3998,(R (R Z7774 u98 98) u116 116),(R u1 Z398 1)⟩,⟨Z1041,(R Z4854 u102 102),Z1041,Z1041⟩,⟨Z1825,(R Z5481 u112 112),Z1825,Z1825⟩,⟨(R u119 Z2874 119),(R Z6922 u28 28),(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4270 u102 102),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1208 u20 20),Z4987,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2053,(R Z5600 u102 102),Z2053,Z2053⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7132 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3534,Z7364,(R u1 Z37 1)⟩,⟨(R u71 Z749 71),Z4494,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u84 Z1431 84),(R Z5266 u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5750 u102 102),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩⟩,⟨⟨(R u7 Z308 7),Z3778,(R Z7588 u28 28),(R u7 Z308 7)⟩,⟨(R u84 Z901 84),Z4745,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1656,Z5387,Z1656,Z1656⟩,⟨(R u119 Z2657 119),(R Z6791 u116 116),(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨Z446,Z4042,Z446,Z446⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4886 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1893,(R Z5513 u93 93),Z1893,Z1893⟩,⟨(R u57 Z2941 57),Z6959,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u108 Z590 108),Z4302,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1228,(R Z5008 u102 102),Z1228,Z1228⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5633 u112 112),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3337,Z7199,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z7428,Z88⟩,⟨Z779,(R Z4546 u102 102),Z779,Z779⟩,⟨(R u126 Z1541 126),Z5300,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 Z2446 127),Z5824,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z328 71),Z3832,(R Z7647 u28 28),(R u71 Z328 71)⟩,⟨(R Z941 u20 20),Z4786,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1724,(R Z5423 u93 93),Z1724,Z1724⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R Z6861 u98 98) u116 116),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u106 Z484 106),Z4104,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1124,Z4934,Z1124,Z1124⟩,⟨(R u46 Z1933 46),(R (R Z5537 u93 93) u102 102),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z3032 57),(R (R Z6999 u28 28) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z647,(R Z4344 u112 112),Z647,Z647⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5040 u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2208,Z5672,Z2208,Z2208⟩,⟨Z3384,Z7232,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3635,Z7469,(R u84 Z184 84)⟩,⟨(R Z810 u112 112),Z4642,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z1578 u63 63),(R Z5332 u93 93),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2542 121),Z5854,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3881,(R Z7734 u28 28),(R u7 Z344 7)⟩,⟨(R u84 Z1007 84),(R Z4831 u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1793,Z5451,Z1793,Z1793⟩,⟨(R u126 Z2816 126),Z6894,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z525,(R Z4227 u112 112),Z525,Z525⟩,⟨(R u71 Z1167 71),Z4962,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),(R (R Z5568 u93 93) u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7061,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z683,(R (R Z4396 u93 93) u112 112),Z683,Z683⟩,⟨(R Z1363 u28 28),Z5213,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2233,Z5696,Z2233,Z2233⟩,⟨Z3434,(R (R Z7270 u98 98) u116 116),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R Z7285 u116 116),(R u1 Z6 1)⟩,⟨Z692,(R Z4410 u93 93),Z692,Z692⟩,⟨Z1370,(R Z5223 u93 93),Z1370,Z1370⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5703,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3645,(R Z7491 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u1 Z823 1),(R Z4652 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1588 127),Z5340,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u121 Z2551 121),Z5866,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z3947 u112 112),(R (R Z7743 u28 28) u98 98),(R u71 Z365 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4836,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1805,(R Z5458 u102 102),Z1805,Z1805⟩,⟨(R u119 Z2855 119),Z6901,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨Z538,Z4246,Z538,Z538⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z4972 u93 93) u112 112),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5574 u93 93),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u126 Z3203 126),(R Z7072 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3505,Z7332,(R u65 Z26 65)⟩,⟨(R u7 Z723 7),Z4458,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1393,(R Z5251 u112 112),Z1393,Z1393⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5734 u102 102) u112 112),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨Z287,Z3718,(R Z7541 u98 98),Z287⟩,⟨Z881,Z4702,Z881,Z881⟩,⟨Z1642,(R Z5365 u102 102),Z1642,Z1642⟩,⟨(R (R (R Z2612 u98 98) u116 116) u122 122),Z6767,(R (R (R Z2612 u98 98) u116 116) u122 122),(R (R (R Z2612 u98 98) u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z421 65),Z4018,(R (R Z7801 u98 98) u116 116),(R u65 Z421 65)⟩,⟨Z1056,Z4870,Z1056,Z1056⟩,⟨Z1837,Z5486,Z1837,Z1837⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z6933,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u108 Z576 108),Z4282,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u84 Z1215 84),Z4994,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5605 u102 102),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u126 Z3305 126),Z7174,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,Z7406,(R u1 Z42 1)⟩,⟨Z764,(R (R Z4527 u102 102) u112 112),Z764,Z764⟩,⟨(R u84 Z1437 84),(R Z5285 u112 112),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2408,(R Z5798 u112 112),Z2408,Z2408⟩⟩,⟨⟨(R u7 Z316 7),Z3786,(R Z7594 u28 28),(R u7 Z316 7)⟩,⟨(R u84 Z906 84),Z4768,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u1 Z1666 1),(R Z5397 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2668,Z6818,Z2668,Z2668⟩⟩,⟨⟨(R Z465 u42 42),(R Z4068 u93 93),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1105,Z4894,Z1105,Z1105⟩,⟨Z1914,(R Z5524 u93 93),Z1914,Z1914⟩,⟨(R u121 Z2955 121),Z6973,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z602,(R Z4316 u93 93),Z602,Z602⟩,⟨(R u57 Z1245 57),Z5025,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2125 121),Z5639,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3353,(R Z7213 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3609,(R Z7442 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z787,Z4598,Z787,Z787⟩,⟨(R Z1547 u93 93),Z5315,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u46 Z2469 46),Z5835,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u71 Z333 71),Z3854,Z7673,(R u71 Z333 71)⟩,⟨(R u84 Z948 84),Z4800,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1765,Z5435,Z1765,Z1765⟩,⟨(R u119 Z2749 119),(R Z6881 u116 116),(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨Z497,Z4190,Z497,Z497⟩,⟨Z1129,(R Z4941 u102 102),Z1129,Z1129⟩,⟨Z1977,(R (R Z5552 u93 93) u112 112),Z1977,Z1977⟩,⟨(R u121 Z3047 121),(R Z7020 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z653,Z4358,Z653,Z653⟩,⟨Z1325,Z5195,Z1325,Z1325⟩,⟨(R Z2214 u44 44),Z5682,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3412,(R Z7246 u116 116),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3470,Z7296,(R u1 Z13 1)⟩,⟨(R Z702 u110 110),Z4422,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1378,(R Z5229 u93 93),Z1378,Z1378⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5719 u102 102),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3658,Z7503,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z843 65),(R Z4659 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1600 u93 93),(R Z5345 u112 112),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2570,(R Z6721 u28 28),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z369 71),Z3982,(R (R Z7752 u28 28) u116 116),(R u71 Z369 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4843,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1816,(R Z5462 u102 102),Z1816,Z1816⟩,⟨(R u127 (R u119 Z2860 119) 127),(R Z6909 u98 98),(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨Z544,(R Z4258 u93 93),Z544,Z544⟩,⟨Z1197,Z4979,Z1197,Z1197⟩,⟨Z2041,Z5589,Z2041,Z2041⟩,⟨(R u127 (R u119 Z3246 119) 127),(R Z7080 u116 116),(R u127 (R u119 Z3246 119) 127),(R u127 (R u119 Z3246 119) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3521,Z7337,(R u65 Z30 65)⟩,⟨(R u71 Z736 71),Z4477,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1424,(R Z5259 u102 102),Z1424,Z1424⟩,⟨(R Z2347 u125 125),(R Z5739 u102 102),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R Z296 u102 102),Z3754,(R Z7559 u116 116),(R Z296 u102 102)⟩,⟨(R Z887 u20 20),Z4735,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1649,(R Z5369 u102 102),Z1649,Z1649⟩,⟨(R Z2634 u55 55),Z6781,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4024 u112 112),(R Z7846 u116 116),(R u65 Z428 65)⟩,⟨(R Z1074 u93 93),Z4874,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u108 Z1853 108),(R Z5491 u112 112),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u119 Z2912 119),Z6940,(R u119 Z2912 119),(R u119 Z2912 119)⟩⟩,⟨⟨Z580,(R Z4288 u112 112),Z580,Z580⟩,⟨(R u84 Z1221 84),Z4998,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2082 u102 102) u112 112),Z5619,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z3322,Z7189,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3568,(R Z7415 u98 98),(R u65 Z62 65)⟩,⟨Z770,(R Z4532 u102 102),Z770,Z770⟩,⟨Z1458,Z5289,Z1458,Z1458⟩,⟨(R Z2427 u63 63),Z5807,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),Z3805,(R (R Z7610 u98 98) u116 116),(R u71 Z320 71)⟩,⟨Z910,Z4776,Z910,Z910⟩,⟨(R u65 Z1698 65),(R Z5401 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2674,(R Z6841 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u106 Z473 106),Z4086,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1112,Z4924,Z1112,Z1112⟩,⟨(R Z1922 u102 102),(R Z5528 u93 93),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2962 121),(R Z6980 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z621,Z4324,Z621,Z621⟩,⟨(R u121 Z1271 121),Z5032,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R Z5655 u102 102),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,⟨Z3372,Z7218,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3614,(R Z7448 u28 28),Z141⟩,⟨Z798,(R Z4622 u112 112),Z798,Z798⟩,⟨Z1556,(R Z5320 u112 112),Z1556,Z1556⟩,⟨(R u57 Z2512 57),(R Z5841 u112 112),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z337 7),Z3861,(R (R Z7695 u28 28) u116 116),(R u7 Z337 7)⟩,⟨Z969,Z4809,Z969,Z969⟩,⟨Z1782,(R Z5443 u102 102),Z1782,Z1782⟩,⟨Z2764,Z6887,Z2764,Z2764⟩⟩,⟨⟨Z509,Z4203,Z509,Z509⟩,⟨(R u7 Z1141 7),Z4947,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),(R Z5560 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7040,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z663,(R Z4371 u93 93),Z663,Z663⟩,⟨(R Z1338 u122 122),Z5200,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u108 Z2222 108),(R Z5688 u112 112),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3422,(R Z7251 u28 28),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3488,(R Z7305 u116 116),(R u1 Z17 1)⟩,⟨(R u7 Z707 7),Z4438,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1385,(R Z5236 u102 102),Z1385,Z1385⟩,⟨Z2295,(R (R Z5725 u102 102) u112 112),Z2295,Z2295⟩⟩,⟨⟨Z247,Z3670,(R Z7510 u116 116),Z247⟩,⟨(R u65 Z851 65),(R Z4664 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5354,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2584 u58 58),Z6749,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u1 Z389 1),Z3990,(R (R Z7766 u28 28) u116 116),(R u1 Z389 1)⟩,⟨Z1032,(R Z4851 u102 102),Z1032,Z1032⟩,⟨Z1821,Z5476,Z1821,Z1821⟩,⟨(R u127 (R u119 Z2866 119) 127),Z6918,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨Z548,Z4263,Z548,Z548⟩,⟨(R Z1205 u20 20),(R Z4984 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2049,Z5593,Z2049,Z2049⟩,⟨(R u127 Z3256 127),(R Z7118 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,(R Z7356 u28 28),(R u65 Z34 65)⟩,⟨(R u71 Z745 71),(R Z4487 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u84 Z1428 84),(R Z5263 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5745 u102 102),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩⟩,⟨⟨(R u7 Z304 7),Z3763,(R Z7578 u28 28),(R u7 Z304 7)⟩,⟨Z895,(R Z4740 u102 102),Z895,Z895⟩,⟨Z1653,(R Z5383 u112 112),Z1653,Z1653⟩,⟨(R u119 Z2652 119),Z6787,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨Z440,Z4036,Z440,Z440⟩,⟨Z1079,(R Z4883 u112 112),Z1079,Z1079⟩,⟨Z1874,Z5503,Z1874,Z1874⟩,⟨Z2924,Z6952,Z2924,Z2924⟩⟩,⟨⟨(R u108 Z585 108),Z4294,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u84 Z1225 84),(R (R Z5005 u102 102) u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2099 57),Z5626,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3328,Z7193,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,(R Z7421 u116 116),(R u65 Z67 65)⟩,⟨Z776,(R Z4541 u102 102),Z776,Z776⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5295 u112 112),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u127 Z2441 127),(R Z5820 u112 112),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z325 71),Z3828,Z7636,(R u71 Z325 71)⟩,⟨Z935,Z4780,Z935,Z935⟩,⟨(R u65 Z1704 65),Z5415,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2683,(R (R Z6846 u28 28) u116 116),Z2683,Z2683⟩⟩,⟨⟨Z480,(R Z4095 u112 112),Z480,Z480⟩,⟨Z1119,Z4929,Z1119,Z1119⟩,⟨Z1928,(R (R Z5534 u93 93) u102 102),Z1928,Z1928⟩,⟨(R u57 Z3020 57),(R (R Z6993 u28 28) u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z629,Z4340,Z629,Z629⟩,⟨Z1288,(R Z5037 u112 112),Z1288,Z1288⟩,⟨Z2204,(R Z5659 u102 102),Z2204,Z2204⟩,⟨Z3378,(R Z7225 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3620,(R Z7463 u98 98),(R Z165 u20 20)⟩,⟨(R Z807 u112 112),Z4632,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1565,(R Z5328 u93 93),Z1565,Z1565⟩,⟨(R u121 Z2535 121),(R Z5847 u112 112),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3866,Z7713,(R u7 Z341 7)⟩,⟨(R u84 Z1001 84),(R Z4820 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1790,Z5448,Z1790,Z1790⟩,⟨(R u126 Z2807 126),(R Z6891 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z518,(R Z4211 u102 102),Z518,Z518⟩,⟨(R u71 Z1161 71),Z4958,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),(R Z5564 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,Z7056,Z3071,Z3071⟩⟩,⟨⟨Z679,(R Z4387 u93 93),Z679,Z679⟩,⟨Z1352,(R Z5208 u93 93),Z1352,Z1352⟩,⟨Z2226,Z5693,Z2226,Z2226⟩,⟨Z3428,(R Z7263 u116 116),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,Z7314,(R u65 Z21 65)⟩,⟨(R u7 Z716 7),Z4447,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1389,Z5243,Z1389,Z1389⟩,⟨Z2310,(R Z5729 u102 102),Z2310,Z2310⟩⟩,⟨⟨Z270,Z3692,(R Z7520 u116 116),Z270⟩,⟨Z859,(R Z4668 u112 112),Z859,Z859⟩,⟨Z1635,Z5358,Z1635,Z1635⟩,⟨(R (R (R Z2607 u98 98) u116 116) u122 122),Z6757,(R (R (R Z2607 u98 98) u116 116) u122 122),(R (R (R Z2607 u98 98) u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z402 1),Z4002,Z7777,(R u1 Z402 1)⟩,⟨Z1044,(R Z4855 u102 102),Z1044,Z1044⟩,⟨Z1828,Z5482,Z1828,Z1828⟩,⟨Z2878,(R Z6924 u98 98),Z2878,Z2878⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4271 u102 102),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u84 Z1209 84),Z4988,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2055,(R (R Z5601 u102 102) u112 112),Z2055,Z2055⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7134 u28 28),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R Z7372 u98 98),(R u1 Z38 1)⟩,⟨(R u71 Z751 71),Z4502,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1432,Z5277,Z1432,Z1432⟩,⟨Z2401,(R Z5789 u112 112),Z2401,Z2401⟩⟩,⟨⟨(R u7 Z309 7),Z3780,(R (R Z7589 u28 28) u98 98),(R u7 Z309 7)⟩,⟨(R u84 Z902 84),Z4746,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1657,(R Z5390 u112 112),Z1657,Z1657⟩,⟨(R u119 Z2658 119),Z6794,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨Z452,Z4060,Z452,Z452⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4887 u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1894,(R (R Z5514 u93 93) u112 112),Z1894,Z1894⟩,⟨(R u57 Z2945 57),(R Z6961 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u108 Z591 108),Z4303,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1232,(R Z5009 u102 102),Z1232,Z1232⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5634 u112 112),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3339,(R Z7200 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3591,Z7429,(R u7 (R u1 Z89 1) 7)⟩,⟨Z780,(R Z4547 u102 102),Z780,Z780⟩,⟨(R u126 Z1542 126),Z5301,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2449 u112 112),Z5825,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u71 Z329 71),Z3833,(R (R Z7650 u28 28) u116 116),(R u71 Z329 71)⟩,⟨(R Z942 u20 20),Z4787,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1734 u42 42),(R (R Z5424 u93 93) u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6864,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u106 Z485 106),Z4108,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1125,Z4937,Z1125,Z1125⟩,⟨(R u46 Z1935 46),(R (R Z5538 u93 93) u102 102),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3033 57),(R Z7009 u98 98),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z649 u93 93),Z4347,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5042,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2209,(R Z5673 u112 112),Z2209,Z2209⟩,⟨Z3385,Z7235,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3639,Z7471,(R u84 Z186 84)⟩,⟨Z811,Z4644,Z811,Z811⟩,⟨(R Z1579 u63 63),(R (R Z5333 u93 93) u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2544 121),Z5855,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3911,(R Z7736 u28 28),(R u71 Z361 71)⟩,⟨(R u84 Z1008 84),Z4832,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1794,Z5452,Z1794,Z1794⟩,⟨(R Z2821 u102 102),Z6895,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z526,(R Z4228 u112 112),Z526,Z526⟩,⟨(R u71 Z1169 71),Z4963,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),(R (R Z5569 u93 93) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7066 u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z684,(R Z4398 u93 93),Z684,Z684⟩,⟨(R Z1364 u28 28),Z5214,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2235,Z5698,Z2235,Z2235⟩,⟨Z3437,Z7272,Z3437,Z3437⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37915 ok37915)
