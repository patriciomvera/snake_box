import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s40481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 57349) (lf 57349)) (node (lf 10625756950164884619280) (lf 8412670144302153367576) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15235326147) (lf 1035944469373550656) (lf 15235326147) (lf 15235326147)) (node (lf 1099004218327990436) (lf 7010438362724686807048) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1253513) (lf 3383707) (lf 1253513) (lf 1253513)) (node (lf 12416508041) (lf 1116987273641459756) (lf 12416508041) (lf 12416508041)) (node (lf 44535388921869) (lf 9150666041026793046100) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194343) (lf 7674566191972782178324) (lf 16175194343) (lf 16175194343))) (node (node (lf 1812111379) (lf 1035930175722176523) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 8043735278220454035508) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 1103463281961631756) (lf 6107603027) (lf 6107603027)) (node (lf 136356019617974) (lf 855785094605422618) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 101715094446217) (lf 123153758814219) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802505322647) (lf 8412724203990356328502) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843421) (lf 134701181108260) (lf 1843421) (lf 1843421)) (node (lf 3244315) (lf 999903583229689918) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 8486511163792654336024) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 119855223881792) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941383) (lf 7010555456314998652936) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 13758734477) (lf 1116976279532273688) (lf 13758734477) (lf 13758734477)) (node (lf 102816082665643) (lf 9150593961442522431532) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898132620) (lf 125352782102614) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792259289136) (lf 936830093333495828) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 83418980840614172431630340) (lf 126452897726528) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 132503030833297) (lf 8486484157588052852788) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002017000365523092) (lf 134702523645972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884563640414) (lf 936849888300892192) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14698143899) (lf 774702703086764056) (lf 14698143899) (lf 14698143899)) (node (lf 16711622809) (lf 981886979388473402) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195727) (lf 1103503965905731626) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326247) (lf 130854232637544) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3359079) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499043) (lf 7527082324569524437036) (lf 99517413499043) (lf 99517413499043)) (node (lf 12027736550504854511622) (lf 954875276960628812) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1621361844068098148) (lf 6493920523659648335884) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1695889) (lf 918833285130780683) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 8486322028001467220020) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 8486529217773582450784) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 828755799991205910) (lf 811091) (lf 811091))) (node (node (lf 47832447000599) (lf 1008922873824018516) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 9150666023434607001652) (lf 1482805) (lf 1482805)) (node (lf 8120967253) (lf 1103492969447112726) (lf 8120967253) (lf 8120967253)) (node (lf 3547567) (lf 828759099599880230) (lf 3547567) (lf 3547567))) (node (node (lf 14832377997) (lf 8486313005409049673752) (lf 14832377997) (lf 14832377997)) (node (lf 1564735) (lf 8855392020763685584954) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 134704134553680) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359031) (lf 1071978764487688286) (lf 3359031) (lf 3359031)))) (node (node (node (lf 319495) (lf 3441009) (lf 319495) (lf 319495)) (node (lf 10847144912192639614982) (lf 7822257251347178405932) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 1080980466318360660) (lf 1663051) (lf 1663051)) (node (lf 1941677) (lf 828753600296828940) (lf 1941677) (lf 1941677))) (node (node (lf 3288604689) (lf 100059853537291) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 954862082686713908) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 1103463281693196296) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007269) (lf 8781541974282720559126) (lf 2007269) (lf 2007269))) (node (node (lf 1677910037) (lf 131950455947350) (lf 1677910037) (lf 1677910037)) (node (lf 11437512784544503578646) (lf 1035927976698970166) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610379350219) (lf 1103489671583268896) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260687) (lf 891813892698193962) (lf 3260687) (lf 3260687))) (node (node (lf 6375596055) (lf 9150422813661565763608) (lf 6375596055) (lf 6375596055)) (node (lf 105015844126878) (lf 8855473085556978401338) (lf 105015844126878) (lf 105015844126878)) (node (lf 1892579) (lf 1103512763877933126) (lf 1892579) (lf 1892579)) (lf 3342661)))) (node (node (node (node (lf 548869) (lf 3391829) (lf 548869) (lf 548869)) (node (lf 15100813471) (lf 954846692342661144) (lf 15100813471) (lf 15100813471)) (node (lf 14161633475) (lf 119852807929920) (lf 14161633475) (lf 14161633475)) (node (lf 57731273482279) (lf 675614717875765256) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 614411) (lf 3506559) (lf 614411) (lf 614411)) (node (lf 12416589961) (lf 8265096202707324796972) (lf 12416589961) (lf 12416589961)) (node (lf 1495239061920104460) (lf 1026940568519524438) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192058031) (lf 7674593213570546450452) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 112155286831115) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446959) (lf 8855392017465150701620) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916691) (lf 1103478675124649996) (lf 14295916691) (lf 14295916691)) (node (lf 140754200477940) (lf 855768598575562778) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 828750302635278484) (lf 125353386295396) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076626847213796245654) (lf 8486529194683838267446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 134702523793446) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 936856486981271620) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335443) (lf 3277151) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 8486529178191163850776) (lf 12013854883) (lf 12013854883)) (node (lf 13758931077) (lf 1117015860944044096) (lf 13758931077) (lf 13758931077)) (node (lf 1108016365720846534) (lf 101164197412872) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 385041) (lf 94567060209708) (lf 385041) (lf 385041)) (node (lf 12550774955) (lf 9150611975841031946284) (lf 12550774955) (lf 12550774955)) (node (lf 5436465227) (lf 1117024657037197398) (lf 5436465227) (lf 5436465227)) (node (lf 141303419363505) (lf 6493974572352735019030) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14295408787) (lf 136348502523968) (lf 14295408787) (lf 14295408787)) (node (lf 3691421747) (lf 8412724202890844700724) (lf 3691421747) (lf 3691421747)) (node (lf 5839151127) (lf 1103496267847827476) (lf 5839151127) (lf 5839151127)) (node (lf 17249018081) (lf 7305766425083811184672) (lf 17249018081) (lf 17249018081))) (node (node (lf 102815008776339) (lf 8412490000317058220056) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276715) (lf 1080966172667019322) (lf 105015911276715) (lf 105015911276715)) (node (lf 123160269373598) (lf 1103486374122078256) (lf 123160269373598) (lf 123160269373598)) (node (lf 3309867) (lf 909831585313407038) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3178857) (lf 10000343173) (lf 10000343173)) (node (lf 15369347237) (lf 8264952087519248678956) (lf 15369347237) (lf 15369347237)) (node (lf 15503843527) (lf 9150539935839179931724) (lf 15503843527) (lf 15503843527)) (node (lf 16040878283) (lf 7305577262904345001996) (lf 16040878283) (lf 16040878283))) (node (node (lf 1433759) (lf 981883680853491723) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 837768491032854580) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 1035951068054077536) (lf 16040714443) (lf 16040714443)) (node (lf 2023669) (lf 855785094336987158) (lf 2023669) (lf 2023669))) (node (node (lf 84023517546408279781031942) (lf 1080980467862077524) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716973740181) (lf 837769592020877366) (lf 101716973740181) (lf 101716973740181)) (node (lf 1549304248956272724) (lf 1103478676064174106) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 3260681) (lf 909828290939273254) (lf 3260681) (lf 3260681))) (node (node (lf 120957017735308) (lf 6863008534118911098904) (lf 120957017735308) (lf 120957017735308)) (node (lf 69823350956087) (lf 1026922976333447226) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214564942032) (lf 1103489673596534846) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522871))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 12282290339) (lf 8486340038001930223660) (lf 12282290339) (lf 12282290339)) (node (lf 12175256455500754599946) (lf 9150566961834990714964) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676941) (lf 891813890684928012) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715085) (lf 1026920777309929483) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 1026919677798383668) (lf 4228243499) (lf 4228243499)) (node (lf 15101206733) (lf 1103473177297993736) (lf 15101206733) (lf 15101206733)) (node (lf 8523817079) (lf 1071939182069088278) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619751945) (lf 1008926169741606923) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107957927) (lf 7822338321638029361206) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 1103503965234642976) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195157) (lf 936842187961401386) (lf 3195157) (lf 3195157))) (node (node (lf 12819112095) (lf 83568655597592) (lf 12819112095) (lf 12819112095)) (node (lf 4362592289) (lf 1116994970625966138) (lf 4362592289) (lf 4362592289)) (node (lf 1859747) (lf 134704133898320) (lf 1859747) (lf 1859747)) (lf 3260743)))) (node (node (node (node (lf 548875) (lf 3178841) (lf 548875) (lf 548875)) (node (lf 15100813457) (lf 1035911484024733720) (lf 15100813457) (lf 15100813457)) (node (lf 55531042086981) (lf 131948912230464) (lf 55531042086981) (lf 55531042086981)) (node (lf 65428391780423) (lf 828750301493461000) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 81000834017446539126980612) (lf 83571943931928) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101166211170440) (lf 1008900880974135340) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912724082829) (lf 1026943867054456918) (lf 114912724082829) (lf 114912724082829)) (node (lf 1974385) (lf 936849887495585812) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 9060401216) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914795126800) (lf 1008905279020646452) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5704933397) (lf 1103496267310956556) (lf 5704933397) (lf 5704933397)) (node (lf 2105589) (lf 8781587012478017601562) (lf 2105589) (lf 2105589))) (node (node (lf 1269787) (lf 1117019159478976523) (lf 1269787) (lf 1269787)) (node (lf 101717107974297) (lf 8855473083357955145782) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825498701903) (lf 1103492970520854566) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326241) (lf 108864000032838) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 8855473066865280729112) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 1117018059967332416) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720617126) (lf 891787499989942280) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 647179) (lf 1035922479140667403) (lf 647179) (lf 647179)) (node (lf 837765199746654370) (lf 1116987274044571692) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5302214727) (lf 8486511200076538052698) (lf 5302214727) (lf 5302214727)) (node (lf 1153054011731837136) (lf 7674566193072293806102) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14295441557) (lf 981896874993221643) (lf 14295441557) (lf 14295441557)) (node (lf 12148170915) (lf 1008905281033994292) (lf 12148170915) (lf 12148170915)) (node (lf 52232641372183) (lf 1103469879702585366) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 8781505950983259668512) (lf 3195139) (lf 3195139))) (node (node (lf 10805797013) (lf 6862999526919656341528) (lf 10805797013) (lf 10805797013)) (node (lf 104466155389082) (lf 8043699252721969889338) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843297) (lf 1103496269726875696) (lf 1843297) (lf 1843297)) (node (lf 3260721) (lf 7674755369545411149892) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 9150395803058917769260) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027382921) (lf 9150593979034708475980) (lf 14027382921) (lf 14027382921)) (node (lf 130857723248842) (lf 666609717644263436) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1187857) (lf 1035926879402246196) (lf 1187857) (lf 1187857)) (node (lf 130303739076749) (lf 8043618184630142189620) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1035953267077333092) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 101165136936982) (lf 2023651) (lf 2023651))) (node (node (lf 6715326495144419672198) (lf 116556688949259) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098979476296319124) (lf 8855274924974350483510) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1549304248956256280) (lf 1103503964831989786) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 3195149) (lf 1071957877524906022) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 8264961083723387158552) (lf 2214846491) (lf 2214846491)) (node (lf 69823216672799) (lf 102263037804602) (lf 69823216672799) (lf 69823216672799)) (node (lf 1153045214564843680) (lf 134702925938750) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 3408249) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 918828887084367916) (lf 15503646887) (lf 15503646887)) (node (lf 14698520779) (lf 9150593983432754987092) (lf 14698520779) (lf 14698520779)) (node (lf 69826572574823) (lf 1071957875780075532) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879456905) (lf 100064618856502) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 98964502741044) (lf 7449600047) (lf 7449600047)) (node (lf 132505178579089) (lf 1103486371437723656) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800679) (lf 7453205266386399789082) (lf 8523800679) (lf 8523800679))) (node (node (lf 88520954929301) (lf 119855828156506) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802505339063) (lf 8412670160794827784246) (lf 135802505339063) (lf 135802505339063)) (node (lf 990912328639266970) (lf 1103478676735262756) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162391) (lf 999900284157935664) (lf 3162391) (lf 3162391))) (node (node (lf 14966579355) (lf 1035911484024553496) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 1026932871938015296) (lf 1597507) (lf 1597507)) (node (lf 1603338648727339076) (lf 5460866824533992112136) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3195211)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 8265123213309972791320) (lf 2617548835) (lf 2617548835)) (node (lf 11953940565911115702276) (lf 1026940568519524416) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 108203214755541699262988326) (lf 720650714149552136) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 13758505101) (lf 1026904286984699928) (lf 13758505101) (lf 13758505101)) (node (lf 90067113590792198824411146) (lf 8412697176895033917484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 123153758814294) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129454063665) (lf 7674728321559367811092) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 123154362794048) (lf 1220629) (lf 1220629)) (node (lf 132503030849709) (lf 1116991671688151092) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510330671253) (lf 1103472078591655956) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007261) (lf 828759099197227040) (lf 2007261) (lf 2007261))) (node (node (lf 10404369013426299748362) (lf 1117024658043895920) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 136901614297241) (lf 1116992771602710582) (lf 136901614297241) (lf 136901614297241)) (node (lf 105785658228184424664186958) (lf 1103512761730449446) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3211559) (lf 114361558171728) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3424613) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923200854310916) (lf 1116976278928293912) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 126452293746752) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 5903624713299868942348) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81605370723245044590002182) (lf 819754091852234763) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 819754093999734836) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 1026940570264436826) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011731607728) (lf 828753600967917590) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14295408773) (lf 112158642372619) (lf 14295408773) (lf 14295408773)) (node (lf 12282388627) (lf 1026919679543509044) (lf 12282388627) (lf 12282388627)) (node (lf 5839167513) (lf 134702523662358) (lf 5839167513) (lf 5839167513)) (node (lf 3326211) (lf 1071944679627227168) (lf 3326211) (lf 3326211))) (node (node (lf 14832328853) (lf 810731501582188568) (lf 14832328853) (lf 14832328853)) (node (lf 483373) (lf 954865381355978810) (lf 483373) (lf 483373)) (node (lf 6510223393) (lf 134702926594110) (lf 6510223393) (lf 6510223393)) (node (lf 3391797) (lf 999907975907491910) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 8264961094718503436332) (lf 1368103) (lf 1368103)) (node (lf 114362498449544) (lf 981901273039814740) (lf 114362498449544) (lf 114362498449544)) (node (lf 130857051963562) (lf 828744804203675660) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5435957261) (lf 1116991671687872523) (lf 5435957261) (lf 5435957261)) (node (lf 1062944631225090188) (lf 8855274923874838855732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716465226540220432) (lf 1080990362862747750) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1859763) (lf 855766399552307222) (lf 1859763) (lf 1859763))) (node (node (lf 819742003734659206) (lf 125353386082390) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307680295) (lf 100061330014262) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558297154224275482) (lf 1103475377931894816) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326221) (lf 8781505954281794551846) (lf 3326221) (lf 3326221))) (node (node (lf 2080595991) (lf 7822257240352062128152) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309471) (lf 8486529196882861523002) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504023779) (lf 1103512763743715396) (lf 15504023779) (lf 15504023779)) (lf 3178821))) (node (node (node (lf 10268778629) (lf 3187075) (lf 10268778629) (lf 10268778629)) (node (lf 12416508069) (lf 1008900880973955116) (lf 12416508069) (lf 12416508069)) (node (lf 14698504387) (lf 9150611997831264501844) (lf 14698504387) (lf 14698504387)) (node (lf 13503521126143398363182) (lf 7674521155976508391444) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14027202705) (lf 102263641784378) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 8855355988668131672116) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353681) (lf 1103496267042521096) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986667575) (lf 7674611231267590848538) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715631349911) (lf 1035951066443415563) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015642841255) (lf 1008906378532274230) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853197) (lf 1103490771363348516) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 999895881279586352) (lf 3293463) (lf 3293463))) (node (node (lf 1318945) (lf 918817892639277080) (lf 1318945) (lf 1318945)) (node (lf 5570617411) (lf 116554004594752) (lf 5570617411) (lf 5570617411)) (node (lf 125909316706469) (lf 7674512142180183867400) (lf 125909316706469) (lf 125909316706469)) (lf 3457357))))) (node (node (node (node (node (lf 90117) (lf 3260753) (lf 90117) (lf 90117)) (node (lf 10625756967207516225552) (lf 8486457120597125791768) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13624729795) (lf 1080980466318344256) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 7305586267904576503816) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 106507) (lf 3408255) (lf 106507) (lf 106507)) (node (lf 12416589989) (lf 94566456229932) (lf 12416589989) (lf 12416589989)) (node (lf 42336231399437) (lf 1080980467258097748) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194319) (lf 720657311219318804) (lf 16175194319) (lf 16175194319))) (node (node (lf 1812127763) (lf 1080966172666970123) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 8265096207105371308084) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 1103472078054785036) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 936849887898239002) (lf 2039929) (lf 2039929))) (node (node (lf 101715631349897) (lf 1035953267681312868) (lf 101715631349897) (lf 101715631349897)) (node (lf 7010591510958326464662) (lf 8486511180285328752694) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804045) (lf 1103512761596231716) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 104465953521726) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204359) (lf 3162463) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 8855446045267516456984) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 1026943867054456896) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 855785093397463048) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 918828891648401540) (lf 83571944439832) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11745468587) (lf 1008900882987483180) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 1080990361923141718) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107217) (lf 8781587009179482718228) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268876947) (lf 126450682822667) (lf 10268876947) (lf 10268876947)) (node (lf 16174686353) (lf 8855419039062914973748) (lf 16174686353) (lf 16174686353)) (node (lf 1098999269653250196) (lf 1103489670777962516) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1720444884563640382) (lf 999900283084193824) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12550627475) (lf 7822194189957278826520) (lf 12550627475) (lf 12550627475)) (node (lf 1116994424628740248) (lf 1008908577555349562) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 123710025195679) (lf 134701583761450) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162411) (lf 8191246185913173721150) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3408231) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565667) (lf 7822230229749414133804) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 8265096220299510841420) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960203) (lf 828743704692031500) (lf 16040960203) (lf 16040960203))) (node (node (lf 1302663) (lf 954862086109429812) (lf 1302663) (lf 1302663)) (node (lf 3288702989) (lf 8855256909476329340980) (lf 3288702989) (lf 3288702989)) (node (lf 16040730831) (lf 8855464099248444571744) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 828759098526138390) (lf 811059) (lf 811059))) (node (node (lf 84022336846697872777953286) (lf 1026937269984591883) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 29140480991253) (lf 1080962875072053300) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510256153) (lf 1103503964563554326) (lf 6510256153) (lf 6510256153)) (node (lf 3178761) (lf 855785095410728998) (lf 3178761) (lf 3178761))) (node (node (lf 14832279693) (lf 8855247886883911794712) (lf 14832279693) (lf 14832279693)) (node (lf 35738356244535) (lf 9150539925943575281722) (lf 35738356244535) (lf 35738356244535)) (node (lf 141302345490593) (lf 134705074077790) (lf 141302345490593) (lf 141302345490593)) (lf 3408183))) (node (node (node (lf 581639) (lf 3457393) (lf 581639) (lf 581639)) (node (lf 10847144912193109417990) (lf 837764094462738476) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 50033081294923) (lf 1117009263874195540) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177957) (lf 828759097855049740) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436088337) (lf 918834384642424843) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 98961818386484) (lf 4228259887) (lf 4228259887)) (node (lf 132505178595533) (lf 1103464381204840456) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007253) (lf 8191264178321450680342) (lf 2007253) (lf 2007253))) (node (node (lf 18143619768329) (lf 136348502523990) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512780695877238806) (lf 1080963973643763766) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066955) (lf 1103490771094913056) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293455) (lf 936849888971980842) (lf 3293455) (lf 3293455))) (node (node (lf 6375858207) (lf 837753102030815256) (lf 6375858207) (lf 6375858207)) (node (lf 105015575691422) (lf 9150620990736868098106) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504007363) (lf 1103503968053215306) (lf 15504007363) (lf 15504007363)) (lf 3162439)))) (node (node (node (node (lf 155655) (lf 3490133) (lf 155655) (lf 155655)) (node (lf 123705863954585) (lf 981868287690981400) (lf 123705863954585) (lf 123705863954585)) (node (lf 15235375299) (lf 123151745466432) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 8781325793804024987656) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 828759099600830600) (lf 9150539918246993887276) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1495237412451287052) (lf 1035947767908483158) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040911055) (lf 7674611227969055965204) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 116553870213127) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 9150539922645040398388) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569923) (lf 134702523580428) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315284664) (lf 7674728324857902694426) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 828746454143238280) (lf 125352782102539) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 8855464076158700388406) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034775) (lf 1103486373450989606) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211553) (lf 999906881764573252) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 8855464059666025971736) (lf 15235080355) (lf 15235080355)) (node (lf 15369674949) (lf 123153758814272) (lf 15369674949) (lf 15369674949)) (node (lf 1108016365720846502) (lf 8191210127429340741640) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647185) (lf 94562295316491) (lf 647185) (lf 647185)) (node (lf 11745452195) (lf 8855473077860397006892) (lf 11745452195) (lf 11745452195)) (node (lf 5436465223) (lf 131949851967574) (lf 5436465223) (lf 5436465223)) (node (lf 132507191877809) (lf 828750302432985110) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117110136283283) (lf 136347495432203) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 8486511179185817124916) (lf 3959873587) (lf 3959873587)) (node (lf 6376054855) (lf 1103503964429336596) (lf 6376054855) (lf 6376054855)) (node (lf 17248952545) (lf 7674701306558673305632) (lf 17248952545) (lf 17248952545))) (node (node (lf 120409073901723) (lf 9150359763266782461976) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911211163) (lf 1116994970222854202) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926708908190) (lf 1103489672657010736) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178801) (lf 8191291221909447508030) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074084997) (lf 3211625) (lf 11074084997) (lf 11074084997)) (node (lf 12148056197) (lf 8412526040109193527340) (lf 12148056197) (lf 12148056197)) (node (lf 1035941177349128326) (lf 954875279644983372) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040878251) (lf 7453151215494289850380) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695903) (lf 1008905281637974068) (lf 1695903) (lf 1695903)) (node (lf 130303739125901) (lf 7527109350565335220276) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972615) (lf 9150666047623862812768) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 891813891356016662) (lf 2007267) (lf 2007267))) (node (node (lf 100615582834835) (lf 1080980466318344203) (lf 100615582834835) (lf 100615582834835)) (node (lf 99517816152213) (lf 8264979114614571089974) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549291054145634328) (lf 134702523695130) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3293449) (lf 936849888703545382) (lf 3293449) (lf 3293449))) (node (node (lf 120956615032972) (lf 819738699360550936) (lf 120956615032972) (lf 120956615032972)) (node (lf 69823350956063) (lf 1035930175722405946) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976714698912) (lf 1103490773108179006) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3244351))) (node (node (node (lf 1630343) (lf 3424627) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 8855274919476792344620) (lf 15503515811) (lf 15503515811)) (node (lf 120410416455883) (lf 8412724220483030745172) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676909) (lf 909828289194442764) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456909) (lf 1035927978913873974) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 1035926877187342388) (lf 7449468971) (lf 7449468971)) (node (lf 16174948557) (lf 1103475376321282056) (lf 16174948557) (lf 16174948557)) (node (lf 8121147495) (lf 6125039693076896153626) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797333) (lf 1026940568519524363) (lf 2214797333) (lf 2214797333)) (node (lf 101717107957911) (lf 8412634131997808754742) (lf 101717107957911) (lf 101717107957911)) (node (lf 999920078253867210) (lf 134700912672800) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227925) (lf 855785096081817648) (lf 3227925) (lf 3227925))) (node (node (lf 14966595743) (lf 981868287690801176) (lf 14966595743) (lf 14966595743)) (node (lf 35738356162593) (lf 954875276826345536) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 1103512764549021776) (lf 1876069) (lf 1876069)) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3227993) (lf 286739) (lf 286739)) (node (lf 123705863905425) (lf 1080947480969527320) (lf 123705863905425) (lf 123705863905425)) (node (lf 11953868503918561476612) (lf 136347495612480) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029808136231) (lf 7010483398720960593928) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9887797121270329483274) (lf 954846692946640920) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 101166882275464) (lf 1026915279752052780) (lf 101166882275464) (lf 101166882275464)) (node (lf 121509793849541) (lf 1035951066443415638) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856913489) (lf 999900282278887444) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013756563) (lf 5771886603) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333678096) (lf 1026919677798563892) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5704818709) (lf 134699570495500) (lf 5704818709) (lf 5704818709)) (node (lf 2105581) (lf 828753601639006240) (lf 2105581) (lf 2105581))) (node (node (lf 50031738740763) (lf 126452897923174) (lf 50031738740763) (lf 50031738740763)) (node (lf 136901614297269) (lf 1035927978309894198) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825498701855) (lf 1103496269055787046) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195173) (lf 1071965575314260038) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 9150620972045170425880) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 125352782102592) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454243941) (lf 999873891047030792) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 385055) (lf 1116987274648551468) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 6863008549512073887796) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 8855446081551400173658) (lf 6375989323) (lf 6375989323)) (node (lf 1153054011731837104) (lf 8191075027137100775446) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 99516071190661) (lf 1008918473160097803) (lf 99516071190661) (lf 99516071190661)) (node (lf 12148170899) (lf 8486529193584326639668) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 1103473178237517846) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3252619) (lf 891800694129475616) (lf 3252619) (lf 3252619))) (node (node (lf 10805797005) (lf 810731500105793560) (lf 10805797005) (lf 10805797005)) (node (lf 102816283967642) (lf 8855355991966666555450) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510338129) (lf 1103503966308384816) (lf 6510338129) (lf 6510338129)) (node (lf 3309873) (lf 8191291225207982391364) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 810742499382820908) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027366537) (lf 1026932873683042380) (lf 14027366537) (lf 14027366537)) (node (lf 130857723248810) (lf 8781316788803793485836) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1140957193) (lf 1035926877187244043) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 8264979113515059462196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192781) (lf 9150666049822886068324) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 1071957876451164182) (lf 2023635) (lf 2023635))) (node (node (lf 711652314142883974) (lf 119855827861590) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1098977826827436180) (lf 9150422830154240180278) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1794139) (lf 134700510019610) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 7305766428382346068006) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 9150404799263056248856) (lf 2214846487) (lf 2214846487)) (node (lf 96111964126363120197550110) (lf 8412697184591615311930) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1153045214430625952) (lf 1103496271069052996) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3408193))) (node (node (node (lf 1188959098322862084) (lf 3424633) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 127005875298467) (lf 954857684640202796) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416439491) (lf 1008922873220038740) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856897071) (lf 5903633724897170210836) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14026940553) (lf 102258876825611) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 918833285802065972) (lf 11879702699) (lf 11879702699)) (node (lf 16175079633) (lf 1103489669972656136) (lf 16175079633) (lf 16175079633)) (node (lf 8523800663) (lf 8191075029336124031002) (lf 8523800663) (lf 8523800663))) (node (node (lf 84122774184073) (lf 119855223881739) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107859607) (lf 8855392018564662329398) (lf 101717107859607) (lf 101717107859607)) (node (lf 999919527894007962) (lf 134702523777060) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211543) (lf 101166881767472) (lf 3211543) (lf 3211543))) (node (node (lf 12819095703) (lf 1080947480969347096) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 1080976068271767616) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727339044) (lf 5903588682303826657288) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 9150566928849641881624) (lf 2885984291) (lf 2885984291)) (node (lf 13758931139) (lf 1035947767908483136) (lf 13758931139) (lf 13758931139)) (node (lf 131407143526599) (lf 8781370829800298774536) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11610988677) (lf 1035911486239457304) (lf 11610988677) (lf 11610988677)) (node (lf 10994466657705893576714) (lf 9150566939844758159404) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130306155323533) (lf 1035953265466703958) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657386792662138960) (lf 7674737328758622568468) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 46732801155093) (lf 123151745286155) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686383) (lf 98964502921268) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269653364932) (lf 1103473178103300116) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1941725) (lf 7010555469509138186272) (lf 1941725) (lf 1941725))) (node (node (lf 85232590957989897410068490) (lf 131949851967499) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416622745) (lf 918836583665762362) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 1103478677137915946) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227943) (lf 1071971072872398928) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3457381) (lf 1409392645) (lf 1409392645)) (node (lf 11611185315) (lf 6715425585324827770924) (lf 11611185315) (lf 11611185315)) (node (lf 12027664488512300269574) (lf 1117024657037197376) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1621357445551800420) (lf 6051198665889813790732) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1187975) (lf 837768490630152203) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 8043600170231632674868) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 1035947769519194202) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011597390000) (lf 7305658333195195957270) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14295670933) (lf 116557292945492) (lf 14295670933) (lf 14295670933)) (node (lf 12550824099) (lf 8855473082258443518004) (lf 12550824099) (lf 12550824099)) (node (lf 8120967255) (lf 1103486372377247766) (lf 8120967255) (lf 8120967255)) (node (lf 3350935) (lf 828753601907441700) (lf 3350935) (lf 3350935))) (node (node (lf 14832328845) (lf 8043591147639215128600) (lf 14832328845) (lf 14832328845)) (node (lf 532533) (lf 8043735281518988918842) (lf 532533) (lf 532533)) (node (lf 1585320401457250336) (lf 134703329247300) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424565) (lf 8781650087062056714310) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540203047) (lf 9150404810258172526636) (lf 56628540203047) (lf 56628540203047)) (node (lf 13289160840) (lf 1008922871206690900) (lf 13289160840) (lf 13289160840)) (node (lf 1974509) (lf 5903651734897633214476) (lf 1974509) (lf 1974509))) (node (node (lf 2214731785) (lf 98964502642699) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693858444) (lf 9150422829054728552500) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396716473473078771728) (lf 1117019159881777254) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1728691) (lf 7453376400973216923670) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 125351037157387) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 981884780365217846) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224209946) (lf 1103478676466827296) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162383) (lf 8191246172719034187814) (lf 3162383) (lf 3162383))) (node (node (lf 4228112411) (lf 837753099346460696) (lf 4228112411) (lf 4228112411)) (node (lf 860289795624386718) (lf 8855464078357723643962) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1876195) (lf 1103492972668338246) (lf 1876195) (lf 1876195)) (lf 3195205))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (node (lf 11208532105) (lf 1026915279751872556) (lf 11208532105) (lf 11208532105)) (node (lf 981897982156300482) (lf 8855473099850629562452) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 13503584177088541343790) (lf 675621314945531924) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 7674638256168252833928) (lf 981886979388424203) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 9150503893848021368884) (lf 11745452199) (lf 11745452199)) (node (lf 8855446076609906966672) (lf 1103503963624030216) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712130791) (lf 8191120065332397817882) (lf 16712130791) (lf 16712130791))) (node (node (lf 101715094462601) (lf 1080987063388209163) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642841239) (lf 1116992771199778870) (lf 105015642841239) (lf 105015642841239)) (node (lf 1810651) (lf 1103492970386636836) (lf 1810651) (lf 1810651)) (node (lf 3326231) (lf 891817192172601406) (lf 3326231) (lf 3326231))) (node (node (lf 53330676293663) (lf 8265060162915189489688) (lf 53330676293663) (lf 53330676293663)) (node (lf 13356277955) (lf 981901273039798336) (lf 13356277955) (lf 13356277955)) (node (lf 130307497435301) (lf 666607518621007880) (lf 130307497435301) (lf 130307497435301)) (lf 3490125))))) (node (node (node (node (node (lf 155653) (lf 3293521) (lf 155653) (lf 155653)) (node (lf 87046201075363972919787536) (lf 8855392002071987912728) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161600707) (lf 1117009263874179136) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820014244) (lf 7674521149379438624776) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 221195) (lf 3441023) (lf 221195) (lf 221195)) (node (lf 11879620745) (lf 9150503889449974857772) (lf 11879620745) (lf 11879620745)) (node (lf 44535388872717) (lf 1117009264277127252) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194287) (lf 7674584206371291693076) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659219) (lf 1116994971229945914) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 8412670159695316156468) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 1103473177566429196) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161192) (lf 7674701303260138422298) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 6789122479188201341064) (lf 1080989263955099748) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653869361651925158) (lf 8855446061760190873654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810645) (lf 1103475378334548006) (lf 1810645) (lf 1810645)) (node (lf 3293467) (lf 1071961177267748926) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335431) (lf 3211615) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 9150593950447406153752) (lf 15235063971) (lf 15235063971)) (node (lf 14295867589) (lf 1035951066443415616) (lf 14295867589) (lf 14295867589)) (node (lf 131407143297191) (lf 936849886690279432) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 139275) (lf 810742499986800684) (lf 139275) (lf 139275)) (node (lf 102815948431523) (lf 8486529189186280128556) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898083468) (lf 1117019159478976598) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192107185) (lf 7010456384819777716246) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 99516071190675) (lf 131950455947328) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080961229026328720) (lf 9150566944242804670516) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6376054867) (lf 1103490770289606676) (lf 6376054867) (lf 6376054867)) (node (lf 1720444884563509310) (lf 101165808025632) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14698111123) (lf 774702704563159064) (lf 14698111123) (lf 14698111123)) (node (lf 1531963) (lf 1026922976333267002) (lf 1531963) (lf 1531963)) (node (lf 123160269373646) (lf 1103512761998884906) (lf 123160269373646) (lf 123160269373646)) (node (lf 3195179) (lf 891817186803892286) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3424615) (lf 4630814725) (lf 4630814725)) (node (lf 12148121765) (lf 810742496698466348) (lf 12148121765) (lf 12148121765)) (node (lf 13893165251) (lf 8486457149184428113996) (lf 13893165251) (lf 13893165251)) (node (lf 16040960171) (lf 7010429357724455305228) (lf 16040960171) (lf 16040960171))) (node (node (lf 1433735) (lf 98965106901044) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 9150404814656219037748) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 9150612004428334268512) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 792716004769005590) (lf 679987) (lf 679987))) (node (node (lf 84023517438318590189256710) (lf 1035944471588290644) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557072917) (lf 1116991672091082804) (lf 3557072917) (lf 3557072917)) (node (lf 8120868889) (lf 134700241584150) (lf 8120868889) (lf 8120868889)) (node (lf 3211529) (lf 882806693175001126) (lf 3211529) (lf 3211529))) (node (node (lf 87971266199692) (lf 9150395792063801491480) (lf 87971266199692) (lf 87971266199692)) (node (lf 69823350956091) (lf 954865384040333370) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709890896033) (lf 16443179112) (lf 123709890896033) (lf 123709890896033)) (lf 3424567))) (node (node (node (lf 1122439) (lf 3482023) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 8264979109117012951084) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 116556688965716) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177933) (lf 855785093665898508) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436219409) (lf 954863182198259723) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 981883680853590068) (lf 7449485359) (lf 7449485359)) (node (lf 15101206735) (lf 1103469878763061256) (lf 15101206735) (lf 15101206735)) (node (lf 2007221) (lf 8191291199919214952470) (lf 2007221) (lf 2007221))) (node (node (lf 2214797335) (lf 9060728918) (lf 2214797335) (lf 2214797335)) (node (lf 11437512784544503480342) (lf 1116992771199598646) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245066907) (lf 1103492970118201376) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326223) (lf 101166479114282) (lf 3326223) (lf 3326223))) (node (node (lf 10805829787) (lf 918817891968090136) (lf 10805829787) (lf 10805829787)) (node (lf 860289795624386718) (lf 1035930177333149754) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007331) (lf 134703731245130) (lf 15504007331) (lf 15504007331)) (lf 3211591)))) (node (node (node (node (lf 155659) (lf 3408215) (lf 155659) (lf 155659)) (node (lf 10805780625) (lf 1008889885857857560) (lf 10805780625) (lf 10805780625)) (node (lf 8338874188302428700867) (lf 125351037157440) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 8191047997842755108872) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 9887652990688889487364) (lf 810731504870522904) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101166882275492) (lf 954857687458938924) (lf 101166882275492) (lf 101166882275492)) (node (lf 1495239061920055308) (lf 1080983764853276758) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16040911023) (lf 7674638249566820237332) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 116557292929088) (lf 10403111059) (lf 10403111059)) (node (lf 62125695672337) (lf 954862085505450036) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 1103490769752735756) (lf 14698569875) (lf 14698569875)) (node (lf 136905708437688) (lf 7674755346455666966554) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 828750302635278472) (lf 1080990363466727526) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653868811560468630) (lf 9150611981338590085174) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701915) (lf 1103489671985922086) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244321) (lf 936857586492899398) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597603) (lf 3342687) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 9150611964845915668504) (lf 12013887651) (lf 12013887651)) (node (lf 14295801989) (lf 1035953265466703936) (lf 14295801989) (lf 14295801989)) (node (lf 1071983720075411622) (lf 855758702970912776) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 253963) (lf 954857688062918700) (lf 253963) (lf 253963)) (node (lf 12550791339) (lf 9150620983040286703660) (lf 12550791339) (lf 12550791339)) (node (lf 6376005711) (lf 136347898544214) (lf 6376005711) (lf 6376005711)) (node (lf 132507057660081) (lf 7010483406417541988374) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268876933) (lf 9060728896) (lf 10268876933) (lf 10268876933)) (node (lf 12282405043) (lf 8855446060660679245876) (lf 12282405043) (lf 12282405043)) (node (lf 6376054807) (lf 134700107366420) (lf 6376054807) (lf 6376054807)) (node (lf 141303889133792) (lf 8191210140623480274976) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 120409073868947) (lf 774702707247513624) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466155454634) (lf 102263037624378) (lf 104466155454634) (lf 104466155454634)) (node (lf 123160269275294) (lf 1103490772168654896) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211569) (lf 999903577860980798) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221568645) (lf 3228009) (lf 13221568645) (lf 13221568645)) (node (lf 15369412773) (lf 8486313016404165951532) (lf 15369412773) (lf 15369412773)) (node (lf 14027382981) (lf 1008918473160179788) (lf 14027382981) (lf 14027382981)) (node (lf 16040681643) (lf 7674512144379207122956) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695919) (lf 1026919680147488820) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 7822257255745224917044) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 1080987064327864416) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 936849887629803542) (lf 2007251) (lf 2007251))) (node (node (lf 100615985504407) (lf 1117009264881107028) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973625493) (lf 8412553067204515938358) (lf 101716973625493) (lf 101716973625493)) (node (lf 1549304248285167640) (lf 1103489671180615706) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 3326217) (lf 999900283486847014) (lf 3326217) (lf 3326217))) (node (node (lf 120957017686156) (lf 7822239225953552613400) (lf 120957017686156) (lf 120957017686156)) (node (lf 69823216705591) (lf 1080966172667199546) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214564941984) (lf 1103496270666399806) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3277119))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 12282355879) (lf 9150422824656682041388) (lf 12282355879) (lf 12282355879)) (node (lf 13893214411) (lf 8486511196778003169364) (lf 13893214411) (lf 13893214411)) (node (lf 15906480301) (lf 936849886958714892) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940557) (lf 1080963973643681803) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 1080962874132135988) (lf 4228243495) (lf 4228243495)) (node (lf 14027432081) (lf 1103478674856214536) (lf 14027432081) (lf 14027432081)) (node (lf 8121147479) (lf 6272613645666841002010) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677893641) (lf 1035947767908483083) (lf 1677893641) (lf 1677893641)) (node (lf 105015777091751) (lf 954863182332723254) (lf 105015777091751) (lf 105015777091751)) (node (lf 999920078253867162) (lf 1103473179177041956) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277077) (lf 891813893100847152) (lf 3277077) (lf 3277077))) (node (node (lf 10671579287) (lf 1008889885857677336) (lf 10671579287) (lf 10671579287)) (node (lf 4362477601) (lf 112155958018112) (lf 4362477601) (lf 4362477601)) (node (lf 55531981545509) (lf 134705073422430) (lf 55531981545509) (lf 55531981545509)) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3277145) (lf 548883) (lf 548883)) (node (lf 1008894837821472912) (lf 1116976278525362200) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 11953940561512599404548) (lf 8456421440) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108203214782563847118798918) (lf 7674566185375712411656) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112709673787525) (lf 83571944112152) (lf 112709673787525) (lf 112709673787525)) (node (lf 101166882259080) (lf 1116987273641639980) (lf 101166882259080) (lf 101166882259080)) (node (lf 112713566560397) (lf 1080987063388209238) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856913457) (lf 7674701299961603538964) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161240211) (lf 119855827861568) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333661712) (lf 1035926877187522612) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1531270608053633044) (lf 1103464382010146836) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105565) (lf 7010510433512864399392) (lf 2105565) (lf 2105565))) (node (node (lf 10404224882845061103626) (lf 126452293746699) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12416639129) (lf 9150666024534118629430) (lf 12416639129) (lf 12416639129)) (node (lf 52232909938767) (lf 1103503965637296166) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227941) (lf 936859785516154954) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3375461) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 1035911485635477528) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311429) (lf 1080990361923141696) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755045) (lf 5534689831825006821388) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647199) (lf 94566456066059) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 819754092523339828) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 9150593986731289870426) (lf 7449731147) (lf 7449731147)) (node (lf 1085498367919390896) (lf 720658410730946582) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117110136316053) (lf 1035940071326973963) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550856883) (lf 8855464075059188760628) (lf 12550856883) (lf 12550856883)) (node (lf 6510272597) (lf 1103475377260806166) (lf 6510272597) (lf 6510272597)) (node (lf 3260675) (lf 936836690403262496) (lf 3260675) (lf 3260675))) (node (node (lf 14832378011) (lf 7527082313574408159256) (lf 14832378011) (lf 14832378011)) (node (lf 532539) (lf 9150503897146556252218) (lf 532539) (lf 532539)) (node (lf 6510338081) (lf 134701986414640) (lf 6510338081) (lf 6510338081)) (node (lf 3326257) (lf 7674755370644922777670) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074183301) (lf 3244399) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 6863008545114027376684) (lf 125905692565637) (lf 125905692565637)) (node (lf 13960265924) (lf 9150666036628746534988) (lf 13960265924) (lf 13960265924)) (node (lf 130857723052202) (lf 5903633720499123699724) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 2214731789) (lf 1080962875676033076) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907620) (lf 8412553066105004310580) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843418129) (lf 1080989263351119972) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023603) (lf 7305766419586253045782) (lf 2023603) (lf 2023603))) (node (node (lf 819738705199775878) (lf 123154362794070) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1098979476296204436) (lf 837769594705231926) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 52232909840411) (lf 1103472079396962336) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 8191210143922015158310) (lf 3260685) (lf 3260685))) (node (node (lf 4228128799) (lf 819738703521300504) (lf 4228128799) (lf 4228128799)) (node (lf 96114251522628260181950494) (lf 9150593969139103825978) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1859683) (lf 1103503967650562116) (lf 1859683) (lf 1859683)) (lf 3522881))) (node (node (node (lf 1188963496369373188) (lf 3449251) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8486322024707295297670) (lf 94563771875372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198019) (lf 8486529211176512684116) (lf 13893198019) (lf 13893198019)) (node (lf 69826572574799) (lf 828744804740546580) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11879587985) (lf 918836583665713163) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 8043699249423435006004) (lf 11879702695) (lf 11879702695)) (node (lf 15101206673) (lf 1103490769484300296) (lf 15101206673) (lf 15101206673)) (node (lf 8523800631) (lf 720660609754202138) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715094462613) (lf 1026943867054456843) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669479) (lf 9150539923744552026166) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305051) (lf 1103486373316771876) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 1071957878195994672) (lf 3227927) (lf 3227927))) (node (node (lf 14966579351) (lf 1116976278525181976) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 1117004865827602496) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 828743704423596040) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375437)))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 981868290106933272) (lf 2886000675) (lf 2886000675)) (node (lf 14295802051) (lf 1080983764853276736) (lf 14295802051) (lf 14295802051)) (node (lf 131407143526567) (lf 828753600028393480) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 13758472325) (lf 1035911484024225803) (lf 13758472325) (lf 13758472325)) (node (lf 10994520702001000833034) (lf 981879285223211052) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 130305886822541) (lf 1080989262411497558) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662138928) (lf 7674755343157132083220) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10182836929063844724740) (lf 125353386082368) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879686289) (lf 8265123228703135580212) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269653364884) (lf 1103475377126588436) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140753864851676) (lf 855785095008075808) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 10671579283) (lf 136348502573176) (lf 10671579283) (lf 10671579283)) (node (lf 16711622837) (lf 954865381221597242) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 134702523826218) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260711) (lf 122058139566174) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3506533) (lf 2483134469) (lf 2483134469)) (node (lf 12148056227) (lf 6862999537914772619308) (lf 12148056227) (lf 12148056227)) (node (lf 12027736546106338197510) (lf 131949851967552) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361843598311524) (lf 6124985642184786214924) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1302673) (lf 98965106720820) (lf 1302673) (lf 1302673)) (node (lf 3020251149) (lf 8264961099116549947444) (lf 3020251149) (lf 3020251149)) (node (lf 14027448523) (lf 1080983765792981082) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 8191102048734865047574) (lf 974947) (lf 974947))) (node (node (lf 7822230218758660702340) (lf 116554004594699) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824083) (lf 9150620987438333214772) (lf 12550824083) (lf 12550824083)) (node (lf 6510272537) (lf 1103489670912180246) (lf 6510272537) (lf 6510272537)) (node (lf 3449251) (lf 936849888569327652) (lf 3449251) (lf 3449251))) (node (node (lf 10805747853) (lf 8264952076524132401176) (lf 10805747853) (lf 10805747853)) (node (lf 532525) (lf 8265096210403906191418) (lf 532525) (lf 532525)) (node (lf 123710025212113) (lf 134703463465030) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473717) (lf 8191291228506517274698) (lf 3473717) (lf 3473717)))) (node (node (node (lf 73735) (lf 3375473) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 819749698637578284) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13960265864) (lf 1026937269984608340) (lf 13960265864) (lf 13960265864)) (node (lf 1941733) (lf 6272586616372495335436) (lf 1941733) (lf 1941733))) (node (node (lf 3288473609) (lf 837769590141796363) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 837768495193604148) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078755344) (lf 1117024657439916144) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1108019663920054450) (lf 8191246163922941165590) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143619768341) (lf 126452897726550) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437260579116744491030) (lf 1008906378532094006) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1558295504352788506) (lf 134702523744288) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211535) (lf 999890383721447462) (lf 3211535) (lf 3211535))) (node (node (lf 6375596059) (lf 8264979098121896673304) (lf 6375596059) (lf 6375596059)) (node (lf 105015844192430) (lf 9150611983537613340730) (lf 105015844192430) (lf 105015844192430)) (node (lf 15369789635) (lf 1103503967784779846) (lf 15369789635) (lf 15369789635)) (lf 3227973))) (node (node (node (lf 10268844169) (lf 3416479) (lf 10268844169) (lf 10268844169)) (node (lf 12416589991) (lf 1035922479140831276) (lf 12416589991) (lf 12416589991)) (node (lf 1679437) (lf 9150621005030519259220) (lf 1679437) (lf 1679437)) (node (lf 110621361578709332299202606) (lf 7674539170375017906196) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1204243) (lf 1008908580172857402) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 918833288486420532) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 134699302060040) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 7674638252865355120666) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520954912905) (lf 1117015861950873696) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642742935) (lf 100064014549046) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305045) (lf 1103496268921569316) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 909831590682116158) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293657) (lf 954846689658306584) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624713411) (lf 1008922871206674496) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260036) (lf 5682272789415183171592) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3178833))))) (node (node (node (node (node (lf 286725) (lf 3342673) (lf 286725) (lf 286725)) (node (lf 10805829785) (lf 9150539907251877609496) (lf 10805829785) (lf 10805829785)) (node (lf 15235342531) (lf 116556688949312) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 8191029983444245594120) (lf 1892455) (lf 1892455))) (node (node (lf 352267) (lf 3473791) (lf 352267) (lf 352267)) (node (lf 12416491657) (lf 954857684774584364) (lf 12416491657) (lf 12416491657)) (node (lf 1495239061920104516) (lf 1008926169741606998) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192058063) (lf 828753600833699860) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403094675) (lf 102263037575179) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 8486457135990288580660) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 1103475376589717516) (lf 14295916739) (lf 14295916739)) (node (lf 141303956299961) (lf 8191210137324945391642) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 720660063086346376) (lf 1117018060974129252) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9076653869361651925142) (lf 1008906380545622070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810637) (lf 1103478676869480486) (lf 1810637) (lf 1810637)) (node (lf 3326235) (lf 909834889216999492) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597575) (lf 3244383) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 1008889887871205400) (lf 11476983971) (lf 11476983971)) (node (lf 15369609413) (lf 1080987063388209216) (lf 15369609413) (lf 15369609413)) (node (lf 135805189808295) (lf 999900281473581064) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 253969) (lf 810742494416699403) (lf 253969) (lf 253969)) (node (lf 11611234467) (lf 8855464070661142249516) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 126452293746774) (lf 1695823) (lf 1695823)) (node (lf 141303419363537) (lf 8191048005539336503318) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12147925139) (lf 131948912050187) (lf 12147925139) (lf 12147925139)) (node (lf 1466419) (lf 981883683269722164) (lf 1466419) (lf 1466419)) (node (lf 5839151175) (lf 1103492969312894996) (lf 5839151175) (lf 5839151175)) (node (lf 17249018097) (lf 1071957877122252832) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698373275) (lf 8264916047727113371672) (lf 14698373275) (lf 14698373275)) (node (lf 34638576050203) (lf 1035930175722225722) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926708908190) (lf 134702523875376) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244331) (lf 8781541996272953114686) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3457383) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 8043591158634331406380) (lf 11611185285) (lf 11611185285)) (node (lf 15503777987) (lf 8855392030659290234956) (lf 15503777987) (lf 15503777987)) (node (lf 15906660555) (lf 7231790286609372577804) (lf 15906660555) (lf 15906660555))) (node (node (lf 1695879) (lf 98961818288139) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 819754096684089396) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 1026943868799320160) (lf 14966972619) (lf 14966972619)) (node (lf 1666396739890462770) (lf 8781442895090918227990) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84023517546408279848181766) (lf 1035944469373550603) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1387137825643986964) (lf 7822257256844736544822) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8120967193) (lf 1103512760656707606) (lf 8120967193) (lf 8120967193)) (node (lf 3227913) (lf 891813892429758502) (lf 3227913) (lf 3227913))) (node (node (lf 120957017735316) (lf 810731504266543128) (lf 120957017735316) (lf 120957017735316)) (node (lf 35738356211759) (lf 1008908577555529786) (lf 35738356211759) (lf 35738356211759)) (node (lf 141302345375905) (lf 134706147819630) (lf 141302345375905) (lf 141302345375905)) (lf 3473719))) (node (node (node (lf 1237127) (lf 3359091) (lf 1237127) (lf 1237127)) (node (lf 11745419427) (lf 8412553061706957799468) (lf 11745419427) (lf 11745419427)) (node (lf 12175202411205714526218) (lf 8265123246295321624660) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175177901) (lf 882806691430170636) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731940489) (lf 100064618528822) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 1008905279020466228) (lf 3154468903) (lf 3154468903)) (node (lf 16174948559) (lf 1103472077786349576) (lf 16174948559) (lf 16174948559)) (node (lf 2023543) (lf 999881587628425238) (lf 2023543) (lf 2023543))) (node (node (lf 1677910025) (lf 8456421387) (lf 1677910025) (lf 1677910025)) (node (lf 105015777091763) (lf 100064014368822) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245001371) (lf 1103496268653133856) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 1071957877793341482) (lf 3178773) (lf 3178773))) (node (node (lf 10805829783) (lf 954846689523925016) (lf 10805829783) (lf 10805829783)) (node (lf 4362592305) (lf 9150666026733141884986) (lf 4362592305) (lf 4362592305)) (node (lf 1859779) (lf 1103512764146368586) (lf 1859779) (lf 1859779)) (lf 3227975)))) (node (node (node (node (lf 286731) (lf 3424599) (lf 286731) (lf 286731)) (node (lf 15100813465) (lf 1026904284635775000) (lf 15100813465) (lf 15100813465)) (node (lf 1613893) (lf 126450683002944) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 693629116385280008) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797105876965343236) (lf 819738704125280280) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 96768164659336) (lf 981879282807259180) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912724082885) (lf 1117012562409111638) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080995317645164718) (lf 855785094202769428) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013723795) (lf 116553870213131) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 981883680853770292) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 1103492968776024076) (lf 1744981) (lf 1744981)) (node (lf 140754200461496) (lf 936833391868379162) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 828750302635262088) (lf 1117019160485757030) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416639157) (lf 1026920779055136822) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701911) (lf 1103490771497566246) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277089) (lf 999907981276201030) (lf 3277089) (lf 3277089)))) (node (node (node (lf 873787397950718084) (lf 3408225) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15235113123) (lf 1026904286380720152) (lf 15235113123) (lf 15235113123)) (node (lf 15369543813) (lf 1080989262411497536) (lf 15369543813) (lf 15369543813)) (node (lf 1108012517094375590) (lf 8191246156226359771144) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 385035) (lf 1026915279751708683) (lf 385035) (lf 385035)) (node (lf 12550758563) (lf 9150666019036560490540) (lf 12550758563) (lf 12550758563)) (node (lf 7449747535) (lf 8412724223781565628506) (lf 7449747535) (lf 7449747535)) (node (lf 141303419117745) (lf 7305631311597431685142) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12147957909) (lf 8456241163) (lf 12147957909) (lf 12147957909)) (node (lf 12550840499) (lf 9150593965840568942644) (lf 12550840499) (lf 12550840499)) (node (lf 5839052823) (lf 1103466581167652886) (lf 5839052823) (lf 5839052823)) (node (lf 3187075) (lf 855771897110446112) (lf 3187075) (lf 3187075))) (node (node (lf 981886983952621714) (lf 6715425574329711493144) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 104466155454618) (lf 7822338323837052616762) (lf 104466155454618) (lf 104466155454618)) (node (lf 122610177917086) (lf 1103492971191943216) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244337) (lf 1071961172301643838) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 10000375941) (lf 10000375941)) (node (lf 15369281669) (lf 8855247897879028072492) (lf 15369281669) (lf 15369281669)) (node (lf 13356277897) (lf 1117004865827684428) (lf 13356277897) (lf 13356277897)) (node (lf 15235375275) (lf 8191020978444014092300) (lf 15235375275) (lf 15235375275))) (node (node (lf 927837191354318982) (lf 1026919677798285323) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 130304007577741) (lf 837768492509249588) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 1117015861346893920) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 999900282413105174) (lf 2007219) (lf 2007219))) (node (node (lf 100615985488019) (lf 116557293273172) (lf 100615985488019) (lf 100615985488019)) (node (lf 1098979476296319140) (lf 8486340043499488362550) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1549304248956272664) (lf 1103490770692259866) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 3178765) (lf 101166210678822) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 819738700836945944) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 1116994970223034426) (lf 69823216672815) (lf 69823216672815)) (node (lf 9445746397716005126304) (lf 1103503967247908926) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3309887))) (node (node (node (lf 9739988966106397196292) (lf 3375481) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 837764097147093036) (lf 15503581351) (lf 15503581351)) (node (lf 13758980291) (lf 8855446078252865290324) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 101164465848332) (lf 1957999) (lf 1957999))) (node (node (lf 10805715081) (lf 1116992772206690358) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 1116991671687970868) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 134702523547656) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147447) (lf 6493974574551758274586) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797321) (lf 1080983764853276683) (lf 2214797321) (lf 2214797321)) (node (lf 105015777091735) (lf 8265096208204882935862) (lf 105015777091735) (lf 105015777091735)) (node (lf 999920078253801626) (lf 1103475378200330276) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326229) (lf 936849889374634032) (lf 3326229) (lf 3326229))) (node (node (lf 12819095707) (lf 1026904284635594776) (lf 12819095707) (lf 12819095707)) (node (lf 1441187619047604256) (lf 981896874993221696) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 57731139018789) (lf 134706147213416) (lf 57731139018789) (lf 57731139018789)) (lf 3162443)))) (node (node (node (node (lf 548899) (lf 3342681) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 83571340132376) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 1008926169741606976) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108203214782563847118798886) (lf 8191075019440519381000) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11611021453) (lf 1008889888475185176) (lf 11611021453) (lf 11611021453)) (node (lf 1400875) (lf 94566456410156) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 1117015860944044118) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856716849) (lf 855765300040679444) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 119852807749643) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 1080962874132316212) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 1103469879568367636) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007277) (lf 747685506053357600) (lf 2007277) (lf 2007277))) (node (node (lf 10404368998033136959498) (lf 1117024657037197319) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16711622839) (lf 1080963974583681078) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451415) (lf 134701315325990) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162407) (lf 999913478834339920) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3391845) (lf 2483101701) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 9150666008041444212760) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670172895966150788) (lf 1117019159478976576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642343) (lf 5682263784414951669772) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 647215) (lf 819754097288069172) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 7822239241346715402292) (lf 3288703019) (lf 3288703019)) (node (lf 6375989319) (lf 9150612001129799385178) (lf 6375989319) (lf 6375989319)) (node (lf 9445818464107209818288) (lf 8781370837496880168982) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12147925125) (lf 1117004866834595916) (lf 12147925125) (lf 12147925125)) (node (lf 12282388643) (lf 9150611980239078457396) (lf 12282388643) (lf 12282388643)) (node (lf 8120885333) (lf 1103478675795738646) (lf 8120885333) (lf 8120885333)) (node (lf 3318163) (lf 999887085186564128) (lf 3318163) (lf 3318163))) (node (node (lf 10403094669) (lf 7822230218754297856024) (lf 10403094669) (lf 10403094669)) (node (lf 483381) (lf 918836587021303866) (lf 483381) (lf 483381)) (node (lf 53332689952801) (lf 1103512762401538096) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375413) (lf 8191264204709729747014) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 819749694476828716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114362498449544) (lf 1117004866230616140) (lf 114362498449544) (lf 114362498449544)) (node (lf 129757540335786) (lf 6493929530858903093260) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 3288473613) (lf 1116991672695062580) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907596) (lf 8486340042399976734772) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396644407632502292496) (lf 1117018060370149476) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1859795) (lf 8191210135125922136086) (lf 1859795) (lf 1859795))) (node (node (lf 819742003801809030) (lf 123151745466379) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1499191) (lf 954863182198341686) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275530) (lf 1103473178908606496) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293453) (lf 855775195645329446) (lf 3293453) (lf 3293453))) (node (node (lf 6375612447) (lf 837753097870065688) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309487) (lf 1008908579568877626) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913040483) (lf 134703328591940) (lf 6913040483) (lf 6913040483)) (lf 3547567))) (node (node (node (lf 1188963496839159814) (lf 3473785) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11879637157) (lf 981879282807078956) (lf 11879637157) (lf 11879637157)) (node (lf 14698537163) (lf 8855464092651374805076) (lf 14698537163) (lf 14698537163)) (node (lf 69826572574767) (lf 7010438369321756573716) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14027071633) (lf 954865384644313146) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 8265060178308352278580) (lf 12819243183) (lf 12819243183)) (node (lf 16174948497) (lf 1103492968507588616) (lf 16174948497) (lf 16174948497)) (node (lf 7986798647) (lf 828753601236353050) (lf 7986798647) (lf 7986798647))) (node (node (lf 88520954929289) (lf 1035951068658057312) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802102669463) (lf 954863185017077814) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853205) (lf 1103489671851704356) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 8781541988576371720240) (lf 3277079) (lf 3277079))) (node (node (lf 14966841503) (lf 83571339952152) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 112158642372672) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727093284) (lf 7010429355525432049672) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3391821)))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 8412724187497681911832) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 1117012562409111616) (lf 15369543875) (lf 15369543875)) (node (lf 127008828350631) (lf 8191102041038283653128) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 112711552835717) (lf 1080947482513244184) (lf 112711552835717) (lf 112711552835717)) (node (lf 10994520702000933650442) (lf 8486511174787770613804) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8707854109071898132676) (lf 1117018059967332438) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1657386792661942320) (lf 8191291198819703324692) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10182981044251920580612) (lf 125351036977163) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16174686381) (lf 8412697181293080428596) (lf 16174686381) (lf 16174686381)) (node (lf 1098995421161226388) (lf 1103478675661520916) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826438225983) (lf 891813892027105312) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12550660251) (lf 6641602569237720039448) (lf 12550660251) (lf 12550660251)) (node (lf 136901614280857) (lf 102260353269818) (lf 136901614280857) (lf 136901614280857)) (node (lf 105785658223678075989245982) (lf 1103486373719425066) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309863) (lf 1071978769453793374) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3539301) (lf 4630618117) (lf 4630618117)) (node (lf 15369281699) (lf 810742495222071340) (lf 15369281699) (lf 15369281699)) (node (lf 12027736550504384708614) (lf 136347898544192) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621361844068098150) (lf 6272559594774731063308) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1433745) (lf 98960341893131) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 8412535051706494795828) (lf 3288703013) (lf 3288703013)) (node (lf 14027448519) (lf 1117012562812010586) (lf 14027448519) (lf 14027448519)) (node (lf 974899) (lf 747680008495218710) (lf 974899) (lf 974899))) (node (node (lf 30238650343447) (lf 981901273039798283) (lf 30238650343447) (lf 30238650343447)) (node (lf 6863008549520194945170) (lf 1035926878798266420) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120885273) (lf 1103490770423824406) (lf 8120885273) (lf 8120885273)) (node (lf 3482023) (lf 828755801064947750) (lf 3482023) (lf 3482023))) (node (node (lf 14832378005) (lf 8412526029114077249560) (lf 14832378005) (lf 14832378005)) (node (lf 434221) (lf 8486457139288823463994) (lf 434221) (lf 434221)) (node (lf 141302345490641) (lf 134703731900490) (lf 141302345490641) (lf 141302345490641)) (node (lf 3522869) (lf 999913473465630800) (lf 3522869) (lf 3522869)))) (node (node (node (lf 188423) (lf 3408241) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 837764092986343468) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13960249480) (lf 1035944469373567060) (lf 13960249480) (lf 13960249480)) (node (lf 1941709) (lf 7453178237092054122508) (lf 1941709) (lf 1941709))) (node (node (lf 5435957257) (lf 100064618348598) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 918833285130879028) (lf 3288719403) (lf 3288719403)) (node (lf 14027448525) (lf 1103458883646619656) (lf 14027448525) (lf 14027448525)) (node (lf 2040053) (lf 891795196571336726) (lf 2040053) (lf 2040053))) (node (node (lf 13745439023113) (lf 126450683002891) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578662) (lf 1026920777310011446) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765570287405265141786) (lf 1103486373048336416) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244303) (lf 8781650069469870669862) (lf 3244303) (lf 3244303))) (node (node (lf 4228112407) (lf 8486340027006813945880) (lf 4228112407) (lf 4228112407)) (node (lf 105015844192414) (lf 1026922978078392378) (lf 105015844192414) (lf 105015844192414)) (node (lf 15369789603) (lf 134703462809670) (lf 15369789603) (lf 15369789603)) (lf 3260741))) (node (node (node (lf 1187977) (lf 3359103) (lf 1187977) (lf 1187977)) (node (lf 11879637129) (lf 1080958476085624876) (lf 11879637129) (lf 11879637129)) (node (lf 44535388921925) (lf 1035944470984310868) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503584176538181550126) (lf 828750302298767380) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1543675923) (lf 1026922976333217803) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 954862082821095476) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 1103512759717183496) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 8191147086930162090010) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715631349909) (lf 123154363039840) (lf 101715631349909) (lf 101715631349909)) (node (lf 135802505322663) (lf 9150566945342316298294) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305037) (lf 1103503965503078436) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 936853188446388286) (lf 3195163) (lf 3195163))) (node (node (lf 10625612834976808763408) (lf 8265096191712208519192) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14161584323) (lf 1026937269984591936) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260004) (lf 828744803935240200) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p40481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ac24f477d90f21df28a2c08301ae0b0401e808ca28700ac21b514183e244ba89fc107005d44f60f380cea27700b421b505da0ba0a7a3b0c69909b5097e030825e81731d8405c51398202065289bc82b0f0a065289ac06106b641c2899c0f9226312fc067512f81f244b626080cea257133406751298636033a893c0f1019d1db642b876ca24b1a5c26c41ff87d607fa891c31d019d44860439092a23f1f8c3a1511d8efe1f9288dc3950709446630a88691085445e8588204a22b0fdc2345071a0e202e2822c2e72089444e0b78200a22303e4886510f8fca1fc643d87f0a21b0bcc067510b810a0bb43adc05d01721d6c43c874300e6001c82351098642033a2cfc71f0b3d41ce07c91068fcf02e483981448ebf02e43ad875f10f221b43a187e700e2002421d50e181721d6c3af887910da1d0c3f390e10875441e03482f5019d44060ed8085220144162d884daa2070d6c3cf5101820643fe1ad9092a1fb0f9c18950fb89da033a87cc35707c943de05084a4a1eb00cc04850f381ba12c439950818952017484050f180ba10f2877c0b90eb621e43fe84d8a1db017400480708ecb1d9405c50e380ba438a1eac71f07a943ae02e8163028943a62db8fe8a1cf1d1c400473380ba1cca860c0b90a624302859c163216543963ad80b8a1c702e43ad88790e8601ca823d04704bd4386004807290d321f443486c6a1bf0f345d050d380ba434a86ec7470f5d436e4318076a1b3036c86bc05d00ed435627485d2a1a700dc03750d182c6036c170879ea19f017483450cd80ba00e403850cb87d60c4a82ac5b709b51e7e02e907d10561e7c12e8013000e415283ec05d0e961de483e5071a0e2098a864c58b04011f3642b87cca18f1dd43c050c590561ea23eec86d0fb9430e11082d6a1831d9422087ed8fa21fb23aec75d0171417e1d380b920be06527f4c0b909b63fa43ad50bf85f21ac284bd09703fd42f602e80d3011a01c485dc7470ea542e6081814285330e9c14c50b78b16331a82dc1ef20b542d60438298a167017406d81d303fe050c858c7750f1942be40387d10eb11d5e3d4882b0ead42b63748704a01b220c40dc87d103521ce43a88728ec71d8c05c480990fa20223d1c7a3201a0c3a855c1ef07c142a6379858f0e49429e0f783e4a14b18d47ed50a38932028a43fc88110fe40e23b4c76910f61d12850ca9b0b2e2a5284fc4c3019d427626785aaa137019c0f9836f02a1417605c905d0f49426643c87a28f3721b43cd50978f1a1d1e4368746a12b058c0ff509380be02e48398148a1231e9483b83108ea321ec3a84fcf9f9e0c42847cfcd106942362f9904b8d8e412c41a5083810e018410e908305361e64845c87b0f4941c6838879aa0db0184841479780a6028a39dc0470092072a39bc7ed01721cec3b2472f8f2e1e7c39787370e861fac83650898ebe02e2399c0b90eb61d7c39787330e861f9c836d06d00e5421e43687e6a10b1e7c41587eaa107087412f508187ee10f283fc3f70a62110a83ec06f000a050a83dc08d061e41e63a8907790f61eb283ac4bd019d41be83780b88eeb21b43ba50738eea41c6436875ea0df1d8480381428f671cdc3d9506d801210f23b8c8790ee141ae02f803701b6058c834c06f10c702e443187428f07215c3c1506785fa0f82828d0510f2d41960ec8142a0c721e43cb477f90f61dfa830c0bd017e0f823f1c8790fc5417e3bf905d90f61d7282dc2f707c141663c48200a0af07a41f047778eee215c3ce5055828601bc829c77120a321e43a1504f8f16413643d8768a097220443350498e6e1e7a823c79f01721cdc3b15045843a0972821c10d035d41061878fcf81721eac431c8790eb51cfe39f886287bf1ba47e743dd87be03241ee47c98dc610942c1851a8e831d043e4503f845208ac36e503d81020a4a81dc099094940e63748724a06f21c43dcc87d0f7140d6372832d06a140ce06685ac94cf299c1da8a7a8e131b7c3938708a0634004017502f8dea1c92816c12f20551f0644087c0a0571b7c197839f06a140a6040845ca04f1b8c197813506a140960a0836090d721ac3635023822a044c36e481991022062810c819110221ba80fc6df0e111cf639e87c506c11eee43a87baa03b0bf4158501b8da21b2c3948708a0331c8434d901790fe220442e50158dc217f438d851aa0271bd41e4835e8447088c11083b29fd712ac34c8fea9fc7100c7f1470f8e521c3a808c311201f1e5c806c8790f55402e26581f50b4d00060048005000212ac297843b028a40263f4900790ae1dda802c32f069d400e063802ea003088c11286dc9fff01ac38486fb08953ff635886bb05f23fee26780ce9ff315fc2504ff7898207ac2d34feb8012000421d8feb09b13fd637d870c904721e44114ff38afe12927f8c6df0e1d3fbe07a83249fdb135c7f5c7e31fd321e43fe4fe785f21a3a7f1c4c508f516fe2e385c50e3916f62df85bd0e3916a61fe8fe28b4b16a406585a49fcb07ac2e084c10b553f8e2478fe1897a11ea7efc5870e393f7611382b09fb71c142f98fd990e220de43e88369faf15fc38e4fd58c4a3f127e9c10b022a071a7e8c4e509ea033a7e7c7050e4621bc7e6c88110fd3f2e7e58c6f0a6e32527e5c53b0a8231827e4c5070a1200ba7e3c30b0d413f1611382fb04e93f0e2c585030aad) (ReplayFast.packedGroup 6 0x3a9c75281e11e0d3a9e0ef81db03c63a9a917c1dd03b63b5a916c7510fc948ae1fb9229887a489e88f8072a44b132c0f285650422169a911c1eb01ee44b2910c05f0a6221e48048148a43f0b8c1f583d2a43b00e490dc0dd00e548662f08650a42f035c241803f012148562c081cca427447c0385211821a44da907c66d09451746349860b0cf1172e2e887150b9546de04691b7040148361f581d500dd482e0a99209872a0562903c1df06b6050a902c18f02a146c632e91b0a4070ad410d9090a403079c10a51ff83d208528a6c52d02913ef635583249f6f17a48a64fb59f6e12b425b8fb49f6f3ef42558fb6a3fb186c31086dca3f7161438e51f9a0da0e9c8fbd1f30f3147d620384050db9417e04382e920bd417604382e9074e41728f9d08b053d47c6828825ea1730d6c85c877704b947be0028074a2e30b3c8b851ed8a02155a8f5c21921a6414412e5085a10a09828f4c32d069d479e265844aa3cb12b441951e380ce07cc06751e18b8208528efc033090a477603891dba176023a8ecc74d23af201c26d51d583ea05428e9c65f0cad44f62ed85fc8d5f019c89e42bd857a0232356c6af0d5a1c728e8c0d3006601c28e7c2eb211147361d382e90efa42648e58013053d472e1d381db032947261ab83e2a38f0f841f183350765471617b81f7225d470e0fb8ffaa38316e426b51bf87e610ea8dec683019d46ee33c87d10f4146e60828158a2a307cc0339150a36f1d443c551b5899e45da8d9c2e10c1a1a5433c4ffb860a3fea8d8c5db0cad42168428440a35f023408e876b0ea546b62f0862ea357196c32b51a98efa065a8d3c485011d469608e83bf0119468e2dc82008e6b05148038734a34302fc05e83e2a33f0b4438e519d8b72435c8cdc7490f1e0802858c5b50a5a08048588144a0230b8430686952022097a82cc0e320b146662988148a32f17bc11c51958052095a8c9c127047a00ba8c8c513023d41662dc883320b1463e0fb90f4a31b11f426c518b828a431c0cb51898cae176c2f48256a30f0fec2255185857200cc046517b8e861df48bd8194a307154c0cb51818c0e112a8bfc03700e545f6824874b21ad45ee1d283dca2f31b9436f83a2a2ef0c14347517587e610f28b9c4bf089545c624d80a2a2df07cc08281509fb7175c7ed516d89e61aea8b5c305225545a610a85810395459e01d808ca2cb198416a516389d61aea848c2df21220a6a8b0c65f0e39457e014810f06a2095a8aec77120c9456e1d283daa2b31d1c03851578e86435a851c0ed21451e8e04382b504361e8a899d05300e1449620083ff0db944560ee8832a20301c48299064a1eb0c141f150f38b861c72878c0dd05be00dc15a821b0536420c3d350eb8e4e3fc283dc0d7007a0b0483d50e5811a420c3a950d182c64192865c3b702390e2e824874b00e50e0e1c186d5071542f613190850879420e3a3807280ef017403b47a385be1e8a83dc08320f5411e0309046a0e30184838507f81ca4492835c08921e51cbe031872ea0ab074c8354299810e0a627ffc0df09ad3fae256905491030b8c865487d811244522cfc4bb0b3d21ee176910090f312cc83f4875810642f2436c0e51fd521ae36f8ffe90cf01ac899486583a643aa42dc1d321a1216625590f090af020c87a485385ce420a039c05d00e501d602e807480e301740384195810a065212ec06104b9024604180908537021c14d4197810a065a0cdc085033510fe031843e887b018c21e408d81060232233c08908cd10ee031843a8887018c221444180c61102130c06104c10996030826484c70184131414980be05220a2c05f0289051e02f81468287017c0a1446581121192047c083011d024e0418092853f021c14f4469811211a214ec08705390666042819890a321d4435484590ea2112407c875101d1f1643a87c4907321d441c47f790fa1fda426c86d1099204e43688128f2b21b43ca476b90da1daa419c87921c91fbe43c88528faf21e43f747d58fae1f523dfc7d70f7d20c64198830904320cc410480b9066202a3fdc8330ff5211e43288468ff321943fc483b90ca20ea363c8810d8d210644088408fa31f4442d484f8fa22142416c7d11059205e3e88816900f1f4440347e18fa21f82415c82b10b120a6415884e902b215c41447db90ae20523c7c8570f1d1cc643d87308f2721ec3ed473990f61e4a363c8670d8d006639c80188e6b1cd400c47318e620062037c0db00ba01ba822c06120894196081805f20c944e60e89138a2ab1bec80f470f8dbe1c3a7fac6df1fe917fe37085fe86a71b941a94fd580d23f5213ac06904e91476371851c82a3019c0a8415780ce055a0acc06702b10556033815482a7019c0a945fd8dc217f2302c6e10c09180637086008c071b8430145238dc6148a28fc6e30a3d146e371851a8a431b8c29043518dca0d421aac6e506a90d3e372834e8e1b1b7c386470b8dbe1c2a8a9c6fb0e11401637290049f8b01a47e25151860a427a3d1c7a30535453e03381e702f20542037d09700dd44e60429138a29b179c017514b893616fa89bc06703ce05dc0a8507785c603841f5830e8f4b41dc3d247a9810a076c1d3810305da087414f91370f5142e60ed806106b642e203bc0dd00ed112e035844aa293198416b47cf90561f3a547c58f151d1fce3e887f2a28f)) (q (ReplayFast.packedGroup 6 0x7a495e532988e2128a3fdc7fb10794c9e2ed82a30ca54c9638a871308da1282095c33302560d4a991c58d0aad4c8633680a105ad4c7e20f842f005d450e00e914290c320e4430531d848a0d5298dc42b08b547c68f88072a6333f3439153178cc61c7298ac58709414c4e3378722a6231a04359530f8cfa20ac3b150258df24092986c71b03914c2e33382d6a613134422e5307806648ae258922a8e7b1cf444253058b1a156242bc03300e242ec42b422fa0a6050a116c22d045e1b72981c08705be1d8a980c5ad017a13ea97fc4b107ee110c887d10f08d14bf607c84faa5f712d41fb861308854be608187e6a5ef02242598832a5eb0bb40f190889be7035c0708df2a5e704cc1aa52f181d60b1c05152ef8de21c8a976c0f525554bae07a92e983d6033a973c2f3058a4b9611082b0954b30b41de8aa4a5c730dc1de8aaca5c330ec1de8aae90ff21fc4374fd98c7217dc7ec8704a5bf2ac41de8c3e95372a6c60f52dd95160ef460252db890211fc7234a9b877a2a6a96cc69d25af1cfc43b5213a42610ea96ac1671c694b4e8068558a5a3205c3a652cf81ee03a47264ee19dbe3b843068eba86cb12ac913844086bb0d7435f8364a59b0ad485a52cb8066120404752c98c261102963c55508c94b0e15c92c2a58b015409e52c3811a1d5c85a52c18c4a09d295fc1d9020606528c8c04323214af617e80cea5773f8c95cc65f0ca54ade3a48070a56b00d4959c0df00e14ac6289854a8ed3144c3b48070a55f03fc0818e368ed31da408f449b8936028c33384faa3b3476403852ad8e621d12955c1e9019d4aa601a80708fcf017c3f352a783b206548638144a54b016401752a38e52407a3d2c2df061e1e9485a52a185be086c15a829aa53f12e4305843ca0f341e4188529d8d2e0c4a94dc1ed021a056294cc3ab20394a5637e83930e150b3e167924181d6028a4bcc587014207324afc95f12f249041dc83b7076a1b5494886c9147e2b9c2c087292527198438e524192be1b549488979076a0edc571929315c61b4c28e9240a5271614920c53515c125e64af86d525221b4c92083bb159e25e456992950a3a4a4a94ac585252714d456649798daa257c948924107760ef451e92990df625e437386c90e52160410789950e3a174c2c486670cd6134456c929315a949064af929517461ca49205295973e1b4c94d851d25294a6e2c292958a6a2e72920c6d512be4a4456483bf14be4a6437d89790d92160438e8667175219c49205291873e0d42920c7290df64a444bc495fa52a4a741dd8b9f02622e7429a8ba30e52257c920929525324a6c94e83bb175219c4948c3bf14be1b9c3648581041e265438e85d30b1219ac268929117494a7694d9241252a4a644af81190dfa1b9c3648acf15662b6456483c90ce20ef43918a3d110604c44048acd0a6a13fc56985150e52160438e866d0cd62b2c2088ad4a537490494a86c90e4e4a6c5678ac9077a28f433381310e3a2b342c0853515a54a6e39392950d920efc1dd8a5f173e04c43338b9d0e3a160429a8ba2a5332eb494bc3bb15b94a56920895f07720edc1da86e70d9228fc5788ae302622b8429a8ae70e521604107871d0b9a174c333866b0b1213445768ae9252719c4948c6332031490636a9240a4d3175c2f9508d8c2e210441a4bcb8bae42324afc6fb0daa257c92083b7076a2baa4cac5810b99257e37d89950df6257a4bcc99512bf2f2c5f186d52482277c4af8979177d49061cf923b825e0d425e5c6d517962efc2a289df132240ac56b5235848a0d3a815c12f07360d425e5c979132b2b5c4c8c3bb174d25e6369896d8b0a48d24afc5391795251e2be871c926b1b4c491c5850a3924062be851a913b48ec44e48d38b0222c244ec89d12f216044af899111631ca436f871c913b24d4458894712be264449183bb076a234c480902b0a86227249ac8b1128e150c44e812f248122c60448085132a22c44b6855b103e1fe42c2926912694a3e28d86d70bf924d604480830a46103c212848b12694a3628287c8a5170bf41f152898a0a146a943c6df0e4e4a1632d871ca507133c347528181da13ea93fc0a105b549f6393871ca4f7198c35d526992460eec09d88d2a4b303b4051524fa03e1b442ff495fa49e257c4a3857d24b225e2927d26912be251c04480830a4614742078425249e24d4932c81f0ff2122a91cc5770a0a1472458d2391162248c1da83bb12024994469455f8b2e157a93cc5050a4149de1298352a4eb0cbc1a952738af20284938c1a703953ff607a85c903d63ff2937c72b0e3949b6040818ea4d71cac27985d2a4d3248c1dd88d3027604bc4a385451139499e372871ca4cb069c931c32f24c30aa41d9495f8a6e257a92fc5db0ca149762bc84710ad5496e2bd81a70ad9496629d895ea02b10ac80a52578b0a146a2adc58d0ab5493e042808909fa141492752558102117a929c1390a4149462ef85dd005d442618c9108a49f15744b6524d84220824067524b82760d4a924c1310a39491e126834ea48b0aa4329524385520eb2920c8d30776248a91fc2a9247b0cbc1d6523b8cc222c491cc3bd124548de2698488a46b04ec28e52338a021572853c2fd0756429a918c0610fd6421c8249089001e097a917c089096a20ca783c0e9019d3a9e2bc85709d4b3a940ec922e9d4b) (q (ReplayFast.packedGroup 6 0x1e128dbc0d5236d48160fa9204a327092c8c950b183ae42c282fc1db20bd467606f919ca0bb076c82e515f820a457aa13c0df27bd4236319908ca2e718d48b9538b8de24e2a876c0df21d94a76072929ca5eb018497a511381b6444a980c4c126010d9606f8364a443078491045d18972174285cc2ed217141fe257907ea78719849e153a181ea48029cbc1012741024601e8090a67701849cb532983ba4cea2bcc579265145360f0914c893703b424d4995841e2652964c4b92591469e06c91a6a5db0bdc97652a782064a9a2afc5030abd45b6395916ca2c719948b151df81b2477a14cc2e905313fae0718fea910303844405425896a11a2a11c4b110f9167e0f1859e90f3018c43c54218e1e1692a09c57b2825500e2bb9402a79b07c49e653a380764e8a87bc58721ed4c9e3309326a667079c9994df381ba37caa0fc63324d14b0618192c0a83b0f24817517181da45c292fc65d24bd15960f88564a83704bc1c84fdd85f63f72a0cc05104ad505e309872ea82b1b042ae5413834e15baa08c1a7281f15b436d83b2a81b133ca03c2ff019d4ff6a0393fca8170eeca04c3b711e5501e330940587760efc4555403834e4f62a00c33507094ffe1d08ff0a7fb198445383bd117d4fee28d86d3203d1d7e3af80030022484a914d22904c14fe636c862ea7ef176c32e85fea7eb058c31853f381ba1cba9f8c6db07114fbe19783aea7db0fcc21f53eb82ae46e40c753e9856a41da397d2290e5d16ae26781f70b551ae610e86b8a7cf0edc1da89b297b318e431b8bd8a7cb15f428e53e381d60b341924875806621d29f0c5f710c21a722b2c1150ac93fee03280e71ff54f7e2dc84daa7bb1ddc0a353db854e0b629ecc5050ad94f5e36e912527ab179401753d387660f929e8c1150ad206ba9e7c0450bde10529e6c4c70ace16aa9e5c10d21354f2632f85e708de19429e3cb5916ba14d45ab53c5843e09d29e1c2a905a942362eb92690ce242329e0c2e301ca3fa634c8fe8a77f14e429e853f18e145ce37585d722e61c124a0d3bf128214ec49d53bf8a8214dc4aa53bd912e14d444a53478c264d1a9ddc58703994ee62a985a6a76f1a0431653b583a603843f353b386ae429a9c9c1d301b600d49c953b183c24ebe2988144a75b0ef418853ab83be18c29d4c50f023d12862bc84a0a74f074c06d9392a74b0b8405c53a381aa023a9d0c03b023d4e7e08f876b0f014e76241808ea73717f436b8520a733183c17080e12462110c008801726954e5e04182e101ae1d929cac35b10b54e4e0b1919ba33601c29c8c74300e102461608090a71f0d5c838538d843209729c5c6710c294e2633883c925dd4e1e4889385877623129c1c21d208d4e063069348a0db0b9c836537f921a0c2c4a4487f90fe42b29bec7390f594dee333871ca6f3466c86953778fd2421c8039089001a05122ecc5d90bfd18c617691028c5b18c4368862ca6eb004422153738d5a0a4a9b8c77102854dbe3748720a6db11c432850f78cda43da9b5c3bb11a94da610c934aa6c30f1481c52f983b24be2772c0c30176056c10a8ee4a45b0e5c9af5229802e001c9144f5f88fa10da7adc6630bf93d562eb85f09dcb019c03293609d7b48b40474eb3a1a61d0c12d883287330e64717c4d11c3f01ac032845c9c2f43741884399a6ce0e649b480671c2e3b941d08e0700ce030c05d82151d66036c0b788970a6a224c033806b1dba01a475e8703018e02ec03290d708b63b9c3a584250c1e20a427d86910c7d385e1cc852f1c0e059c9b48e17072e01ac06180691eb60314447835b07c63e8a70bc3a126d1381e035806700ca381c2978e2e87334da406280c312aa387c7aa89111c2e22541cc83e31ebe239a70bc0c3017601940ad81fd042a385a7aac06712ca25549b480c5018624447aa936b112a0e641f188e707923b5a9b5c0c30176019c0ad81fd042a3aca7aad3690742059c44a4e1f80ce259406280c300d2019470f8ebd02ce22541cc891107c6239c1e48f54a6d34d9c033806b00d23e3c7678f4d0a5e1c3437d895d0c1e3e729b3c0c7018616b29b2c1651bfd4d8673f93611bea019c032936382ba37fa9b0c0671cfe01947084e7f9cfe058c0b48e749cff39fc0af8eaa9f8309943bb81489c0b38140ae8df89f77058c7914f5f80ce0194703835b1c553d767dd8f5d1eb6182c7af4fbb9f823ee43068fba9f83183c3098fc0a6bf0314061806900ce0e0c37e8389066a0f829aec57b034e071a9adc8c3077624329acc307051d4d5e1dd88b6a6ab0eec446535382c605a473c53518af61c729a7c5d90c5d43b63a487e921da10ea9a6c64d0c9e18a290fc1d5243d4d2e17090468e5f1cbc12f534984324d1e177825ea68b495c09e534389ae420e8418800a6831a2c2f08628a67f125499ec3fd08f54b0e08081968acb15940d74785874e0ae43c28195000a004c96147858f0a1e0c86287550532001c046533b8aaa066a1eac1e305e20f52961c2df25854ce60ec810302914cde02f81e10ec54cd620586dca66705c40a953318ace3f8a35cc2e704c91ad635a87130d714cbe0888158a65b019c067517390e220dc2f8503788b645cc22f483b8dfa0e5c38546c38d860d1a3dec5810b9d0e461c890348d7f18e435f883b0be61af43618705206e0d1a35fc7bd10ee0d1c35f8704a657) (ReplayFast.packedGroup 6 0x15c2ae0c2c110e956fe369851aab7b08240d8928aab77083c2e953e186164f82abac2f707c555aeaba956aab730eec5a155b7ab2e0d3aadac50109fe3022ad9c40f22e556c6442945aab5f2abc11a8b40ab5b1bcc37a8b7aab571bec95152d38de6165c28192d30e4156a606085aeab4f14042818c6289df13bc27080ceab4b287c29f8c90ab4314ecad055a38a8e2802ad0c547141d567ea54959d8a763172acdc0a303914f562f193d4a28f19942129146aa731794a9c5599834e0eba2acc5970ab1512e1dd8a748ab321c4437881b1f9a512c2ac54618a765482592d4611649565e11e824b005d565637f82710bc6564e223862eab231124317530587c60c14180862c90a30ca437a8850a01b1634982900d205d563e55483bd1861563685784d6ab17020422d558981ca1a5c1728fceab0f0c8c27b86b4ab0b0ef454855838a8a14dc50653198cca3f7a42ed31910b956061e095078de6140c2cb92d30e494eee04e93ba9493541c524557f96ba0ef452c519580aa4652a80c5872a0155f61de89acaaf708cc1a94aa7877a2a9aabcc39d0e1955de1d0870caaeb0eec527557387762912ab5d56b15d932362c6858f191955c61dd8b38951f16345474a0b8b1a163c505556f877630baab6c3bb2ad70efc53f556982ea05e40e35567884a540aab2c01f005204f2ab1cc19077a2a62549c3bd152543ee26f90faa25701ac89554b5a96a0eeca5954b5a96a2ba2a6ad4d515c955860d3951aaabf0eeca69555da9462b82aadca71077e2b7aaacd1f50895555e0e381c92aab013c09e5553a5fa03e40668324aaa304440aa554f81ee0854aa6c0cb09f522ce49483bd1165552e1268600aa931184919545f88c2517aaa3d04d0fc92a1654283bd17e95516a99954380a6072aaa0c3970e1954fe13c862ea5170ecc94583aeaa7b0c2c34e553b8da615c2a9cc26b0c5d54de317827b08b554d63898604aa67071c0e580e901454c162809304a9af093c30254c5a9ae5312a98cc0507762c2aa72d4a529ca2b82a97c3bf151154b66398547141154ae19486ef06bd54a63758b3eaa4f131c2d65525aa220eb2a60c6e90dde1bac5c94a41a9822902a91c6ef0dda2ae251dc3bd1475548652283bd15c5547ea8f8b270b162c6aa8fc58f0b1a2c3a527ca4f077a2bb2a8ec5470a7626e2a8dd50f075e54660f481c6aa2f16142915515aa220ebaa89c9ab0a7a2a52796d5131f5616e479655138b6a16cc795551186760cf4017550f838e072c0748214aa1b047c8278200aa071614a8154ad8dfe52b2a85d2d92159542633886370d35541e1df83bb14f15236281948caa0b08ec16c55038262148a2afc1910abd5406332927ca9ff0eec61654898b1a5222a7ec3c9215153ee13f862c96ff2dfc60f83c9197d53e62cb858d192d53de2c1809d086612927e1ca7914ee3f0c53a548f8b0a523aa7ac3bf14f953ce2cb8c90a9e31b641d654ef881e1482a76c5df047e17faa75c33507ae0eb2a74c5770a0a016402a8520a897512c81c54e787c60eb2a72c3bd148540ee2c3903aa98f0efca6354e390561faaa70caeb29bf0ef452654d78776535aa6ec72b29b55316a628a50a9b716042e44a4994922b9aa6cc3bb186d50061389400a9af0efc54054d5877e29da524c3bd1491534e57294d1877a291aa67d4cf07760efc54154cf94a60ef457854cd877630a2a65c6c90d9618a2a64c5311c9d531e1dd8a7aa98b0ef457754c390521faaa60c3bd15bd52fe2c787209083210443754bd846a42962eb86eb21491b1e19486f70d8d42fe85f86baa9770cd4a5cc6ff071152de1dd8b36a96b0efc53d54b3877a292aa58c727107544a61919128a95f13ac35854ad84e2446a3fdc48b0ff617d2a4cc6eb293152ae337945aa82315eca08533588124cd2a54c5370a823242a53c4f30d6152961dd94a3877e29caa00c6ff2801528618f82d4a9230c7ca48549f8dda3052a4ec4bd09921adaa4dd31f0bf9526631a8704a92f0c7c35d5495998a14d464f549388aa013422e549184920b52a19c3fd2865523e7e4851b0a3a0ff4094802ea91b165c2ab548b81960f8a810d0210ab944fe28d851d07fa44faa44c58f1911521e2c1843324a5521617e90aaa8830edca2054838056008409e5481876a2b42a3fc3b515ad51f6569947b876a2b9aa1ed43d287f0edca1f547987760edc5d15477877651d61db8ba0a8e70ed457254718776300aa37c3bb183130761dd8c1ca8db06440e4546b877630c2a34c3bb1875519e1948346a8cb0eec5ff546387763012610c3bb184151861dd8c1ea8bf0644919545d863e0b6aa2dc6f507921c8aa2cc207019d515e0cf81c8a8ab03dc0e4483d90422224390480b8a2a202c41e545388160ff42fe54518c6e5124439c8731109513e31c869ca89b21c4382544b878206441d754498de219c4390544787b20e1aa22c293058a0a427b8c6fb0c513c667b78f190b6e3dc262cc58d0b1e3162a21c597192543be07290eea4fb1b7c93e45cf8e56173aa20c3bb17554fae9f5818ca87f0eec5ce543d959a50ee1da8ae0a873032410a4bcd878a2f32a1bc4e90b9110d602c84a484ab10d412a860290e721cc85652ef8ce24bbaa1ac1e5019d50ce1248602a8630924302542f849217faa16c081030d50ae29d89fca853150429a8b18a687037c9a1478585c6)))) (q (q (ReplayFast.packedGroup 6 0x61c0fc8e2f2a0616ec41787f7081e109449b848d077e21d247ec897118a258c1cc88fd247224ec2a183a1277923e64a088f90742267247cc8f912c925064b288970a7a228a462c941118a259444b853d0262228a4a0c8c52c1a225a462c897118a4e1c2c783992d45231644b88c511fa0e644a089630a8e3b2a4a0c8c511fa23e41cc8897026214f445048f98a76225a462c0c7018616b447c88c50732141444b853b2d65231628288c491f3141406380c30b5a225c2c788c5918a0edc47c48f7912e1b4c4a0870307325ab447b924912fa14f49c248f792820e6447e86d326ce496c38196ad076a23da4a0d6af0da6225c2a3853b1282492444a4905876a2412b59c8972d4614f492488a0ad630eec46b56af91ae0eecb56c89712520e6449696a78b1e2442ab0c9110792239a7ddcecf1f76389a96bc57b2ac13b2e098889491f3496c47c4ebba2e625624a9c2bf208123f644b88fd0b1e16344a9497d9146163c44a48f191ce163c4784955800a051244bc89712a925de96b87049197057c0ae8e18912f232c4bb897d112e25dc4be89411233019c03281310315232e75d839b12320eec4654ebb92ee25f444bc53f112d25de035806900ce0e644bb89551d9614ac75d497792ee3b2e1cc852d12a925de03480652d5a232c1ce8291048a01a40328293018a02ec03580671da23b2c30789770df65a9c38586a906495ab61dd8918ad570cd492156a986560f0c1af56a780d601a431656a5a48a0aa4a7852458cc24912b51c941129a14d44be56a18cce1aa416d54378afe50da846c6f121194a76172929ca42705749094fb58b123ed2b31c65b2cc557b605095ecab8715ecae152498b0a49228a3c583228d09563368254a86319aca18569f8e4e458a7fdc1f71ff5024606b80908af3197c2bc49958e5226528b3c0d522cd57862bd95e0848719ac12152898aee4a22999c10526653ace0308eb2a2b305848ac506f80be41ba9bcc0db26f14dde02f9376808301041f985ef0a26105a909c1d32c7d43b60b190ed200e219400a800524254be604292f8ad3b09bc315569b8bfa53b498f569981ee427ab4bc2330bed5a5617c92eaad270e1c13c838cad230dc436e568f82960e22b46c6d30daa045ab45c31b0d0a1ad22eec0e70145108e2ee84230bf91e1606b8784ad1309f41c656878db21b441c3568584d208c2b41c77f0e895a0631186dcacff140428a49c9878a2722b3ec1f707c159ee37f862e8bbf141428481ae8487177c12185feacf302fca1c567783ca06bab3ac1cd0392041c9624cb580ae04f2647d4f9191e32d2b16d62d187d59ce0f481c4ace3138c992566f805e068ca8a566d835e030c017566ba536062ab34c1e92515599e1bb86dcaa271a143294a3d876a28f29b1d513154139fe73f8e1126c637d2b32c1312471598e3408652acc3198c2ff565f825a016ab2ec1f7075d596e0d18127039529561e483c514a959662b79657898216b2b2ac12f0429594e1e18ac6abc30694af0565185e60be4329564f85e60ac2b26c1ed02a5592e02c85fcac930ed453751a7807e469ab23c32f06a159160f6810d02a1590e1fe802eac830ff4a4e847aac7f03fc0a24fb589663ed2b1ec40908f558ee1c483852c7307cc0a955a9817a56a2b1bc597182558d6097818aac67549c2b85631836606dc0c7562f8a624be2b16cbe907862e62b15c5db0cc6497c32b82212c3158a60a98382ac4f06842b64bad87720ef45d656158dfe428c36e4b5396a65852b12c6632c32497ab11c5052bd5588660283c51785587e1c4961d82221b72b0dd0a30709586632b86850561585e093802eabcb0cc4199802ea1470cdcb0b4aa380d20314af24a9d80a6428a547ca97151e292254bcaa3153a162c54b5617867200ba8cec16f233958565d583cd16c957e67bf85b91e39323e2c78c8e98b33164afc5613834a15c2b08cbad076e2bc2b07c12b06a60cc4017497f9f361c7c7bf497182760d5247ec97f12e2162c4b248f791ee23f429a88f8ac1b253c29a8964aba75764ae9560b833a048c10381c4ac1316147e4802f02521472937c58124dd581e2c48872ac0b028498a5603825e0d52b00c6db07092d261e283c9169157fe10785caabfb26ec2cb89b8abf70f0c4f155f998b6165c6334a0b941628642cb8a0c943b2874afbc58b142d1d7e031875eabeb2e741e68b5696a70f241e28b52983f307c2c68c2897432e842cb8b9e8213042408586dcab5b1ba4ad655f38182032c10a55f183d616b2a2cc20d28b157be0f881c8abdb161c90755eb8af615aaaf4c5db285f1984a17505d843a4172af3c3c525dd579603380c307c20e0aaf1c09703915786286856caa531c148569528a8672ad41e68ac8a81f176c33082a90ca650cc0d3857b281e0ec418281f7238d50ceaf09432a01b0f2480655e18cc20aa4050824905b14dbe281855c90e721cc9b755dfa1321e22a19c2a90bb6198432b8653099250cc23d55d3aba63012aecd5d90a6e57642a289e8804f006c013806500d610dc22d55dd89961172aedc53f140957665fc853f13cd575e2308ff8abab320451b85391951574e609853913e9574631c83c907bd573e1dd8afeab9b573429b854513495736543853f13450d0e1a18514ab972a2c54a8539135557261dd8b62ab8f4a6c0e355c58c6a18e459d55c3834e) (q (ReplayFast.packedGroup 6 0x1b8c3728aff2f5e1b7c37197b30a8e518abd9d7810dc65ec2bd7d7af0dc6316abd8c3bb13cd5ebebc086e313fa5e0434386cb0d921b7c37187170dca05840b5816d18c60efcae697af18be37146a28d6b19fa08440f3828905020a1c1d182d52cf618ac22482ff26595ebe37086e318ba1b7c63186871fb70d147ed504ba09617c2bd6c2192f370b8412f5781af365e02bd5d11f00e95336a668b2eaf5316c427d57a79fda4d9aa97d52f16055e9624a8436af4711346eb57a18bae1b1a75ec0d926ce120475e579f8e321b8437183fd267a10dc2b39542af371b8c372979b2ef95e7607a82daaf37083c36f979b0dca1504a1483bb18255e6e372979996225e5e1dd8c0aaf2b037c866579389024d0aa89c6cb0e2e544abc0c08102325e02bc7c6e10dbe1b8c63e57878d0a1acaad1c6e12b461514bc78ffd2f0e28a4bc8c63714555e3e2a285412f1618d450f55a38dc21b8cae38ffd2f1a18d4ad18c6aaf1b31b42a38a02af1715042a28a20af0f571c31c86352f0d5e262a08545144531f663c8c810c6631f2bc3c54514615e16a7f8b32af071ecc1dd8312aeff51ac59b55c78dc21b8cae386370c7231d2ae3c6e10dc631dc31a8c7a8d0f1b7c3438c130dca0eec58c4689863609b4149468782325dfc2a287190dc21a1c34480812f06063c0c383952b8d5e0e370977f0a8a1a242a097830c72083ca545783841e3252344ca0f0c72284a343d77f0a8a1504bc18687141a22547fe4687841e1b8436586c91922225c31a8207041a324c34384e70d125a7406757838a82046438c926b2b060204bc0d745031e061c1ca929aaeff1b8c372977d95fe0eec5fc4ffd8e321c4438b8ffcaef75a543584ffd89e645b47fe926aaef315145075777823628da344c6892d311a1e3888717217e1ac43439458aeeb03b4073845caee71c6438884f50426174a703c0431c0d2876297852d1bb9282e5058a1d144d5dc637f838caedf1984bb6c5e10ca55dae7a78ed106b63e0abb4c3b7137947ee37191faaecf27b41dd89bcaecb0a941d9576382760efc4de5695899e5a52bb0c47128255d7e146828f01020e8abaec4cf098e4862b2ec1f12cb95d6e37096b5093a19ac3cb575980ba017c0318e02aeaf12ac2578f76aeab017406e82df01710d261d98349067a04f283dc3eb05c641eaba9c02d004a007ca9250dda1ba434aa86c0ff03a65432b66c5852d99177602385dcaea3014492c56638bc2598aba7c6690c095d36248804f24b15d2e083810b0ad947a61c791e8a03318cc33886f120315d263409218ae8f0bfcb4c57458e32071aba1cf7b0c1e3d0aba0d08f14715cfe32e85fc994b3294519853918f95cf61768262ac031b4cb00573b8c1e5bfa85ec60f05da42f2b9ccc39174e0f345b054178972505a909c52f24255cde0698072ae6b160c2914bcd98222f346555733a35a1a3a4bbc9770d411ec6101878f0f614d960b79364ae63040c0a2572f8206065ab96c78d210e4d9a116c22d05615cae263856726795ca6263933cae4f074c0b1806eae4b15f42e6572380664e9a11bc3b7046d437686e830eae43183c397571f87ee12c421e4dfd82de05946fe571d83ea055ab8dc7b31101397604380851cb95c662fc96e88f4b086c15a87a48f47390471d87a31c7d1ea67228e351c6e38f43d48e3eae2f00b4015833f2249445e0e9911702855c567a3835b1ef55c4e3f08758aa831bf4aa057118cc2234ab87c9bd1372163c4e3570d81de4802b85c7290ba5468e07191a2aa1f543cb84c1e7038d5936086964cae0f012409e570581de0852b81c4c50806112ab80c60d26921e84427863aadff48c421e96fd8022005c82354e3a9c619e249bc65d126d5bee25d867eadf31c4c16a56f78cce0b52753c4711d4d5bd60ba96f3820a0552b78c1f302ad3f6e3758fdaaddf037470b8072addb016489d8256add712a426c56e980b2095ab73c39d049a0d3c36a86d90e161c4c2ff56e5849a4fda092d5e5005e04941a856e389e61cac32d86b0adc313cc22f56df827640d2b6ec57b24f95b6e263847a93475b6c4d3854113452a865458aa10a8626aab6dc5470a8a2a22ae5d5cd2b9520962cd81970efe2092b6cc69b10c321842f856d78ce2507c430944eadab160c25256d3860e0a4ab68c6ff2d9f178431556cd9f92146aa4ed49d0d061942b65c847110d5b2623c856aad8f078c1e796c0a11f4bbc847941ead8b189422d56c39f8a0a32b60c0e5095a4102b5fc0592c854a062489280ad7b155477b56bb8c2618347c853f385c24fcab5cc837101217dc1a285148e7b1bd439e902ead6f079407b9074ad6b070438e40198fda0062b59c0e50622136440387b4ad0700d408080db032e5a0c03856af88fe4f3ab51c1e10a5a58fab06c4b7237d4f66255852f237d4ef6079806503ee44b295dc40325761784225538785f6033a9b3c4b107ee10ea8eec10103a2065a8ccc48323b93b962da81d722251da601a87689d9707640a24e2f83c24662703c3f31283144c20949378bb6194a47ec57727b123e62f09244918b1bcc39e90a8905f225c0338065118a20bc0c588f911fa14f4450897d073123f6033806503163b9444a48f980ce01940c5853b0a8e2252417c82f112e14ec9c3482f912e23e446280c7018616b4033806511fa163c29e85350732381c450894d11ae) (ReplayFast.packedGroup 6 0x37c40c7837306ee0dac71e98691c925564303844d1c8e43343a1986ba0c65cf2c34c0ab016e129c25c8e53019e0bfc71f821d22fa0972c33c4ad095e393c729807d2385619672183731c794a9689292a4b0c701a468090d300e238ec018821f007200bc8928e46b0c3390c1b98e34b0bf07d40a9585d8c1e3942c2dce4101ca00dc03987430fc6606c72984cf0992393c725852b26cd616607792cf1be2615e01b984ab0ab00dc9155853895e394aa64d1c329914ef625b93bd1c9d6146009825cb097037c03953c18306390a996c0ef00ca12ac03198510022005c1fb8e4b30a6612c264932d0c1e38f418180cf039e07ac0f48e4f1c8a16cc9e0984ea65b03bc03284ab088214bc2958e351c9e079c0bb964d265a5a548e18e370606390472281db1c7a03949a55851b0a2614e72985d1309d614607784ab309610f421d860f0a5e14ac71e8e351c9e0c0c0f384cf2659612e077806509561fac843904910026144c268e4130961d82c28d087100212ac2678e4f0b661d84c27ce41309b0a24721476181ca1d82c25c5b31c9e07ac06782dd05fe0c0c71f8e3d043a6126307825eb08f0ad4188584586e6390aa61c60b2f9e4a7ca61863ab0875564724584183ca38e2c1fc36d1c8560f60308765208e1fcc00b8468a707021c9c1583b9c7e429c71b583984c641c48318003272160bec1a982eb06f005c9a3583581ca0bbca0b53bd89564ef47265817814e183483687a10fa246ce30682e1236612e425784bb1c923934727806b03ee605c10e8e3f05fa488c9de8e391be260d48e48262b02f1a5430682e12022097c3cd87af302d60d68318743306705bc86b51bb8d2a18341709831001e46ec12f583185c201843b1882b0cf15fc630691f12fe160be6f8982d850e390ac14c6950c1a02d40e782e11c9a1744724806b098a60b4c178e4530524af471f91bb20d960be0f181db1c9e159c71b582d8d2a3f8c23e84d9236660ae4158804b05339342e88e49080613140358307039e096468098291c6e07440ec81dd1c7238d472785632e0660ac0a98157003a1784b0a582b81de05e414958298ace393c0f081d71c6a38e405f94592796390a8f8c003001e47c2c13c08909521d6ac12c0a703be38d4b26815b02ee608e86b8df0a20738d496a9102b04311f4c108e4503b638dc10893ccb043029c05981cf236a0f84348864d074a136471f91f30ffd607ec0a8e428ba3174494e85d105ca1a5c07293ac8ba30b943d587ef0ba1606e72082e501ca505c71e981b303b09e4721581b9c820b9434b80e51c7600dc03998198e961ecc1889817877a0c4ac0ac1cf302a38e40bc8156b02b074494d8e36b027463c7295811a68e3922b16c6972c59603e0bd8e42af8b1a4c34a8e4d1c820bdc43357398c260fcc25c8442ac230edc85a47b1a0ee0fac0ea87b0a52f0b3454e50c7a672431c95f4be5812e07325efd611076a4a5a5c9c3b717392a062a2854718d529b654083b514d92e3e333831f2f892d3e611854117fd2b26c0483b9077a2b225a6d73917ca0f0c5c94a6f971e30cc1e18bde94bf297c5af83cd1749297e1e483c516992976b9c83c9078a2d3a52aca5514ae297c1e68a8294ab295452e83c314dd58b60729090abf72724afd89f693ab4f1414a49c993922752708ce1102ce3aaa5a9cb532c5960365ae83cd174539ce0b3816d02de39ca84ac0db21292a8667683eb19e129861da8a609347268c550580b8b0e1292b13c57b2c4d60261dd83bf076e297ac03c587093d60169f389d7077626c2c01d8031d3a120c7265803890a11fc7255801874e0a7abffc40f08bd420e06f90832dd508ae016822b2cc210dabfec3f3253d051e0e9852f028d4f7e25593deaff737bc6ef86131b2d5fe602c843690af034c42b57a580a61b8437197a4afef11fcb7597f58ffe5fce3f88466af4b0ff4bd256eb88fe5baa89dc6e10dc6007c89d57f185de1d6a864c1d9200e1e0c3c781452192065a8ecc0df23b15fbe297852b1a85378669f8d25143a14426c7cd8f0c1a183c6f04d8f9b32182c6c750afa15e1362b67c6812d9d5fb63f393772fd7005421d57e9876607bc1d649cb841617324e4c9c913955f9e36c864b27a55f961e283c916955f8e0f58214af0f2ddc5e283c3180d2f465e88b7d078630522b0c65b2ca25e1a249c4930ac25ca2bf0c581041e49aabeed7dd052548260c79209030d5f7e1388292abb30e3c81a55cdab9a0ef4aec57dd848a0c92bedc31f0d655f663368fdeafaf1b5436c8628afab3c740b18ec88d8f140c36357d3850218ba9fcc6d527f15f4636a9290af9f38ec2f78e46af9b16b42ba8570a23b0f2471150bd86b642f243cc879223a4ca2be5c6690bf95f261229602a4fb199c93e57c7858e0bdc1d981ef019d46c62ed802b05520cf492291b1076613240d6847aaf8b091416a57c38e321c442e957c18d3235aabdfc4c922ed2bee57d8b0aaeef1b7c37186e516825ddc64057bd8e221c5c35d57bbab8a2ccc31b8b3495f7104457d57af81be03746d85781a20e18aa130c21904c1518e41b85f6a89b1f8c4084687a9c61102288d4630d0e5e0428985112f5e046cbdd86e12f7a283c37496b928995ef6a3197812f5e046c50b57bb8dbe2852bdcc0752f6f447c9b357b5877627d2bd9c0e5061d5ebe36f86e516321b942a289b8a8c7))) (q (ReplayFast.packedGroup 6 0x38dc9578e45078e0f0c0a280850336165484453af839e07cc0f781f71c6a4abc9d78e4eb11f1d0cc469816b05f0b94c17588d80ee6202c20d81d1c766104c40506583ce079471a90651c6d61069968df1006e0d5c06e80710e861dc483e8e4306e6394471a91010626610471b507d83d207cc0f78e3920fa38d2c45d83f1c8962263bd87ed0881621e0fa81f703d638d41898e3892a762146f881cf26fa38e40b28e351c8607b41408289050e38dc71e8e411c76021403082ed07d603844a94815902a1fa2c42d2d502de079c71c534b8a621102867d0cf03d238e49a58163302f4cb46f850cfa65a37c486780851c6e079471c8163302d433e6f88e4505e2073c86781631c8638e413e827903d6390471d8e4f01ba00dc25d90e2a19f37c472282f1302e38e40f281eb1c6e393c25d9885006e38ec13b90cf01ba3902c42c1eb1c9e12ec178805f039e41a406e9881b1063902c0bc3131ca14d2e99681f71c9e12ec0f78e371be2036cc0b934a8627620c189507da1a238da189d8851ca637c406d8e45039e032c0648e4105c60fac86e835720fa1f3c3d9921f20ee0c4c1d282b30d223f743478e3f0c4a0e9c72487a31c6e62040f88e4ea1bb37c472283eb05c6036cc0e8e3b006e437415a8e3f1faa3f1472486070c9a48ac72558859be2036c72298831c821a5444087af303a1d1c8698e3ab10709f4721588181b6073c29884b70ebe0b8c13b8e40b05f1a5418950cf810a073cc1790ceb02f032c05e80c31be202a417582f105ca38fc7228e41265607cc0f781f71c7238d49578e4f02c609dc71d803700e21d0c3b897ab8a5a21929a5c52d25f13f0603580cf257a0c0417b8e3f1c7a3904043821d1f820374c0b934a8b270bbc25384cb097e131433e8e4f1c9a392c06f98270b26136aa64c60b2f5611021b2c2271c7e087c71d8025310218941b294c91c916206016987d0a5e3922c3fc62530fb133422550ed85d6394c16f8e4106ca43b2c23c0b701520b7403483f7308e181c7e28275278a38fc0148e3b05be00dc72080730e861f8c21d98671c6a14c487691c31c9d619e0f98158b08f02a4915982f806e61c2914c60f24515f3e2698200ae0303d435756eb89525abe1fa8466a987391c1f994c2a78309fc72085d11ca14df685e932d8502390a8a6c0e50d325baa85ed6af1c7a394407780652e02391c8a68e4d09864df472483f3265a38fc99582ff1c8a488c3578e4f1c6a12dc85e532d9c7a39449be8e490c1e5abc8a68e4d2e02391c0778065265a03249e0906d0f421fb49f6852b23c2393a9bed14d08a23932996c29709865f3cb4c514dae025abc71e8e5101de01949968e49099a453471f937d019e5f3e35781e903ca1ea29bed6af1c7a394417c8e4101ca1a64c16821d05ce391c71d97cf008a0ad4c23937d04715abeb5797019ca2114c2278e4d265a3922b57ce511c7a394cb57982d2c395abe7288695309d587671d97cf2e0145ae1fa96aea29b1334077806526560bfc72280cf0d5e0bb40f581e51c6a393c1ad92af229a1de4824938d30dd3f06307860d1c9245ac729426583be017c1ad8fc12112424c3cd801304c93f06006800f1f81403e34b80e505ba0c0417e8e3d1c7e60bc71d906d201e611aa13c087043a4d2a99cc2dd05ea0bdc71e8e45043a0d6c1328777267143be34b90eea3d7074c0ea90559c6a0df472243658c4a392472880d1018202f405f83651be203cc07791271c9a38e4720869905be0ad418887b5100e4f7a1b2c0d1006e01cc3a1909906ca4a84720436581f239341b284ab095e39243128e5286cb03d471c80f91c9a034405e87710fc600dc30380871a0247ac724836510b2005482a80b305d20bac7228e530c3a188ca138e3502c614c40a18e4f06ae463aa13c37d02b2043cb0e505580ba41544198e3503a2075471b8e4506fa4a6a8f5c0f51c7203e472680373096181c3a1874d20c6201c8f58e3d0c4a394c7288693284d47ae10d82e704bd43b607c8e4d30fa03440788df101f2393407a8e3923d638f404380c1017e34048768e4930fe09d482a82e91c8a0de41bf9558a1db03d471c80f11be2058c0e9808700ba03e472680d1018202f4876853121a6393c3a1874d0e8e20cc403986705d6391472991b50d22441688285acb0ff00b4060844ab0fb12a425598139c965c0c72451eb810e058c0e982e723d641543188357095a12bc72298131c9d61ee0ad816330b7054471a50b585be0ad48ad90b4a42307840ee81d71c6a38dc71c921130b637c2c3cc7e3307e3f547e28e490c0e1102874c4ad21d160ce0688e4d259e03cc71c98331be160ae7e8982b30ef12bc726582b85ca16c47e88e4d0d2e136cc158678b0eb07dcc39c64d2f9b5f342d758719c8609e471d586fb05a38eac36c015002e05143bb825eb0d71fa43f5900720920514009825ea24f0194893586983aa0b8c4195867810e0ba48445209a19a4824c07c1791c85586e8288262a2230b841738e41222238fa866c1772c3639348668e4508a2392425c93bd060a394ab0dc17b00ce12ac25484af1c92392c72984032e06619c37f862500f2586a904c18f06e638f46f8815b06ae02ac2538d01031e0ddc1b5836f1c8a433472684ab1c92435caac87430c0e61aa866c14b029a43340799208a19b0534033815b06ae02ac2538d01301e) (q (ReplayFast.packedGroup 6 0x43c01482750c3a394c25c8607021a38dc04282e70e66008c0a380cf03ba07447278e39259e4bacc0d42e78052340416e82e73082394cc2a8275310e38d408781110c39621e16e8023028e6104729802905ce615413a868b019e181cc438e49016e02cc07e988f312201fc6f898950282058c2208e431c721fb413c874d30b238eac4ac52f028962462978148b11f0b7401482e730aa09d430398871c9202dc3bd87ed0a5e1102c45ce4d259e03cc71c8df102c6435ac2ac2e731063904171988aa9f7392413a82770c0e53ec71d98551be1621e17398853082394ac42c02b30fd6106c2082e6b09b008c0799130b0830b94c405801a652392ab40c14920124d9a30ec61d2d010b9e71e82e71c7e0bb47229841075660041778e53028e61347279875b0ea14342d7584d9c7a0b9c71f82ef1ca6193472582ed1c8a61041d58e37074a0b84720814705ba60048938df100464bb471c80b701fa155499487810f0e1d1c3f9846900124322c20ce3d028e0bb472282e720ce38fac00ce3d05da391416e814707c20bbc72984c91c96133472483f7099e393c1738e3f05da391405b80fd074a0eac71b855526521e1c3f98468a2230bbc729814709864442bfac15b028e4b54721836f02ad5eae0f1981506de3912b9ec1d721d1164e30682ef04be1e8440387d10b25599e25784b91c9a219c724406f82c6074c002806ea7eb077c02f825b0e86003441982ed05c6620471e53dd806e4ebe13b8e3aa6ef12bc1789088a5931fb472385b904b6051c68092af1c92018c25593df07e64f648df86910d2e10f471a852b1ca6181c72786490c9a46d471f8e45010e07541f598690f1208140ad81532e3a390c19c81112ccd4abe20184c500d616e426881471ca2117c3b084af1ca661f4346807f019d44d612d84d11c96600c25484d6a26713340a3911785f2449a885c2f9213d432606d90bd82de01c2858c66f087218b283ec2eb053510fe9bb843a86cb0d6c9ee973c8627412435c4147887e393412d8147095a393c18993f51be10c4e1898e3d087e39340a384ad1c9e07dc72281f51c6a0d6c0f58e3903e24abc12d85b902ca442c88b4147887e393412d83651c72051c72281f303de07dc71a92af1c9e254e0b290b0828f10fc726825b028e41f46f890bd06ca38e41898e3d00c2073c17680b90f1e432471a81f51c9e16dc88589530409442e1f5984ea1930c4c71e843f1c9a096c85e81cf05da44d285ec43f1c9a096c1898e3d010a02bc71b81ed03de07c471a8e451c9e14b4132507d86ca38e421f8e4d04b60c4c71e907d010a000c0068e3703da07bc71a8e4502c644cc903507d86ca38e421f8e4d04b6051c1898e3d039e4fd43ad8e4f05da39140f981ef312238d471b92af21ae43243a44365887e393412d8147062638f40e790bd03ca07a46f88e372216391212dc0df01c60d920a3c607028e392421f8e4d04b637c49be8e39089e391c2dc81471c925c0c21f8e4d1c96600c1fa8ecbafea135a12dcecb062638f4176825b1c8a6244c49907c9d9762147658003310d41960438089300238fa43dc071001210f20a3c43f1c9a12ac0a38e3503da38dc04281cf062638f403081e71c72038c0f98e4505da422484381f51c9e032c06490e90d2214ac22092c90c0e1a3c7294147887e393425583131c7a14bc0a38e39217a07940f48df11c6e391406f887a828f10fc72681cf02ca051c3ba878d2345051e0b283131c7a051c9d797aa887f10fc7209065309a37c221fce5120ca37c49be8e39062638f40e782e101c211442298e491c8e183c1f996ff308212dc3d08e4f0fda07d421f90cf8a5e38d2832ce51062638f486780db1c72079c0f281e91c6a38dc722835b310a419485c9007000e1d2403a50cfa19e0c4c71e81cf311e392430796ff05da3914c4893af3127414c86b589183d207cc71c81631c693b2e1898e3d27ea3b2c727588fb11e392c04483131c7a4fd472790cf310a3b2e86b87430e8e1dc497a8e4503e607bc71a8e370a5a4abc765588f862638f486781cf089a391c01c97f11ca6621c173864d1c7d621ec4283131c7a01840e79069010a38dc0f681ef310d5fc617797f0b11b1784326862aa19f623472980ab27ea393c25b8e49219e1d0cc4290d6a7eb0c4c71e81cf03ea07dc0f58e3527ea3912c46c0ab016e0c4c71e81cf0976393c0fa81f7310f440c7225841816e0c4c71e860f096e098c72781f503ee38d4bd5c35b1c89433e8318771016e0c4c71e90cf0c0e41b412f82631c7e004cc208e3506b639140f481f71c725eac727584183ea393c25998018c9a392a867d09901560c4c71e81cf300239148678e4f03ea07ac71a93f5a7ea38e2c00c1f71c9e12ccb818e4aa19f02ac05b83131c7a073c2598e4b220607b471b864d1c7e0874c004595a5aa37c2189d817310a620418983c781c203741b2ce3926fa37c2189d88f039e390c14082791be2394471d805d311a621c3a58e4f0f660d9472282e325ee392c1898e3503ce38e41f593e9305e38fc3268e528627390c14083651c8a0b8c6f8988d0e961ecc72898871c9e1d1c02e984104f238ecc47877d0ee2433c1898e531c7207941e392af061e4ec415a8e491faa38fa1b2d88f0ee261040e781f303de4ebc71a92af1c92433c0a28e5306ca4b021e3c1cf03ce07940f490651c6a) (ReplayFast.packedGroup 6 0x38d40ef808700be0b9c3c087830e8e02e41098e3d0cfe0c0c72984af1c9a11342288e47243a37c233fc4a70056008c0a380cf0896189472984af3065084e3c0879b043a08161ad825c822300ac1028e53042619fc08882051ca60c0c71e887b05fe38fc10e82e730ba097a43dc111040a394c1818e3d021a38dc1828e4505fe38fc1d3821d05ce47da109c111040a394c1818e3d05fe38fc1828e45021a38dc303887a840b04441028e4105e60bd471f8e3d04261e6443e860720d921f610987990222081472082f51c7a0bcc71f821d3022044406687a58056112a109c10d1c6e04441028e4105ee39141798e3f074e0bd471e821d05ce47ca102c2051c7a1e946f8805d021a38dc08883011c8a0bec71f83c701fa09bc109905e8f4b043471b8111040a38f41808e4505f638fc1d38e4526fa38e41f583c70f4a09ec71d4573878e184c9b4986e88d35fc47284205878e0b9c00e8029028e081425784b9042639347248607089a11447238df11ca21a5490e961d0e861d2c83187b31052098c188863b06ae0acc2f581571c860e6c12b4205840a0f1c8dd8e50840b044406680bf021a38dc1738023014e02d40ee81d103b6393c71c8e4523864df41808e531be238f410294171c9108160a381939f823942088c023028e443c71e8469019e03440c98e530222392c1028e3901ee5c047208573305239422b9c023028e11a406782051c724b3c0c98e532e02390434b84af01a2443c71e810d1c6e02142b99830840b064c7298023028e11a406780d10ae6081425d84af2cce393c7268e41305643ec27b93008ae7064c729910f271e38f2102c10d1c6e07448878e3d0326394c9c7910f1c7a01840868e37010a0b9c011814708d2033c0688763105615cc72481931ca6081472286792f8a39422b9c1931ca6008c0a38469019e03448878e3d021a38dc1738613097215cc71c81d12dfd15ce06884f9a6fa505c6f8411189f239240c98e53096a1184011814708d2033c06882051c8a443c71e810d1c6e044417380fd0056112c303905d2f9a393a27cc1931ca6443c71e86132161064e011814708d2033c06882051c8a443c71e8061021a38dc0428111021e0b9c0158d010ae6392c8fc932909f21b7432597e71c7e0d5c10e90450f321e6c84587f121120a7c0c9887ca653051c1028e4507020f8a8fccd01028e04340878111040a39142b98e4b0c0e47f48588e488ae7192432685730db942c6011814708d2033c068910f1c7a043471b82e709625bfc0e88e3926fa1cbc6f8505d80c202140ee907101720d5c3c183e5074a4ca243ec5e120b920561b78e428ae70e049e9446988d2443c71e810d1c6e044412d859f1c9a394c25f84c1097a392472785731c96184c2aa852b2162322a234c2051c8a11a4721836f302911a6253910f1c7a01840868e37010a0b9c3b190890eca412484387f3102a394c23484c51c92184cc1b84a7087911a60868e37010a0b9c253910f1c7a01843b287f3102a08147228e4b1ca6129c04282e700c21d943f990890e8e421c23485551c9e132c724861307ee10f2234c4a708d20fdc1fa8e491c8e113c6f897f521ad205625384cd099e13247248e4f10fa392a102d10f1c7a01840868e37010a0b9c0ed82050b3e205425384cd099e13243b28e491c9e392c3f9887d8aaa21f240ac2050b3e043471b81db221e38f40428111021e0b9c0a38d01102a181c8fe8e4910f638fcc39864d1c9e392c25b8555307921ee173821d23f120560118147019e08142cf810d1c6e443c71e802b09f221ec40a8e4a90f700ac102887b30fa39242cf810d1c6e021417381db221e38f40308023028e033c27c87650fe60fdc0a384692df7154c2d7487b840a167c0868e37010a0b9c0ed910f1c7a01840158023028e033c27c87650fe6393c43d8e4b0aaa417623483f70cfd21ee71b881580c2193482e8e3e89f313e472784b70cff61f472444f9828e61f472484ab1c9a1a3c27c85ac8b3f008c0a380d104b6033c2618e4c840b043471b910f1c7a008c0a38e53040a034412d80cf1c9a12fc26084bd1c92393c72585550a564bec40a859e840b394c102810d1c6e021417381db221e38f403082130ec620ac33f8e4f10f64e3e3068e5090f71c7c17396fa8cff084c01591e71c92390c8878e3d0c2601840868e37010a0b9c0ed90890e8e421c33f971d02b605ec43d8df08cff443c71e8613021a38dc04282e703b64e3a109c4b9096a604a102ce53221e38f4030810d0046051cc4786d10dfe055c10284a7097612bc7278e4d1fa216b2102c6071ca638dc0ed83c1010a0b9c015801d004600a43b180b910561e0c3c7867f0e3e393c10284c72eba19643309515056108160ad81db01fa008c0a380cf0b5e16b42a985b10426066c71c83c50409623e088810f1a02178436e510fb08a443ac43c03721c5615625c93c1308337c439994fb8c163942887c111021e00a46808275221e392430fc61f0c4e1b72887cd010222043c01482750c3a394c303810d1c6e0b9c21c9841265a37c4887985503ba393c26384c11c963934a7d981aa21f12e412d8e4d097a13047258e4f07ee1554887843cb0ab340430e932d1be2394c25c8607010a1ccac20cd010222043c01482750c3a394c0118147019e61046f893c101e63932c20c023028e033c0688d010222))))) (q (q (q (ReplayFast.packedGroup 6 0x21402f82e70ec61d9482487ed0eb6408c7208573268e37c400b8007088605048345023822238d41ea8e3d1c860a5c72484b903b20b9c042805f0ec641243098283269238ea3adc2971c9212e40888e3503b20b9c04283d51c7a184c838467f852e392425c83d51c7a184c0888e3503b20214173835720e2188614b8e49022238d407e8023028e034412d80cf1c9a130425e8e4f2442392a1eac2971c92044471a80fd004600a40a383d50c42034412d83c71c9a390417a9107221644bc13a84bd1ca6393c1ab8e4b1ca2182c910462183220f5431081111c6a076404282971c920b9c33f8e531c860a04c20467f810a044471a81d905ce06441ea8621052e392407e8029060609d41ab867e8c430a5c7248111004600a40a384a7097212dc7298e4f060609d40678339022e1434ad443d58322044414b83d5204639340c8862106021d6c0888e3503b20a5c72480fd0046051c2619699019e38e4c4580f30e8637c43b881633129408e13881910c420c043ad8607022238d40ec8085052e392402f82e7095661543b28e530fda20ae9a5918f1c9d1d6e14b81110b3e0f52399c2971c92044471a808503b203f4173867f8a5e424a310c191052e39240888e350046051c1ea83030b3e188425384ab019e3934967988b01f203cc71c87431c8237c43b890d102c60d5c86e462182220a5c0c883d50606167c30381111c6a076404282971c920b9c72182810e6637c21ead68d2fae18a436b8116852f044471a805f05ce34041ea867f0c0e0a5c3108e3d0c4a394c728875b1c6e02140ec90230ec61ecc41591351c8a620c7208695305e0f2433e5135822238d402f82971a0219fc3108e3d0eb638dc0ec82e7010a408c3b1882b1ca218947298607028e5f1433c50238cfe188471e826f0046051c068825b019e12fc726475b8226045430f46218c4237c433f860707aa0d5c0888e3506b61d6c72280a703b204fc71b90a71c7e45f4836475b822238d41ea835b1c8a0b9c33f8607052e18846f887a506ae051c3ad8e4110ce393412d9383204638fa3adc6211be20a5c33f860705ce0f1c8f8875aa047429c71b80850eb51e9617b82fd1c8238fc1e393828c430f540888e35226a44cc0a3867f052e044471a937d1c72074c3d2984d1c9a096c3038d011c860a241438e411c7639449b491bb010a394c71b86210c36408a3d2c60705ee09bc17e8e411c7a38fc1e39426852f0a5c6f883d5022238d43d291359c8a0d6c899d32d1c791e9614b8df1094e008c0a3807f019e0c14729845130ed0a5e08892d5052e02ac86b429787aa0d5c0888e35052e393425784ad1ca6393c3d28e3d221f0d6c882d18f1c890a5e25380fd016a044471a87430ee205141ea81471ca214b472790b11c820a5c27a85ac852f1d2c3d9874320c602ac253867f07aa008c0a380cf220a38f43128301270e394c7228e3f305e0f0c14b51058cfe181c1ea81111c6a008c0a3835b20da391495e8e3ea163044471a8023028e42c233fc02b0cfe112a858d1c501f23914883835b1c79417e01c825b21061364725847d26614176c49814490f70eac71f46b985ce3f1471f808721c519fe0888e3505ce03f425384cb098a12fc7278e4b1c9a0784044825b0cfe1f9c2cac5951c6919fe0888e35099614b472743d5822238d417380fd07aa129c26584c5097e393c7258e4d03c2022412d852d21250f5608883d5200e1d2443d8df10d7238f433f8e4125aa21f61e390d68f4b12bc3d2467f828e19fc17a96670f491ae643d8df107aa401c3a4877920920b9c3e686b91c8202ac33f487b87aa1dec403937d08a2113c71c8e4d1c8e16e489a92c91c8219fc89998528d730b9c35c80728f9b486c35cc00704b90f560888e350056051c68087cd1c8a1ae405380b503c2074c0ec8e4f1c7238dc9be8113022a37c41ea8e3d089621ec8fe92cf0327064c729487b8cfe3904173802b028e3404225860723fa098c72987a10d2e201c88243d586020f5235cc1111c6a03f435c47cd822238d407e81df0d73050c2cac6b90b291f2e8f890708d734df40b28e388cff044471a805f05ce03f401587cb05f20bd417b82f31ca638f47228e3f03be021c33f908904b63934728860d0d72412422887791be24b5490347778eee1ae23e5c1111c6a0b9c07e8023028e033c89380d101ea37c471c816303a6050c837900700064ada1eac023028e033c0888e35005634040f081d303b2393c71c8e37244a044c43e4297852e39041ea87a9b10638f23d2d8851ca50f560888e3503be021c02f82e706b61ea425384cb099a02e47278e530f9a0f5214bc1111c6a077c043805f05ce00ac14b8e3710f6392c3d28e3d06b6417433f87cb2112487c25484b31c72393472781a51fc9417625384cb099a4c0c727905d1ca51e9614b8e37022a044c0888e3503be017c0148d010c3e1e9406684a70996133413a93031c9e394c1ab905d8f9e0f523d2cd01052e38dc08981150c3e1e9243dc2971c6e0454089802b1a02131443d8e3d10fb187c225487b898a1ea60888e3505ce00ac10e835b0cfe1e9c14f467f8f36460435c4297822238d40ef83c1052e03f40c8867f0336154c3d48087052e21ec0888e3503be017c17390890e8e390c14082791be245fc71d487b8056129c43d8625089521ee2538e53096a4aec725467f8222) (q (ReplayFast.packedGroup 6 0x51c14b8e41243a1d0c83182e7019e13dc3268e3f20da181c34742e79be21134723814700d60a5c720921d0e86418c17f8e3f20da181cc3e429781f2442a08ace391be2058c05580b5016e04540348e3d052e39148c783570f3d0a5e05580b500d209963188e3c822b051c08a82f9225d045608a8e4084271e340a4c7472191045671c8df1022a084c0a381488427051c7e84149894e16b208ac303060a38f49ca8e44822300ac14b8e49042638dc08884a7096e12c42558e4f1c9639342b3847b09d24f32088c2131c6e044471a82e701fa008c0a383db1c9e18840a482651ca6419426780cf022a3934967914101e638e47208df102c64ed208ac14907b6393c1f28621022a38f414b8e49022238d417383131c72074cc2e83d4862705241328e5320ca0f6c72783e50c42045471e82971c92044471a805f05ce008c9be96951be2390487083130fd61fb4824874d0f9a04fc86b4313852e392408a8e3d0046099472983db1c9e5a54720937d1be24fcc30381111c6a0b9c02f862102920f9483290e1028e133c06782131c6e00ac9b3843b1c96005c2b3982108f509960a483db1c9e0a5c72481151c7a184c1f28621022238d417383d503a613e471c41498c42045471e82971c92044471a82e7088605242cf8e530c26099472282f705fa390471f900f20da39343d087ed25f65ce472585a91c8d05260668621022a38f41ed8e4f052e39240888e3501fa029c12d83c71c9a390485882f905e605247298e3f0ef2184c189459f8c42045471e81111c6a0b9c07e830505fe391471f81df06b64482221c621022a38f41ed8e4f042638dc0888e3505ce03f42b38e4b0112110c2cf8e53060a39140ef90fe8b3f084c71b83db1c9e159c72585530c42045471e82971c92184c97f4443819a18841ed8e4f022238d407e80a704b60f1c7268e41216205243b987f1088504561ed8e4f022a0bec71f808705ce0bd472083c7022238d402f83011c8a077c3b287f3088603340a385ae8887084c71b82971c92154c2b394231c9504561ed8e4f042638dc08a8113022238d417380fd004600a40a38d0107ca18842218e530c3a41942678275019e0d5c84981df1c8a56a40d683e08887110c2cf8df1052e3924c41981a8c430a5c7248111219d167e14b93c11c91110e1ed8e4f07ca0a5c72481111c6a008c0a38e4d2446130471c80cf03a603cc6f881630a5e0a5c72482e70ebd0f96011814701a2096c06784c11c990f6e1ed8e3d07ca0f1cc4043e5842638dc1f2844306ae00a41ed8e3d060209d48538e3f010e181c0888e3503c20a5c724805f05ce4302221c3db1c7a0f9418081111c6a078414b8e490a62084c71b811502260b9c07e80291a0238bc3bd87ed0b3e424c0438089002238fc72584430c0e09d4327837f0db9167e14b8e490b3e18821f2c3db1c7a0a5c7248023028e0f9433f80d104b60f1c7268e4122160bd4310ce5329f6188233fce45052e392407e81111c6a0f940f0853105ce424c8328e530e3e259a1f2c3db1c7a044471a81e1052e392429882e706ae620c7208e43078e0a0413c8df11c7600dc039874d0d72438c3f6860726e90f6e1f28e41052e392433f8e530c261ddc0888e35028e1d6c399862106ae0d6c1ed8e448eef0a5c72481111c6a03f417982f71c7e39141ad87771c5d1d6e10981a31c6d1cce14b8e490cfe394c30981111c6a078429882e707a919fe1f28e41022238d40f082971c9214c41098e3705ce03f40a382f90b3e4194849835706b639140d183da87cb044471a81e1052e392429883e51be24df471c93991ca115ce30983d487cb0f1c0888e3503c20a5c724853105ce0f543098e5320ca044471a82e703c20a5c724853101fa4b543f343d5a4625bf42214213842615cc72983d51c7a044471a81d9010a0a5c72482e701fa008c0a382f90b3e0f94067912701ea03e46f88e391c9a058c255962f20de393c1ab910e87cb15cc72981111c6a076404282971c92017c17384a70992133c3b28e4b1c9e1fb41f242138ae6394c0888e3503b2021414b8e4900be0b9c72083c70eb61d943f682130992133c7258e4f07cb0fdc298843a842739040888e3507aa38f433f835b1c8a0d5c10981910056007401181470e66044471a8147032215cc7298e41042619fc1ab83d51c7a0d6c72287a51c9e0f1c0ec82e7010a017c3ad875d0efe03f40a383e50c9a0e94c0047a5804600ac00e83e52a2261d41d9475b822238d41ea8e3d0cfe0d6c72283571c82084c2b98e5303220a5c724802b003a008c0a384b11c961934399c3e52a224f4a33fce4104260f5471e82971c92044471a8023028e19fc7228733094e12ac9de80cf259e37c442d8e388e6739041e387328cff084c1e383d51c7a1ccc14b8e49022238d40118147094e12ac0678e4d01e64b3c6f893951c71084e1e385731ca60f5471e81111c6a076414b8e4905ce03f40a380cd060a0bfc7228e3f06b60e9c1098733033612dc2a985af1c9d15ce1ea8e3d022238d40ec82971c920b9c30984b90ae619fc72083c70eb60d6c3d28e448cff15cc14b8e4907aa38f430981111c6a0bcc71f852f267115ce14b8e4907aa38f430981111c6a03f401181470cfe15cc068825b0c42033c726835b098212f47228e4f1c96456c43c4573852e392425c83d51c7a184c0888e3503b2) (ReplayFast.packedGroup 6 0x15cc44e904720e220cc003814127211d6e10e843d1c7a0b840308df1078e3944307906b1c96193471f906d20c61d0c96a90d68c43087421e8e3d05c201846f883c70956617439745d183be38d41ab981e887b10f417d8e3f0606394c10e83c71ca21a54c0e92031c7510f60348147087a393483a8e4b0c4217447244621887a393403481472261174621e8e4d00d2051c2e8912d1c9d174621e8e4d00d2394410e80611be2051c06784c31ca6182c172906b0b27164c721443d80d2087418380611be2051c72880cf087a1de472485d11ca61e7426784c904ea393c72583570eee6184298968126ce00143f6874d309510f60308df11ca208741e38111028e18847248625099613147298e4f1c9609c41358159087a1d6a310c607094e01846f8821d0d320f1c0a385d11ca6133c2648e4f1c96420484387ed10021d343b08feb21ae16c471c815b0429164ebd5843d83c238d210ece41043a39421f2c4d130060fd4c25874307b71f5c233438bb0f638e210ec7a9043a051c306860f1ca6392412dc2f9225508760308df1043a019c034806b1c6a0f6c71e8e4904b60e2c475835b1c8a390c1418e3b043200dc03987430fc6418c310825f1ca602dc415438b843a01846f880691c7a019c1ed8357071638ec1418e4284b701846f8821d00d601a471e806707b64fe412d83570dfe0e241418e3b0717098417ac0370715096e10e825b018a051c1f1425b80c237c40348e3d00ce0f6c72282ed09f108763d4825b1ca601840a3821d221a033c71f82f520da418c3a180611be2435c0ad83e525a9087617780611be2051c06684a7087a1cbc7248867099613147268e4f1c961a4cc13859303ba078c10e8e371c8a38fc1d592e7043238ea21ec0611be210f41ed425b80c237c40a3829705f23934067825b094e133426484cf1c92392c727908101121fac8439049245600dc71d82771c7a01846f8814725ea48a48e48e4480c3613cc1687a31ca601940308e4d01e6051c3f384bf019e38ec8998e510d2a0b741e3937d1c72183410c825f20221e6c15a87af1c7e220417e8e448f4701940308e4d01e6051c3f384bf019e0f1c183937d1c720bfc1828e4507d660b43d147e780c23934079937d1c7201940a38e490fce201472984c3019e0c0c17f83051c7a38fc722906d0f361ebc9f4986e900b39240308e4d1ca21a54c16845329851f9e0798e5100ca051c307860b1c7a394c181909e80c344cc72886990222051c0308e350fce20143da88070ec205648668152900b4df471c811111023914721817b2135018617083c71ca24df471c81d300c23924255973a80c31f9c717937d1c72074c17080611ca21a641e3806521d2393c03f844f1fd212bc2548e531c96470c9578e452e3620127f4c2e100c23fa2717c2e11ca20224058800f1c96100c262876110021e6c8c0825e90f3132488b47e7a6fa16e471c47a5895645d23cec3071ca6132472584cf1c9e0224031825b094e087c1138e3b1c7e0b7c3ce8763218a4a823cec77724211de67208699078e1de410f82271c76480c71f4779898a392c2658e4f099a394c1e3811104ea1ddc3ad98168eef07840f190548eb7017404482e5094e43bc87192db00620fec8014733b106132c720844b07f6391c01c84031c96420c35cc6991ca101be35c91eb06ae39041e38111307e39141f58e4306e60dd41b48e3530c601bc11746b982c6618233fc0d100e50df608881470a5e38d41be81588c43418c3f19347002e4a7a2cfc2e1078e04440a387470f36435c3e6815b25aa0d5c0a844f99c6a077c881444382de483221ec0db1c72603c1e38e4104b639340a3806d05ea019c06d8e392e023f44af943db878e390412d8e4d028e01b417a88671c9238d429792d51c6a0f1c720825b1c9a051c03682f510ce392405580a701520f6c727912f00d238f4307986d30d610f21edd2d51c6a0f1c720825b1c9a051c03682f510ce3924055844307b64d2c034860f1c79110e3f487ed200e1d348f793b085eb37c406d8e3905ea603c1f2c111028e054a17ace3525aa0f1c72082f51c7a0bdc722835b05f2394c30682f31c7e41b483187430f3a401c05391ef02850f6e0a380d104b639341e38e412216394c43380cf1c9212f494f83f71c950f5694c83138cc20b6a173c44d1c8e37c402e806b0222051c71e911105ce392c1898e53052e3904149921d0e86418c1ea8e4507b638e4ba38e3f208a0d5c1ad914f1c690f6e1e38111028e0754905910287ab051c03582971c820f1c25f83052d32033c87d8fd11c7213dc1ea93011c9d0f560eb92f686270b9c725806b1c7a44446f8844d1c8e12fc2688147096a0c4c067886701a24b3c14984691c7207540e981d11c8a38d471b836f25350c4e7288e3d0c1a12d41fa8df10072051c05f8fc11c8a0c4c71f82f31c820a4c1e3921d08d21d0c0ef90631c6a098c1ab98148627051c10e906d0f32418c84587f10e860a7ca128075074a0e9c2a992d5208638da173c06b1c7a44446f8844d1c8e00e47288111028e0b9c729860d06260f5472082f31c7e41b4831874300ea056c0a992d487ab39446f883c7243a1a543a587b3275a60ba189c44d1c8e00e472884bf00d613440a380cf10ce03449678e4100e638e434a87430e961fbc3d991b311023912173c40300d611347238df1097e))) (q (ReplayFast.packedGroup 6 0x996117813f1c7a09741b58e41032638d400380d100c237c402e90690062001401c803720de391c71d835707c909760c98e35000e034405f80611be2051c0438085015a000c0068e3f1c6e01c41d587430ee243e40a1413f80c237c40a382651c76086400380d1017e08bc1e5874320c609741ab813f21320e2c72090b51c7e097c0c98e35078e429c75981d91c6d04fe1328e3b04320f2c3a1906304ba08bc00380d100c237c402e813f0ae620ca1e5c2651c7601846f88037079509960c980611be24b541324573810e02140078e3f1c6e4ecc12e42658716390411781931c6a001c05f80611be2051c1e3826503b207840e98e371c9e38e4967843d0e861d3483188070ae63924c1a8e53231e0d5c1f0904510f515ce00381931c6a074c71c92cf03c2393c0ec8e37018202ec0308df1022215cc72386b920bd15ce02c83fb005e085c12f8607230d10f600380d100c2608a132c265000d0f1e0c98e35000e03440308df1010e02140568e3f1c6e4ecc3cf438b845e064c71a800701a201846f880f51c72074c3cf835706d6021c042983a86d7064c71a800701ea38e40e9826581a201846f8805d21b508be0c98e35000e03440308df11c8a077c1178e4101ea38e40b18265310208be00380d100c237c402e81931c6a39140ef836b21121e6c4198743045e38f41ad87cc845f08bc0c98e351c8a077c0308df100ba001c068836b10661d0c1c58e47078e00c401b8e3b07cb087c00380bf017601846f8811104ea181c017964307f6392c8358e48878f064c71a8e4503be01846f8805d000e03441b588330e860f921c5c0611be200e400380d100c237c408881470ba201c4967838a86d7001c722836b1c724b3c0308df100060344728869900e61d2c3d990fc86d701846f88003032638d40b1920c845f39141b58e3d078e08bc7238111010e38fc11380891c96001c05d96bf1c7600341ab81931c6a077c06880611be24b541ba43e580c237c41e5c67f000d0dd60a1905321a508be1e3800d00060d5c0c98e3503be001c06880611be20dd472080f51c72058c117807086eb0f1c0448e4b010e38fc0068357032638d40ef800700c237c41ba92cf1c720fac859437586ae064c71a800701a2030468083cb0ee2050c0ad8e4306d20dd41f2874b0e9a1ecc4038e510d321d8426c83110b6211f41598fdd25ae193cb1e86dc87cb01842e88df0879701846f887430ba10f1e0c98e3503be001c06880611be2017441987430f120f2c1e385d11c8d0f2e0c98e3503be001c0308df11c9a4b3c07c8e391c820fac84a43c7832638d40ef80611be2001c06880bb02223404721836906ea0ddcc438e3a86ef087c952436b832638d472281df000e03440308df10c62098e2ca81938222051c0ac986503263924c2e82631c820b840308df103263924088814702b2054c904800701a21cba131c111028e056413188151c89098e0c98e490222051c0ac815324120d5c1318e3d30ba001c06880611be20bb407a8e3903aa1f2a131c111028e61140ac41938222051c0ac81532412056c1ab800701a203040308df11a02064c72692cf01f238e40c78e4106e60dbc1bb836b1c7a3914aac82e103aa181cc1c41938222051c0ac815324120d5c00380d1018201846f88d010326390407a8e39031e09f41b7837706d638f4722955905da075430387ca843b14ec2a08bf8832701842688111028e054c0038307301e03ea003c5731c920f1c00384cb0b26393a003c5731c9201846f883c7000e38d40ef8e450eb6051c0358192800f0f2c726875b0ae6392410e843d1c7a0b840308df10222051c0ac815306ae056c2cf874320c6097413180070c0e5c0c8c38e4b07ca391a2cfc0611be221f410e419383c2393c8e18192878f188471f875b0ae63924035821d087a38f417080611be20f1c02e81470b3e42240448e4b098a033c17f8e530cfa181c8f8467d887a38f49c7889c8c431d6c10e843d1c7a0b840308df1078e017404390890b3f01846f8821d087a167c71e45d18072612a1e5c75b0ae63924035821d087a38f417080611be20f1c02e8147097e0f2c06782ff1c7e021c2e890890e8e18822e8c3cb0ae6392403584bf028e033c1828e4505fe38fc21e8e3d03b607542e88e371c724114828982488d3074c71c43cb9ca615cc72484bf0eb6087421e8e3d05c201846f883c7028e167c2348e510f5e215434a860d1f8260bc33e83cb1c891d6e2b98e4900d6087421e8e3d05c201846f883c7028e129c3ad84f925aa391495e8e3f0eee39343bc8e53089a391c01c80710e863944831860d20d91dde3bb8e4f043a10f471e82e1078e01846f8875b09f239142b98e4900d612bc8e18e528ef31ddc727821d087a38f417083c700c237c43ad84f91c8a15cc724806b23851dde10e843d1c7a0b841e380611be21d6c27c8e450ae639240358147095a12ec2598e4d1ca6392c18290748eb704440a3875a8c4348742268e468ae704440a38621016a15cc3adc15324120562310c43d1c7a617410e82e100c237c41e3872e827f0d5c088814702b604fcc2d45738c42393410e843d1c7a0b840308df1078e051c71a85730c0e1d6c72984c30e5e12dc72781150b8216b23adc0611be2087421e8e3d05c20f1ca0b45739c6a087421e8e3d05c201846f883c700ba1d6c72986130972) (q (ReplayFast.packedGroup 6 0x286633082a905b11b0e41b87b90d8617ca4ebc6650e563f5a4a3c72b128d1e7e09b879e9393199c123945c926b196cba496631fc64d3243ed69b29da494498f94d690f7053419a944690571a0447c48158d0a46f2402d5e506a51fce20885f08fd71c5425247e780aa012c0c547cb863e1ea6333916c8f4709148f4479f84a249d23add3bf0eb615142a38c5a8f3b5e2cbc64779898e4ba23add3bf0eb6325a3bbc4e91fe51d6e9df854318c51cce2c58caa8e5f322c2c78cb08d7332cc6468cbc8c6318c45128a070a6a285233fc1f1035d19f633e8e7502da37fa33ec16702c237d2318c6312b0627fa318c5412855188636986db070d187e04182df05723f3a301c6330bae5b622cfd3651c210f5619a83d488d31094b9a43e58cd6180a1e5c6d10da640521b5c6d306d611a41f283ca8b2719bc49b43e58b0a14fc92497630a390f2e23486d306d60f2c29f9249134d0f2e23486d30daa0f941ea836b0796161444b853f2492146c20e842d1432582415283b3075a0644ac045598a061562234c6d506d65e5c588924b087a091454843e586d611a45e3893502760f92234c4690b2614fc4ee459386d61b4c924446986d61b4c29f924908d115ce3b5811e88d3161428e813b2ed10dae1b584690abf52a4635446988d21b5429b853f13fe0994815952e88d3302c1b58c9104ca56121f2c3b716210dae1f283cb0daa0dac3e1888308d2316cac1902b2f3111a637386d50a6e14fc4ff902b16060ca42c9836186c214b4817436b87ca0f2c234836b0a6e15cc2af45958206462a2b9c3b51815157e1e583e508d20dac40d855f0a6e2a445e38c870da21b54154837d28be0eca2afc6d50da614dc1ea8bc686d7206c62d8a890ae6319c62c855f177a0dac2c9c3c917f90dae36886d510fe18e4637866705520daa2b9cc5b0daa1b4c1ea8bbd0abf14fc4ff855f076e2c0a2afc6d5205511a61df84691606316c36a853f205627fa234c537087b0ef460543e587961bfc2af90ad10e220dc2b98b8107ca29641df8abd08d21b54369813b0a3e0d4c207969687cb1bfc5bc843d0cc247ec37f86fb16ba1cb4b3182a907c915ce37f8b790da214dc2b98b6e8abf1bfc36884690abe2e042b9c42b2e7d157e23486ff0da6157c52c892302760efc55e455f8dfe18e45c2855f08d2199c8fd86a716ba23e41f2455f8dfe18e45c2957f063e1a0435a44f982762922234c6ff16f210f629b8b6e87cb0ed45a543d5a4b6570cb2e952687971b4c64c85370a7e31cc9248a26878f07dc2d6438b803a049ca99437d8cc20aa432b437186e20f8a1bcc47123a50dde210851e86d7195c1d984610abd0bbe336960485cf1b64368838484cb19ac12485d884c712b40f1883284c30c14955425d80ca5822117c9c92bf60f241e689d6832712b406c84810aaa065c3c387830fe61d542328009011d051e38a81cc827f07bcb39411585f23ef2088c0e323c901be029964280c31a3c2648656800f01bc1178e3d000e39141719880800f08bc71e9883000e0d5c1178e3d00c237c40378e4105ca0b7c08a8e531c7e39247e298470c464d347254007845e38f40c98e3500c237c409f8e3902c601bc00380d10222051c1308e4105be0b8c71f8e45044e435c12e874322ba38da130c22f1c7a01bc0c98e35000e098471f90ed275d09861308e45045e38f40c98e3500c237c409f8e3902c6001c0688111028e089c12e8e3727ba4402130c00701f239341178e3d032638d40308df1027e38e40b1806f016e02cc06893dd00e21d0c9fa937084bb0eac94c81af0af62f92117ce4300de0bb472282ef1ca6001c05d91111c9a064c71a80611be204fc71c8163016e02cc068822f1c7600dc86987490e9a1e3c403825d231e393c2db8feb2f9e4d0a12ec06f1ca2064c71a80611be204fc71c8163000e03441178e3b21a61d0c83182ed1c8a02dc0608d0106ae0dc41b382612452181cc21422f80de0b841418e40827f01bc00380f51c820b8c72282df1c7e0b9472982e11c7a02dc08a8e49027e1d0c1be9878827f001c07a8e4100de0b8471e985930e1045603782e31c8a0b7c71f82e51ca60b8471e983f1fa901be0c9800701a201846f8813f00de045496784ad095e08bc7278e531c7a13e48824115827e018412e800701f638e408a8e4905ce61c40c98e3500c237c40b1825d1c8201bc00380d1017e051c86987430e9642643d982631c7e4fa41c58e4484c71d2c3d9825d1c8201bc09f81151c92001c7ea8e531ca21a5444091a11c890976037813f016a064c71a800701a202fc0308df1028e03e407a96671c9a38e472984ad045e058c7278e3d231e18c4722406f827e0d5c0378e3d016a064c71a800701a201846f892d50f3d01be00380611be208bc72692cf01f201bc71c422f822a39240308df1095a12bc7278e530c4a1cca08ac1931c6a001c03084ab097212dc72692cf1ca60454727413f84c6064c71a826508d2099421e87430fc642640c98e3503b238dc117813f1c7a09741b58e41078e0de41bf83cb1c920ddc71d92a11c7e089c1ea4377800e4b3c0c98e3501760444680837727b2391a1e5c007259e064c71a81e11c9e076471b80611be2340439992250c3d0f1e0038265087a1d0c84c81931c6a076471b822f027e38f412e836b1c8202fc0a390a71c7e61c41c5c21b2169) (ReplayFast.packedGroup 6 0x1c642e44e639e6e39b40728e629e6f035c06c8f6e887f3cdc2dc8fbe80235fb4008843e9cbf020c0448e5e8ac7158c263963ca50362240a2526d897211027d1c57d0a453b8e7e485209dbb0f345d44ea988223f62318c75b0c61395e296852f1f45395672b8ea901ae395272bc0e101aa395a76dcee31db612cc76e4ee3896e12c477152678a2632f28f9c50317f5105e2898043082d46be286850b005d44565ca8c3b07862f9a879c03b235d050e0e98165028543be0e991a29e6712bc34b84da9e2f3ce479986131e2d42462e981eb0b9142168f98fbc99970df4264924499533f2c6658ca90a6a320282ec6610bd20a9c3294fa18a5e3dce0b3905c9edb3f143294f67855245227b2c5372bb53d8604291149e6b0864c244ec38a5a438270bc0dd1c2e487271ecb310b2e2c426f8d4f3198d33762da85b31e692dee09181c496db013421b4aad9f425aec7a74aa995522abc558908f1559191e3238b6d13a614dc4e74b6d8a7215145bd4647939a2db429f8b74844703bc0f48065032215ec6f88e3d24ce49b423c80cf04c20c0411188fd0ada578436b86db0ca6198439d9533005e05f4b8391930461088e0c88df100ca03bc2bd926724da088c365864719b93b0625790ee99bb15ec87981e90b59088e0c8806501de37c42bd926704c207a471e86530cc21ceca99817d04465c1266dccdb19ba18cc66b4e69990a150c6674223832237c403280ef0af6499c93682610ca6198439d8e3d2a6605f438b856303d2033c18092ed08f2170499982231ce239a41464e7187ba54449454e69a1465a42429c3bd2ba5088e71e85dd0af61ceca99893700ca0a1c8c982570052085c111934507ba113c1ab88529cb32ab455786331551214e4298ec11d8642447348e711cc239bc9408e589d873dd47b68ec31ee63d04bab852f0c1a4212760cf611e7e3d9c7b28ec1250314bc25c860f2109424606c82b9212258b434c8fa090a73e6c7368f631e963dbc7cc860d0572214a936c57b03d215c436b8659060a471a933c4770ade15c48e186d70cb137c62bd80ef00ca37c423b92310ade15c48e186d716de1944330873b2a6605f4af952318aea16842b751af820246ba914c3dd1efd489e01a80db02d201c2912c08705be4222910c2a9126d487e36d85070a12565c92552118a5614b476a520b89924cf2904c2a70bd25a12903c2a70461480e15385e9046147e6378858d0e4947de21391169cef132423d4df79bee059c73b51f38d1a48628f8c243293547be11d8247005d2ace1e483c5156547aeb298adc86cb077c1b24e839d06232c75a51e59996150c64051e1876a2f6a891c28107190ba617682e91e7d29be18b912294bf297c537410f821e619a817c3cd205d4726ad686f9173132fe6478cbea1d30744874502381ee408a7e0c6331f8138be0e88e2ea37b00e4109420585da08128ddc4b7269546ce07193dea3571bcca5f509583a642528c5c0872ea946060f591e0a2fb196ca4e478583b61e128bac47f2dd537c60328df0a2bf12ac8df4ac985662b228aec0f90229456e1cd97c8844b0894b8c514fab8e5e3a89ec0332e6d44d60bb970ca2670bdc82b5131897a4a02896c1612d4544ae295960ca1fb199487e51218e5250da88bc65d2279444632d97489cbb020c72e504383da410a887c3392c3d442e32d9618a20f12bcac4510581ba48aa881c01d22bd43562bf90d4a20310ac9fd50ff8cd6524287ec727295d43e63288657099a501a876c9d5052540c602a9030a1d3035410050e183b25cc286ec02b02a9436e2bf85d30e26127a868c7750f36614490350cf820a58e2866c1ef257941e606b90790119430636993f0a16b078c38f930ea16715f439485c89deb04e409493d49c1f3bd40b78e0ea16355ec2fb509f860e426e26886a0a127199c8fd50838f921b4c38450718f8a0d7a837c6e1262d41ae1d08ff4a0d3117c8c3845ca0cb10b428f505f8cda49fa82ad32f23721472828d2d90e09413e33883de8d3f1c8c80b869ea09319c43788e74a08f0e8438750238986098280ac3030525251e3718946a02339247e283aca01f5f547114fe98386499a7efc5db1faf109c7ad4fd598ca151450b4fc18bae5124b65938a9f7b195c3288eb385fe1a3a73ac85d0d35180e33886029ca75dec35d4e518b06146a727c0f504290d8e0a083629c9b0abc1184e4b9e263ae40b18e1c874f3cfc1d38f429c930c0413a4e47860207bc1f14e458bae1fca721c65f1fbd3906097926c868720241a188689c7f00fc2099713011d1af62ea86bd2626194a71ec3790dae3a9a39bc0630e6d0b9e173862a9c7716140e645ab9f6e46aa19fc2710c46187481f833e87c30c140fb85ab0392133c1f081a70b5d38e60e982008b5715ec2c085aa8d4b1aa4352871c9c6f05ac8d14e3582d64642717c1692d05384639397da9bff109cba74df5869a4b126f8c0ef265534062a5881110261f8c3c6843b016a02ac1004cbd896e16d4295843b289a152a109c2131dc932ce0b591a3209e4642658c1010ed132ae25992c69933072402781c69917015402881ca98cf489c9b34393872640d262dc72b25092f1e37295e50db92d665a48b58970b195c16c84c9267d2e066478cce96f3168cb134b6f8cbe4db25a5c02d05620bfc9e44a898c720f7a39bd7fd09721cda52cc72727fd)))) (q (q (ReplayFast.packedGroup 6 0x8c448882f073a1ea2417c399245a20bc1cc80c50c0e031c3478023111e0e74430488f80d2019c44788ad1d7e184c77448ad818a030c1f1806502ce14bc716956112c9223e035806900ce019471881671dc12186448863326d520be06280c307c6181c063868f0036224444f88a3111e18cc33883c91f5d0e6633e8399130e22cc032806b08ba134422d840f0bae181c0348861051e0914456899925aa20ba456c60313392186183831f1332237c43086a08cfb0e64035806508b610ac33e8963129a006c29c88a08cfb0e6445688b700ca01ac22e845b084e02ec06384fb25461b44448842b0036008c1ce942f270a19f429c93548cfb02ec06283250c0e253c46a867c916f008c4488999073a4daa456c06b00ca116c215839900464b54452801b112e22842a1894c914b1c241ce88f691333ebc7ac860f1f4d0e6637588ad073222dc31b870510ee1cfc035806508ba134444c9509131122664568399116e01ac03288910dd618dc38288770e7e11742688fc7018a02ec03495e9064a0a3c12688a487330e64456801b1186226496a842b112e150444948c3a5aa151c44b48b7803601ac032889f130a116c2158545129122b603580652b66116a446c13b2a2d0e66035806508b5006e01183950035009e72b8ed6804b01ac03493b68037009c01188910736230c00d806b111a008c032845b073208cc1cd83a1004e239c2078025115a4922012c8912d6222443778025116e3f643d4c3bb119900964c68fd91305006e00d802307362234012802711ce095c14187a9105d239e011839b26b601ac032931a91bf18e4319898e916f45cc4c248ad8dae1b4c03580690c5d223645b88ad063e223245bc027018e02ec035806700ca22dc9ad81312ace061c10784fb08b922b64488027077a22b492486db249622961dd88a491ab4dfc456488d80d201941474027804e5f8445b882e804f008c1cd882f12762234183850f1122019c032820f030e04bc46a802711cd22f633588d2911b008c44888df111a0e6c45e96b091bf008c1cd88df00460e8444885372d6123c6207845a91bf237c1cc86ef11222584478895d12ca0f24035806900ca117431684d10cde1a7a478c3990dde18dc38288770e7e426c70f48e786162292013c06b00d2019422e828f09d2092401348df91222234011839b2d61235e82990e0916f0e6c011488d8742008a33ec0c7018a01ac03386710d1e23c21ccc39900ca019c107818711220eec09788b68733239c01188970a7623bc1cf882e80472244011867d11ae224c1cc83bb122a22321ccc3990046235c450867d1126103c215889922e6226c01188d7112a01a403388a311be223ca5d8aa291af2464448867d256e04bc461467d91220e6433e893b11ae008c450812f2c8e241233ec0230cfa14dc44a467d8a8219f444b491d83ae080233ec06700ca083c0c6402380ce0194011801b02b62474494850f027a19f249dc3bb112124a648e8399112224a4b5848df91220314061835707920f8c46f4929923a224403380651186167c06280c312520d5c1f188910a7e019c0328965223a0f240b38ec89253224448e9357018602ec0ad8067042a01a48608aa3120252ec207842b0a7e3aec4ae48c38776230a492c32f2b3124761cc892512c60e6448e89250a722532492c91d1243151429f893a923b019c032813b0cf9245609d851f0db60d4246fc06711be14bc7644399a6be0e6246fc06b00d2019c46f48f19d8e14bc7bb43999122031406180bb00d2019c03283e30e1e225c1cc88f1122a25f410a81fd1c96403c1ad8eaa922b247403380652c69237eb8a8ed4915301ac03486fb2359224646f88a91122031405d806900ca5f7448a48df9122237c494891d8e1e20ba46fc8a9124a237c49086371122031405d806b00d2019448a829304660c1c1928249123a507c41b885f26121a8246fc8a9124a224406280bb00d601a403380650c5a4fe448a866f05260c1c1928265048a24744ca8929125a52e446f4995ab5620ba496c6390dde4142454c8a9124201a4035862d1122019414986ab08b92456448806900ca0a4245ec06b00ca150422e84f3112d22a648a889100d201941488293063e22a40358069155922a645488bd132924564ca889100d2019c032891507820e0c46f829105260c7c454892d117b18d448e824d117924b61e09100922b19bc48a899507be24b248ac891132a01a4032863505220a4c48e831f049a2452880c06900ce5daa4cac92911221c3cb564915915222f61df88bc9123224449649118856445a486c7130ca1224696b891125b2019c03292db122a24a429b853f121a22441078131030d24562c08729132a56ac2e488911242134429c890d220224743019019081e165c9448914a5b7160496c80c7018616242d792db12521ca4ad589212892220c41b83a1112214e448692892202103c48e92e98bae18cc2f852db8a6e14fc486966511214b6649292d525af225c96c92d712514b6644b96a707314b5e29d8910a5ab13cc70f52cf8db646bc964c2af07654b1e02b9542a5770aa493083b10db20cd40fb90f524894ade0328067031508b6328865705fe08b2957c6690862160c9cd52ab884e5f2a947c42b203e1c4c38a928e9f7f54d480f86d10c0138f601580232bb2464c8f44b1daa3e38f458e4f378e22) (q (ReplayFast.packedGroup 6 0x1bfc13896cea3e30edc5cf51c583ee033a555c3bd155544be20e802e87130eec58442e785ce0e2431c8635194644bc29f8a30a35f18d48d6512f85ce46bc1c44e3d8b2e4d82173c3890c720b9c60886391c7a44ba173c2e7071218e471e91c523df14fc4e151c5871218e429f8867877627ca173c867071218d431c82e7238a28c429f8ca2a38b0e2417391aea387133c17c80cea35f18d431c941b2b8a46b61dd8c34a32710b492942e785ce0e2431c91409deb3bd428e5141a282325429f8a22a283151c29d8a12a27f51c45844e3ba27e0ce61dd83b515b10b9e1c486390e060e5404097df04e20b9c14893e30dfe0ce4aca8f771fde32a40988e3aa27f2ea41db8aeca25f0eec58b512980b20a3a661c081072a0ce41488e57005e47d422d4c758aea174c2e685a3116d28ae29f853714010b9e37f82f705f20b9a19cc3392d1d0e26661838918ea32741c48a2b041e0e54040818f026214dc63b4a2b8a7e28aa63ac637193618dc894820f072a02040c781310a6e31d2894c53f1451446ea328b0499870e244338cc3223614fc606511b8712219c6618e3d0a7e2c4e1dd8b12998738f4660c9bf16f70eec4f74867872a083c13886ff2b2a02040c7818d2fbe0a440968123029a258c763802f223659ec3158221060a2dec2248867238e033c2e581a72b510e261c48c230712330c31b8cc11c7a44761dd8b2891bf59341c643898712237caec813b18ee506c5158539193909ce139967a9c7b1bfca0d832d1c7a0e3c138963aa21b178470848df87122cd4ab783898712506c31b95d923d2237c09d959518ea326c31b853914514426094802e87130e24830838922030eec1da8ad4a19b04a400d5061a19a2e925bdc2712b2a0204bef829120c20bdc899905b064a4f8c5bd8f7687130e241ca95a0a1f75934bb843898c6e5e141c495a0952714ec507438984e243e437f83350712052caca808105223ddc29d8a92a1f314ec60650cd876e2ba2860d10f2c7505760ae950ca14711e4328509f8cce528284dc0a10b0e0722462c141118941d6345868d019d414e3459341098a4862828c6e30b0a4a12818c5032f410946459851c804b148401285090a0e0944120802e9f0f079c0ab4e6b8b0a48e428e85090f51399e8188e6b090211fc7334e6b9f0e121473550319cda3e542418f888f531ea40e550238276591a807d09f21ed05660c7818b040e05627fec13b2bb13f46371826b11660cfa771c1ef2a31006e00d8ee29f93006ca064fc7803650d27dbc01b235d3ebe00d90309f4f006c90f4f77803647ba537c01b14dd39c600d8e709eb3006c87c4f07803647c277ac01b1de93ba600d90229daf006c8664e538036394a76ac01b2251201600d88048ef3006c3bc4ec780364f525e3c01b178d205600d88149d77006c83a406f803601ba72bc01b254938c600d96be852f006c14b42618036098270fc01b2f8d384600d96149547006c928499d80365b324ccc01b2e8d265600d95249327006c7fe498f8036568a4c6c01b2d31262600d96b6824b006c092498780365a5243ec01b10f9261600d966e9307006ca2c497d8036590a4bbc01b2c1125b600d95e489df006c27749658036583a4b1c01b2145258600d90fa92bb006ca884959803654524a7c01b227d253600d948e9293006c9eb494580364c7a49dc01b265524a600d910c9243006c975491980364af2482c01b25d923de00d910891df006c78348eb80364932473c01b2445237e00d919291ab006c8e148d180364712466c01b2281230e00d912e819f006c06748b780363f42017c01b005d22ce00d8fc8915b160462d48a991224912452c36f2de1191636087f28b5719b405082d889e3199c70844a18c8a1c7204ac01b1d4e06b492e84710cb60eac2d58655238613c404a84a091470aa4a78837c91435944075832486f30de41d58ea686f3197c23883790caa17848da48978af6225a44fd4130c9a504244bc01b034e225c92d8137259d226e00d91af2d9200ba44bd275065e069cbb08c8b24c254ca44ac8910db9224e10b92ac9123006c7db488f803656da430c0971ecd20be00d941124b60a948d747a9acee07323abc4211ca10dd606e8374853300f415d821b011a1d5c14c473d803604dcb0b44e38036028482f83190642161c4bc81cb286a138c23682ee8cfb1caca534557820a054a1ccc47f0aad00960128352818f04ec92586db0a3d0316330865281871b6c9f240bb8aee49e2035d2a30da64f92034d0630e86486a033c4ab087501962a9847a804b1b6c2904023848a492a00dc399004a01a4035862d0036224406380c5018602ec03380652e6622a437f83e3004622844ce88ef12c611741e481411c0248440b78ed723023ab2011c01b004622a4062806b00d218b406397330dfe0e8c33e889f0a7e258233ec6ff0da601a4035862d0cde006c032867d0e7a2254ab0845b12422a2421589588e7b006c29f853712da224a33ec8a30a7e25921ccc025073201ac032898d08b61174268801b113619f44a2853912b919f64c9840f1122006c44d8023018a030c03580670856260c33e898f073a48b446883e311d6257419483c90282484439e467d80d201943748fd90c7208cc9ac8976804b008c3d492d5112e0e64012801b1136151c4c74399873219f401187a9a5aa229233ec3990cfa) (ReplayFast.packedGroup 6 0x43e687c8b3094770eec51d5399877654829cad2510d7527661da89d8a7230ef44cf415d81c605729c7c15725365bccb84538793664e161df89a0a7072b041dd8b60a333034c8cc4f3381ca3cca8e4c6ed2391461606991848457087c11551c181c647027d7c5171f5d49c62bd9270a3030bdc7f74e5f81ee46021bdc0851cbd043e1bd810e86ef141c1bb43618de60d825c2cb850ca54dfe25497f68c3f035c30f537d8972532212ec04d04b93b061728ec0a33300fc8cc482583ba20928acc03522b1483601b920c996305b465847cd85c21f32652c0e130d104460eb81108457007c11547b181c21ec22afc55f19494dd6074975aa38312ac8e05371898e5e7a3b4c16d0ed12e761df8a5694c32e741de8a6097730ed44edcbb90a6e15144ed4bb993b214fc5dc536dafd2539a9b5d12526d3015c21b52db91d6071a5a3d7872bea0f241da8b46978f106c2148bc6818f031c96d924aa6c308cc1a694ef0bed4d7e125805706a94d6e2e98630a6b3130c22c51f3a3e62fe2092c39b12da049254fca9f29ea53829abc92907592f6e5f0863517b54d261359348a6ab0eec5af512f876a30d2095c23d12ed008e01180c702560cc4216912e911f5684ad24125824a00a44474cd9a53655a266accd50c6a33629a7c6d906620ccc4a2954aa4830b34920534d887211529a5cc2f0c6a30d2651c1552de614249f24c9d993a18d46515339831a4ce4c335349854a08c27b2cf6518c215145094b91829e2e2c31a8b90a68f150429b8b10a3df47bc58b4c7798ee14dc64e5345885650c29a0c50712014ce60c7810503192dce36995391165219e43389c296e3053c5b9863916e14cb67e5863918d525962c2813b004a10b420e824512c94cae17096eea65307bc87a499d933a25da98fc23b1166248c0948f77133b10744ce531b8c6a297298bd4891be148f69f7923d2627067c15680ce83273dfc7be8f811e02064c732530f95d218d45755309a8fe2baa4c8c3b713214c0e7e282d4958f1bbc56349c98136272297fc45d08be111c21b52fbacba4a2a5a6c8290c75297652e8b4c9f4f09f41184a698c6a283a344ca690d1131aea548c6a8e5f1cbc2c6944298db04ec7d389228f3b1e7431a8c6ca5ef30042a289f098db2a0463652ed87722e8a975c13b122a0d4496dc42d083a25b296bc131249214240ac4ed58b463b52564d2d7049608f45644e418736390296bc34f06aa04dc4b64ac98e7a25b41a84a83975a59245414a3db0122b2451e8a3e973b2e7453950b5897642d25cec3b9173910c692886b4884710c42114e47875a391c1d952d59972162c65052af83e216b2880c6e90e4529ae88083b5077a29aa880ca7f07722ea25b3d5e122012b1e5b383bb158d49ae07b8fc694cf299c1de92d4a43f3b1c315510f820a617a661c66b05a9258e06083248bb3260c0e642e7852a0db4147414f829e244417344238b0a19a4957974f0252108a0a7c2e712c6053c9fb824d198614fc57f414f92c60b9c9fb824d029e18dc6618b07136e0e542ec4cc385ce4fdc12685db285e258c527c5372a41176688b865d0bb61b8437f8271269e443c1fd85d8829f0b9c9fb824d0bb650bc0a78a4f12c70b9c2ed942f12c61514a524963a43e18dc17383bf0776176ca178a7d27ee093c32e94ed0bb650bc88b86e10dfe09c49a783fb12c6330c4d0521f85ce176ca17814f2ad946b67db856a8c0325143004c6faf1231bc2a38a04967746b459d5101849e08fc01745d98bb253b4127802e9f5f042c65a4f078cd63c1a3dec0bf019a13ea0a7c2e70cc644048b6832309e619f443e872b27ee1a0c40a828304ee053c1c1826103ee1ef2211c4230dc217f436b86d11f5d4406173866329da21f400e9101085622cc094851ea23b02041ca8294a20344043818630a2030b9c331887d01020e540a58123031531362a08537189943e656983c515cd41864a28aa30bf9415e341933c843b0874605853717f93ff62c58cc894573ba40c34a0394565de462e455f9ffa317c29f8a0285cf0b9c2af90278b02394e279872b24d6172432d8e529ffb151429b8a10979344048304a9f87765382344ca7d07722e9a2afca9f0d12308c2af8ffd22391a262af8a9f0d1230cc7fe95708d13157c54f868917923ff41dd8547137d2f263448a9f0a8e27ba589c31f27851a262af8a9f072a43e434490270a762c4a344d0f9072a157c54f82e7026214ec91c8bc90b4a52241e280811f021a2482b818ea1f32a7c87c455f953e487c2af52d587722e9290fca9f2b3d31b650f854114012a7e31a921f18da30941dd8b2b0f460ef454f4c6d98da18d490f92d50f3a151c96b52d9883a25da96bc3bb1ffa270296acc6d0c6a487c2a389f0a57b0eeca3f87a314d30ed41de8a68a56f0eec59f4c6da43e4adc1ca8635257a4b54649853718d94b561ca853b0a82317c8138b1498db31b481383bb16552c561dd8b14a59f0c7c1549320a57b309429d8c0ea56f4adc1dd92b70c6a487ca0d947ea56f18d490f8ba728360edc5754df19be232ba956ccb52e0e117a952c053039949e60c3836f031d494e216845f0092148a928c4e709ee033a635d59d18d549361eb83d9019d29961de8a64929f464c4a7522d83e215c27eac71b0e2a1aca7d7cfaf0a4128267ea85370a7e2822911c58111d649aa90fc2e72433))) (q (ReplayFast.packedGroup 6 0x28c11780bd035e11e47118e8f1ef63dac7be8035220927367168f2f1db24e4c74b490d888e5f5c9fc83030cde0d2c09d833302aa0f7409983e90d164fdc47595d308164c6c4f084a19eca280c5448a088817336c5a943e98e524ef2099c6e502660cbc56485e707d2128432d8651266a102c87587008817100c20544a182662b24197923507d24f24802824b047a48ecb2390231696404425091a1087a028c9fa93fb12761c6a250c9252792179c79583af094206c42cf863100fe3fc49fa890c924b069c2bd850b08f215c238dc5e727f61944853930c894316945058cb7139e273429a89d0887b0334a4543e98e3643ac337813315920cbc91a964724763cac802824d047a08cc81186e5169640445d6840d124a0ebc91e84a1036e06c422284c3264a2e3c207843d07d2335221ec5a5172e2f5c35c8a0b19ba2a5c66393e118550fa62d2843d196e4f1c1f48f22887b1ae45058cdd18b214e421e8a9097af32dc5be8b770a6a2e1a5a5cff50e3704cc197923b204618c2250c3af075a06e4250440da2ee0c14a454133959204cc2069587004200ac01693c90cb6179c32893d508f21c6c91a8245063e0a8c668827505191c6e05182b12c9e03247ea8bd6881b04cc9e48b4b080e10340998445004200ac016865127f61c6c33082b1017e03246474cbf8c1a182c7a94627817e43b2205c3fd081618b46688629069e09ec13b862696970084015802d0266179c5a5865127f61c6c33082b1017e03240668c8f81462f5c2d6889a97af06bc3d4965503912d2e1fe8475197e1152385c0f309f5100661d83b517cd08b653386330d1104ce116840d02662b241fd8b4a82672b24116840d005a101c9608133216e091418f828c826708b40998407081a13342238fbd0e263fc2099c22d080e103426684010cc204ca200c22d005a4b042028407004200ac20684cd0dca111c8e9870108022eb47f3871b23ea028c146834b0f5110362018ac8845b08b4206870b169757b44c6cac90bce2d2ca0649158e5a4582385c41b15911036116846f159108b64c690eb045910062bd95eb0ae2133c957422d931a5b9c48a92eb081a4d7c21b802d07fe10043858245045a3fc43898e40845b091437293bd0df61c4c116470b931a0d3c36a870c87872f5c61583c3170d10367f4834f06a208f4125812711221034369870b0e2648d4647862f1c833ef40669416991f3f7432b4bad817e0304347498d991e456c0408e412052081c8ae901513192aa65548a6b14ce1a248478baca0e3179c85b4fe98db61b64206c40d1591323e636863097a30be41924b8f88aa130c65f4915922a2b241fe958a922b245491a86d52af224543268b8f263a0914326872d0cc23fa416c491595920ff426486490dca245499a8bd121d63fd434787bd08a92f46380845522ba1a046474b4996922f4248acac907fa245436a95790c6132fe27d807f08b52d6637a872320e222125a4cb59079a2d245cf472f8e5e32fa9ebc62d25e745741494c3786165b5a5f1cbe3076a30da8e9c403088a3ef2099c4471f79049697993e30266049411e85e723a54bce12592f282670d541a781330db61b5436c9436a3a7197c8e993d70ca150de37293e30cbe08b2a1ac51d0e2a1c2a51bc6392ed528ce51b8a332e8228b2429c8532b95440e881815499b7574c32383c9141132e665c8cdaa857297c5a990a514b93fce274865f1fe533562d28cd4a84f18cc51b531b9e3a0594764516f94be4c6c5a94cc7a62e328429e8cc6a2171ca438549f593ea27861da89e099ab3e0c35c8f8092c703344b1496d865e25b45a58cd4a16f196c88586509e5759148b783ae9e373c6c34c8f2a99ab1b64a06896c99a3111cbeb4cb999aa18dc31c8cd0994f42dc65c46b9994e1ae2a11d0750c592e5e5cb86b9196d505e15893dca82744c422c540d88de474aa03c4c70ca94ffe2a28a26a7f7179c32c461d8c3a41d496ac07f05254796b19856c991f1b4c2238627081a115403f8c8e9cd3111c89295368c4f0a4c313845a947339a451c4df1a3ca28da65dc4111901329e6f8872f0c66522496a472f8e5e32ec2c58ca69be332fc3198df0997f1cbc6644c8f88de13ea5c0cc8f170232fc2c58caca7eb5c0c1fe847509f611529f9c1031ee53a0e02d88049cf73a0c0b481631cf54fc632d86baa1434cf47de48cb91963822558d0a11561286e50a8a1b0b2e28e29f1c46f02494f7e0b38eb89f274f7c306860f1f254f7e7a3860b1ea14f760308652a7af0bfc1585003a7aa3f9c03085e720054f564488652a7a70b241d94ccd9e76398415d8f3e996f3e04767835b1e99325601a8033000d323626085cc8e67327c65b859719ad1ae63998c95199a165c35c4733991a1ccc35c53c181ee13ea9dec6fb073a1c2a420c8410e0948c63cb92592b52172a763c1a70b02570c9188fb711d63262708cec71c214ed69da85470a8a2ff2976c837101217c436085148c8b1914b5c4a6594c2150497683b514c939c61db8b9a98872614738802e9883310c29d8c40a68f4d1c57f853b160547ceb81845697f756d48f9424184822012417c82f17f54bb69768a78933f0ef41dd899ea76b279c2a089eca76726dc2a089bca75f0eec581539b97262b82807c13902522a8a738c1a31dc639c25ced0f712fa0bba55ad00f20bd28ee51d8b9d1569) (q (ReplayFast.packedGroup 6 0x30dc2af422d8046053c31387031412276cae995cb1eca157caf386710459189ea0d8022880347a401143c38bae185a1cdc4cf1f790d668f9849e86ab2e2c31b8b8886572f645ed4137871e008e09b80230b021b9462d413781f60e7409b839b06aa03ec1ce813706560d645ea83b518510d6619580fb07360f0c1da8358878727b429f8c0a86b304dc07d839b13ba15146368bbc865703ec1ce813707360d644fa832b076a150c6368bc2865727d45b28c3f17560cac4628c1286b303ec09b839b0a8e150463689d901f60e6c63693b486ab2d4c1178547048b0f0cbf2980c826f0cbc09b8585249604ec446823d0496107462141378dca008c32d926f01f60e6c1ce86308257199427584252da9008eb7280fb073a04ac011813712ca0d3a116d0172a7904de0118965026d008e095802301f60e741ac8245045a2f8c1aa8b5308024bbc4418887106e1cfc31383b5106e2f745e185d70c663d543f9840f156a2ed2313cc051862175c3198f550fe6103c55a8bf4845b03ec095839b045a189c1da89e30a8a2f12313cc070a8a27da116c02329820d6409580fb073608b41cd86270d121c6c31a91e08e37202c382887123c220dc38d480b878a0f245a8471b876a0f7c337905d0bae09145e087f317664f247aa905f01421cf420782891d051a264f985451805189e8978be0845b189c31b8671045a0f7a313d2f7076a2efc2a289de86b303ec1ce812b069e04de095802315062784a60870510e221dc4378837108e1cfc7e68a6b14ce1a244e6941e82570cbc09b888d24961074216812a826f232c07d839d13a64b7c46589d301f60e74011958f0c4e03ec1ce88cb112e274cac7802325ba04dc93a823325c61bc4934883515363f342808bcb06b20ef452d9389155d0d665b28c3b211e0d64846413781f60e74465889713a6563c19780230dca04641a68137024e224438d873d12e22a6c28092e30bae2a14208880b0fe525c64b88e42912f0cbc0d392fb112d27864f086390c6a2aac9a549e1954a18dc553934a93a7232c07d839b2b9927362eb94510ce24e2ca8492ef03c6513c30b806305da0afc1f388ab2d81232e197824505524f0c18b936c8e373934157826726d9189e971863325c1102eb22928b03e60eba1aacbe9076a30fa1a9c35302de059470043539c26059c756402381f61c6c1aa8245073a0e6c011840b01f60e6c465871b048a0d4c199815513c21a341aa83dd0db61b544e9866120a60e7401185e114362014223862f04fa0a0418992ff2eea13ec2d888eb139a189c4fa8e731bee05847004a1b848a0d4c4f0868d0cc21b54829839b073a026c31888eb2429278619983310daa09142f0862b19a209f4017809b0625274e12285e10b0e417c2d580a1178e09f4c46920e8e3731b438d497188361cb2486c5e125723f7431548cb919603ec1cd8355073a04ecae98bb913ea0ed45e18539179d232e09d871b81f60e6c1ce88528c8f2d4c117853f1691189e50186391ec9188e7b295d48c3b058c76c45e3899e16ba250c5e104d6481a202c3c919ad0fa6537828e86ab0cbc2f0824527864914154831d2fd241d21a8ce7b119637ea1a7c5e314d906160f390548267594419240fb8dca04cc2c08c5b01f504960c287a881f7049419786e5159204cc38780fb0e02449499a91f5200a591cade824b246a106c1a783af075a067c15688b708a90d3e8d0840d01461c6a1a5cf2502ca3b420c9cea51d923c040818192824b04cc387812506a203ec91d813b069e0934119923508161014554422d968e1514117412581f604cc5648021045a456c0979603041e04941aa9214845b04cc38780fb045a0ccc126834b046605541ee92eb28563a3c1f48a3302c23b221aad24101461774313422d82661c3c9a780fb0db22b244b88355066605541ee822d0cc2474c2028b5313ea157c98d81bd1f060b647e29742845b10145a983dd080208b47c1440588160fa62af8f65141219c42504185814602f40d740fb8266061419796472b7a401412592351592160407d93c9088e18b4311826f04f60ebc0cf88b708b903ee09983e9030a401419792352476591cade8ac9080a092c2c080fb0836187422386228c3b5bcc48640fb8d1a1a2cb7995bd124a0f045bf83af033e06dc83a85af116e01fc07d82770c3a32dc7dd89d28c3b2ac41de9637187d10160c28ac902660cbcb239005049648ec91a861d080a4f2422395bd0c5a09ecb7985810b62188c32344058c3a0614802824b065e48ec91a8ac92c8e04cc37289e1080a47f24f0d6f30d161a3447585810836188c486c3af121a067c03f90748837106c32f846f09d2601a486c5b10c8f0ebc0db890c8c47468498280a328ad18760c2832f2476408c09983e919b506160c28ac88bc70ee41de8baa830b111c2f1818506a204ec91a834f248e48ec881823d07ba04cc1f485810dca188c13d82850c5e18b4369866f0d161a3447582b1281a17740e4861d16f207c4323840b263632dc2508a1a8c4706141a792350dca2a5c7ee85e31cd2116c31189e0952f4f5c22e49e187fa4fea486ce231e3a3b24b918e64830b04cc2c0890d025e083c0e3929b01020612486c90d159125b6192828c921b111c4868355263a04cc9fc827706aa4fe413d97d706060084199815507ba181c2c0868b12da23ac96d92151cfe) (ReplayFast.packedGroup 6 0xefc1dd8fc28b5f468449d4435804632da0a1c587013a10d204cc9a30cbe026462a80991346050c274802321ee0bbc236841b041237da20dc0a10b0e25e462881c88287268c04c820f188625e40918be88133026427489a28133197c20d94f70e06008c04c83a3134616c423e8425251a1f242348ca30eee31c4c0386d70db614240db81bd08da04cc2e585af0192073c0fb965d0c8e3c747bf8f011d923dac0b280e3010a040c02f8e391d821e343c88f850eea201c3478965028628dc26e441bab9a02664d184e91346083caff8c430132008c32f85870bd6106c04089e3112200bc450822119ae4ae492a8495231e07244ca867e9143268c1078c430836161caff80990102278c017889124aa40a42658be30cbe228424a828f04d60e6a4f1c12313c6061c82181c69bf75bc47c14c558dc61d5c62a85bf21ee0bbca7b847112ee08ec2f4888c98ab1d5c4bc8c55025225dc7bb82a70b552fa644884e90cbe43dc1778b9d08e22fa26fbc8eb14de336e151932099af095c1109188998f0274214980a8b43068c1d940998cbe11c42d085a31ff2026406790850dae22440d28ea697c757bc2d7439b873619424d1cbe30bd6008c4d18cc726593356011956a99a311bc0174be38046268c31c956a9347268c5f18cc78eae161c21287c908d232ec09c85ab054e22ca5f1cbe3276a0eec5814cc593224c2265dc23b048e43347bb4c8da17644f24d1c9a3122b1b8c38185871229268e4d18be382b611f465d80a1191a559c5f14c8d85663d9c50c8283050a32325f1ccc50a8251e4a3d8be2998b50fca1d8be29977559c65bca490a825392647d0a5153d323671488571cdd226e2bd95e1113527664ec952c98e313b481d49e38346278a636c65f08da130cc034c59888e474a62ac139277531460838cb4970f42b438286ef170d313e9e492b9055e00ba621c12d2775268e38189a3077e2c0e9d985450a8e2c0a61bc1052aad1ea63308adf0f520b2432b8653099258f235ec23307821af42f9424d849a0efca8e4c2b97b626125c3cb870a762df25f4c23b11192f8e569854115992f567d286131ead2d2e154809f17aa2eac19e8f76813f0aa49e18a191756027c4ae8995087a2d2a5f0c2a926d92f6e157899497b319bc47c409588e20df445186d701292f5e2828b6f24ba19bcb034bd5855223e4346936c979f11849914bcb8e8a01d25d9c33b17652f1e92892548a2b104428a4bc58aa63f8a5e1c65b26212efe32d80c905fa225a1aac14f06a90aae1558230977b5124295938a977304649764bb58db624025d9c5e91c990de62f2837896a30d6c5a84bab8bce50323abc5070ead0f2e1e5928e92cb25947e8433f80460cfa5cbc6351fb52e3e011975e9717160496d4b8585e242d25bfc0e32e792dde1fa937e86f30cec9a44095812a0de4bb04b5185da434212ec41d04b92d2e0758e1e95bf0df4665847a8c8b20dc3224ac98dde2dda402d65d0b59049e015812710092ac633082a9248a5fa483a93dc8c8b10443224aab882217da554c20f24624852553c97d23592a9604d965e9537160405e8209033e1e5c0e44a9786e60a52548c12d25492a162d084772c452a0e64685d294db0ed456f4a6b8bb6197432b9057126d299e36b900f0a3d296e2c2801d02721ea2519c1f511f9286e217841f130927d60118a3c93c7048c0e349e1855e25da4efc6630dc249ba4eec2a91709276e0f880ce93b315049ff432da0ea0cb24e9c71d039a083c39649cd8aea15b24d3c65b0d0219f24d2c0bd2a99263604b945492e3494422f412587161ea40288124911b0a9c5c2485392c21172126c24d26c520eeb81987d0ca91e8e5ea8bc30a6a2f3a1c5cc8b2a6509062bd81a50715009609d8025085a1074120802e8e170144920439d916e174a116c22d18a10e3ea4a8c78849b09342a3853b134909364d3853f152108b629a8c4e81f7115422d84bd0e15008e07d8965065e008c1c786ff04e252e481a8105283658ea09bcc710822314207dc137073a1b9407d832f200a591c01186fd205a2b240939125107503ee09b839d01f6008c3d1898c826f08b4011838f206a0cbc07d86e5026e199498c8ac9279211bc34186a7262a06dc04c888c826f008c1c780fb0dca25c456440fb8dca04dc4b2832f200a591c8118ac920560934093885301f61bf49b5883ba3ea4cd437e94b12c7609ec2f3883b0e263ef49ac865090a704dc4b29023065e48d4815885292cb04dc07d822d0dfa55e2116c13701f61e8c11648c5abba41a2405ccbb18a91c6e9a98e048c4f3f843584407803e09d2200cc790a863312116c22d069d02ee21680ba8497194c32a85e708f508b611687a3004508f693081b7143108b6b728137045a08f490c80fa847b008c09b96df047a189c11687030dca275c318423d804604dcb6f81370802092cb238627045a196c38188c5047a196c142840726d2450c71885e70ca21a0c3559068880f0a1432d845b08be40dcb81840722ba1942125c22d080208f4125871b0c4e1c0c405865b1189202e142845b101640da462d16d0c61225e40a8652911b49341d7480bae0641c238dd143086e38c48384689a15659f42b6432d9122428c017422d804604dcb6f8023065a04dc372822d0dfe09c42f0941b218108b609b822d200a08cc31387031412280cae995cb1eca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57cc80f83e50e2639ac234847b0cae10b44f042c586ce0e8a025c663049a514c1a7847b222e4fdc2648a6b0d6a0b14025434f8cc6514c126834f0d6a19243268f5b0bfe01644ca836b804650bc51e434fa7ee0dac1a793cd0cc6514c5b3437f992a01c21bdc6d10db25a24b43436b8cc6176c1b585fe86e3276451c436b86d61aa433186e126a10dae33194530bb6445c329805912b24b9a1a7c24d0cc61cac93d86b1217e13243248f5b0bfe4cf402c834f0aea159c48685ce869f3b544e6823f1f6d08b61168c48849b445c9fb824d047e016425e889b26790ac636e9001022638c2126c24d27ee176c33184f724a2205444b93270095093625e9117267a159c249824d0d4e41ba126c0c9222e4fdc02c83fd0bb6198c3298959285e4b92120c063011212c4844420d85c24e32103c7130fd507160e681c9020e5c1a0c9c20724321a0488896630e06064c0e2894d0442089c15780c72d9e18b41ee89a70da60dac7f192490a8e14ec3ab83a32ed6273a103c703029e598c888868101325b8c0e2894d20ba088411380c72d9e1b4c1b59249049907162c28139232648e4369893483271614219801f0052089c4b2921e8287012c33284eb02863f7c7b54125994e4c5c650404b84823dac02580592dc209047b5805500a204949388021009601640c987270c4e444481b419384823dac02a8051024a0ab4025805903261c540a3837b1915064e09282ad04823dac02a8051038a04941568207069e064a103c20d040d064e01182411ed60154028812524e20084313911106fe196c156804b00b208cc9e282b105260c8c10395f306e25c044908fc7075e1b64328915d1cce064c6478b6a840f260c103864789ce39021bfc02329890d3e1208125069e0cd432d82ad1ed6012c02c95f306e20ebc1bdc1e512e10dc61208f6b00a201547be813f120a1c549ca434f824a0ab41208f6b00aa01440e242b180460e8c1038bc6838b196c0a381c5033e49449ca83231c810496158871504823dac02a801d024a1c9ca74872b14ca0d3a120c6e10cc649bc37085eb0442445c2ed841f128a03f41b8975109ee139c226845304820e941568a1b034649448f1893b249a073c09f81f72c16072408495e10e2a189c1bd86ab24bd0dee3488bc30e024f14381837b0c82212c427877f0e9a06541bf8dfd14163bfc03b8e0c86ff3bac7788e5b1dde3bcc259933a86f70decbac837f1416383c0ca878307163b1475f8edb1caa4e921c5c16502ce38621bfcf791c663b9c7dc8df31f4109061b897510442445c4a280590cc6299c158962b0e2a16a444d82410c8e397cb3a4371a22e08841b88a1b25ce192c35a43718cc6088488b8945083e299c17e92991f861a0c1b887150d761c2c48281c50e7a0a0c8758cb729890dc688b894500b2176c370838b0d4a04241b880bd03d2566a1b8d0f5102a0dc41bf92d49f871ac435a87150e160e2c0e481231f7707a47274f7d84424a641c546278cb619343134a8f963a0efc54742b184420ac497386850cb61aca7bdc99f270d3dae110802304ad3d5e93086d906f92e3e18f9303171d09562ed9221055209545d5899512ba0c145f042d1aea20b442de47a5890a3fb43d24f5381ae4892795d2490da61c32780c4a908fe3ffa768c0352455314e3b887e30a6212dcbf593b097e3467c1c54b6b98a62dac1e48bf0994f4c5c6534badabe62eb4a1c868e93a3289c4e883c913d9009e90880269d8316d45064eb185460b62714c1cd1c52072a756d669075d0f9628f85230da61c5480f4253a4ee094c36c83e49c2b3a0470a815f1d613a9637e910a9d2f046c58c4e8f89861a3a741c6e300f60944134851d14671b4c5194e7f8052007412b4e7b9e8e12dc7a64e73829e0f7a533c42b14ce17f2714c1e51c9d0b4e7bb82d295b738a4a208ada9cdf130c7de4e698afa174a732d7032c4539369288e408c97192c32696249c875944801439b8cc211e41cd889a93c7559cb3289e29c83196c40a86b090c30cd418f86671ece490c93082a9012e0f647118896863b0cd4921926107ae388c558831d10c138a61da83b715dd388e2f381a311223ddc04d8a189c3f06cc16b4c55989a267219bc33718a9384e2c28139258e147a626c13920c902ee09c80ba94671b5c36d90c08eaf59345198c4c88671d5c4bb84330272148a702cb410c662cf242ec85d2a79380661d83bb168137de59794291615315e62b841119092f465d68bd0989b15dc6264c5584764822626c50523c931066268c4098a3015412b4c438dd2527a5f4c65b112d2f8e9ea8657099209825decb9d0d4e4f225c3c2a71135223609185d88f5319842c281312a065994924842d083a1b5c28488b30f52223252dc09b14b52aa6bb786570d1658f251bc6cf24dd210e42188831779016e04d824700f610b409c805a93c7540c098842d1551268e2c095ba8c8f00740d281232a65026604c84eb0c8e026418f932105de193435a4647813213ac323490d81ea3f1a210c65f29ee108461546478132191c32f88a18cfa1a1434192228c8f008c04c865f0e0617ac21a94f70842191c31a968b0eee559c94683a311421a0448689658da61f22450c5a507ba45bc3978f808843197c210846f300d1dde4ae89e126d9191e21a802301321c0cab3928d228e2e1c1d185a508c221c47ce881b163a) (ReplayFast.packedGroup 6 0x3d2c0688485007e47043ff8751011d14c677b82bdae563d220a4c59d1e7d03e62578682800703cc7a58f4d0b663d340018f4701f239840a48f1301de0af456a8f48857b03bc70e80330af203cc7a584ad268603d47a080ef1c3a020c03180f31e9612b406880bd090a19347a28f3f05be0af43d3908b218a1d1c3ae933723a2077475c815b1dee04340a942bd85720b7c031829b2542085c79d8e31160a3d4c0ee81e11dee043475c41498106018c0798f4b095a03440eb82bd16fe42240a48e1d01e23d04232c6991e9d0af62bc80f31e9612b415e8e1d01e23d0417182df1e863cfc3b288010ffe421c3f8864d1e920fdc2409367195611942988ef70aa63ae41d590428ecb03cc7a580d109ae12042cec64d1e910af62bc80f31e9612b4068803302921d4c40084d709023d2432682bd1e7d052601981488af303cc7a584ad01a215e47a483f709023b2a2bccf510eca3d040788e1d01ea3c4c03180f31e9602f4416859d1fd620043a391d102b615e4725459d8eca3d0407a8f1303ae03c470e80f31e9612b406880c10ce619dc3d28f451546200441384d70b3a11f459bc55326792a8e05e90870e8e46ec8e88eb902b615e60b48578905b38740198f13010603cc7a581110e8643223b2c08300c603cc7a584ad01a20b9434b8f3316fe20043fe8f130e8e20cc7b080ef03c23bdc70e8eb923a2056cb2640f981d6039c14940039e9a000c3b28f49105a398407580f8905b3d3400187651e9220b470e80f101f33d0417282df01f23d42416c0f31e9612b44168f4101ea2a8a416c82d10022c163a3913c95473c4c55187490f1e3b92551cb051e251d960798f4b095a1d9440087ff0e8e1d445518f4101d603d40788e611e263874582c03321912a8e0798f4b05c63d0c5518e61234e3d1489e8ad7889e3872551c0e701d238747898077244e056c72590cf1d0d1d960798f4b01a2135c2408e6101d62b5c7a0400381e63d2c7a684ad0eca398407380eb01d23d044168e1d1e2603cc7a580d102de017440087fd0e8e04440018070905b03cc56b8f4a8ecb03cc7a58f4d095a03440418aa31d72017c0f088330eca1ff441684d708fa12047a48fe30aa614b42cd4aa381e63d2c7a684ad01a2030405f8aa31e2603bcb808e1d1e8200cc0398af98e9a201c56bc7611e9d2b5670e803301e63d2c25697929547020c0798f4b1e9a12b456a8aa302212b560798f4b01a21d0c3fe84d7090a3d142278e1d006642f2551c05d00fe3872466c2b901f3193479f40f381e603e414945798aae3a1a238cd2d0e390c4e05085790a1a11c43368b6f20ba195436b86d90d961b441518ea7119a395c1894a39834e0aa451c4a6b80462c12533cfb72c2600ba532c14f10fd14360d2850d1d4d294e11d889a949b198416d916501362e1a466c58705de23342b54a39a57650424ecc46106fa388c7ab49cf9fbe29ac88b41278f3e0cbc0d1965b27a6049a4b2d4d912c925c638a8713012e5e745f249618cda25846638b9c92cb008c59e493586063f149ee490d8dee1bc45cc4897808e45c42de466b8ace5b6a1b4c4c12389099e46294da827f09f413c813f04ce0e5c1b4866a90972cb43198b288eaf448427488c48cd7008c7e2866b15d60ef48b28a4c8cd7008c3ab86010cd60ed44258339278655aa425cfc504b2008c319938915aa221411487c520220c9c809466b95d218cc5764601957e18cc561436984ce0e5c7e2802304fa09e41b48cc314790da67e2822920221b6419e860084cf008c09f83690cd610c2114c26704524db23f5c9bf138218cc4e14757967e2d0c3198b38827f1d5c393905104f21d5c140827d072e5a7c7e296f70e4e0e8436f813e8d6b14e429a89bc84571c9c331924e827f08ac7e286b5060609d400f9259027d1ad67ea9284827f008c00f802904ce04f4928813f2ea628f2115c6b506061aa413a822b08b11d5e1b48279004653145898ada8cd71d5c1b4827d04f2008ca628adb0cd650c416a8a1b06da3f123abc02304865312218ce05166d0da6011836904f209f457883bd14a64f0c5ef4369804609f413c836927ee5eec0a7865b1f8a10c416a8a9e8863008c9fb930f029e5eec32d87030c6a2e3ca5943698dd2008c13e827904b21c1443b88470eae0e541b6836904da1fac9fb843113662ba41e1866f0ce22bb432d86b30e56151c5734431804610c4c0296ab133d10c601186e90e0a21dc42383b510960f0c337867108622b6432d86b30e56151c56944318ce219bcb558023075e067c218956a90970ed49fb8ad52d5652d23f5c02315d64af40118aeb2d56537a3abc6e90e061c1443787c104b23f141d1875715822bacb54901315ae0c9c7234757a7ee3f14374870510de1f047e68877108e21c441b82590eae196c3f58ae9157e516cb5490130cde2b5419386530bd240423f5c2590dd21c14438883710ee211c4378fcd27ee1d5c32d8fc5078619bc32991650db217a48088a3c8eaf1ba43ab80990bae0f0c2f88671081e2be43f9950316111d5e5748abf27122cd239ec703029e0e8a358c087239d1aa6960802d30fd1a9606d909721b10f867fd83e08d071a4c26c464b95465f2a324c78b0efe040c0cb86278aa616922e7c1432cc10dd607f837486cf04d41b394348aeb0e5ca0043678db64a421a7d06b0a0e141436b86d32546)) (q (ReplayFast.packedGroup 6 0x145c2878f490b8e3d342d2922d2cad171e1fb80170a5632f40858f13037a39822e2d0e11ded0556297810baf6e4742079d2f91d71006609880191e26109400b8d891e8a394494486d30dae042c51981551d7203cc70e804908a2192c7a7870d1e8e18bc297825d942229a450a40f388fa143c01c90c90e861d143b8879308260054432852d008316947a64019a6663ae400b928d1fca06c47a68ef70a5a4384011877313721dfc1db92be802f03cc78980171c3a4f7c0b693331d0d005e00b8f4b08a63d1400c8e870a2609747d180f31e2608242e08f4d0b62000c22884f31e9e3d1c1f9852b22561f943f487930fb6010420b8549214a18e4a118c7a8033005c7a580f31e2609742e08f4d0b8a056c2298f45009206c422884e900463bdc7a381dd225600643f2970729061dfc07e974b1fc2190c0cb425d802e3d2c0ad845301e63c4c2e38e87009211440118f4700325c1c12e8e5f2bc1097600b8f4b01e63c4c7fb8f4f01e63c4c0ad8f4d0eb63fc43938ff50e5e2eb47c9401981e63c4c0d88ef71e8a0fcc031825d1cc200fc04180171e96267494482171fca4ccc7a68eb92256040c00c45c781e63c4c0b091351d710b3e385829084bb09740798f13036606f474381c102b60584a878eb884bb03cc78981bd1d0e07040d980171e9636242e3914b0b7e2fc40b68e1d008e0b3c146423f89923d2200bc01701e63c4c0de8e8704ba005c0798f13037a3a1c11f81611d71190e2aa8f48847f056c0798f13226a079c0ab81530056005c0ad80f31e2607040de8e830e1e008c743823f1e8e13446c48f4f08aa053c14c85c31e9a14ac74b8c628533070438e9375093a2db211fc01701e63c4c0ad8d89047e011c2278f451e9e06f474381610a263ae40f381b32a2e44d4387815702a628cc0a7802b18c60a6488691e685333d344e68c690b2e321211fc01701e63c4c12e81bd1d0d05264828292802f190c00b93df1c39005e0798f13104e07a47a181eb1e9a079477b86431d72017c11f80171e8a398406c8083050a3d3c79d844f0a5a3d1c416803d01b23af414c8148904f190c75c823f002e3d1473080f31e26209c9ef8e1d1e9e113c43695751e8521b67a3852f0f4e017c06c808303be21b47a689871ea23e4c9bb908724d921b67a380d9010616cc41688791e921204bd3482d9ea23e4c3498b84904f03cc789838306ae3ae489983a527be058470e8e870362113c77b8f470a5e431a321c15b01e63c4c0f3964d2666000c8b4461f887a241220cc2f909921aba12ec16d1c3908fe7a08293051a08fc75c80f31e26005c7a281611d0e113c7a3852f0956018c001815b1e9e1a640118e6103623bdc0ec861f1e7e088412e948308322db423e886d01f110660118faf0bf617e4a1784270286106463782151be2032c0f596271fea428220cc70f0c4508fe00b8f450526000c0ad828d01e63c4c02681e7266610642fd85f9047e50bc830810d0c8608523c3cc6f1be1190e21385812a651066730815b01e63c4c00b8f4505263d3c9998e870076079c2278f4709563d0434c80f908fa054c014825d228503e606c90af011d005e73080171c3a17443c38744802f3984242803f01b23d3c32182851e7617bc00b8f510d2603e440087dd109a10642a28640802f3d3c3218e61050a3cec2f78485007e209c3ca87dd279e45ac00b8f490472193466648278ea6469a3d3c4af095a3d444c38f4c8c873d3c7308485081e03647a08699104e3bdc32187a709b1190e26884af095612a42568f511e8e3d247a684030cd6161c32184a4904f1a6424280d901e63c4c00187a7229a41fc26c8f491ea2129c25682611e9a3d0c3bc82ff0f0a3cfa3d3c7ff0f0f1d448d340f38f0e03ca3d2c4851c7d1e1e0ad964d0f0e05ac743478782b60414c2f8d8902b605bc70e8023020a5c1c3c38f4703f23d3447e87a508a63d2c7a785cb0b6e14ac0aa8c872a82053ca7c8cce8f4b04140ad816f1c3a008cb838585219e0554b00851a8f0f1614227851b146655423c1c02302791a0e242958d234d16760318f468af3040c75c44659c5e3bda161c1b11e25080e3c78e3881e7059475c40eba1b23872073d0c90e921e3c8894003840639840738e1d01d23c4c0b790d901e63d2c0018f470956080c73080e91e2616e40758af91e81000e1618f4501ce38741018e6101d23c4c0b780f31e9603ac7a0800307f6479c3038f4f0d3201dc3a587b31052220431f8f43029e4682161c0e701e65ffa15ec4a91e91080e0608003017e080c78989211e82039c70e82bd058621d215ec0e71c3a056c9ef816d1d0e02f42ab420381ce3874019800301e63d2c2dc90c902de1d143a487510f1e43a477b82031e8a167423e84810579080e0738e1d006643243a2875101e6469c7a540e781ce39840798f4b04063d1424280ef1e2616e40788f4101a2469c3ac880708ca1372101c2030613113c7a3420381ce398404180ef1e2603c47a0800301e63d2c06885791e8a1a0c23e84811e920ff4b94866b0aa63bdc0e8820323ba065c74380fd02063ae40b9985e840712ac03185b90f0e1e0c3be880701721e248d9830904051a0e0798f4b095603bc78980e71cc202f48e088010ffe421c3a893a31d0e1a0c004843b0a5e1d9675c81730aad1a0e0738e610b3b0344047457981de3c4c0738e6101e6) (q (ReplayFast.packedGroup 6 0x42e77b80050b62005c8e887490f1e43a49998f128157006475c8105000607b40d88f1301563d1c1f9810b090a120c7a58f491d76043c70e91bd1e9a159c0d782ad29d646e2087c1732c99042e01f8017037e38fc70e850f009102ae0d88f1300323ae4082803f000a16c400b80031b1202ac23e808f0eaa1e3c10081d703aa3d347a184cb2536433c0878381249a04b4aac91f50aca3842055c1b11e2600fc00285b1002e02ac047874f0eaa1f5c3c78201016a075c7a693312d5e3d22055c48509063d2c0858f48803300fc00285b1002e0064297852d1e8e3d3405581b11e2638e43c58751011e11f424193311e9102ae77b8005007e16c400b80ab011e1d3c3aa877d0f1e4afc71c8f13041e008c9f340ab807e005c2428f4b08a2170470e8f1310ea0ef4b934019800a00fc00b80ab0fd21d5400c91a7011e3d1c7a5847d09063d247f1855302163bdc0ec859482174cc40d88f4d1e2646f432140ab800a16c400b90070f1e438471c82c31ded00661f9803f0b62005c9ec912b08764d9c7a58f4d016a12e47a485c11ea23c4c8db82b322ba23347a04005802e0064002810b1e8a05c40be847d0922398401f81bf1c3a11440248f471d7214bc055808f0ea61d3c3ba8c5321c23d349e68ef68157001400b817d08fa05c42488e6102163d1401f81bf1c3a11447a3801900923ae429780ab01aa46fc78987e90362401c2e241bfa3a2034c8ed417d800a05c425e800309f600641268f13037e43ac24d817d0c61126e25e800309f636249b9424d82163d140028171097a000c27d824d0936116c87580190325126e0fc84511fc638742bd91bd1e9a4cc40e4425da68e37da126c691000a05c425e810b1e8a362402781c32e9a06f40db849b05663c4c38e86ad1dee07447a786a71e8202147a880e105ca385c39b868683270204318417182163d1400c81710092387401c8193003205c40248e1d0e921e3c12681f503ce3d347728f12849b001400c81710092042c22d84bf049a398470e8f45037a3c4c8de85ad1e99093600c81710092042c70e8f451e92005c8cc420385ba033a0b8ceb9000a05c4296852f1e9a3d1c2288e1d1e92042c7a28019002e466473081c3037a06dc0c68631284254ec38641719d723d240858f45000a005c0b884511e8e4d9c3f287e90ea2401c8708ef7036206dc7898e61007e03549ce41719d723d240b88e1c8327387400b807482e3042c7a28039002e466473081bd036e3c4c77b88d72191042e0028019002e015c229844d1c3a3d1c0b88eb90a5e064c7a4810b26ce39843f49007036e17120c9ce1d1e8e3ae4297825d1e9e000c1fe84bd086e13ec12690eb0c9607a40c6863082e3001402b8019000604140b8848f07fa12f444884fb086e09345df91e282e3006400281711e2611347a38f4908a638742e3852b2e5a3b920b8c10500ae05c43c1400584063d2c0c985b91e2600147a681eb000621e422e4519899e033a101cf4b032616e478980050c923d320c9c2031e8a3d2c28c93331d72064c2558f47089e1e9c1494193800a3d3428c81930a5e3d1c324c4cb2be1064e28c88271e8e19240ec8192904f00147a681eb04063d147a580170006113c2658e1d01be033c16e92f9032519267a5801700021a0c3a1864925663872324c0051e9a14640f5800310f114660028f4d00323c4c28c80490c923ae2341c7e30ee210ec00a81448a3338747a58f13000a3d341018f450a621464730453181c6005c01991d10e8a1d243a8878f011e4b2c874847d0a61146670e82139e9606dc77b81d1233900167a58019000a3ae40248e1d0a32084c78945198006001475c81712401084e0eb919c800b3d2c00b81e10a5a209c70e85190ee21a0c0a28f13000a084a413c52d1e9616cc1018f45002e113c7a38827141a05f47894519802e1462341c0170ee23b0c0c9451981be455a101cf4b0032080c7a685191e261a0c75c8049237a3872341c0e3095a16cc3418ef70206254a341c1b70d06398228cc19304063d347a585191d7214b42d980171d86401c3a497951c3a05f450645198032012428c42038006080c78981eb10da21e60be821490db080c7898f4b0a33146470e4203881e00641018eb908be0126082804902e61e0a101c2031c3a192604081d31e96006400b80232e0e041c8d186491ded080e7a585b901c6005cbca82030e9120b646a8f50904f038c2db8c530f1238e228cc017037a477c730425d802e12642478e6102163d220c9c1b11ded04c6297886d02e63ae200cc1311e9e00647a580170006209c416842b10f2113c28c825d032616e42d98f132fc63d320c9ca1f144a18e40c9914084bb3d3c00b9069118a09740658f4d0aae14b475c45199fea14644628e6490f33d3c00c8f4b002e3d1c43689f9141a134c50990eb276e0972436c52b0a5e3d348878eb8905b3d2c00b8f45251211547f18f4908fe27ec2dc85b31e263d340f584cb0b4d209e94685188e5f1cbcbc88a2c8e5f18d4a1340198262006494485188d0f3d1c321c4511c39146600b85a514163d3200cc0190006145c2268f4708a610747a785190b5212f427d86430c96589c0e78e1d0cd63bdc0f581f51e263ae406d93f28c971a447a38003019e205416e8f511f2612e434346438a5e14ac75c85c79e9a07d4b2b451988a638742268f470a32) (ReplayFast.packedGroup 6 0x3ae4040964c8447088c25cce1d002e21d2111c5651c3a004474380f901fe3ae40808ef703da00547a580d90076022c00b8003199a24a403887430e8a1f8c3a892cb1e9213142638f471e9a14ac03340f980223a1c01d801701f2387425c91d081f30dfc2278f4b06fe15cc0088e870076005c7a380f908fa136c08f87670ede1df440b82231e9a14ac2d9854a84470ff40088e870cd65ca477b855323ba4b0c78981db04463d0a26dcf4b01b215cc1bf83fd1e8e12ac07c847d0a1e15e47a78b6d09b61a647a0828527ed136e7a58f47095603640088e870076005c26d88010ffe1dac3a891a48af311f400b80030b6216e42d985351e263d343bc81eb0cd60b7410a8ef702ee03ca07ccf4b1e8e12ac2b980d900223a1c01d80170006023c07c87530eb2421c3b58807023e135c8e085b30a6a3c4c7a684410ef23d3c34c8f9305f23d022b9cf4b01b20044743803b002e3d24240808f0ea61dac08f837f002e0044743803b1e963d2424081bf1c3a03640478759100e12a426b85351d7a0c2225cc4b910e90dfe7a58f45002e004474391a70ea61dac06c8513232200543d2424d9e9603640088e870076005c1268f450a26469c3d28753002a15ca126c6911e960044743803b049a3d2424084a901f109361bf86911e960044743803b002e09347a685b3095a476456b424d86fe3d2c2bc8f130b72093456b457986fe0fec56b80111d0e00ec00b91d1037e11f47f1866b0aa608fc77b437f8d223d2c06c80111d0e00ec04580171e8e12ac07c847d09023d241fe85791e261654249866b0ac65ca477b851d0aa6169c70e823f06fd169e1fe822300962db22cacf4b1e8e12ac34880171e9a16cc8ec84db1c3a1ff46298eb929ba44d22bcc4ab00223a1c01d80f909023d2423e80d9002e16e48d988030f1e080487481d71dee19ac7a645659c3a3cec00b95c11e8114c62db824c847f004474381010e861d143be8751032e000c0ee81db1e9a3d0c263893b120a08fa25cc745209a126e1df811c887700449138e86821f00447438101002e10ec8c8810f1c390e9e0018ebb097a004474387812272126c7a0892905ee0e9a24dc0111d0e04040e88781032e154c00b80e1040216c425e85b50b4e3d32242c01705f20c147a081ff1e8510ee0088e8703a238dc7a580db19623d142d485531c5d0b460e880111d0e040475c82d11c3a036c8ac8cb10f023d140cb83818aa616a2168c0111d723a1c080801708a63d148c887670ee2484c07541ff81c207fa165c0111d0e040425b80170a5620942a985a91e8a0b0e89582bdaa8e464212dc9cd08961b4c31542138006136c3b086931e82096c7a84173802e07d40f58eb91c723c4a098d79521ce3c02085c1e700223a1c2898017041e055c7528a07029e3d3a075c4511e8d013e01c90c8802300140088e6102e6005c0758f45009e3d2c0de8f13036e3bdc0e885b101c608043c687472f2a38743c88807210e1e242e5821302163d1c098915e8217042c7f184d708fe3d22109c01701d63d140278f4b002239840de8f13036e3bdc0e880050b62038c100878d0e8e5e5470e878b0efe154c944972f00923ae2085c4af09523d440858f4882e7005c0758f45009e3d2c0088e61037a3c4c0db8ef703a200142d880e304021e343a397951c3a1e44403878908fa172c86d84d7095e3d44085cffb0c9a3d0c8e68f3e809f03ac7a280111cc206f478981b71dee074400285b1002e013c70e803901b6466a027c451000a3d1c27480eb1e8a0fcc03180111cc206f478981b71dee0744042804f000a005c0018d890146042c8b882cd25e216f479d8f3f1e9a011410d912b197a1f942878731009215e2085c2b30b62005c6c48f4101c208043c690870f2a44ac7a682d10b7a3cec16580451e7e3d3c10d919681d7004473081bd1e2606dc77b81d1000a03ac226810b02e3114c70e410b8b62005c06d82010f1a1e3c3a3810b21a63cea085ca9d0932362494b82c905a23d0479f8e7b231503ae0088e61037a3c4c0db8ef703a200142d880171e96038c100878d0e8e03ac7a5810b1e8e12ac0088e61037a3c4c00285b1002e038c2e5817d1d7205cc887410b95ae004473081bd04263c4a00cc47d092a0af426b4011800a16c400c8f45002238740858f1302e23d2c126c0d3002e474429887491e9a1e3c48e417182e23bdc0858f130022387400280d30b62005c00191d10e8a1d243a8878f04023b940ea8f4d1e86130476b88d1047f3cfc8c28f4082e3042c04580050b0251b2085c01100323d1400281b11dee042c9998eb88217005c0ec810b0b823d3476187730efe5cbc2a985550b523d22085ce1d0b623d2c7a781d90066034c00b81bf23a211f424087430e9a3d243be88072e5e154c99e920b094e3d4434984da802300647a28005002e042c0b88f4b049a3c4c0d88ef7089e3d3c7a384ab26663ae429781d902060044000928105ba3af47c9823f11d509360b88f4b000a00647a2810b011616042d8801703f2172c0e481f1089e3d1c255876502fb074c71c852f0d061e220b8c019021f114c7a2410b81b202ae2298f4a8033022c00280170006006406c80d301ae03547a58e1d1e823c4c1078209050a13947a78f3b125217bc6668a6f27ee26a200cc40f000a16046c480191d7202ac0858e1d009205cc6518a330a35)))) (q (q (ReplayFast.packedGroup 6 0x3d340878ef70076398423080031b12387408a822501ba036c7a58f411e2612f424881951e8e070416586ad2f51029e01d8e61014e02840088e870076398405384951e8a144cb9a811114c1029e26380111d0e043c77b81010076398400b800303323d140f980a30bba008470e9191196211ec3b380a70aa646a20f9c1991e8a0044743810f1dee040401d8e61002e46443b382031e2607040f9420380223a1c0878ef70202005c8c8876b03a232cc7a5822303ea0b420f9c6610ac6131c77b8011000636240e392930ef207ac2e182a31e7e47347a188d523ca092a0ccc4c7021e00ec7308011000636243cb8493038e4a4c0f585c30b590446087803b1cc20044743800303e60444289819883e7043c01d8e6100223a1c001804303333d1424a92bb0f2d04460088e87021e3bdc0808017273e04420aec95d076504460888553074a0044743810f1dee04040cc4111874a131c0878ef7007639840088e87002e000c99f8f450086144c0ae8f1302221de20aec101273e44e2088c0111d0e00ec73084c7267e3d1428980432c8e0e940878ef70202005c00182dd055a3cfc08f876721324734101829d1e86085c10d82b311aa3cec49b9418821f043c7a5803b1cc204447a684c70ace4cfc7a280111d0e144c02181f31d7206cc78985b902b9080e16e83a5055a0a7c79f41f382223d340f88567098e00ec73080110006043482181b303e64814b18924d2c5107ce01d8e6102223d340d98f130ace410c08684c7267e3d140f88003019e043c7a5804703e611f424b8203055a30ac46a93d484070044743851300860fc420184131e8e1f7440091c083e700ec730804702223d342b39043021a07c42ee85e3115104460878f4b0076398423080111d0e005c2d9822503663c4c0eb823f01c608043c687890f221dd44098807225a3ae40f6810d02223d1424a8feb040613142ce81f28407000c12680ce8223038c2d9801703ae08043c888070f1a204c3b5878908c2004474380031c6a3fac005800d03e6080c08842259c3a037c08a410f844a15a46c4800300763984087962700063aec1128d89000600ec730810f1e9a124423081b32bc23c4c0eb823f049a387406d8114849b0b7402385dd005e0acc151821720ba3cfc14d95df090908fe2da80111d0e005c1f883fd08063d147a385130a563402112cd89000600ec730810f1e9a124425e80111d0e005c99f8fe308f606cc7a28f4707e2499c789410f8922159c0f8866b005600842f381af0146198492285bd213900ee008808b00763c4c1128f4d021e3bdc90a93cc821f00ec78982251e9a004474380f90202074416881f504461dac71a810f1e8a1e2c2d4877f2305088e3c683a68077004474380170076387406991d104463bdc658823f01f20e047a24223807611841118f4d0ace3f9407c403b8076114407c403b9e8e0044743801701f2114c7a28f4f0a2600ec75c8177049a3d34295912b0fca1fa482687db272e153477b814f2c8909360bb8e5e80773d1c1f980111d0e144c031803b0106005c00180ff0a5e09347a681eb057a46fc9f680b51f2658fc39a8fc90ee61dec79f8793102e086c20b90a50a9909368969009225508962308223002e03540eb85b501f20804229878d1e8a421c89580ea844738740698114832b12442288e1d01ba0b3c7a041159e9200447438e1d006a017400b81151e9616cc256807123b21d0c3a487db03e6065422f41f390461f8c25685b31e92005c26284c91e8e3d44295869324da184433880670a9e19cc382859907f23d848104195822a3d2c2d98e1d095a005c0088e87006a01c43a6880709ae11f499e8553029338747a580111d0e005c01a80710e861dc48968eb9023a1d3440385b3095a11741098f4e823b004474381e703da119478941158b1200447438e1d006a005c00184bd022a047427d80710e861f8c3b887ef225a3ae40a4844d1e8e39ec7a7852b0c9611040e781f31f261d7c7a1864d05d1052625e800309f6004474380171e8a144c8958f471fc648e40a48f13031e16d44ff41498d22000c35782dd0d0a3d4425d867b0e3e05247a1411d80223a1c01a8017023904560088e871c3a00d400b8115023b11f424881bf1cc104562d884bd0b1200447438e1d006a005c00180710e861d243f1877110461f6c8968eb9022a3d14289912b0aa23d1c7f184032e06154c7a785e1029e4a6c77b825b139a38bc83a955104163c4a08ac5b11c3a16a42a9858900223a1c01a801700063d3c2268f471cf614ac9be859b1ea2078c8a88f4280db0b04172869520f1005600a8e1d08a603e200ac0f900223a1c01d8017000601b40df91d110ea11f43a1874505661f8c3be904d2da63d0400a8ef702024e5c08e850f06820894b7681150bf600447438101000624dc97382f3074a194475d81cf032900567a082b300223a1c00b8223049a3d4449b844d1e8e4a7c1f8801527525fe2126c0030229088e7a082b300b2004474380171ed608842fd85f90936004474380fd01fe25f475c865103da0a5a07cc4db0526136c25c82b31c3a0dfc111805900223a1c07c81011dee03fc75c800b01fa09347a580d90076005c00181bf23a211f424087471e920ff44be866b04423d3479f84ad0a623c4c20c91811ea23d0c0f186b08447088c26dc0111d0e03e40808ef701fe) (q (ReplayFast.packedGroup 6 0x79c0538e610153595c07c40a780163c4c7a3852b1e9a00ec0d981c10ae21692033c00b1e2600040f380111b12083c2c085c10b86055c0a980f908ae28cc0158e610a3a4dd4b5a849d086d011e0058f130002079c7a380111b1205dc0ab8153146600ac89a93e50a563d342e18e5f08aa03e414c8e6080033d1c75c852f000200ec7a48f4726ce00ec7a483f709625fcc3f2401980763d2400b97950e8600563eb917480033ae401d8f491e8e00047a284831cc2004474380ff00763d24258800b1e26005c0d98ef703b214bc8c886830ecd000675c80011e963d1c00a8e6102e200ec7a4801702a9005675c80011e9611f401d8f491e8e12c40058f1300223a1c00b8d8903663bdc0ec80151e82114c70e803501ba14bc03886830e8500560e0805322e21ab42df954f08a6062a000c47d00223a1c07f803b1e923d1c1fb806300163c4c04480170006120423f8e611e8a1e5c0d98ef703b200540728f41058e0b3479f8f3b0a5e000410d8734802b07640088e8701fe3d1c0058f1300763d2400a87730eea1dfc120819705ba15547a681eb11de133c7a882e505d63d041638f3e802b07640088e871e8e005c297963e8017002c00c8f4b0b6e038c01d8f490966004474380151e8a010c1fa847f09ae20043ee8940802b011c7a3801900163d2c2db81d700223a1c22780151c39011e00c800b1e96075c01d8f49002e0fdc29580670fd21e3c8d1401980763d2404480471e8a002c25981d7014e006470e80111d0e144c1fa801708a232f47a340a7801602a40538e1d08a202d2053c0a905ba002c05380ab016b14ac7a340ab80223a1c00184bf225a3ae4067803b1e9207b4b5e811c815302a40558e1d00223a1c0238f450086002c00b80710e921f6c2da92b0815700ec7a480471e8a0fd400580111d0e005c22892671e8d029e80387490875011e00581d700223a1c2da8171002b00d4073400b80763d2400584b109523d1c7a58015089a3d1200acf4d00763d2400584b51ea2004474380151c3a00d486487490f1e1d143c980b5094e000c28983f50826118c7178ef703e21214067401580763d2400584b11e8e12a40c7400b814e3d4400a8f4303aa3d3401d8f490112004474380030016387401a80db219202ac3a2874905c60ba43a8878f1e823f240ca817303e239842dc8ef7058e3d2c6588a9d1e89002e0538f51002a3d0c7a6803b1e9200447438003008e002c08682e305d23d047e4828503e23cec77b810101aa114c7a78f450bde0fd471a84170fc21dba06ac0111d0e3d340538f51000600547a18047001604341748fc903e23bdc08081f51d72075400b8f4b0b7232cc0be83091e89002e01d8f4900223a1c00580631e8e03547a5844f1e8a144c23f813081ab018c07540479e9a133c0fc80111d0e005c6c480e301aa03847a58e611e82011c14b86ab22e207d47a782850312114c44b8f3b0c0a3d1497e85ef08d2144c500410d814e3d4400a8f4303aa00ec7a480890eba1d444198789032a398484487dd002e07fc8d18f411e96114c7a7810d1e8906560ea80111d0e005c07c916703fe0acc8ae8f408157017405540a7802a3d0c17881d500763d2404480111d0e029c70e805d006a036c055c8632191029e0538f45002a3d0c178844f1e8e018c05581d500763d24044801720b1029e00a8f4305e2075401d8f4901120044743851300323874053800b00c63d1c098847f031f11447a5413180763d241fa80111d0e010c00b84130fbe1db408f40a780763d2404480151e86075417880191c3a029c07180d501c23d2c7308f411e9e04343ec87e32ffa03aa086c03b1e920fd40088e870a26010c20b84130bde11f43858f3a814f00ec7a4808903aa0bc400c8e1d07ea004474385130086005c844875d245e1dac3ee908b0f12104c23e84831cc2011c2ee82b303fe46447a0801325e241f479f401980ba036c431804e802b3d340fc803b1e92004400181f70032130448c8f3f002a3d141fa80a71c3a063c02e80db009e1d0c3a387d711aa3d44358942503a2074c2a98ef71d72410c086924d23a9029e7a68003014e20b2088c1011ded029e00a8f4d03ee000c00c84c1123223447a08f3f05d63d147a7869501d65ff430594e2802b00640b880db00223a1c01a8f4d03ee000c00c84c1123243243a28751014e39840468ccd002a3d3a053c745209a1d0c84c80111d0e00d40fb80030982246479f8017153a23541b482b31ea20b7483e829d0026432a00ccf4d00763d240088e87002e000c7a580f901c616e473088d51ea2029c70e8035026243248ec8f450e861d3434b80532132201c7a0801901464bc438582b31e7e3cec10d907c814f3d2c0018f4d11aa3d4407180a71e8e00ec7a483f702223d3a08ac47f1c0d0446349929f210e20048d940a7800623547a881f700763d2426580cf05ee3d0434b8b77014d043e4408ca50f55042e00186990d263d048e18f508077044408a803b014f113c7a2403b822a100c262810f1dee029c7a681dd00223a1c080803b1cc2005c20785132322545c3b3876f0ee21df440b912d032e3ae42a9847b09223d2c2d98cb30a963c4c2cb810b18e504560538f4d1e8e14ac73d811100223a1c0878ef7020200ec730801705863d1424a84531e9616cc41285531e9e482c7c9862d142257fc6494111814e) (ReplayFast.packedGroup 6 0x54a44378fcd16620654977418996622b9c0c48b2d032e4e2497781951579065e5988189165a19c43788883110a221c41b88450e7e065c0cc8b29283e0f0c34e823304b20c1c1cb828c833357a4524419795ce2cc40c48b2d032e007455e81991652221c39f86710c0e292412181c1085e107c4a2869d28fa0fb450d81a312ba10f48bb8ead1e710706a188a4883330f24443873f110620dc524908f25d23914119840f156a2bda0cbcb3103122cb43388ae72a822af49c48883110a221c41b88450e7e0f2c59485d725d21a6c9c5840f09a24d320caca4907825aac87c418f876a05520c4c727149229648498b110d6a00720bec6f70ce20f2442e4177a49a4d5a0aac02302a905ce974883710be20d47e6867125de180ca2493892d8e1a720aac15515a505c61cf836682ab0eec5d1414b8ce218dca854131829e010c098814b12c9054e4d58a5102362a2a0a5c11b0e5d04c60a78c7c816b008c59240ab80465ed403140a98046219a04ac3bb00cf008c031c06302e6018c05a89c3138e0f2caa089bf135e26cc1e48095137a02ac4da84250f92019c36984d1203e081c050899e812b018c1e580a90129018e4e38131136a054c4df8063029627120a9c9b327ee09244cf413188fa04c40a980a98afe56ac27491211382162405489bf0cd237fc2138359050e1c3a054c0b51386271ca248883106e3f0405492e8826327140318131137d02d60aa817102ee054c03180b5138905c60aa817d02e202540a9417d82aa27140318177937e05c64ef815282ab271c0aa817102e727140318911137d05c64da83cb137e052e04a814a82ab420c4e28063084626fa0a9c9b70d6a26e20a5c9b9137a018c4e28535136e02ac4e181498e4e4142055c063138a26f426980672e1e0f0480c89c113660f141e489b10aea26ba04ac9b3137e271c4da89b92b56270404a89b7014e270c3e5899e814f10442eb863325d220dc4214095937e27044e38729012a270c3f58671015502564a38667133d019e4dc90a9111220c437985b12e1e16ec1e589bf203227044d983ed0d3e19bc04a406380c6271c381806730090256c0288f9133d019e4e289b300ce02544da80a7138218d48b9887f082216244db94030291029e15489c510565dbc4e1866f0c72029a0a4c9c50c6a57f443f4095813202540a78e7314ca26ec856866f0b1a21bc47c9245137a3f344e086cb13ae4bbc4e14131a3ee26d208ed7b1136d04564f283bb13690446b2585fe821b3e4c556410b8e3a1b3c1d640f985422582079c023158503ae83a88f881cf114c87640e3972a18cc5c640bf962e02fc29b8b08817f2c5c05f853b165902fe05f91ef0f52278a06ac1072cd902fe5a189150e0602fc06a8b23215a21bc7e68aed162e38f42cb84e915b221fc1e0842081ab14142868bd7290e224205fcb41029e108c04c8b34816b15fc33288b081574e4405391551382175c37880670e4639d4441888509a220dc42285f10c2a02a6207934c80cf0f041e48066814f27141ef95d10782019e1e289af2d5626c2031c99f1365011e37588410c2d0086016802104ad010ebdd84308083026c16b403b9c5a1874797401d97fa008c9d7401998ba283c2a18c90802f337421f4015899a130c22a40118dd62432005c1792a9d000e05f82f92f010006001801700223a1c01d8f4900163c4c00080151c3a00d400c8f45089a0fec7a580df00e21d14826801d08fa120473087970382014c0d98ef70202047c28784370086090c7a68a670081010e00c8f45000211347a5803b1e9200742408e6100163c4c0d98ef7002a387406f8555029101060058f13003a11f400c8f45000211347a5803b1e92120473083fb00a6005c00a8e1d00223a1c01a80df00e21d1482681b31dee040408f850f086e4dd43a688071e9e12a400181eb0996170c067821320160b7429a80f2803b005c00a8e1d00223a1c01a800100323d142268f4b01be01c43a6880700763d242548f4f00163c4c26b84d90b663d340f5810a8033004474380151c3a00d400b8bcb00223a1c2898017002a387401d8f4907ea00d40058f130f26413420984831cc206cc0889190802b000422780191e9600ec7a480111d0e3d1402183f508fe144c20980150fb10066228800180163c4c0088e87002e000400c801d008205dc2298f452a2e144c4fe40419c3a00447438035003200ec7a48f47002e5ee200ec0191e8e00ec7a480111d0e005c7a593670fda1d3400e92b51c39007601d8f4900323d1c9b3908710021fa43ed87e50f261fc40058f13003a16c40088e8701f239840d981c11e9600041fb84b1002e1cec08a854b0a9e3d142878f4f0ec2053c7a09137050a119c9fb802b1ebd00760058f131e96000402080df0039010601d8f4900323d1c9b387ed0e9a002c789800100223a1c00b92a9003b44d470e4019808e38740058f1300023d1c2958f4d00820074c2f820f00163c4c00081e70152595c7308f4b00a600647a24041808e3d1c2958f4d00ce002c789800103ce00ec031932f253601042bd8570808314ac020406380163c4c00081e70006011c7a3852b1e9a019c10a8e1d00223a1c01a803b1e920fdc0318089002e052c05380a91cc206cc77b81012cae3d2c22b80df07fe01c4449802e8153002c789800103ce02a2053cf470a563d340058f130002))) (q (ReplayFast.packedGroup 6 0x3c3477c82c70c9a3bf478886951e1d11d689889a52cb1102647983b7074f008c45f41bb9472088a089c47f0e26044c0dd81a1034a025c04d88910ca2195c1538fc9113506ee23f87270142022404181bb044609443fa849506f748dc1d3425184a209ce48b83b511f5094640c80850112156c24241bb8226026c0d1815591220df2089c113279a026c529815508fe044caf482330e4e06dc0dd809b01420dec242808504a2247c47f896b12b60f14a83425187863f8c164872722621c4c36f8251113a1bec2f08aa905621152128c23304a209cc1d3c48312110dee05083c3036e06ec04b809b033e068c07588a900de2274bdf801b247e5aac1bd891f121209cc497437b86f60eec46d437b867e09cc1dd88c0867f02144748943201a25aa139c0890106175c3fd8411129624f4139893e82ab11fcaf48727012e028448d893312f626044ba833f12d20ed40aa819f01d622741398956867f246c0d3818e822711fc3938713035e044c111c18f123506be04b809b014228e40cf81a305524f0c07583c31122390a089c47f27ee4f3439391310e2606cc04b809b0142021c0d781132df2416c1d3889b1fc6410c23d838b019a13242f0837b113a09d47ae86b91e2e16dc7b441af8e4e1c4c01585e7040611e423a8409035e0cfc393864d0e26080c2f38f7104450cfe06487270e261b7c9ea93dd0df60cfcb9943a7812e02841d3905d034211dc83a8fe6822706cc0dd809b0dbe0a9c163864f005e3f4c08986dd0dfa1bec38396c2892b249c249c3b51205121648383b5125d120e1da88f488ff06ec36f929288df008c9fe88d288cb008c46c4463804628ea21ac2a90cc2228c7ab93290ca9087636b85090a0a141c1e18adf14b600ba012c025043a10d40128099080214ec29f8a790f5227b222bcb9f087f0edc21dc02315c510d6012821d004a302c04c840114ea1ea42a389e8804b10ec012843180462922012c43f086a068c21d8431004a0b0a21fc43b086210d422b843f0b0a026427c9532887f0aa421f443b8a7610ea22bc5850272313421686db2a06546a21fc3b3087e1b6c626443f87660cec4ce443b880210ec0119572887710c404c87030f520a7c97583bb2a3910d6218809908021c0c21a83b514c61ea414f92eb07762b3a21ac3b50a760552219c3b500460eec5654431886218e431a8433086a14dc2114435886a008cae7443588660ed42a08154886710cc21a83bb0a6e10ec2a08c928867100400e853b086510ee41588cb017d10ce62f8c6110562a1a218c023077606241dd95230e0a21bc7e6854115fe2adca7e8b0c885f18e401183bb017d0af61dd82bc884f0eec0118ac08847008ca1e4417876a0eec20b4421876a2eba20cc63905e5105e57e88cb176d02ee05d8925034e27840ae440180460acc1df946103110ffe2c3865f300e129404e8cd087f31c6c70a43f3a1860b6a1efc0232efd0f0e01683a78cc217a4153838a874700bc4ae9764873f51e40c4438b8ca639dc32b435587160d521cccd210e390e060f5851886ff56b48e48cac86f3132c43543678bbe07221acceaf02de380a1aace0902de3ad2184c7f30d82145200ac0151d650be6bfc903685e7008c11242f180460622174c2e90046010ca3589650c66008c70042eb972218e41aa42e985d20bac64e863719350bae29f82d085d3008c0218639235d0b76174863905ba2e42174c2e906aa050464d42e98c6a18dc1aa82dd82823272168c72f146228a4167c63912c90b3670d81671d6d0b2e3938667292d0b0e1dd8188857b008c583421b85be086c96642ad83462eac448865f132a4ca4329429f80460e8a14ec83708222ee4858429b829e1c1214cc02330090a16361887084e7140c2cb90192892220c41b881b07324ba212dc729048906fe01981be83ff07540ff4255ab561d5a126c0d9259509263308eb08487161421942418c721a6a012c585004908fe2f28272845708ec1bc4225817e2d02111c46f27e9084e33089dc840f2a0420042038bce3162034c03700d208320cac243032907e60a790ac83e70aa4367951317c107760dd8f6683af0e847954199849208aa0cbcb8319920f2461241958bb60df4718825523610626a3e819915ee075c00e8195165210440c48b2b0bc22924330819715ce49141be8b310cde1a34230831d157a2f84a2d833d0676220c3fb848b090e022c2688f6714320a147188f7718b211620ecd24d2d55075e524866103122cac2f0819903b21bec0eb90530136267401682a70cae11ec51c947c83b3292433091fb032e1cb20ebca490cc2016c4ce82a72a0907065ec945a833306640c48b2b14922d2ca3e4199832e292418e947c832f29240c48b2b105651f20cac189165609945244189831206540a79541165d06560c48a4928fa065c59781950332212c33396dd163906560c4947d15ce2af4598941d110a203c3e28197165e0f2437b8199032a018c588902502821b141ae860f0a65065e52486370c6a2cb415490ff1651065652c884a8313181c5738b3103122cbca94886f1f9a065455e945b283a19bc2c4818f1492198415492212d4a4914594843d0dae026492d824a832b29240cb8b2d0cce06245978b3115ce0654739866f031e292419a82a9244249149308b290dae1b2c36890a504660b640d1809b1129065e3038189165e) (q (ReplayFast.packedGroup 6 0x836aa0808482971194601814b0ce2301a0a5c085041a301c042835708ca300c485829b1ce621dc1e0873f08460e9419a814b248629ca0a5d45103c6052ca8482e3061a12b4087c10f07a50836aa08c04808f19c431985d706ae0a6c0239451029642947398877041a211c39f879b2716542425580e506b9021604280232bd25392042c02317fe02146028c0708fe30042328c030c722d5c377870510de3f3457083bf14e60b3443990390cde23e45a342cd97fe0214602846518060efc5398c0708fe300431c8b570dde1c1443b873f059a1a6c33788f917250b362c48085180a2ffc2328c03077e2d5c1948c070c721bbc382886f0f8202645f580251216134425684d52bfe279c166902517f10b361e783d10e3e0b34496447f88ca300c31c8b570dde1c144378fcd10ee1cfc485950928924bbc0a584ad01ca078c1e78023059a52f457044759f5a16d47974085810a3004ad586fb2aee279c241801c810b301c5fc8b5700462b841948465180619c45ff86330bae1bdc0428fc10a4a4462042c43900462b842328c0317fe18cc5ab890b077e29cc042840f08b6115403d84d1203241242c48597105e2d1a232c46f063e11fc6028475090a57a45ff8465004a08cc88e448588fe301423a93b488ff11d423f44838a7a2fe2232c47508ca0094602847f803a29645fc853d13cd119623294b11809119623290a5180111d63e5846f80465572232c02315c24e6c41594a28173075417181ff0f1e02e2204d5990dfe0f641eb81a7238e0abc13896d1311a1a2c44f8ec7078d0f1613894ad21f50cfe5368aca8537008c0a790ad05361bb458d83bb188501e62c0807915222a92087c7cf067d0036006810e84c7003413143a7801a4dda1cdc00d21c50dee006910686bb003497a40b9801a02e21a6c00d10650cfe0068762865b00347e742cd801a410215dc4cf078d09cebb6896484a33b7461e4171887a0f1a09ac171026a5f42103c0232abd07e6019932a83e751dc56841c3983a2c8a0ddcc2100462c9a0cac19505760b046cd41959ade0ae46b8417383ce26620aec357053d05166fa834d2329044e07a892881630b443c3879d040e18cc4b240af815e3dd434c8f9a815f1a4c34a8f6e815b3e743078f8e814b00942d88200811313044ed40879406327a042c00d02e5020e33181a7124a176c08885cf02b9003e166816502de382a006c083010a21c4006829b0dda07e44b3400d801e003419f95e91169003e0e1800f010a003419f81131106516c337922104a1003619f800d0106070c007808510e21bbc3828637113a18e40898883115e23e4a55898a801b0034007c1c300460222006c113010a220c43887c30106070c3778705010e0f24a2d941d0cde003430681952a5648841de832c801b02140e187d30f860294007800d016202b4057867910aa1f443ba879b0f6a097c1ae852d028a05949d683ee832b020c04288710dde1c143e194990c1a54ac0f94087810602144388087113a52644c5811327ee445c0ca8273077e22d2043c99b0386044c41581ba810b008c042808681130eec45c408583860eec1bd881b010a022451c88c726de23221c9c65f08da31b4328437b83860cfc128c02304a10cfe1de81c284a30eec45341f38046233a0e1c3a7280a070c0f9892701060cfc4378fcd125e1024b5583c11ce64bbc128433f81060dec0e1c3a7280a0d040e1891f281e50220e1c08311c21bbc0f98927010a022431c870510e2206c0e18a39122e1574281891283e7008c45f83bf11560cfc1c98023117e1cac2c0929303e650221c9c023117e0cfc39585810cb60efc4559293146e1b2c18f81c322fa3d9c921809724990dee0fc892e867f246c041833f123e009420088ab004622fc1db88f3066a28e4921892f122e0f042c68a64867f0e9c1db88f3281e5012196c023114d09ce01188da84a32f6444e408381060944232425382520e8a128c083077624aa041c46f0105088e08d801c8107008c0418223077a50144534223810622ac01183bf117d070e47983b7117d06ee1de88b48107044c04181bb0552332c7118e5c83773d9c1548e5d033e29ba0d0c661034a22440d0802d065a0e6a089c023010f502c45f83b51175020e08980a1010a022404387270cce424c93e96dd038606ec111940f010624cc48489310ab616344108889283a0bf4471408384a20214044808304a625a400e923308224992129c253122e0eec93188c884a7021404480830ab6163440f88210ff222242458411121e5074930833511c909464ba891f067e0e4c1dd88ce844702140448083125e25cc49c89512466207c3fc848b0776103c20888db04a6262a0ddc485010e199cb6e822304e61c9c04280890ab616344108889037623cc1db902f117e4a5447041bb810a02242ad8821111216341da941d29622372043c113014206ec1e280870446022404182510fea0dea043c113012e026c043891b24c20cbc1614087810a021c93086611eae0aa436c833d22624f5477c83b117c6235477685b71df50f16042808912f6249c4cd896f092a156c2c688211112507447682fd866a49820ddc113037602842bd847505fa249c51c849285fb02840428087147210241e2847f1df23c1416482c705fa59f4526447f89a6120a1e2c0a108fe134c49c83c511e911fe0428089010e) (ReplayFast.packedGroup 6 0xe40018db501ba05b403887450ea21b2c38b82b301fa5c0c6f292171a260b2432b40fd80065e8c67e8db501ba111c3b480fd1eed047622d8cfd02da5e8c28986e30dca047214bc3bb021d087e36586c92a7d08060018d1f06ae0dcc0e88d1a83331b8437183fd091e10da0b4c19900061b8438b86e519de36ec100821f1b8a5ba42268dbd02d2181c305914f1b8e0a5cbd2864d05ad0a5e1598cef0006369c06e86cb0e2e36fc32b82c91a1600cc633853910e905a66dd844d1b7a000c6d380dd0e321b8438886e30e2e1b940b497f907fa36fc768971f07321fb4a41874d02b601da0b4c0031b4e03746dd848f02d24c1c6df420180060a4a0e8c2e12c36486a0ccc19900061c6437087110dc61c5c3728da719de371c17280390526371410f8695243a5bbc3a182b30fc6506462897fd1a160e646de82b9097e367417d851302da1764502419991e2000c14983030c4a3a3a0b4cdbb0932342a0afc039006e35da03ccc6b071d000e03c819900060a240b4815f19ca0744b26820083a3000c144815f0332339403c81692e8a0744100c16519c5057e03c8199000605a4100815f03a2059c698415f8e32345c0e3815f2c9a34c2100c0790332000c0b7816883a31c6437186e52c9a30da0b4c28901e212946b58cfd041616c401b93a726f235140e8964d1aa503c636f80ab014b053c8bc400383321b7c03c86e11b8a357400181cf01e233bc06d8169015643640a787490f1e0294549820082d333bc6ae87190e221b8c38b86e5096a05a40f68c37073103c66e286cb0d9209fc00080f11b7a183c31786df0dc6157a078c7190e221b7c371845126b5000e36f80791b8a066400182c7052e03c413f800105ba259425583d485bb01e40cc8dc500060b1c14b86e10d961c4438b814f02ae594469c912702660b72163c0790dc21c4436f82d106360c8c726400383321b7c37280791aba37143648717000633bc14b80db0156435c0a7874902ae414c3c78d3914de267c84a400380061b2c364827f2b22449a14bcd5d0e321c4438b8cef096a05a42ab83988333066416382968957183c3068dbd099a371a1eac4b9019d0b1e38c86c90d9e1b340f481eb03ce07941c38dc30ada082426b42978d961c5cb2886df00f206646e280f50dc21b2438880cf0266414c174419981ea01e436586c90d9e1c4436f871704fa0a7c0cc82092ca20a5c475419981ea1b243678e4f2cf206640f4838c852f04cc829832527ba2ac483382c684171b7c3718630829b33f442b8d128267032c060864680f301e406580c1019a1b2c38b813320520a5c2554133819603043658717098a3d6203cc6cb0e2e0534bb98993026605344c980810e321b2c36486cf0e221c5c18b8a6f0416272c86a81f503e206340c3827d050601e40e4812324064bc4017959327b9053636f86e5029a29bc26a94c50dc21b9436694b5151e28f41ea802489ab053453786e10dca13642d684d509b70094a5a44d9829a29bc1e244d5872a370a0a6c7190d921b3c36f86cd019213541ca887b029a37141c3814f03ee1a245c08dc289ab02f4064808102b61c6436684d504fa0a0c26c890523c607dc0f7856d09ae07dc0f781cf1ad2350c67d8d5121b2040c8bd44d982b61b8437184d9004a31aa26cc4d90d9e1b7c37284db2cba2b6a26dc6cf0dbe373c67d8d951afe2d4c01b8219075e01d494d87431a86418c10244d98d9a1624b1384d78dc21b7c26d44d5817a032438c86e10dbe1b3426b81e912423f1c2b684db09a9135e04084d709b1135637086cf0dbe36e46e1965d09a9136e5c08025024913666dc86e10d9e1b7c0c681ed075e135226bc081267112d625a8d3880071b2c36480cd000513565a9802514bd101637086df080a30c225cc6cb0e2e594225accef02c63572255cebb0ca112966c082831b890f1637286df29890b1e18f86610d9e490c36586c90dc61b9436684a5058e520c25584b5078a09f413880cb16f20e1c7de9043213611ea25ac6cf0e321b2437186e5071a041425a955689571b243678209078a155c1c643c58d921b3c13e8557070d0b1e252831f0cc21b2cb2887190dc21c4436f86e30dca0f1447584ab27ba0b1c0e584b504fa0e640988dc4896b1b2436788de89571b2482943c5863e198436596510e321b3c90a81c7058e0f149ee44a5841e1c6436486cf0e220e541c38385029a2a0c83985d285470a8cb28914882fb18cc0be449d812e026cb558335249a498466581a311210c6618c8cda81af035c160830e8937008c88d433b86764b2219fc023067e0eec73844978046534a24ad521077e512a249c023296901f603e9278890b52d45cb8a9e89071604949447f87760892237c02307a751bc58f43498da21b549e182a92fd2332c53742f980420be2116cc4104590b36a0c8c51000d093e2e789ce8353009c1868143859a226208bc1170cc61c9c0a14199abe61aba0a1d24f05063fc208bc727203e1b442b08663249e093c7f88a59296206648b183cb272a21f41e981a9022e050c1a441178e4e407c36a86d314b252c4205811687a706641e8c3dd009658aa1e7c5db23623c1a186cc0f00462c52166ccbf17a9043e0118ae108ca300c042820d180a0a6c43b873f029e0d5c48583b7287a301c166950b0d3639cc43982e301ca12b40f1810e859b11bc0a58bd91801))))) (q (q (q (ReplayFast.packedGroup 6 0x3a3a071c6cb0e2e0bec3294095800e080200ac6cb0e2e025467e8015000e038c0018db51b02037401b80730e861d143b890630ea25eb46cb825f060236040018db5029a03b48a28d12829b0da48f1893b1dae37b46a283551d86354a071c007029a11340af8cfd000636d406e80730e8a1ce43a190990c0e00546c080031b6a0b9c1478fc51c92368c10b82b501c505360038607002a116c6c080031b6a1c5c173828f1f8a392418082d51b4600a489d8853153a0ad4c33847d03d20d540a640d78d961c5c04ac4bd0986194200ac0071b0233f406b8ddf006e005406b860700061b2c36482571b6a374431794cb01ba0b8c04a830300e6088407b87431bda1f8c3bc971f1bc9095e06b845a8443078c12b4075800601cc864807501a6356c0b681bd1a3d035e00a8007000633f46da8d811ba200dc226828f088609bcb628d6b11ce088200ac0d7000e37b46e881e319fa360401b80031b6a0b8c06e82571bbe1134110801504bf43c46d14257896e0e6a11bc00301ba034c6d681bd0a56144468f4221800633f46da8d811ba237b46f780dd006e0b8c0f184bb0735087e646809081a7000c06e80d31a110806001828e81c708dc10d40d78982001c00180e302be375c67e8db51b02037406b80f70b8213ec23e80730e8a1d443c980911a2644c46f283f508261c6438887170a2605a60de847081af000c6da8cfd000e360406e80e302be35ac039874b0f660a3c0018db51ba20fac17186cf27d241dc06b8da30566344c17d8fdd01da02241d7415f82be33cc0228ce6824306f4681411d846a2bba071c44d000e000c67e8db51b0237446ef80dd006e025447385c10f7a01cc23e84990e8a344c3a88090812b33f401b80031b6a0b8c6b581d5012a12c46f297a520f6344a04accfd000636d406e839a8043363cbfd400782d2001c13c86c90d960164226862f03321b2c38b8e6f0ca1001e0b486e10d961b2436786e30e2e008404a8007023204741e08121072a038c10082eb16e218ac829868d030e0ebc29b8b4884030084071809502d20e54090811d0782001c08c86e10d961b24367845b097e0804315868d030e0ebc52f8b8b0049061e94d926b030d080636f83c10dc21b3c372804319720f3419592430909038e010845b097e02540b483950242047400381190dc21b7c372820112ca038c02184050dbe18cca3440e38dc21b7c071420187821c6436586c90d9e1c4436f87170c562d4c08583af05fe4a6c4c18186824309e40b4411d82d209e404a8169023a1c641ca8cd8823b001c04a8021023a04646c68d8b04421b2c3648200823b001c04a8121023a34ea090c007012a056c0108003024236a46788dc900ee1d0c3b89063043e0886289914e843f046436586c90c0e18ac8368d9f030e0bfc89680f70702373a100ca2b0c5504860038095023b0464365871708b6061c25f80f704c2004e49d8652800f001c38b845b040640da003c09502b600840b480030e321b8436586c90e221b7c37182790c56001c0ba817f002633b469b8d5b1b0e036c9d58da9023a17341008db2802702540b4802104f2001c0bf81750d961b24315860702b61c6437087110dbe1b8c0098ce319ca048408e85cd19f6080665480790b6a14b431c8c96824333946748ce300061b2436786df0dc60e346788aa106b60d94087853716c9047638c8711060a07dc1ce82ba802702540b4821f088e09e4003817f02ea015436586c90c56181c0ad80dd00ee1d0c3a4874b2132418c3c787b3023a04840098221024600ba009c0dd00061c5c16b8d851a6a3564076979b2756074c0098d9f1ee623542968da082430acc16f906d061e0fb46ab411d81ba05fc0ba805502b61b8436f86e30dca095c7b582172f3634cc6ab8d851c720b7c2d8825d056e5842003c6cb0d9218ac303815b00061b843728ce11a3e348c68d921d05c21d0c3a290630ea241b412f8d1d042e001c166864d2332349a003c0031a3e0acc1648007242e193469340fd9a4a183c68d4095804205a437086cf0dbe1b8c22d84bf01e2025467980fd19c2144c2888161277e14fc671964d114a13a463c8cf1075e588462b40fd80061c6437086c90d9e1b7c371871704f237d40a28105020e338c4c6816519ca06f416b893b071a0a7a04ac0f100061b84371816701fa09e46fa8145020a0acc69b8d3305c2025207ec0f102de05b40b387190dc21b7c37186cd1a46345468b803903ce03f431886232c9a3e1c2e0856d040234ac319873281fb053c0ab4095812a1ebc3a38077243a059c69e409581ba1b2436786df06221a5414f814f071a02ac0b3816f1a8e3ba4698402182d2000c38c86e10e221b8c38b845b2f4633f46da803901ba008423882791b2e0b8490d87430e8a1d2c3a887b301fa37d40a28105056635141878167012903f63b8906301fa000c6da81751a8a09e46cb817f1ad6216c1ab80dd02b64eac6e881d305c2017408e90e11aa606dc8538d13230a368a08ec52d2e0637b46f2918f245e37ba07ec0031b6a05d46a282791b2e05fc6b5885b06ae03740ad93ab1ba20b8436586c90c0e18ac12f801310ca14b48c78dec8043116c67e80031b6a0374bd1803902d21b8437186e50a2605b403887430e8a418c826811d01fa00841ca8279206e365c042860705c2097c00983bb024103f622d8cfd2f46) (q (ReplayFast.packedGroup 6 0x1b8c38b86e500c23f14173839506e6037c021809501a604c416882db01e21a640718c3b1a3235d41f581bd1aa903c60018d1f1a6e06f40b18d5a81c7615c3a587b30d32023206fc003000e5ebc02e8db51b0237446a2803705c6077c1bd8def0c9a3794254839a80c3000c004871700a60b5406980610029034e37086df012a3962030c0030d961c5c6da8d8101a637bc181806081af014c0018294811b0eec18a40898dc21b7c372811d1861014e004800304f2369c13c8dc5012a1a6437286df1c01005600a827919dd00560048cfd012a1b7c370800319da001c67c869919a6265c372804301ca1c5c14a8ce704ae56bc11a82db05aa5e947e28cf705ce0dcc2548cf119c60b8c0ef832c8013002467e8003000e022400a80090c0e1c5c6f480d71bde18946ef84591b8a09e40294089802a00240038089011a18946f48def01af034c6c082791b89034e01b869705ca0afcb77408d800e022413580150012181c37086e51bbe532c22c96e91b0200dc90d87430fc65c7c6f2864d04bd02260048cfc80a70b6c6c097a5006e486c6f2911f2101005600480031b69002600a8003001209e46d34015802a000c0048ced000e36c43038d7130ae1d2c13882951052034a00ac003001233b40038db101be181c3498db70c4a36b422c801504f235c4c2b80370e8a48ac3a88daf2f4a34243268221011900560018da70013001c00486950d3237ac312800708b9002600a8607000e09c402982e5011209e406980032f5e181c424884f0fc61d34039917f001201d46c188590c4a35e2044c05305ca181c00a800704e209bc6e080d71b8e212442786250fc61d346de984b00122162029c607002a001c36f826b04e209bc372822500065ebc370805300ea022414a80d7109a213c3d7874d0622612c89e82b3006a0b3206bc607000e1c6436487110dbe1b8c38b863b0c7e009482988eb13464d6a044c6df0112034e31f863b0e221b9401289a30e790226427874d00ee056c14f40759afa09e46e04053806e486cb77874b046a2d3200ac00719f21a6400387190e221b7c371845d0892188c65490912ee609bc067400780061b8436f86e3000e0054029807519da095c14780892d8a33fc34a8c7719a502260038003002a014c03a8ced04ae0a3c37086df012a334c34a814d19fd01d600a8053000e057c00186e10dbe1b940448d711b5617bc03a874b10520a3c0698043012a51aa069c45b0e321b8436587110dbe1b8c38b86072d8a111c137863d00f222dc50184e9139619442d196da8113001c001828f000e014c0af80dd002a01cc3a5882908b61b8436587110dbe1b8c38b80890c0e5b1406986951b0637642f7863d00f2280c27486530ca23f8c17d820f18e9034e30386cb0dc61c5c366863f0c763f2c1378271013222dc3288b791fc50226003805302be037400a80730e961ecc37086df0dca010c04483bb305d022600a80950dbe014c00380030dc602240698fc5223a188a069c6df0dc2334c00186cb0dc61c5c37282d5155e56bc1108d771016124432b40958d961c5c0a789351ed9022600a80070dbe0244044814d1b05024631982ce8113005436f86e10dca010c1db8015000e000c36f86e1052a014c0af80dd00e61d0c84c845b097e1b3c371821b01120bec7e2814f06da44741b98bdd016203c41d784f502ce05bc7e38d30811305346d24053889a0254071800301ae014c048913b0112066406d8d5b11ce08dc6d9408980061c5c00380d3153a0b5400a844d01da1b843718091228644ec02980d7012a038c36586c90dbe037416380372436087c3a4878f059202246ee8de11dca358c357817305ba139431480b085bb000c0bc8294811313040448b8b09f50b2607686e30dca32d40de815b1ac648347728dcb06d23772163c0dd01da017422680e30dc61b946bc84b1043e00d468c8cb5037a056c6aa807701721d246ba878f06d23b946bf40d3812244ec02980d7000e0054226809501c6034c0cc82c71af2340c019821e858f034c89d80e3006e486c3a28751043e4514686421f80061b8436f910518ce181c8a782750a7244743974199800e025407180031b5a35c401b8c67245614bc3038d37152e09d2048c05301ae001c00a844d012a038c00186e10dbe1b8c23e84e90932214c06981cf012236b46b88037245632a431980788123034c0488d791a0612c4019839b220a319c17282e30c0e14ac6c18d75236a35fa048c03724361d0c3a287d70ea2024468684b107ee119a029c0d7000e000c029847d091e12646bd8daf043e343a029c0d7000e0054226809501c6000c37086e3033203b4bd280531bb635ec6d78437006e486c1f887430e921f8c3c7929f1bce130c27d80cf0b6223ac0e791131ac9066606b8007012a038c0698003033235ec6d78d0f22fe42ec8a241998e321b8437183fd0331035e04a80e30e321b8437180d719ee0ff4bd2848f033306649b492c713120732071c30301c5035e163800319da035c38c8711059203b454e84fb019e0acc2d888eb19ca17343d881f719e10b26163913b089a33d40038ce7000633b404a86df0dc61c5c16d8cdf058245143a990872e3e181c13a911d2b950b1e2268cf507ee12c40038ce7000633b423e849919be02441ed874e84af339c2f78cf28443000c0ca8d091a060ad4683414d8606) (ReplayFast.packedGroup 6 0x560048015000e00c636f86e309e618c200accef19f6002438c87110dc605e40ba8ce50b9a33842da8511003a14ac2898cf5089a33ca004c00700065ef2003c6df0dc61b94004800707760972003c015000e1c444d140098066005401a817f000e1c4436f86e3021e002469480d30112268c6144009800e00cc00a807500065ebc0ad90d70e961ecc018805300121a641ca86e10e221b7c37289a31b2e0b84bd982b309b6531201bc1fb069900d60198015000e5f0c1ca815b006201d402980090dc21b8c01a8025169e0fb401b4035806e000cbd783c505660fb401a4037af82359a01ad0d70e961ecc18780b305c21a946ab4015800e005438c87110dbe1b8c9ad4015802a001c01b86e10dbe0ba46f44015800e002401b8d93006601d40298607002a015401a8d2880ab000cbd786e10dc605140de82b3012a344201bc033006201d4029800900061c6436586c90e221c5c34c80550c0e18ac317844904160a3c6cb803508e208441308036806b1b7c01a815d03a1015602980310d2e1a640198003000e01d4bd780090e321c4438b8d971bde01543a1913d00e6344c01a816880ab0b8402e80551bda12b41318f61069a37446a981e12796351202ad063099e45e41ab90451d66368a01bc6c90d9e1b7c37186e5258a0414b49829e8067000c00482928063000c004829300a6001c004807500aa00c436f86e5044a1b84371803322f20d5c03480371876043c61789f3029e0a6c08d8284806f1b7c372847e80671b7c37282250006001c03a97af00a6002402a803105c2056c86b97830e9500c600197af1b26355c01b8039006600c46c68d0502b65e9486b8d910e9a16e425491d6806f01cc3a5874d0f66201c4408feb1b16365401b8395231e366417284af1e664a740fd839a806f1b948bc836f1a66058c43340318dc21b8c3728031006a00e401980371a3636346828d6d027a06dc0a2909b2285015636f86e5044a000c00380752f5e014c02a809300b201cc3a587b30119016601a8033006e048468c405580aa002437086e3011e365c02c82b3016e45e40a2814f2eee346a05bc0070012364c00180752f5e1b8436f86e30dca056c86b845f0e9a5bb4403847d195216c426e405980aa00240478d97000e364c00180752f5e014c37086e301ae056c0bf90d71a36117c22e874d006a01641fd88072dde10dc05b918c81af45e40a797771a3606f4682809580664392047c0550006001c03a97af00a60b8404983110f5e1d1c3cd90d70f9a056c04740938dbe1b941df822480ab000c00380752f5e014c004828b00020b8402a815b3032435a02ac6df0dca089438c87110e2e01541cc8035077e4caa02ac6e10dc61b9402a813d1cfe06f415981f91a15023e1ab917880eb01d4003845e80eb001c67c805300ea1a6467e407580a601d402c808f19be02540048ce905c2001c67c80e50dc21b8c18887ad0ea2024c11d80d708fa12048a18e3119ed035e0018717011e001c67c805301ca01d466f8059012a002467482e106221eb43a887b5100e024c16b96b320fe12a467f864d19ed024e37286e10dc65bb423e8092812b1b8415982b91ed633aa047ccfd011e001c67c97a519ee12a403a8053001233a417080e50dc21b8c34c96b3062211f43d797f9210e0fec67a860f2e3d023e03a805900a61b841598f6b056e33aa03ac009040101867e482d480a7001c0018db119da5ebc02987490f1e018403a8da7011e1b7c05586e50006369c39e8db4811f000c0ba817f1a6e43bc6ad4075800e000c6d88ced0012361cbd7806100ea000c68480530e8a1d443a387190dc21b8c0e5887523be06fc12682b31b5611f46d783fd22764dc4bfc8db3032a12b41ae92991b5101d60018d1f000e36c467680091b0e5ebc03a808f000e000c6d88ced2f5e018438889a30dbe1b94a6680031b4e00d40298745209a025469b80ff023e034e29a8510812b000c0bc85b91ab5023e04780070dc21c4436f86e31346009403c408f80060e546d3407580c21b7c05580031a3e00d40298745209a1d0c3a3805d00ea34dc07f811f011314dc2884075ac9a000c6d38d1f0efa3524ba2810101d2079c4528da905da076c13191cb074e36cc6cd8fc91b6d018602987450ea2000c030816d1a3d01860ad80030dc21b8c372948300c2342401991a7011e36ac23e936880c3056c37186e5000655540de81051ab6058c69b405380061b8437186e50ba236ac8bf913d00e6435c6b88d09006a056c68f8da7028a520c0509368802b0024003800319f2364c6d88d7d2f5e0bd4bd640098012001c00186e10dbe1b940298db11bd2010c04a8075002a08d4669830b186100560018007002a5ebc00486e10dbe014c6f4806100ea45fc3a587b304f236c437187170dca034c16d82d51f8a0b9c1ca81311b9a34a483b81bd1acd01860038dc100a7000c00a80090e321b3c388871700a6035c03082b301123f147ee835705ce0e541b983af01c636d46c08dd11a8a0b040ef8d13036e06cc238835106e9038e00186e10dbe1b8c372809502620b440718d371a3e058c0d88d5a81c71b8436f86e50d32334c61d95af1aea34641f581b11aa9022600186e10dbe1b9406f8043012a02246b8869928d1022604a83bd0111037e0018db51b020ad46d1406181ae014c0018007002a5ebc00486e10dbe))) (q (ReplayFast.packedGroup 6 0x33c01882e91bde36d434b8de88067001c0408009089e532c00187170e221acc22986df0dc6188c2af8021050202bc6e2403180121b2c364969c802b182c1864009800e00241438035002a001c00187190dc21c4436f86e30e2e1b94018803308a2113c6c08dd70a262c2c63c823503262a2c03f8f3721220182019c0350a2200c400a800700061b8436f86e30e2e1b9401980ab0c6205ac29c8b0b18f201fc6c0804f1ad608d4104806102a500c601c8009000e1b2c36497d30092001c04086e10dbe00c417440498072002400380030dc21b2c36487110dbe1c5c35d80490c5e020417440498502001a01cc035002a001c228844f0092000c38887170d761b7c3718513007232046b886991af9012600187110e2e1aec00a80070dbe1b8c6d58dd30d32064c4d1977680731b8436f86e30a2617bc63c4035800e000c38c86df0dc61c5c3728033006a0b6c0e2807f0c62572c104822113323f2479b40358dbe005401980ab0dc21b8c01a805300aa00e468c85ef18f214e40434039800e1c6438886df0dc606f402480390b9a18c202ac0070e321c44371871708e206f40248d6b02ca351201ac0070e321c4436f86e30e2e114c01a8471037a4d6a029c0070dc6348c0de80491ac2059469e4035800e0024140801500061c6437086cb0d921c4436f86e30e2e114c22786bb0c5e02c44b285d3037a03f200ac007001200d40c180150dc6282200ac0150012001c01a81830cde029485688770e7e014c0048007006a060c10540538dc21b7c3718f3709a213cc3118241140500560048007006a060c077866f0b1207ac029801510e5014e00187170012001c01a828701de07ac7e482d503061b8c372873d01be26b42a28a8c806b1c6401a8053023200cc0e3964d0071014e004800700a605ec0c0942c80a700d400380090e321c443718717007245e40a7804908e100e600480070d921b3c1f0912322f100d601c8034809f37b46ef852b0a2100e638c87110b9900260048035800e020410540338102001a004cdc50006369c0048dc10d32264c00387190d921b3c38886df0e2e174c84885c901de3f2446a83811b72042c1818385222a020400ad075131d002600386cb0d921b7c2288dc51b7a0024000862f0c1e2594040898e8013001c6e284531b761b8436f86e30dca09ec6b985ef0102280ca5b95d2800f1b3c01c8007001213cc00a80330d92595c0fa838d006900e600a8007001213cc00187110e2e0aec35940338066002401ac00709e6005426086cf100a1b8c37086df0dca01e412e8025076e1e8a019c007001213dc00a84c100061b2436787110e2e09b43598033019e07d41c38395006100ce18291c4802b001c00187110e2e1acc0038009006a00c427986e30dbe1b8403c8711007213ac019801500061c6438b845b072a00940279641170236cc6ee8ded1b9e378c06e82e316a612c4b90810b1b2a1a047e2404f8066001c00486cd006a00c422d839509d644ec37086e32286139c38c86cb0e2215b455380570ac2061a01cc009000e139c27b80030e221c5c359915104c20c1492881ef006a116c38b80070e22002427580030e321b342b696410dc613cc00a86df0dca09743ad83b70072350c6a08d311a5e34fc2da85552fde321a01cc003143a4a9c6a48d511a9e01dc6298742806b0054004800700061c4438b844d0d6600d401c8305009e34f46ea8dab03c214b406e92511ee607bc0818d4c809f1b8c27984eb0dc21b7c372807904ba08b420883bb08c900e601a8009089a001c27584f30066005437086df0dc6013c01c8d3b1b9214b403c8031045a10441ca802518c500e601a800700061c5c38880090d6611340198015007234f46d580dd02ce00c49d583950d52363201cc007001200542268035009e078c27584f300ba000c37086df0dc600e40298d451b6a14b40b38079045a0374171841100e2319400e87430b220d32029c007001200542268035009e13ac27980030dc21b7c37180531a6e14b403c822d0822318c0a7802480a7005401c80070012113402781e30e221b3400187170d6613ac27986910e321b8437186e501ba0b8c70b839b056612cc34082f92e0635ec2b585ef0249013e37184f30d22000c36f86e51b6637546e782e304ba0efc70b4035800e000c38b871100121acc22684f309ee00cc00a869122a200d46d98dd51b9e48743a587b31102013c6b44035800e1a440048015006613dc27980030e2e1c44359803500a6013c6af4053800e1a440048015006613dc27980030e2e1c44359803500a6001c00484f309ee00cc02a804f1ad5015600a800700061c5c38880090d6613ac27984f7006601540278d5a80ab00e40f1869101ba0b8c90e839b0e9612cc414868100aa05e4b818d6480ab1b8436f86e306e21e742c881370c81014e2268d61009f05e49004035889a000c06d91bd1b5605bc8a890d71b925c6c3a54033802a0024003869100061c4438b80331b4e370c01a8d5d09ee13cc2da8053089a36ec359804f0e9645443d988811b71014e3728dc31b7a14acbcc4035800e002401980f70d961c4427385610d5d00ce6e18d39002a00240038167006206340c581bd1a1647443a187711d8606c46a54015801233ec00a8ce30a5a1444670800700621b8436f86e309e601e4677817f19ca16d464b83950049) (q (ReplayFast.packedGroup 6 0x30e65b80bb804628f406180bb0041030ea678585026e05148568585026e051451e8871106e04c420785f71eaa08cc54f80c3027226741358bb2818728f424a80c30ab1051631c8e532ad504c60988137947a009414d83350267156424a4131947a12545da8558825706940d0802e824b4fdc1e881218106013a08fc3bd2bd2290c29b8a44823b1c148568ac6821729041dd955a821352d45e48a3900e5041628191ab25a6220c0c8881b179e3d5a080d35d004103f6711837c81a701640828117181a0404333872701fa2fb48a9830d0bae008c57183b7173e034c45082a9212600845fd8c0b182a043c2c686f1082204cc125866f0e42220c41b83430be9041608080fd00b25c4421f8b9f055228e418e80730db203141be920b1fc603ea080ca75077e10ea07ec05900462b8c1db83bf173e29d4a80806981420aa450c8f67063a2eac123831712ba2f8202ccc1300d227a402c801b00462b8c1df87a914e901666098101181a03f40118ae3021e30541df90ad14ea21c443788370c8a3f345f68059013104060118ae3077e57a453a406980d20404606406982b61c0cae9870300d104064888545021d01a621d8c130b0a056c0348401004a29d414d814f10e2198408086c3076e04645cf82a9093a38a416b410182020c7422b410184662c4c8f8406980d2409c608406980d2304a02cc05923e101a61df8a75020208740348098820316141df8a7527ca146c8c9811902521afc1db889104662e7c51c821281fb053c31c8635004a30444d3830c81e356ac18640038006120a074c00305610396001910c81c7000c94940df8006274a06bc0032669034e0019350818f000c94240b780065c5a05ac0032fb102ce00181088163000c9bd40af80062522052c003207d02761ee81a91692091452e858b1eb9025637c83628037160c2128523048600b4212858300360a9c65d85aa8037006c09d8a3c81130a0c7d3401b812a02942128583011214841bb86d70a12027400d8c2b06764ca4627409d8b06109432f8c712a0602749dd81cb033e0852052c2430272022415782ad06750256212846909d23fcc09483ff036e0cea049ce2702de3c8a047c02d133902262c1842501120cdc02d95ed003604a4668408d80460e7a044c08909be13b402489f48113008c2c184250cbe43dc24f846d18e2012451e40878cc25aac15481d911aa501a03cc11928cd01de8568ac90e0901d67c8852b1f390156338869e8043008c03a805515ca015401083bf2e2229da03ac0551812305c03a853d13d501d601080551812305c1d08f2b0a6a083202ac0230776015458f802107962c04587853503120ef445e8a4680ab008c02a40598cc20aa4b55849d0d7a0b6202ac3bb00aa2aecaa0802080ab008c1dd94d10776008ca4083bb00aa008c591802103760f2437a835700b22bd4b8882a90312134c03986d9248a0df4337846128b61a7c44183070fee4524045848880e70aa433083ad26da10f4182824a80b301541ab80a100b21b643368b4b19964914151868e80b302841ab8be1062e3d9a02ac0030042081c39397d90cce47ec0dd83bb00460b2c278831f16022bd4268866f0822516c44183b50fee2b44246808b1ecd014e24e8a188043008402c80530566013cab1405380b2014ca3795e900e5014e029807300b2015403a8023281e2b4203acb1f11962f4a029c07300b20edcaf4805280e70164010804f1531016600180b500aa0084456802480ab000c02a80b50042196c9378401040e29da02ac003016a0084af480550b0a01646448c5b0a7632ba02cc0550042018402c4069866e090a030c0a102550166030805900aa02d410e8585053621c441b814f07760ed456892eb26c2031a02cc00300aa02d401085851812316c29d8c1680ab008402a8059259e008c0f9405980460154af480b5053621c40a7805900c22b445d8864517750186430802080b300844308bd280ab0edc011947280a7008c58f40218046070c05a805900c201540dd8053077e01a453b807300422a24003887f0cde306c47c83b7174100865ad83c10042437a039c053077e01a453b831d28e901a61dd805380c202d40dd90ad10de3f3402a802315ca125c0348abb2ba20ed49c4866f00a62b42034c49700462b9418e948080ab01542374061816a0154011863907a5016602a8023016a016431c80611831016611980590b0a02d402a80690776306435f90a5077e046460d947714ee1784115837d0cc2091c18e82a900360ff404c838a80d308cc0dd802300aa2c7c05a90a516422b94856886f1f9a0ed4a698ad1063a070455d405980aa008c05a81bb0dd2016403483bb163e2c047548af480c302d431c806080d30164011955f0046015402c8069063a51dca404069816a0264030c3bb163d016605a81bb0dd201540118c1915ca043c7ec83bf214a104453b947718362fbc18e8b4a80ab008caf494d52bd2081a029c8f91641013e2ed824e80930cd492683ad26260eba01cc66f0ce209ca01ac45d08be41a422284368067008c574403180462ce2010c2a90cc20ec4004c1af1431001e31b904e8007001c018800908a2532c00187170e221acc04086df0dc6188c2af80210502371c6d386951b8900c600380810012000c36f86e30e221c5c35b86230c623cdc38c909100fe00cc37084550996) (ReplayFast.packedGroup 6 0xaa4b3181330cce00141ec80ad1ece286419088f704ee021c5f488150bce195441d847702463d72056c49d000b1f2c15480bb003610f451c843508f6598cb8181710e0204cc016850707fa11e406b8e492a06147c091832f058a02b400240bb8552199ca508023259e0aa43e583c1079e053cb3181330006175c11986f1024a0eec05d814b082217d441a8a391f9a047c39241258bae04940c485f5106a28e47e691f90041057619e85a082a7008c0984035a5fe00d20a7c061029b0eec041414781025c120a2d4030041000e00183de8073000c01c40ab800602aa09bc00306fd04ce00189648263000c56d412f80063802096c0032a6104ae00194cc824b000c57d412380062e02090c0032b4d047e0018c1e823b000ca624109800618f207ac0030c810386001854881bf000c2a640d980062c6206ac003185102fe0018c3a8177000c5fa40b980062bba05ac003158902c6001863e8133000c5b2408580062dd2041c003187d01de0018c8480e7000c5f3406180062d1202dc003152901660018a5080a70eaca42404f9e123eb42aa8fa8804b578401040078a0a0082001c0070006009402d801b0cc2087448093e5083a04a44ce8f770109000e0038025268a000c00d87a9111d00960018023296a2444003c0252bd2013c003800316f6008c00185452235013e01295e9000e0eec1db80250046000c5d28a39008e0204027806902121b64665837d15be4cf4201845a809f000c00383bb2fc22d3a023c8610639009601280070e0614dc1dd8058804b5294003c023000e57a4a72800700461c0c29b811f00b1001e0018023179200940118003006202fc57494b5063a01a451c8073157e10d419386d907923f8c92280070cde2ccc5ac825927f1009601285810e5602c4001802513be124a012c0230312000c02980250a8229aa012d5e9004a0a6c4378fcd00c21ba49fb866329da57a48fb804f0106011a030d5e90046048456e40538046000c1da8ae92bd20ee451f404b81c202e2023d62b00960f0480e85930e4500962ed8fd70249000e001802500c20874023402580ee011c0308053000600946268661133a02161e182a7150a2de453782d480ef011c001833718a9014e023823b048e2674001c061008e014c01287cb000601dc31c80df017501de03b800300a6011c030808517ee42b4438881b013228e421a802108c247b42cb8bec8133000c09640858006014c0238061082e01dc0018053008e01848568871103602144658a39086a008423091ed0b2e0eec57940858006018421940778006014c02380250f9601840428b69188e312cae886710cde311447c84208007014c02380250f96018400188cb147201cc36c92450cde026404280b500ee21dc437873f1f9a44fc1dd944f161a0f9c88040b580a602640428047004a1f2c217409980c2014c0238025000610d43e58a3900e61b64665933d1fc6026431c845b01023d9204cc053008e000c51c80210a02104421a846111960acc2a2811d10e21fdc40d864525da122c243855d01b243ca001c703000602d40018053076a0212001c053000602141dd80231599000e0298047004a03542a282990132000c85687050dde2d52001c12f0006083c0a3809b011616040e38be508221f2c43887f7053a1234198833309a204ac33f95fe81ab014c02380250f9618e405d83bb175102660298047004a14dc3e58bdf1c761ba431c870510e219145674053808e053c14d8871106e202404c80d501ea0c2429b8aab0a8a04641a2823300a60a641c88ace81eb026407a8123025b018419f4123808e198414d887110360cd4b5582a924c20f040c88e730cde195423092331472008207ac04701aa026414d8871103601845db833524c2064451c80fd2a92008206fc3bb17e503563818099016b14dc1da80588133108c19a8047053621c440d8837029e49840298a39032203f4119802108c250542f9406181aa026414d8871029e011c33687030b0e028403080b50466037c27590f7081e518a05ac587014219b427180de80c3011c0308099053621c406a814f0e060464091812d0d8608cc2d580b501ea1cb4050866d09d23fe45ce864d20b903d605a8233014213acb50905d173903560308099053621c40a7804701aa0cd407a81190d8608cc11e40f5866a006c2c380a1053621c440d866d12f2072c9398191033e008407c80f5052e05dc10a923309c2575a07cc19f03460284336932107e603e206ac01b00c2026414d8871029e0a6406a86c302360a5a06ac099053621c40a78047003601841db8837053221dc39f82330b56417c1538545008e0c7c06a8bc080c302640238061259e0c72030c047014202d42c38099066e008c381813105e61f2c18c967100c204cc4468b0282670c7c82f89c9016a2ef47bb4131808e026419b829b10ee1cfc4388837029e03563488047016a02842c387030e5a04c4119905f156a0924183944f0d4219bc268831327924c9447581cd0392015c06a41318142161c33685f30bee175420782a321ee2ad4251839311d613bc1238cd1033a0722085c56b0041030e47e802081771c0c20c40478046533c37480c30b020514382804710e2026405d94e5149e030c2c0814501765394322810a808f0a6c51e833501861604a678e532ad6011c54f813102660082098c3350811)))) (q (q (ReplayFast.packedGroup 6 0x1c70985850296001419d91092a650016098816302e9000e008819f0346000c02980470cc255d487a80588007000c15483ad2ea61b6c62a4003a486004419a814b0322000c40e888501fa5a94230866f246601dc087945b0109000e41c87bb000a503c1978097064e00440cf85810f96000c0048233068e0464096812f0236507c0558133041e2f9407540098cc20022008c01105520ec2008d2bb00720044709804902f20e8a024c02918a9004617e800500920844008928b087a1b641d4826101890126002801100920f5c45b85ca809300142c081c70232326400883c125160cf4024401180720f0400880050b02032c10483d91dc6426c02a80651ead0156015802d023200142c08c9918aa012609b940f0022000c0909261119622a419380970cde053439188830f72202443483470bda59fc09640398db64982008c0050b02004401c81c90396083c95d802501864b1450c4039800a160404d92bb004a008409883a28023160419793ef0f3e049c1d983a3054204c40ba802102be07dc47595e3019d0016008812502960aa407183b1000a1cb2008c01100720aa493083b1065e001409740398092004433082a924c200e4197809700aa04140bd401180b60154011809700c201242c681910022228cb5284610cde156c41083bb11121c8437a809880230044030819f00ce55d40ee40618046018402480111042222419a858d033e025c033812f077616140dc81b52892043c2a18133015603ac03e924280cf1cb40714061832201242ad846101f900460c8804900c203542c680051056228cb5296ab026611843378011107a156a030c1230776018202dc023012d016602088a88093020c01183bb012d00ce0198f94808739b47b782c11e7900ce7cb85551e05003e226842d006616140058ef5001e10b4019800b0df618bc05292d88067002c00786fb11661134a9c400f885a00cc226841d001e114c005897713c608fc135862d053e4bca019c44d001610742298977047e2dcc11d826b24920a7c148400f889a10b40058b730066010c00d92fd083a10b4229800b001e008c06c899d124604a4135828f077e3ddc02d400f8066010c00d92fd083a10b4229800b001e02e428e801b260200dc0618107129e008c135828f1eee0472007c01b278226949dc80e50092003a02ac3bb01a901262c5924901560a7c0494043801612fc261862d085a09ac4ce40378172042a019c00b085a11344ce826b0c5a1a9c35191fa801f008c095400b801602ec005842b0006003c048842d133a08ec05f82a7213d003e011800b0776025c1de805880170524021800f00161134229801b06ae26943de83e30046075cb2b81572a9e00cc01b8c2701a614f44f94037879256e2019c02706a6284a007c00b2a82003cae480f2801f52c4393909308c5002e005800f0c6655042138b60801f002c348842b001e55045af802307761802007d5411711002e021844d08a610b4215841d001e18cc0058c3900464ada018c00701721472005c6330d220d5c00d89a50f7a0f8c00586750d2a19dc0198031011500ce1ab83c90066507444587d500920fbc1dd805d01b605bc03390d7026a1d0c01b8188809338ac4618e208067162418680270b2e02e482a400b8dea18cc3488357134a1ef41f18e8f09a200cc04583c90d3e0fb47c28f3111ce002c013830c806718cc1ab80318eee2642007c69106ae006c4d287bd07c63a3c01883bb186630b433889770052075c4d2954f13de054400740318d223a3c1ab84d10066008c0188b330792012402a813f060e2752024c143079200c2021c44d09a2103c22984f3085a10ac20e8043009201cc04481410066008c95186e70e1e2ccc59c867107921a7c09f830706160a3c98f8a4a82834a8c36a870f203618cc011813f12ee331454f82a5047608c2045c02315d5022627992a30daa13940118e3b2ad625dc11d82a5016a5fa41f4407389e6012495186d500360224ab7834100d6046495186d5203653fc03987b728ce531c0458bc880e701ac3948fcd00e64e24a2480d30b12165c0c5972480e71f04194835700d61c3cb7a8ca1208e28bc0398609012902260448633061a0eec319832900d6046480d8357208e27c40a087b70f82064c8124141877e519c53e8991011708cc4bb82a5016a08c2044c34100d60d5c38796f5203613441dd8c3517e6034c2eb83bf14fe411c4f980730fea38ec24689770252022c152808905a501ce0a083290f821b1c04a818b0c1e0d62024c0030046024409740438856065427980232a82010c001809109e613d4272804900e506562798023270618049aa86010c6657220c9c3c1185629720c5c5c1030f06c4061418383d64ee20c0c4bd00c905ee1dd80d282f300b462a40218ada00820bbc56f004105d62b8802082e711ac0104169835600820b1c4790041057e2398020829f06b4010414b834e0082098c50b004104962bd8020817315dc01040558de2015205ac227016901b601e806c816b09a41144097826201861548061044a001445196a5076213240cf88f7102a025c985406180c227640924061817201844418661055200e4a2d80470169049651c802110360184a4680d88247001491f411f8a5e3b6206bc52b0a5a3b8205dc023023902b65d38e451735021e307830c80e70edc03940058f96) (q (ReplayFast.packedGroup 6 0x3d45e889352079035e01f95f301ba59e404c80f51fde008c02286d521da03bc8ff8fc7075e28f2051c0dd01ea02640588045007e1c4c36894ed285e17f408880d72556107c4a280e70096028caf989850b5e0572051c09901ea037401f80450da250bc05887130bfa4aac073804b122204442ff87150046045c8d080a32ce9045e02280b101ae1b4438985fd29da286a073c7bd2aa6039a06bc0450da20daa02fc3dd00bd01b603691eb15e1017e0d48a5d1692035c7ae401f805a007c5ed404b8096017a084c4cb020b161422591870a0e146a045c08b1f65000e08b800282070de400140ff84b6000a07ec34f000503d6875800280d701ac00140f1a166000a075c4f100050396b88800281bf5c2c00140dd9fea000a06cd2a300050356469800281a356ac00140cda1fa000a065c8b1000503164af80028183455400140bfa036000a05dd153000502e6384800281633fc400140aba03e000a052c7290005021e383800280e31bf4001405d8df6000a02cc727000501163868002806b03c4001400d9d42000c01a80330742008c0228e9b001a0a1c2278e8507ca3a647df85ef00320184660400d800637e402e80451d3600d40528e8d00660e5c1d0805920d2129c26695f3087a3a8c7408e950d2a003202cc003008a3a6c30380a51d1a37e406e8033072e0e84011807108be021c8a98e7902ce435c3a1874b20c620a405886951d461aa430d8e89051e4eacbcd906d1d2a085c7458299060a4684b7483a91561011621c845d000610e401a80a51d1a00cc14082871d123a14170860f1e6a1e843f6884f01621a4434a8ea3008a0c3422086fb094e12dcb9980471d3d01160018033072e0e8402c4035800600cc1cb83a1006a0a047508e892b56011474d860f061a0166297852b1cf25c7474f4045800600d4ad5803305023a241438e8504323a84b81844f1d3a3a642f783f5008a01643cc87930e72105411c847d30060acc2ee4059800600d4ad5803305023a241438e8504323a8439480a5072e0e849c08ea330fa133486e8e79040a3a549f89176806b000c0528e8d00660e5c1d0806b08ba0954ad5808720d2016401a80cd080d0296001803305120294394915504cd02960018033051237e41cb83a100e2000c019827d1d120a0c74280a50e86418c10c8289074239e41028e9501563eec1fc40ab800600cc1cb80a50e861dc473c827d1d120a0c742821920c6081474a843d078e55d474f81ef1d8639f2052c0a500660a246fc828322fe3a12052c003006609f474482831d0a08641448df90742034406d8e81274257ccb3c91ff1f8e39e474a8e7d02ce42e2043cea11bf203742f5845f083e01c473c816721ae1d2c414810901ea181c34a987d1d4501c60198f872e3a229474080711d3e172c74a85b513a101ee1d0800280e305bc0b68e8080db2acca19405f800643ac0018ff52aee020481486d108be41a4b8183fb019a03048768325285e0bbc8a1936902b1012e04092d6808701c496880de807b284c1869019142d00ce00180230e1e00cc021806d00f601fc01e95f32cf25c1489a8fc72be207a40128125018604f401086db0c42546c02f403d806600f414c800300961c3c01980430295017e019803d045e48a2025c00300961c3c01980430046030c01281252aad012e0018f21009601b43878033008600f41e385ad1efe073c0f881f51e063b340818099045e0e940cd87810efa2d443c4800104fe07fc7b7404b80065504001870f0066010c01e843d1efe08bc025814b1e05012e0018033007a10f47bf822f074a021c74880cb02ae3b3407f805f03aa129c036870f0086066c3c0804b16a23dbc13f8000810f000c036807b0e1e00cc021803d0046026421e8f7f045e029409e81250296001c0438144814b00ac0a78958813355040014087898e05d2036c0030e1e00cc021804980063fd4386845d1fe2231436997030e2a042a019c0032aee02047fa90292a823fc43699069118a5c0c38a80cb02164fac01981b12cd5010e01e8055009100f601e8e2502b6010c03681671d9901b600195411f0d010e01e8e2502de3c8201ec003007a3c840ad816502d63b3474895412de500f6001803d0dfa056c01194b1007e5c1489a81eb03d23e5c1c1838704e20cd45d6897f17bd00fe3878002807b000c38791351d9a00f40de81611d2100f6001815b2e0a07ac7cb91351d9a39b4021803f007a3e2479e844f04f63e647fa8f8d000214b404340439cda44d4766805f02b65c140f48f7f03d63e5caf980ef2cf23f1c78181cf0132000413d827f1f323cf47b78e630086451403682e30f0a41e43a78f9b1ec61a441a68bad0c4a19347da40998006056cb8281e91efe07ac7cb91351d9a0d6c8758ff50a5a2eb44bf8b7c806f000c05c80070a3610748aa83792e0600da04bd2870005024e1cb80028123088c0c4408b9f621554785408982960eba042c53d162d020e0118b3a80fb3b4c2968f9e80ef16d47cf4073944228d42c7830c80ab0154afb8a2680ab165c02a40678b0a5bccaa8851c80c314f429c801c80b7080cc3e4059806a44a422f40558b1a2832001c0bb0006054a029c1f72df501263138f96806f001c01b4047819240ca01cc7b728cd00a60f681e50319004618685971ff90026014802d0bd200bc15793d50cae132403240058296) (ReplayFast.packedGroup 6 0x5fc009845d1cbe061a009c41d0036004c0c0845c8027000400d841d00ae05fc22e800f1cbe004c0d88071010e008c2c280e312ee0cec1ee804f00da0efc52a401381720364aa7400d800201ec02e80ab003a1c5400680130a3a03f4050821c8027003402e80ab003a1c4c0de81390252004c0178f7727b5004e0068139011d00360118045001a01742f080b32559003602e80ab003a029402280332be659e438a804712e208547e381eb0396026c015800d00ca0094010802f0db61282006c05d01560294b3c95f3003a026402f80450066011c4b88fc70e2a08540f5817704ca072c04d802b086e30ac01180bb001a004c01f400d801a022c0168055002e0242016cfab0a262d1a015c05d003a008c04c802d005601240378435016d0126022844708a9011e0008265050e091c97f4033814a1c5402e80a121ee0bbc0198e290396417c0f280f927a2178407440338046015c01940458002017405580a52be659e400e87150e2602ecaa780f7003602847e381cb0046520c02282db0b5609f40198429311a57b2019c05d006604f2022c05d1eee00ce2f080b2803b00040498033003a04ec022401d80ba02ac019871500360072022c0bb006600a402e80ab014a017c38a801b2a9e494c4ce801f147900fe052839e8067008ca728023006600fc29a9398807f00a401180330a864e1a019c05d01560294218402980f6000200ed5170a3a55140d980fc803310f41f190a7060a4ae40328658802f16345ef4013802e134c08a84d3002614f457940178026021403140138776034c29a810e8003007400b80450daa00fc0008033004600f400984c1100a0a62009c02301ba00fc00b803d0052007428780450da602c438a80010066004c25f97030896042ca4180551f16144c7494013807e02640588715008a1b4c36a801d004603d406e80a3002e00f402380290a1e0004009801908b5011e94d840b2de2008411780551f0100f628780610a865e6200cc0330046006402a810b22620712014c01d002e143c02286d301621c5404c803f000200cc00980a301ba03d4229844d0052595c0ab859f003200fc02a80472262042a00ccecf1f1e14bc01e8018808f113401f807300aa042c25e848f02264bf48a480e6805300040198453003a005c28780f5007e026400980dd0046032405e89a521da106c192401d8132004c04093eb000200cc07a803f134a02f4064809900260374040802921da426c1924017808a1b4c0588715013200fc00080330026037407a8023002e5df400d851d0a36002c4d293012372114c7928f9d26ca4fac7604017808a1b5404c803f000200cc00980a301ba03d40118017003a012402580471f3a13040b88805168e3e0a025c2bd021d011e08780470712406488d40498b6a163c7928c7f008f320c319849a802f011436980b10e2a00fc000803301ea006c28d9301089a003c03a4015814a1732008c3bb01e5000604c84d10026028c07a8023007e012c008801500025d9c00b8047184618cc6134047804600fc00082c2802f37ec1a5400181ea02642688011002a011c00980dd002e3cb421e91770092000430680771e4d01261ee80b51c91011e04c84d100965c7407a80dd007e011c0b8801100263c74afc8f831d923e140b286931445005600880b10e2a03d401f809909a2012c06e8083271e00540b880471f061a4c7c2401581ea037404c8083061a00440588713002a01f402d840d004d005604c84d1009600fc00980dd01ea0054349834a802b13445188a210d26005a008c099007e004c06e80150c4e01240cb80110b723c8a024c03f002a189c04c84d10026028c024807f048a297c319801680ff035c1e080450daa026406e80f500fd012606b83c1008a1b5404c84d1009600fc06e80f5009201fe1d68fc500fe113c8c38293288a258a03fc09901ba3f14058871309a2028c07a80232926117403f8113021a0bfc21a8cd712d901265e6822f0a7a091200ac0d70782011436a86d301621c5404c84d1009600fc06e80f50092113c00a810b011203fc0888113075a2f3429e822e82273f14326810c81ff0f0407f81130c9a0eb2088c0b10e2a0114369802102161344024807f07821b5404c80130146005c26986990c662dac52f8173075a05a44948f188113026402283c10daa03740448a5c802b0264268804b2e3a03d406e803f008e011436a80b10026044408985b91e3e3c9c755852f0029044e1e080ff032e0eb47e2810c82233c941a585b913a1035e07a84d101621c4c06e84552e060114368805b0ca1014e21e8052808f011c94140c58b0a061202fd1a123fd004e06e80f5004602c4022803f01321c54369801301ae03145d68f872cf257ccaf8811100be03dcaa78fc7003602840e59565290609d4225809c80bf037401f80b10e2a011436980c52be657c408880991f0e03d45d680d70e26004c36890691f7a0264b81845500be2cdc13d827f24fd0446af99679021600840f289892e0a41a2062c045018a035e01f809901621c4c02286d50026035c06e83af075a07947e281472889035e1ee91a1087a24ec30f8e1f1d59004e02286d101621c4c04c811101ae468421e801281af035c02286d50132028c06e80f513ea0eb41d78fc52536079408b828d12c6044a08bc7e71ed5044606b80450da202c4389809901ba))) (q (ReplayFast.packedGroup 6 0x409c00340038006001e01480072bd200240118f7a800f00240118f7b00120a6403480230012018c00683bb0002043c4fb89ef13ca003c00389ec801f000408780d3014e03444f8400d815200260028023001a00240c480010a8650f2004c0e50011003600080090cc2008c04c815b0552003c18b802500422f8404f8a1900920d2436c833d19960df49ee95552e6600345e28100801f00240728009278600747b38051055205747bb815507fa100ca09400999aa008c0008009296a5394002803d01b201c429c8b1b006a034c55c817d1489002601180052a42001429e81890cba0352003c53501a5001600083bb021e14e40694001800e030400780d900e215f40049193120200ec00a8001083a0044002918f185500460048901083a006c2be919300d600ec00b8001036e094c92c4005801e02fc000924501b20024480841d003601c42be9193017e00ec000800723f64c346158a9b00320012007c00f00020044026899d003a00cc5d940118012495a007c0090002001c2c280ab0a36464c038841d001e0044834400f8012161428d841d000e02ac03891930002003c008c43d1855003e2c28007001e031c00380ab0daa01c400d8001134a4a2a007c0090b0a146c20e8007015601c428e919300360004083802f001e001c828400f89f6468400f4009800e00da000c099002616c400080292be6006c022800d002204149e084548003000400980290a7a0a62000c0130b62002431380310002001c060810907ba034c5a4830d001e00a414c400f86a607f40198f2f1e52183c78a400980260f74007815b00ce0024796802b06a5002600780090025003e00983dd004e3cb42c28007015611d4369800f0a3500ae2c2800708a600aa009c013048a00b400b8007015601ac36980011202003c2298355004d00b600982450afa00b2013c029045d004e01380d3002600ec00b818e80771614016c007008a00ae01b851a8027009c1ee8585000e143c05586d30a3a146c0008013001e114c01d8ed91c5a3cbc07080db03a62044021877112a9009e015808d07ba15f40138015005a00fc007806b1f4a000408f403f800e240401bc6d3015500b6003844d2682040a013c00d0b82031401384bf020900ae015808d001a15f400385c9021200fc22a402b802e0bc4a3c80179cd2001e0528023000e0e7c04c800707ba01040148037002e019c0118059005a0a641a9853d0056034c0fe8f2f1e3605ec042402d813200a4003822f001314f45a44007800e00cc00e8037085a2ecc4ce4007808200dc20e842d01321c54016845d008e10f408280070a3a257409480ae800f00dc20e842d00361c4c2848007001200ba023c037083a10b46154041806e10742168029002e0264033801b014a01644d293010f7a1134229800f07c60d540208c2b045d01060138fad1d823cba01bc7150a4604e438a851b0a0e1424017803708be00740198bb30e2a008c28d801b043a28f201bc7150052146c2838509014a00bc01b801b013201644d287bd2a9e12fc06783e301da007c1b34037814a1c5428d86d7003600b402c871308b6115407d80330f7a18bc7478650802302e42c295be8017010400580990ce200440118099001619bc01b4041801619c4337809900462d8c01bc0eb1475002e0118037001619c43378aed0cb619f40698039831200a429e8062806f0ef433786710016008c1ab803701d6198419c96a5055249140ae86d911222f8417b8040806f55ac02c865b114247ec0c48a430a6a2912005c3bb0016184c30683bf008e175c19483570ce21bc433780390e3e0d6c025803710d2203429980d280730eec01c87c31106034c194836080730eec005860d077e011c2eb832906820d5c33886f10cde20dc4349269046600e401bc059006d00e653f80491c75002e1dd83bf008e175c19483570ce21bc4337800b00720f041e6804b00b2033401b97a1106a014c08780b90da6013a029c6071c8a02b4b528a70809f161428d840f209500de069850309fe043c01880370002149c2948ede80731bc41af87c30f8e21a442386190a4e034a005c3bf008e175c19486f10cde013c1af87c30e8221a444584fd0016043c27f80d280170d041ab86070b0a00e4069851b046642a4005804501be0e7c0248a78809f011c1df85d7065219c4378866f009601640279051021d013e06984ff10d21f0c04a80eb00522682025c3c114fe5a9412840398bae1614069804b0bea103c28d852309fa0464bd08038809720d441f90310f7e01e40184047877e011a024d3c32d4a491415495750db25fa2023c6710cde0eec0238c2f01d629ea023c0032bd229fa022c029002f1614009851d0da602e4216841d001a005c01f8bad006257cc00d85850a3a1b4c05c954f008a07a40f38c2b0306003404c906900660272022c5850a3a1b4c05c801b2a9e5c1422e403f802601aa00bc41d001a112c03595f28027107400680170026112c22691e701e257ca009c41d2666005c28b8585085a00340098453003a00cc0778099004606c401f8129008a03c401791ff003e027404b8bac808b189c02980cb12b2198451e403f8b0a030c0ba84c72be21de405f80d9129a1b541554001adea0002019c281000100b6043800080570a24000402584fa0002010c283000100761438000802f05fc00040138002) (q (ReplayFast.packedGroup 2 0x175c004800f000e00a4002853909fe14d4008800b001a27b2008c007005227dc51387cb2af900363e593848017002c42895b0800b0004006810e8007000c0148009000a2dea007c00100120a5c00483bf000e00241dd809914ae034c3e5853516b900361dd8009801200040148063031200e42a18afe8013) (ReplayFast.packedGroup 1 0x11800907760004348800680030004069800b021e000c00285351849001600280c08017000c0688c350f962a7a002c059000d000e004817b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40481 : (runProg 6 (evenMask 217) (s40481,get4 s40481 0) p40481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h64 h69 h78 h84 h96 h100 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s40481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z780 u14 14),Z4862,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1695 65),(R Z5612 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2610 u116 116),Z6755,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3881,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1004 84),(R Z5245 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1928,Z5786,Z1928,Z1928⟩,⟨(R u117 Z2852 117),Z7077,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4403,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),Z5374,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z6030,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7353 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z586,(R Z4671 u127 127),Z586,Z586⟩,⟨Z1386,Z5488,Z1386,Z1386⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6394 u116 116),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3445,(R Z7738 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z4884,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R (R Z5631 u96 96) u127 127),Z1743,Z1743⟩,⟨Z2656,Z6830,Z2656,Z2656⟩⟩,⟨⟨(R u78 Z293 78),Z4042,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1051,Z5296,Z1051,Z1051⟩,⟨Z1974,(R (R Z5806 u107 107) u127 127),Z1974,Z1974⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7165 u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z464,(R Z4450 u96 96),Z464,Z464⟩,⟨Z1224,Z5392,Z1224,Z1224⟩,⟨Z2187,(R Z6130 u28 28),Z2187,Z2187⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7448 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4771 u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u84 Z1440 84),(R Z5513 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2429,Z6482,Z2429,Z2429⟩,⟨Z3506,(R (R Z7768 u28 28) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3784,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z895,Z5197,Z895,Z895⟩,⟨(R Z1790 u36 36),(R Z5708 u107 107),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6890,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z322 71),Z4271,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,Z5322,Z1088,Z1088⟩,⟨(R u71 Z2012 71),Z5838,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2945 57),(R Z7228 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z503,Z4562,Z503,Z503⟩,⟨Z1288,Z5415,Z1288,Z1288⟩,⟨(R u44 Z2254 44),Z6210,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3339,(R Z7578 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z693 78),Z4794,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1553,Z5548,Z1553,Z1553⟩,⟨Z2489,(R Z6550 u28 28),Z2489,Z2489⟩,⟨Z3572,(R Z7852 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3828,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z941 u20 20),Z5225,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1871,(R Z5758 u107 107),Z1871,Z1871⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6961 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4319 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R Z5342 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,Z5958,Z2058,Z2058⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7277,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4610 u107 107),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R Z1364 u28 28),(R Z5438 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2323,Z6318,Z2323,Z2323⟩,⟨Z3386,(R Z7645 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z723 7),Z4824,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5578,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6650,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u78 Z788 78),(R Z4867 u127 127),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1703 65),(R (R Z5617 u96 96) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2617,(R Z6762 u116 116),Z2617,Z2617⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3885,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1013 84),Z5270,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5790 u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2858,Z7102,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z421 65),(R Z4427 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1191,Z5379,Z1191,Z1191⟩,⟨(R u121 Z2119 121),Z6058,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7368 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4690 u127 127),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1391,Z5494,Z1391,Z1391⟩,⟨Z2401,(R Z6410 u28 28),Z2401,Z2401⟩,⟨Z3469,(R Z7743 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z4889,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1751 100),(R Z5636 u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2660 u116 116),(R (R Z6846 u28 28) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4202 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1058 117),Z5301,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1981 7),(R Z5814 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2913,Z7191,Z2913,Z2913⟩⟩,⟨⟨(R u78 Z473 78),(R Z4462 u96 96),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u57 Z1239 57),Z5397,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2193 44),Z6150,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u126 Z3302 126),Z7454,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z637,Z4778,Z637,Z637⟩,⟨Z1484,(R Z5518 u96 96),Z1484,Z1484⟩,⟨(R (R Z2450 u107 107) u127 127),Z6498,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3524,(R Z7785 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z903 84),Z5201,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1797 100),Z5715,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u117 Z2757 117),Z6894,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4283,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R Z5327 u96 96),Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z5846 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2949 121),(R Z7248 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z519,Z4578,Z519,Z519⟩,⟨Z1317,(R Z5422 u107 107),Z1317,Z1317⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6250,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3355,(R Z7591 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4799,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1560,(R Z5553 u107 107),Z1560,Z1560⟩,⟨(R Z2501 u108 108),Z6570,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z945 84),Z5230,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1897 u53 53),Z5766,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 Z2815 126),(R Z6994 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4347,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),(R Z5346 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2067 100),Z5978,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u57 Z3019 57),(R Z7292 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z557,Z4623,Z557,Z557⟩,⟨Z1369,Z5454,Z1369,Z1369⟩,⟨Z2339,Z6338,Z2339,Z2339⟩,⟨Z3413,(R Z7680 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4829 u96 96) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u30 Z1609 30),(R Z5586 u127 127),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6682 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3725,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u78 Z799 78),(R Z4871 u107 107),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1729,(R (R Z5622 u96 96) u107 107),Z1729,Z1729⟩,⟨Z2630,(R Z6783 u28 28),Z2630,Z2630⟩⟩,⟨⟨Z270,(R Z3998 u96 96),Z270,Z270⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5278 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1954,(R Z5796 u107 107),Z1954,Z1954⟩,⟨Z2878,(R Z7132 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4434 u96 96) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1205 u20 20),(R Z5383 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u44 Z2140 44),Z6082,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u126 Z3200 126),Z7391,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z599,Z4703,Z599,Z599⟩,⟨Z1423,Z5500,Z1423,Z1423⟩,⟨Z2409,Z6426,Z2409,Z2409⟩,⟨Z3475,(R (R Z7752 u28 28) u116 116),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨Z859,Z4895,Z859,Z859⟩,⟨Z1755,(R Z5641 u96 96),Z1755,Z1755⟩,⟨(R Z2664 u116 116),(R Z6867 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4235,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1070 u69 69),(R Z5312 u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1990 7),Z5818,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2925 u116 116),Z7197,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u78 Z479 78),Z4523,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u121 Z1270 121),(R Z5402 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2207,Z6174,Z2207,Z2207⟩,⟨Z3319,Z7460,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z679 78),Z4785,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5534,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2454,Z6514,Z2454,Z2454⟩,⟨Z3548,Z7803,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,Z5206,Z907,Z907⟩,⟨(R u100 Z1851 100),Z5736,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6899 u116 116),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z334,Z4294,Z334,Z334⟩,⟨Z1121,Z5332,Z1121,Z1121⟩,⟨Z2030,(R Z5856 u127 127),Z2030,Z2030⟩,⟨(R u121 Z2955 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z540,(R Z4587 u127 127),Z540,Z540⟩,⟨(R Z1337 u94 94),Z5428,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6282,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3373,(R Z7596 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),Z4806,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1572,(R (R Z5558 u107 107) u127 127),Z1572,Z1572⟩,⟨(R Z2505 u108 108),(R Z6594 u116 116),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3613⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3859,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z952 84),(R Z5236 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u117 Z1905 117),Z5772,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2830,(R Z7000 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z366 71),(R Z4366 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),(R (R Z5351 u96 96) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2072,Z5994,Z2072,Z2072⟩,⟨(R u57 Z3029 57),Z7301,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z573,(R Z4646 u127 127),Z573,Z573⟩,⟨Z1374,Z5467,Z1374,Z1374⟩,⟨(R Z2346 u125 125),Z6358,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3422,(R Z7694 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z746 71),(R Z4833 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,(R Z5602 u96 96),Z1659,Z1659⟩,⟨(R (R Z2581 u54 54) u58 58),Z6713,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),Z4876,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1738 u36 36),(R Z5626 u96 96),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2637,(R Z6791 u116 116),Z2637,Z2637⟩⟩,⟨⟨(R u78 Z288 78),Z4026,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1044,Z5286,Z1044,Z1044⟩,⟨Z1963,(R (R Z5801 u107 107) u127 127),Z1963,Z1963⟩,⟨Z2897,Z7147,Z2897,Z2897⟩⟩,⟨⟨Z440,(R Z4442 u96 96),Z440,Z440⟩,⟨Z1212,(R Z5388 u107 107),Z1212,Z1212⟩,⟨Z2180,Z6114,Z2180,Z2180⟩,⟨(R u126 Z3205 126),(R Z7434 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z624 u14 14),Z4722,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1430,(R Z5508 u127 127),Z1430,Z1430⟩,⟨Z2422,Z6446,Z2422,Z2422⟩,⟨Z3500,(R (R Z7761 u28 28) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3778,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z887 u20 20),(R Z4903 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1765,(R (R Z5646 u96 96) u127 127),Z1765,Z1765⟩,⟨Z2677,Z6886,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z317 7),Z4255,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,(R Z5318 u107 107),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z5827 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2929 u116 116),(R Z7217 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4551 u127 127),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u121 Z1277 121),(R Z5407 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2246 44),(R Z6194 u28 28),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3327,(R Z7488 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z685 78),(R Z4790 u107 107),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5542 u107 107),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u44 Z2472 44),(R Z6534 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3564,(R Z7830 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,Z5215,Z917,Z917⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5753 u107 107),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6907 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),Z4307,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1127 u94 94),Z5337,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2053 u36 36),(R Z5867 u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2962 121),(R Z7263 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4598 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1352,(R (R Z5434 u96 96) u107 107),Z1352,Z1352⟩,⟨(R (R Z2318 u46 46) u61 61),Z6302,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3380,Z7604,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z716 7),Z4816,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1591,Z5572,Z1591,Z1591⟩,⟨(R u121 Z2535 121),Z6626,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3866,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u84 Z998 84),(R Z5240 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u117 Z1914 117),Z5777,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2848 u53 53),Z7048,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4386 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),Z5370,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2076,Z6010,Z2076,Z2076⟩,⟨(R u57 Z3034 57),Z7338,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z578,Z4655,Z578,Z578⟩,⟨Z1378,(R Z5474 u107 107),Z1378,Z1378⟩,⟨(R u126 Z2382 126),Z6374,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,(R Z7730 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z758,(R Z4850 u107 107),Z758,Z758⟩,⟨(R u1 Z1674 1),(R (R Z5608 u96 96) u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2596,Z6743,Z2596,Z2596⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z782 u14 14),Z4863,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1698 65),(R Z5614 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z6757,Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3882,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5246 u96 96) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1931,(R Z5787 u127 127),Z1931,Z1931⟩,⟨(R u117 Z2854 117),(R Z7080 u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4411,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),Z5375,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),Z6046,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,(R Z7357 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z589,Z4674,Z589,Z589⟩,⟨Z1388,Z5489,Z1388,Z1388⟩,⟨(R u126 Z2391 126),Z6398,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,(R (R Z7739 u28 28) u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3750,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z4886,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,(R Z5632 u96 96),Z1746,Z1746⟩,⟨Z2657,(R Z6839 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R Z296 u69 69),(R Z4046 u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u117 Z1053 117),(R Z5297 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1975,(R Z5808 u107 107),Z1975,Z1975⟩,⟨Z2907,Z7166,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z467 78),(R Z4451 u96 96),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u84 Z1227 84),Z5394,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2188 u108 108),Z6138,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7450 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4774,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1443 u96 96),(R Z5514 u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2431,(R Z6486 u116 116),Z2431,Z2431⟩,⟨Z3517,Z7779,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3786,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z897,Z5198,Z897,Z897⟩,⟨Z1791,Z5710,Z1791,Z1791⟩,⟨(R u117 Z2748 117),(R Z6891 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4274,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u30 Z1090 30),Z5324,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2013 71),Z5840,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2946 57),(R Z7238 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z514,Z4567,Z514,Z514⟩,⟨Z1296,(R Z5416 u127 127),Z1296,Z1296⟩,⟨(R u44 Z2255 44),Z6222,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3351,(R Z7588 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z696 78),Z4796,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1554,Z5549,Z1554,Z1554⟩,⟨Z2490,(R Z6558 u28 28),Z2490,Z2490⟩,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3829,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u20 20),(R Z5226 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1873,(R Z5759 u107 107),Z1873,Z1873⟩,⟨(R u126 Z2809 126),(R Z6982 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4327,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),(R (R Z5343 u96 96) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2059,Z5962,Z2059,Z2059⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7280,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z551,(R Z4614 u107 107),Z551,Z551⟩,⟨(R Z1365 u28 28),(R Z5440 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2332,Z6322,Z2332,Z2332⟩,⟨Z3388,(R Z7647 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z725 7),(R Z4825 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5579,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2547 121),Z6662,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3713,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z791,(R Z4868 u107 107),Z791,Z791⟩,⟨(R u65 Z1704 65),(R (R Z5618 u96 96) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z6763,Z2619,Z2619⟩⟩,⟨⟨Z247,Z3886,Z247,Z247⟩,⟨(R u84 Z1017 84),Z5275,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5791 u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u117 Z2863 117),Z7113,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4429 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1197,Z5380,Z1197,Z1197⟩,⟨(R u121 Z2126 121),(R Z6062 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3120 u108 108),Z7372,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4691 u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1392,Z5496,Z1392,Z1392⟩,⟨Z2402,Z6414,Z2402,Z2402⟩,⟨Z3470,(R Z7745 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z4891,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1752 100),(R (R Z5637 u96 96) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2661 u116 116),Z6853,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4203 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u117 Z1062 117),Z5304,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1984 7),(R (R Z5815 u107 107) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2914,(R Z7192 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z476,(R Z4463 u96 96),Z476,Z476⟩,⟨(R u57 Z1248 57),Z5398,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2194 44),Z6158,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 Z3304 126),Z7456,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z641,Z4782,Z641,Z641⟩,⟨Z1487,(R Z5519 u96 96),Z1487,Z1487⟩,⟨(R Z2451 u127 127),Z6502,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3545,Z7788,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z904 84),Z5202,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1817 u107 107),(R Z5716 u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2758 117),Z6895,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4286,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1112,Z5329,Z1112,Z1112⟩,⟨(R u71 Z2021 71),Z5850,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2951 121),(R Z7250 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z522,Z4579,Z522,Z522⟩,⟨Z1322,Z5424,Z1322,Z1322⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z6254 u28 28),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3357,(R Z7592 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4800 u96 96),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1563,(R Z5554 u107 107),Z1563,Z1563⟩,⟨(R Z2502 u108 108),Z6574,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z947 84),Z5232,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1899,Z5768,Z1899,Z1899⟩,⟨(R u126 Z2816 126),(R Z6995 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4350,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R Z5347 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2068 100),Z5982,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z3020 57),Z7294,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u44 Z559 44),Z4627,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1370,Z5458,Z1370,Z1370⟩,⟨(R Z2342 u125 125),(R Z6342 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3415,(R Z7688 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z740 71),(R Z4830 u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1614,(R Z5598 u96 96),Z1614,Z1614⟩,⟨Z2560,Z6686,Z2560,Z2560⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z802,(R Z4873 u107 107),Z802,Z802⟩,⟨(R Z1734 u36 36),(R (R Z5623 u96 96) u107 107),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2632,Z6784,Z2632,Z2632⟩⟩,⟨⟨(R Z271 u14 14),Z4010,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5279 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1955,(R Z5797 u107 107),Z1955,Z1955⟩,⟨Z2884,(R Z7134 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4435 u96 96) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1207 u20 20),(R Z5384 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u44 Z2151 44),(R Z6094 u116 116),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3201 126),(R Z7413 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z615,(R Z4706 u127 127),Z615,Z615⟩,⟨Z1424,(R Z5502 u127 127),Z1424,Z1424⟩,⟨Z2411,Z6430,Z2411,Z2411⟩,⟨Z3489,(R Z7753 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,Z4896,Z864,Z864⟩,⟨Z1756,(R (R Z5642 u96 96) u127 127),Z1756,Z1756⟩,⟨Z2667,(R Z6881 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z314 7),Z4246,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,Z5313,Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z5820,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2926 u116 116),Z7199,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z480,Z4527,Z480,Z480⟩,⟨(R u121 Z1271 121),Z5403,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2215,Z6182,Z2215,Z2215⟩,⟨Z3322,(R Z7472 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u78 Z680 78),(R Z4786 u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5539,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u44 Z2459 44),Z6522,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3550,Z7809,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,(R Z5207 u127 127),Z908,Z908⟩,⟨(R u100 Z1857 100),(R Z5742 u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6900,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4295,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1123 u94 94),Z5333,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2044,Z5860,Z2044,Z2044⟩,⟨(R u121 Z2956 121),(R Z7256 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4590 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1339 u94 94),Z5429,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2295,(R Z6286 u116 116),Z2295,Z2295⟩,⟨Z3375,Z7598,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),Z4811,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1574,Z5560,Z1574,Z1574⟩,⟨(R Z2506 u108 108),Z6610,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3860,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z958,(R Z5237 u96 96),Z958,Z958⟩,⟨Z1908,(R Z5773 u127 127),Z1908,Z1908⟩,⟨Z2832,Z7038,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z367 71),(R Z4371 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),(R Z5364 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2073 100),Z5998,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z3030 57),Z7304,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z574,(R Z4647 u127 127),Z574,Z574⟩,⟨Z1375,Z5470,Z1375,Z1375⟩,⟨(R Z2347 u125 125),(R Z6362 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3424,(R (R Z7695 u28 28) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z748 71),(R Z4835 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),(R Z5605 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6716,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z4881,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1739 100),(R Z5627 u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2651,Z6792,Z2651,Z2651⟩⟩,⟨⟨(R u78 Z290 78),Z4030,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1046 u53 53),Z5290,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1966,(R Z5802 u107 107),Z1966,Z1966⟩,⟨(R (R Z2899 u54 54) u64 64),Z7153,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z456,(R Z4443 u96 96),Z456,Z456⟩,⟨(R u84 Z1215 84),(R (R Z5389 u107 107) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2183 u108 108),Z6118,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3207 126),Z7435,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z625,(R Z4727 u127 127),Z625,Z625⟩,⟨(R u84 Z1434 84),(R Z5510 u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2423,Z6450,Z2423,Z2423⟩,⟨Z3501,(R Z7762 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3780,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z891 84),Z5193,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1787 u36 36),(R Z5650 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6887,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z319 71),Z4259,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,Z5319,Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z5831 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2930 u116 116),Z7220,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4554 u107 107),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u121 Z1279 121),Z5409,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2248 44),Z6198,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3328,(R Z7491 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z687 78),Z4791,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5543,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6538 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3566,Z7831,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,⟨Z935,Z5220,Z935,Z935⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z5754 u107 107),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6917,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4311 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1128 u94 94),Z5338,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2055 u36 36),(R Z5868 u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2963 121),Z7272,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z546,(R Z4599 u107 107),Z546,Z546⟩,⟨Z1358,(R Z5435 u96 96),Z1358,Z1358⟩,⟨(R (R Z2319 u46 46) u61 61),Z6306,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3382,Z7615,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z719 7),(R Z4817 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1600 u96 96),Z5574,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6630,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3868,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z999 84),(R Z5241 u96 96),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1919 u69 69),Z5780,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2849 u53 53),(R Z7051 u116 116),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z386,Z4391,Z386,Z386⟩,⟨(R u71 Z1167 71),Z5371,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2080,Z6018,Z2080,Z2080⟩,⟨(R u121 Z3046 121),Z7340,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z580,Z4663,Z580,Z580⟩,⟨Z1379,(R Z5479 u107 107),Z1379,Z1379⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6378,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3430,(R Z7734 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z768,Z4852,Z768,Z768⟩,⟨(R u65 Z1689 65),(R Z5609 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2605,(R Z6746 u116 116),Z2605,Z2605⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3694,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z783,Z4865,Z783,Z783⟩,⟨(R u65 Z1700 65),(R Z5615 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2612 u116 116),Z6759,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3883,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1008 84),Z5266,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1937,(R Z5788 u127 127),Z1937,Z1937⟩,⟨(R u117 Z2855 117),Z7090,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4414,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),Z5376,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),Z6050,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7365,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z593,Z4682,Z593,Z593⟩,⟨Z1389,Z5491,Z1389,Z1389⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6402,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3447,(R Z7740 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3752,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z4887,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1749 100),(R Z5633 u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2658,(R Z6843 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z302 7),Z4190,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1054,Z5298,Z1054,Z1054⟩,⟨Z1976,(R Z5809 u107 107),Z1976,Z1976⟩,⟨Z2908,Z7179,Z2908,Z2908⟩⟩,⟨⟨Z469,(R Z4458 u96 96),Z469,Z469⟩,⟨(R Z1232 u96 96),Z5395,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u44 Z2190 44),Z6142,(R u44 Z2190 44),(R u44 Z2190 44)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7451 u28 28) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4775 u107 107),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1447,(R Z5515 u96 96),Z1447,Z1447⟩,⟨(R (R Z2448 u107 107) u127 127),Z6490,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3519,(R Z7780 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3787,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z901 84),(R Z5199 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1792 100),Z5712,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u117 Z2749 117),Z6892,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4278 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,Z5325,Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z5841,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),(R Z7246 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z515,Z4570,Z515,Z515⟩,⟨(R u30 Z1305 30),(R Z5417 u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u44 Z2258 44),(R Z6226 u116 116),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3352,(R Z7589 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4797,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1557,(R Z5550 u127 127),Z1557,Z1557⟩,⟨Z2495,(R (R Z6562 u28 28) u116 116),Z2495,Z2495⟩,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,Z5228,Z943,Z943⟩,⟨Z1893,(R (R Z5760 u107 107) u127 127),Z1893,Z1893⟩,⟨(R u126 Z2812 126),(R Z6992 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4331,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R Z5344 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2061 100),Z5970,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7284,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u44 Z553 44),(R (R Z4618 u107 107) u127 127),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R Z1366 u28 28),(R Z5441 u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2334,Z6326,Z2334,Z2334⟩,⟨Z3390,(R (R Z7650 u28 28) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z733 71),(R Z4827 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1605 u127 127),(R Z5580 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2548 121),(R Z6666 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3718,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u78 Z795 78),(R Z4869 u107 107),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1706,(R (R Z5619 u96 96) u107 107),Z1706,Z1706⟩,⟨Z2620,Z6776,Z2620,Z2620⟩⟩,⟨⟨(R Z268 u14 14),Z3986,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5276 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5793 u107 107),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u117 Z2864 117),Z7123,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4430 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1198,(R Z5381 u127 127),Z1198,Z1198⟩,⟨(R u121 Z2128 121),Z6074,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3121 u108 108) u116 116),Z7383,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z597 u108 108),Z4698,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1393,Z5497,Z1393,Z1393⟩,⟨Z2404,Z6418,Z2404,Z2404⟩,⟨Z3471,(R Z7749 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z4892,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1753 100),(R Z5638 u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2662 u116 116),(R Z6854 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4214,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1064 117),Z5305,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1986 7),(R (R Z5816 u107 107) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2920,Z7193,Z2920,Z2920⟩⟩,⟨⟨(R u78 Z477 78),(R (R Z4466 u96 96) u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 Z1265 121),Z5400,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 Z2196 44),(R Z6162 u116 116),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R (R Z3315 u96 96) u127 127),Z7458,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z644,(R Z4783 u127 127),Z644,Z644⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5520 u96 96) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6506,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3546,(R Z7794 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3795,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z905 84),Z5203,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1845 100),(R Z5718 u107 107),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u117 Z2761 117),Z6896,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4290,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,Z5330,Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R Z5851 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2952 121),(R Z7252 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z525,Z4582,Z525,Z525⟩,⟨Z1328,Z5425,Z1328,Z1328⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6262,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3359,(R Z7594 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4803,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1566,(R Z5556 u107 107),Z1566,Z1566⟩,⟨(R Z2503 u108 108),Z6582,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3610⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨(R u84 Z948 84),Z5233,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u117 Z1900 117),Z5769,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 Z2818 126),(R Z6996 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4359,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),(R Z5349 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2069 100),Z5986,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z3021 57),Z7295,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u44 Z561 44),Z4631,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1372,(R Z5464 u107 107),Z1372,Z1372⟩,⟨(R Z2344 u125 125),Z6350,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3417,(R Z7690 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z742 71),(R Z4831 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u30 Z1620 30),(R (R Z5599 u96 96) u107 107),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2570,(R Z6702 u116 116),Z2570,Z2570⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3729,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z809 u96 96),(R Z4874 u107 107),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1735 u36 36),(R (R (R Z5624 u96 96) u107 107) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2634,Z6788,Z2634,Z2634⟩⟩,⟨⟨Z286,(R Z4014 u107 107),Z286,Z286⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5283 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1957,(R Z5799 u107 107),Z1957,Z1957⟩,⟨Z2885,Z7140,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z431 65),(R Z4438 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1208 u20 20),(R Z5385 u107 107),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6102,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3202 126),Z7414,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4707 u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1428 84),Z5506,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2412,Z6438,Z2412,Z2412⟩,⟨Z3491,(R Z7754 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3775,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,(R Z4897 u127 127),Z882,Z882⟩,⟨Z1757,(R Z5644 u96 96),Z1757,Z1757⟩,⟨Z2668,Z6884,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z315 7),(R Z4251 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,(R Z5314 u96 96),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z5821,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2927 u116 116),(R Z7200 u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z482,Z4535,Z482,Z482⟩,⟨(R u121 Z1274 121),Z5405,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2243 44),Z6186,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3323,(R Z7481 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z682 78),Z4788,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5540,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u44 Z2461 44),(R Z6526 u116 116),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3551,Z7818,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3821,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,Z5208,Z909,Z909⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z5750,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6902,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4302,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1124 u94 94),Z5334,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2046,(R Z5861 u127 127),Z2046,Z2046⟩,⟨(R u121 Z2957 121),Z7258,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4594 u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1340 u94 94),(R Z5430 u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2310,Z6294,Z2310,Z2310⟩,⟨Z3376,Z7602,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z713 7),(R Z4812 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1579,Z5570,Z1579,Z1579⟩,⟨Z2507,Z6618,Z2507,Z2507⟩,Z3619⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3861,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z969,(R (R Z5238 u96 96) u107 107),Z969,Z969⟩,⟨(R u117 Z1909 117),Z5774,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2833,(R Z7043 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u71 Z368 71),Z4379,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),Z5365,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2074 100),Z6002,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z3031 57),(R Z7305 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z575,Z4651,Z575,Z575⟩,⟨Z1376,Z5471,Z1376,Z1376⟩,⟨(R u126 Z2377 126),Z6366,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,(R Z7696 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z749 71),(R Z4836 u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),(R Z5606 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6738 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z4882 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1740 100),(R Z5629 u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2652,(R Z6808 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u78 Z291 78),Z4031,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1047 u53 53),(R Z5291 u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1969,(R Z5804 u107 107),Z1969,Z1969⟩,⟨(R (R Z2900 u54 54) u64 64),Z7158,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4446 u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u84 Z1220 84),Z5390,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2185 u108 108),Z6122,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7444 u28 28),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4730 u127 127),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u84 Z1435 84),(R Z5511 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2425,(R Z6454 u28 28),Z2425,Z2425⟩,⟨Z3503,(R (R Z7766 u28 28) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3782,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z892 84),Z5194,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1788 u36 36),(R (R Z5651 u96 96) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6888,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4262 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u30 Z1084 30),Z5320,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2007 71),(R Z5836 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),Z7224,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z490,(R Z4555 u107 107),Z490,Z490⟩,⟨(R u121 Z1280 121),Z5410,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2249 44),Z6202,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3333,(R Z7526 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z689 78),Z4792,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5544,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2482,(R Z6542 u28 28),Z2482,Z2482⟩,⟨Z3568,Z7834,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3826,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),(R Z5221 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z5755 u107 107),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6920,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4315,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,(R Z5339 u127 127),Z1129,Z1129⟩,⟨(R Z2056 u36 36),(R Z5872 u127 127),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7275,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z547,(R Z4602 u107 107),Z547,Z547⟩,⟨(R Z1362 u28 28),(R Z5436 u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6310 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3384,(R Z7630 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z720 7),Z4819,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5575,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u121 Z2541 121),Z6642,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3875,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z1001 84),(R Z5242 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1924,Z5781,Z1924,Z1924⟩,⟨Z2850,Z7063,Z2850,Z2850⟩⟩,⟨⟨Z387,Z4394,Z387,Z387⟩,⟨(R u71 Z1169 71),(R Z5372 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R Z6022 u116 116),Z2083,Z2083⟩,⟨(R u121 Z3048 121),Z7348,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z583,Z4666,Z583,Z583⟩,⟨Z1384,(R (R Z5480 u107 107) u127 127),Z1384,Z1384⟩,⟨(R u126 Z2386 126),Z6382,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,(R Z7735 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z777,(R Z4859 u107 107),Z777,Z777⟩,⟨(R u65 Z1692 65),(R Z5610 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u116 116),Z6748,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3696,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u78 Z785 78),Z4866,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1701 65),(R (R Z5616 u96 96) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z6761,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3884,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5268 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5789 u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2857,(R Z7097 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z418 65),(R Z4419 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,Z5377,Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z6054,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3104,Z7367,Z3104,Z3104⟩⟩,⟨⟨(R Z594 u108 108),Z4686,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1390,(R Z5493 u127 127),Z1390,Z1390⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6406,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3449,(R Z7742 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3753,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z4888 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1750 100),(R Z5635 u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2659,(R Z6845 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z304 7),Z4191,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u117 Z1056 117),Z5300,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1977,(R (R Z5810 u107 107) u127 127),Z1977,Z1977⟩,⟨Z2912,Z7185,Z2912,Z2912⟩⟩,⟨⟨(R u78 Z472 78),(R Z4459 u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1235,(R Z5396 u127 127),Z1235,Z1235⟩,⟨(R u44 Z2191 44),Z6146,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u126 Z3301 126),(R Z7452 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u78 Z635 78),Z4777,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1461,(R Z5516 u96 96),Z1461,Z1461⟩,⟨(R Z2449 u107 107),(R Z6494 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3521,Z7781,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z902 84),Z5200,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1794 100),Z5714,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u117 Z2751 117),Z6893,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4279 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,(R Z5326 u127 127),Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R Z5842 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7247,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z518,Z4571,Z518,Z518⟩,⟨(R (R Z1312 u28 28) u58 58),Z5421,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u44 Z2261 44),Z6230,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3353,(R Z7590 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4798 u127 127),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1558,(R Z5552 u107 107),Z1558,Z1558⟩,⟨Z2500,(R Z6566 u28 28),Z2500,Z2500⟩,Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z944 84),Z5229,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1894 u53 53),Z5761,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 Z2813 126),(R Z6993 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4334 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R Z5345 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2062 100),Z5974,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3018,(R Z7290 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u44 Z555 44),(R (R Z4619 u107 107) u127 127),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1368,(R (R Z5442 u96 96) u127 127),Z1368,Z1368⟩,⟨Z2336,Z6330,Z2336,Z2336⟩,⟨Z3412,(R Z7651 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z736 71),(R Z4828 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u30 Z1608 30),Z5584,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6670,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3719,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u78 Z797 78),(R Z4870 u107 107),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1712,(R (R Z5620 u96 96) u107 107),Z1712,Z1712⟩,⟨Z2623,(R Z6777 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R Z269 u14 14),Z3990,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5277 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1951,(R Z5794 u107 107),Z1951,Z1951⟩,⟨(R Z2876 u127 127),(R Z7128 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4431 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1203 u20 20),(R Z5382 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2136,Z6078,Z2136,Z2136⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7390 u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z598 u108 108),Z4702,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1422 84),(R Z5498 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2407,Z6422,Z2407,Z2407⟩,⟨Z3472,(R Z7751 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3759,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z856 65),(R Z4893 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1754 100),(R Z5640 u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2663 u116 116),Z6866,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4231,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u117 Z1067 117),Z5310,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1987 7),Z5817,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2924,Z7195,Z2924,Z2924⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4467 u96 96) u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1268 121),Z5401,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 Z2198 44),Z6170,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3318,(R Z7459 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z651 u69 69),Z4784,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5532,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6510,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3547,(R Z7796 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z906 84),Z5205,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1848 100),(R Z5723 u107 107),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u117 Z2764 117),Z6898,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4291,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1118,(R Z5331 u107 107),Z1118,Z1118⟩,⟨(R u71 Z2023 71),(R Z5852 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),(R Z7254 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z531,(R Z4586 u127 127),Z531,Z531⟩,⟨(R Z1336 u94 94),Z5426,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6266,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3372,(R (R Z7595 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z705,(R Z4804 u107 107),Z705,Z705⟩,⟨Z1571,(R Z5557 u107 107),Z1571,Z1571⟩,⟨Z2504,Z6590,Z2504,Z2504⟩,Z3611⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3858,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z950 84),(R Z5234 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u117 Z1903 117),Z5771,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2825,(R (R Z6999 u28 28) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z365 71),Z4362,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),(R Z5350 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,(R Z5990 u28 28),Z2071,Z2071⟩,⟨(R u57 Z3022 57),Z7296,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u44 Z564 44),Z4639,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1373,Z5466,Z1373,Z1373⟩,⟨(R Z2345 u125 125),Z6354,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3420,(R Z7692 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z745 71),(R Z4832 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5600 u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2576,(R Z6710 u116 116),Z2576,Z2576⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3732,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R (R Z4875 u107 107) u127 127),Z811,Z811⟩,⟨(R Z1736 u36 36),(R Z5625 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2635,Z6790,Z2635,Z2635⟩⟩,⟨⟨(R u78 Z287 78),Z4022,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1023,(R (R Z5284 u107 107) u127 127),Z1023,Z1023⟩,⟨Z1960,(R Z5800 u107 107),Z1960,Z1960⟩,⟨Z2888,(R Z7143 u116 116),Z2888,Z2888⟩⟩,⟨⟨Z436,(R Z4439 u96 96),Z436,Z436⟩,⟨(R u84 Z1209 84),(R Z5387 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2171,Z6110,Z2171,Z2171⟩,⟨(R u126 Z3204 126),(R Z7421 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4721,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u84 Z1429 84),(R Z5507 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2413,(R Z6442 u116 116),Z2413,Z2413⟩,⟨Z3498,(R Z7760 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z885 u20 20),Z4901,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1763,(R Z5645 u96 96),Z1763,Z1763⟩,⟨Z2671,Z6885,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z316 7),Z4254,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u30 Z1078 30),Z5317,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1995 7),Z5826,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2928,Z7201,Z2928,Z2928⟩⟩,⟨⟨(R u78 Z483 78),Z4546,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z1276 121),Z5406,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2245 44),Z6190,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3326,(R Z7486 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u78 Z683 78),Z4789,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5541 u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2463,Z6530,Z2463,Z2463⟩,⟨Z3563,Z7820,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z915,(R Z5209 u96 96),Z915,Z915⟩,⟨(R (R u100 Z1866 100) u108 108),(R Z5752 u127 127),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6906,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4306,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1126 u94 94),Z5335,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2052 u36 36),(R Z5862 u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2961 121),Z7262,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4595 u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1341,(R Z5433 u96 96),Z1341,Z1341⟩,⟨(R (R Z2316 u46 46) u61 61),Z6298,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3378,(R Z7603 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z714 7),(R Z4813 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1590,(R Z5571 u127 127),Z1590,Z1590⟩,⟨(R u57 Z2509 57),(R Z6622 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3862,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z997 84),(R Z5239 u96 96),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u117 Z1911 117),Z5776,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2834,Z7044,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z369 71),Z4382,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),Z5366,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2075 100),Z6006,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z3033 57),(R Z7322 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z577,Z4654,Z577,Z577⟩,⟨Z1377,(R Z5472 u127 127),Z1377,Z1377⟩,⟨(R u126 Z2380 126),Z6370,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,Z7717,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4837 u96 96) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),(R (R Z5607 u96 96) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6739,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z4883,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1741 100),(R Z5630 u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2655,Z6815,Z2655,Z2655⟩⟩,⟨⟨Z292,Z4038,Z292,Z292⟩,⟨(R Z1049 u53 53),Z5293,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1971,(R Z5805 u107 107),Z1971,Z1971⟩,⟨(R (R Z2902 u54 54) u64 64),Z7164,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4447 u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u84 Z1221 84),Z5391,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2186 u108 108),Z6126,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3231,(R Z7446 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z628 78),Z4768,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1436,(R (R Z5512 u96 96) u107 107),Z1436,Z1436⟩,⟨Z2427,Z6458,Z2427,Z2427⟩,⟨Z3505,(R Z7767 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z894 84),(R Z5195 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1789 u36 36),(R (R Z5652 u96 96) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6889,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4263 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u30 Z1087 30),Z5321,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2010 71),(R Z5837 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2941 57),(R Z7225 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z499,Z4559,Z499,Z499⟩,⟨Z1282,(R Z5411 u127 127),Z1282,Z1282⟩,⟨(R u44 Z2252 44),Z6206,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3335,(R Z7568 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u78 Z691 78),Z4793,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5546,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2488,(R Z6546 u28 28),Z2488,Z2488⟩,⟨Z3570,(R Z7846 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3827,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),(R Z5222 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z5756 u107 107),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6926,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4318 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R Z5341 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2057 100),Z5954,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7276 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z548,(R Z4603 u107 107),Z548,Z548⟩,⟨(R Z1363 u28 28),(R Z5437 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2321 u61 61),Z6314,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3385,Z7631,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z722 7),Z4821,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5576 u127 127),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u121 Z2542 121),(R Z6646 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3637⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3880,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1002 84),(R Z5244 u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1925,(R Z5782 u127 127),Z1925,Z1925⟩,⟨(R Z2851 u53 53),(R Z7072 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4399,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),(R Z5373 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),Z6026,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),Z7350,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z584,(R Z4670 u127 127),Z584,Z584⟩,⟨Z1385,Z5486,Z1385,Z1385⟩,⟨(R u126 Z2388 126),Z6390,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,(R Z7736 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z779 u14 14),Z4861,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1694 65),(R Z5611 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2608 u116 116),(R Z6754 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40481 ok40481)
