import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s26742 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1116976278525018136) (lf 155653) (lf 155653)) (node (lf 59926672416781) (lf 8855401025763917086774) (lf 59926672416781) (lf 59926672416781)) (node (lf 135804116066455) (lf 118757994070048) (lf 135804116066455) (lf 135804116066455)) (lf 3227975)) (node (node (lf 1187857) (lf 85765396987932) (lf 1187857) (lf 1187857)) (node (lf 1107989974220062870) (lf 8043744303011894837332) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1585320401457250336) (lf 3187075)) (node (node (lf 1253401) (lf 117653515960364) (lf 1253401) (lf 1253401)) (node (lf 12953567392) (lf 7674539163777948139528) (lf 12953567392) (lf 12953567392)) (lf 13577312605488510992432) (lf 105557411594251)) (node (node (lf 6375858207) (lf 1116994970222805044) (lf 6375858207) (lf 6375858207)) (node (lf 16040730831) (lf 118756651892748) (lf 16040730831) (lf 16040730831)) (lf 3244303) (lf 1035933474257109003))) (node (node (node (lf 188423) (lf 7896026202248525037592) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 9150503897146556252218) (lf 7449600047) (lf 7449600047)) (node (lf 136904298930329) (lf 972881984928333872) (lf 136904298930329) (lf 136904298930329)) (lf 3424597)) (node (node (lf 14027071633) (lf 963856087936040988) (lf 14027071633) (lf 14027071633)) (node (lf 11584834534455804051482) (lf 8486484176279750525014) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 61029942616135) (lf 126452897726475)) (node (node (lf 119307280490633) (lf 864793387331960876) (lf 119307280490633) (lf 119307280490633)) (node (lf 98531217821735768159698950) (lf 7453376393276635529224) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2023603) (lf 112155286732811)) (node (node (lf 53330676293661) (lf 963886874261880884) (lf 53330676293661) (lf 53330676293661)) (node (lf 132505178595533) (lf 7674737328758622568468) (lf 132505178595533) (lf 132505178595533)) (lf 3391773) (lf 981902375571374166))) (node (node (node (lf 1269899) (lf 7822284261949826400280) (lf 1269899) (lf 1269899)) (node (lf 12953460911) (lf 8043735284817523802176) (lf 12953460911) (lf 12953460911)) (node (lf 1843419) (lf 999907975907491910) (lf 1843419) (lf 1843419)) (lf 3342687)) (node (node (lf 29139004497941) (lf 7527136358968959959068) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074909) (lf 9150621011627589025888) (lf 4094074909) (lf 4094074909)) (lf 7584161895) (lf 963853888912556043)) (node (node (lf 102815008776339) (lf 1117004865827602476) (lf 102815008776339) (lf 102815008776339)) (node (lf 1663051) (lf 5903624713299868942348) (lf 1663051) (lf 1663051)) (lf 7986667575) (lf 136347495333899)) (node (node (lf 123708011454617) (lf 1080987063388209204) (lf 123708011454617) (lf 123708011454617)) (node (lf 14295916739) (lf 8191102048734865047574) (lf 14295916739) (lf 14295916739)) (lf 3309867) (lf 1080987064931844192))) (node (node (node (lf 81605370723245044590002182) (lf 8486457120597125791768) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4094074901) (lf 8855473088855513284672) (lf 4094074901) (lf 4094074901)) (lf 6376054863) (lf 3441009)) (node (node (lf 84023517546408279848181766) (lf 8486466129995403804700) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 864796144299327646) (lf 630578721601978376) (lf 864796144299327646) (lf 864796144299327646)) (lf 16175194343) (lf 918820090991050763)) (node (node (lf 10478020867438799912972) (lf 1117019159478976556) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14027432139) (lf 972862191302819852) (lf 14027432139) (lf 14027432139)) (lf 7449862207) (lf 1116992772206690358)) (node (node (lf 88859811120685952352403462) (lf 8855301946572114755638) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834326425623) (lf 7305631313796454940698) (lf 47834326425623) (lf 47834326425623)) (lf 3178809) (lf 7822122132363240767512)))) (node (node (node (node (lf 548875) (lf 918817891967991832) (lf 548875) (lf 548875)) (node (lf 11068532865973856059404) (lf 9150566945342316298294) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 9076770979996205891734) (lf 8781505954281794551846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3408201)) (node (node (lf 5435957257) (lf 954848888547016732) (lf 5435957257) (lf 5435957257)) (node (lf 4362526745) (lf 9150548947436481200212) (lf 4362526745) (lf 4362526745)) (lf 123710025179345) (lf 3416479)) (node (node (lf 1677910025) (lf 131948911951916) (lf 1677910025) (lf 1677910025)) (node (lf 1630403) (lf 720650714149552136) (lf 1630403) (lf 1630403)) (lf 132507191877809) (lf 123151745122315)) (node (node (lf 14966595743) (lf 981890277923356724) (lf 14966595743) (lf 14966595743)) (node (lf 14966972615) (lf 972859992816402452) (lf 14966972615) (lf 14966972615)) (lf 3178773) (lf 954875276826345483))) (node (node (node (lf 1237127) (lf 8855256894083166552088) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 8265123232001670463546) (lf 16040468655) (lf 16040468655)) (node (lf 1117015867454570648) (lf 7674737351848366751806) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3359063)) (node (node (lf 1812127763) (lf 1080949679992504348) (lf 1812127763) (lf 1812127763)) (node (lf 104466155454634) (lf 8855446079352376918102) (lf 104466155454634) (lf 104466155454634)) (lf 61029808136231) (lf 83566373568519)) (node (node (lf 972861642219094152) (lf 1116994970222805036) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 963883583311200390) (lf 8781541966586139164680) (lf 963883583311200390) (lf 963883583311200390)) (lf 958549) (lf 117653515960331)) (node (node (lf 87046201075363972919787536) (lf 1080980466318344244) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 132506252353681) (lf 972891878654083092) (lf 132506252353681) (lf 132506252353681)) (lf 3522845) (lf 1035945571099918422))) (node (node (node (lf 85771571798154) (lf 8486367048604578218008) (lf 85771571798154) (lf 85771571798154)) (node (lf 16174817457) (lf 9150539929242110165056) (lf 16174817457) (lf 16174817457)) (node (lf 1843413) (lf 999917878491463760) (lf 1843413) (lf 1843413)) (lf 3490145)) (node (node (lf 83418980732527781374738436) (lf 8486367050803601473564) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362592311) (lf 720652914045222924) (lf 4362592311) (lf 4362592311)) (lf 1949898) (lf 1008889885857349643)) (node (node (lf 8043492070650799079562) (lf 1035944469373550636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13758980291) (lf 7010429357724455305228) (lf 13758980291) (lf 13758980291)) (lf 16577781975) (lf 918834384642424843)) (node (node (lf 8265006124671624773784) (lf 1117024657037197364) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 14430134419) (lf 8191210135125922136086) (lf 14430134419) (lf 14430134419)) (lf 3506477) (lf 1080990363466727526))) (node (node (node (lf 1433745) (lf 8265105198911463276568) (lf 1433745) (lf 1433745)) (node (lf 4228309015) (lf 8855392030659290234956) (lf 4228309015) (lf 4228309015)) (lf 122610245099727) (lf 3359091)) (node (node (lf 118207768879251) (lf 9150566931048665137180) (lf 118207768879251) (lf 118207768879251)) (node (lf 1581121) (lf 7305577260705321746440) (lf 1581121) (lf 1581121)) (lf 132507192058031) (lf 963856087935844363)) (node (node (lf 10805813397) (lf 918834384642424884) (lf 10805813397) (lf 10805813397)) (node (lf 5436465223) (lf 7305658327697637818380) (lf 5436465223) (lf 5436465223)) (lf 210014103650366) (lf 1116994971229945914)) (node (node (lf 127005875364007) (lf 8265060179407863906358) (lf 127005875364007) (lf 127005875364007)) (node (lf 12618104419007622332438) (lf 999917874867585050) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3309881) (lf 8486204919017992585240)))) (node (node (node (node (lf 1597575) (lf 1008889885857579032) (lf 1597575) (lf 1597575)) (node (lf 3288719399) (lf 8855473083357955145782) (lf 3288719399) (lf 3288719399)) (node (lf 136903762043093) (lf 936839988938145830) (lf 136903762043093) (lf 136903762043093)) (lf 3195211)) (node (node (lf 9731940489) (lf 1035913683047645212) (lf 9731940489) (lf 9731940489)) (node (lf 8120705077) (lf 9150566961834990714964) (lf 8120705077) (lf 8120705077)) (lf 15101272225) (lf 3539325)) (node (node (lf 2214797321) (lf 918834384642424876) (lf 2214797321) (lf 2214797321)) (node (lf 14161633475) (lf 747672311913824264) (lf 14161633475) (lf 14161633475)) (lf 16174940336) (lf 100059182432263)) (node (node (lf 12819095703) (lf 1116998268757737524) (lf 12819095703) (lf 12819095703)) (node (lf 6510223439) (lf 7305631310497920057364) (lf 6510223439) (lf 6510223439)) (lf 3277079) (lf 963886874261880843))) (node (node (node (lf 10268844169) (lf 7822257240352062128152) (lf 10268844169) (lf 10268844169)) (node (lf 12819226791) (lf 9150620990736868098106) (lf 12819226791) (lf 12819226791)) (node (lf 1558297154224275530) (lf 936853183077679166) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3359067)) (node (node (lf 12013707411) (lf 7896026204447548293148) (lf 12013707411) (lf 12013707411)) (node (lf 4362575931) (lf 9150666042126304673878) (lf 4362575931) (lf 4362575931)) (lf 135805726941351) (lf 819738698689216523)) (node (node (lf 50031738724379) (lf 981890277923356716) (lf 50031738724379) (lf 50031738724379)) (node (lf 8486466157489704943750) (lf 8191291192222633558024) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8121147495) (lf 119856096297012)) (node (node (lf 123708011454623) (lf 1035945568885194804) (lf 123708011454623) (lf 123708011454623)) (node (lf 1080987069898670224) (lf 7305604289999667413014) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3293473) (lf 1008926169741606923))) (node (node (node (lf 253969) (lf 7896125281440327368728) (lf 253969) (lf 253969)) (node (lf 3691421747) (lf 8855401031261475225664) (lf 3691421747) (lf 3691421747)) (node (lf 1745053) (lf 122060287049822) (lf 1745053) (lf 1745053)) (lf 3424615)) (node (node (lf 85772108734610) (lf 9150503880653881835548) (lf 85772108734610) (lf 85772108734610)) (node (lf 106115691405487) (lf 999876090942701580) (lf 106115691405487) (lf 106115691405487)) (lf 7584194637) (lf 1116976279532273688)) (node (node (lf 1286173) (lf 1008923970718318636) (lf 1286173) (lf 1286173)) (node (lf 8043708269824413548682) (lf 972858892767887372) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2039929) (lf 963870381587218443)) (node (node (lf 2886000675) (lf 8486340043499488362550) (lf 2886000675) (lf 2886000675)) (node (lf 186924762046546) (lf 8191246163922941165590) (lf 186924762046546) (lf 186924762046546)) (lf 3244337) (lf 1117024657037197319))) (node (node (node (lf 1695883) (lf 8855419023669752184856) (lf 1695883) (lf 1695883)) (node (lf 105015642742935) (lf 9150548943038434689100) (lf 105015642742935) (lf 105015642742935)) (lf 1008928926708973726) (lf 3252619)) (node (node (lf 100615985488019) (lf 8855473069064303984668) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592289) (lf 6124994647185017716744) (lf 4362592289) (lf 4362592289)) (lf 1974385) (lf 1008892087766876188)) (node (node (lf 2214846487) (lf 1008906378532012084) (lf 2214846487) (lf 2214846487)) (node (lf 6375989323) (lf 7453376395475658784780) (lf 6375989323) (lf 6375989323)) (lf 3482023) (lf 963875882433953856)) (node (node (lf 11879637129) (lf 8043735279319965663286) (lf 11879637129) (lf 11879637129)) (node (lf 135804653084887) (lf 972881983854592032) (lf 135804653084887) (lf 135804653084887)) (lf 3522875) (lf 819738698689380376)))) (node (node (node (node (lf 106662426919046) (lf 6863008534118911098904) (lf 106662426919046) (lf 106662426919046)) (node (lf 4228243499) (lf 7896071256936496496698) (lf 4228243499) (lf 4228243499)) (node (lf 136903762043033) (lf 999890383721447462) (lf 136903762043033) (lf 136903762043033)) (lf 3457357)) (node (node (lf 10805715081) (lf 837755296490618908) (lf 10805715081) (lf 10805715081)) (node (lf 1405189058732671000) (lf 8855473099850629562452) (lf 1405189058732671000) (lf 1405189058732671000)) (lf 6913024067) (lf 3441023)) (node (node (lf 119307817394327) (lf 1008906378532012076) (lf 119307817394327) (lf 119307817394327)) (node (lf 14228750530) (lf 7674701293364533772296) (lf 14228750530) (lf 14228750530)) (lf 974931) (lf 105562176487476)) (node (node (lf 1318945) (lf 1008918473160097844) (lf 1318945) (lf 1318945)) (node (lf 62128917192781) (lf 7674593213570546450452) (lf 62128917192781) (lf 62128917192781)) (lf 3244315) (lf 1035944469373550603))) (node (node (node (lf 221195) (lf 8486340027006813945880) (lf 221195) (lf 221195)) (node (lf 62125695688749) (lf 8043699256020504772672) (lf 62125695688749) (lf 62125695688749)) (node (lf 12765570287405265141786) (lf 8191291226307494019142) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3490139)) (node (node (lf 12013756563) (lf 8855256896282189807644) (lf 12013756563) (lf 12013756563)) (node (lf 4362575925) (lf 8855473103149164445786) (lf 4362575925) (lf 4362575925)) (lf 135255904018598) (lf 918817891967762443)) (node (node (lf 102815008792731) (lf 954875276826345516) (lf 102815008792731) (lf 102815008792731)) (node (lf 7047094281) (lf 999873891047030792) (lf 7047094281) (lf 7047094281)) (lf 974935) (lf 126450682724363)) (node (node (lf 106113677893777) (lf 1035947767908483124) (lf 106113677893777) (lf 106113677893777)) (node (lf 6107603027) (lf 720658410730946582) (lf 6107603027) (lf 6107603027)) (lf 3260711) (lf 1117012562409111563))) (node (node (node (lf 647179) (lf 8855355973274968883224) (lf 647179) (lf 647179)) (node (lf 12282388627) (lf 9150566950839874437184) (lf 12282388627) (lf 12282388627)) (lf 53332690034775) (lf 3309935)) (node (node (lf 1237015) (lf 8855392004271011168284) (lf 1237015) (lf 1237015)) (node (lf 105015911309487) (lf 130849736343656) (lf 105015911309487) (lf 105015911309487)) (lf 7584211047) (lf 819740903148535836)) (node (node (lf 18143888187405) (lf 1117012562409111596) (lf 18143888187405) (lf 18143888187405)) (node (lf 1495239061920104460) (lf 5903633720499123699724) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16712122584) (lf 1035927978913873974)) (node (node (lf 10846928735012479320070) (lf 7896071254737473241142) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14564368533) (lf 936831192845123606) (lf 14564368533) (lf 14564368533)) (lf 3391797) (lf 702645108243398680))) (node (node (node (lf 1433759) (lf 9150593950447406153752) (lf 1433759) (lf 1433759)) (node (lf 855784546461073558) (lf 9150593979034708475980) (lf 855784546461073558) (lf 855784546461073558)) (lf 1843297) (lf 3449251)) (node (node (lf 6715326495144419672198) (lf 102258474123308) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11806208975238779502624) (lf 972859992011096072) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 62129856913457) (lf 1116978477548142603)) (node (node (lf 4228112411) (lf 864793387331960884) (lf 4228112411) (lf 4228112411)) (node (lf 7449862223) (lf 891789699013197836) (lf 7449862223) (lf 7449862223)) (lf 3260681) (lf 1008911876090232839)) (node (node (lf 10994520702000933650442) (lf 9150539923744552026166) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 118211661586583) (lf 891800694129475616) (lf 118211661586583) (lf 118211661586583)) (lf 3350935) (lf 981868287690637336))))) (node (node (node (node (node (lf 286725) (lf 819738698689445912) (lf 286725) (lf 286725)) (node (lf 11068316686594672508940) (lf 9150548930943806783542) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 9076798002144061571270) (lf 7305766428382346068006) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260743)) (node (node (lf 1140957193) (lf 819740897712635932) (lf 1140957193) (lf 1140957193)) (node (lf 4362526773) (lf 8265105231896812109908) (lf 4362526773) (lf 4362526773)) (lf 1585320401457250336) (lf 3219847)) (node (node (lf 1677910037) (lf 119852807651372) (lf 1677910037) (lf 1677910037)) (node (lf 106115624206496) (lf 693629116385280008) (lf 106115624206496) (lf 106115624206496)) (lf 13577312605488510795824) (lf 112155286667275)) (node (node (lf 10805829787) (lf 918839882200645684) (lf 10805829787) (lf 10805829787)) (node (lf 13893198023) (lf 5903633724897170210836) (lf 13893198023) (lf 13893198023)) (lf 3260687) (lf 1116998268757737479))) (node (node (node (lf 319495) (lf 8043600154838469885976) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 9150539925943575281722) (lf 11879702699) (lf 11879702699)) (node (lf 1117015867454570708) (lf 8191210149419573297200) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3473749)) (node (node (lf 14027202705) (lf 981870486713958428) (lf 14027202705) (lf 14027202705)) (node (lf 11584825526706189451290) (lf 8855419057754612645974) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 61029942616103) (lf 702645113813434392)) (node (node (lf 119307817394313) (lf 963872580610506796) (lf 119307817394313) (lf 119307817394313)) (node (lf 118211393151171) (lf 972886380290555912) (lf 118211393151171) (lf 118211393151171)) (lf 1728691) (lf 116557292929076)) (node (node (lf 53330676293657) (lf 981901273039798324) (lf 53330676293657) (lf 53330676293657)) (node (lf 132506252353743) (lf 972886381095862292) (lf 132506252353743) (lf 132506252353743)) (lf 3440925) (lf 981902372551442443))) (node (node (node (lf 1400971) (lf 7896071238244798824472) (lf 1400971) (lf 1400971)) (node (lf 16174686383) (lf 8265096213702441074752) (lf 16174686383) (lf 16174686383)) (node (lf 1794261) (lf 8781650087062056714310) (lf 1794261) (lf 1794261)) (lf 3375457)) (node (node (lf 46731190542357) (lf 7896071240443822080028) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009373) (lf 9150666047623862812768) (lf 4094009373) (lf 4094009373)) (lf 8121032807) (lf 981868290710913048)) (node (node (lf 120409073901723) (lf 963886874261880876) (lf 120409073901723) (lf 120409073901723)) (node (lf 12175256455500821782538) (lf 6124985642184786214924) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 16712130791) (lf 136348770959412)) (node (node (lf 123708011454609) (lf 1117015860944044084) (lf 123708011454609) (lf 123708011454609)) (node (lf 14295916691) (lf 747680008495218710) (lf 14295916691) (lf 14295916691)) (lf 3375405) (lf 1117015860944044039))) (node (node (node (lf 1187979) (lf 8855392002071987912728) (lf 1187979) (lf 1187979)) (node (lf 11363716799950764785684) (lf 9150620994035402981440) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 6376054815) (lf 3457393)) (node (node (lf 84023517546408279781031942) (lf 8855401011470265925660) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864796144299262110) (lf 5534689829625983565832) (lf 864796144299262110) (lf 864796144299262110)) (lf 16175194319) (lf 954848891969896476)) (node (node (lf 88521223397525) (lf 1117024657037197356) (lf 88521223397525) (lf 88521223397525)) (node (lf 1712333) (lf 7305631306099873546252) (lf 1712333) (lf 1712333)) (lf 210014640652382) (lf 1116992771199516683)) (node (node (lf 12282355879) (lf 9150449851752004452406) (lf 12282355879) (lf 12282355879)) (node (lf 52232641372183) (lf 972865490777276442) (lf 52232641372183) (lf 52232641372183)) (lf 3211577) (lf 7895909108658213191704)))) (node (node (node (node (lf 286739) (lf 954846689523826712) (lf 286739) (lf 286739)) (node (lf 11068532865974057410572) (lf 8486511180285328752694) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 9076798002144061472918) (lf 7674737338654227218470) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3424585)) (node (node (lf 3288604689) (lf 963856087935975452) (lf 3288604689) (lf 3288604689)) (node (lf 8120705079) (lf 8265123246295321624660) (lf 8120705079) (lf 8120705079)) (lf 123710025179297) (lf 3441021)) (node (node (lf 18143619751945) (lf 136347495333932) (lf 18143619751945) (lf 18143619751945)) (node (lf 1663171) (lf 7010510420318724866056) (lf 1663171) (lf 1663171)) (lf 16175186128) (lf 126450682658827)) (node (node (lf 10671579287) (lf 1008911876090232884) (lf 10671579287) (lf 10671579287)) (node (lf 16040714439) (lf 675621314945531924) (lf 16040714439) (lf 16040714439)) (lf 3162391) (lf 981896874993221643))) (node (node (node (lf 1368199) (lf 9150404799263056248856) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 9150566947541339553850) (lf 11745452199) (lf 11745452199)) (node (lf 1117015867454554264) (lf 8191246185913173721150) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3408215)) (node (node (lf 5570224147) (lf 1116978477548339228) (lf 5570224147) (lf 5570224147)) (node (lf 104466155454618) (lf 9150593984532266614870) (lf 104466155454618) (lf 104466155454618)) (lf 108203214782563847118798886) (lf 83571943833624)) (node (node (lf 972865490711134344) (lf 918839882200645676) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1035941177349128326) (lf 7674755336560062316552) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 958517) (lf 119852807651335)) (node (node (lf 88521357631641) (lf 1117009263874179124) (lf 88521357631641) (lf 88521357631641)) (node (lf 1080987069898670284) (lf 999917874464931860) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3178785) (lf 1035945568885194763))) (node (node (node (lf 112159850864778) (lf 8855301930079440338968) (lf 112159850864778) (lf 112159850864778)) (node (lf 16174686353) (lf 8043744292016778559552) (lf 16174686353) (lf 16174686353)) (node (lf 1843405) (lf 118761215295568) (lf 1843405) (lf 1843405)) (lf 3514795)) (node (node (lf 86321931657363) (lf 8855301932278463594524) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228341815) (lf 792710508083281932) (lf 4228341815) (lf 4228341815)) (lf 1949866) (lf 1035911486239457304)) (node (node (lf 8043618172539944263818) (lf 1080980466318344236) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14698520779) (lf 7305577262904345001996) (lf 14698520779) (lf 14698520779)) (lf 16577781943) (lf 954863185621057590)) (node (node (lf 8265006124671624773776) (lf 7822257256844736544822) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14698569923) (lf 855766399552307222) (lf 14698569923) (lf 14698569923)) (lf 3522861) (lf 1080990361923141643))) (node (node (node (lf 1695889) (lf 8486466127796380549144) (lf 1695889) (lf 1695889)) (node (lf 3691307031) (lf 9150539935839179931724) (lf 3691307031) (lf 3691307031)) (lf 122610245099679) (lf 3391859)) (node (node (lf 100615985504407) (lf 8486511165991677591580) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362592317) (lf 7674512142180183867400) (lf 4362592317) (lf 4362592317)) (lf 16040911055) (lf 981870486713761803)) (node (node (lf 720662262378037388) (lf 954863182198259764) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6376005711) (lf 7453232280287582666764) (lf 6376005711) (lf 6376005711)) (lf 3187075) (lf 1116994970222805003)) (node (node (lf 1035927981531652230) (lf 8855355989767643299894) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12618104422856248573974) (lf 7305703374689027883040) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3359035) (lf 8855139800492854706200)))) (node (node (node (node (lf 1204363) (lf 1035911484024455192) (lf 1204363) (lf 1204363)) (node (lf 4228259887) (lf 9150620988537844842550) (lf 4228259887) (lf 4228259887)) (node (lf 119311441764505) (lf 8781587019075087368230) (lf 119311441764505) (lf 119311441764505)) (lf 3342667)) (node (node (lf 10805715085) (lf 1080949679992438812) (lf 10805715085) (lf 10805715085)) (node (lf 8120606745) (lf 8486511196778003169364) (lf 8120606745) (lf 8120606745)) (lf 15101206689) (lf 3359103)) (node (node (lf 88520954929301) (lf 954863182198259756) (lf 88520954929301) (lf 88520954929301)) (node (lf 1679555) (lf 8781397851398063046664) (lf 1679555) (lf 1679555)) (lf 974965) (lf 100064618266676)) (node (node (lf 14966579351) (lf 954875276826345524) (lf 14966579351) (lf 14966579351)) (node (lf 7583965263) (lf 7674566191972782178324) (lf 7583965263) (lf 7583965263)) (lf 3293463) (lf 981901273039798283))) (node (node (node (lf 83572548509830) (lf 7896044216647034552344) (lf 83572548509830) (lf 83572548509830)) (node (lf 16040452263) (lf 9150666026733141884986) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224275482) (lf 999903577860980798) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391835)) (node (node (lf 10403111059) (lf 8043600157037493141532) (lf 10403111059) (lf 10403111059)) (node (lf 4094124085) (lf 8486511200076538052698) (lf 4094124085) (lf 4094124085)) (lf 131407143297191) (lf 837753102634795032)) (node (node (lf 50031738740763) (lf 1008911876090232876) (lf 50031738740763) (lf 50031738740763)) (node (lf 7047094343) (lf 8781587002582412951560) (lf 7047094343) (lf 7047094343)) (lf 8121147479) (lf 123154362794036)) (node (node (lf 88521223381137) (lf 1080981565829988404) (lf 88521223381137) (lf 88521223381137)) (node (lf 1080987069898653840) (lf 6125039690877872898070) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3162407) (lf 1035947767908483083))) (node (node (node (lf 385041) (lf 8043699234030272217112) (lf 385041) (lf 385041)) (node (lf 3959857203) (lf 9150548936441364922432) (lf 3959857203) (lf 3959857203)) (node (lf 1679517) (lf 1071978764487688286) (lf 1679517) (lf 1679517)) (lf 3457383)) (node (node (lf 116558434312338) (lf 7896161312436369653788) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115691405471) (lf 936836691275677728) (lf 106115691405471) (lf 106115691405471)) (lf 7584194605) (lf 1116976278524854283)) (node (node (lf 18143888236565) (lf 1035945568885194796) (lf 18143888236565) (lf 18143888236565)) (node (lf 1679437) (lf 8191020978444014092300) (lf 1679437) (lf 1679437)) (lf 1693419988264583272) (lf 981884780365135883)) (node (node (lf 3422871587) (lf 9150422830154240180278) (lf 3422871587) (lf 3422871587)) (node (lf 1531287650685304852) (lf 891795196571336726) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3260721) (lf 1117024658043895920))) (node (node (node (lf 1302663) (lf 9150566928849641881624) (lf 1302663) (lf 1302663)) (node (lf 135802505322663) (lf 8265123241897275113548) (lf 135802505322663) (lf 135802505322663)) (lf 1008928926708908190) (lf 3375481)) (node (node (lf 118208171532435) (lf 9150620974244193681436) (lf 118208171532435) (lf 118208171532435)) (node (lf 35738356162593) (lf 7010438362724686807048) (lf 35738356162593) (lf 35738356162593)) (lf 62129856946281) (lf 1035913685262712860)) (node (node (lf 4228128799) (lf 1035927976698888244) (lf 4228128799) (lf 4228128799)) (node (lf 7449731147) (lf 7674737324360576057356) (lf 7449731147) (lf 7449731147)) (lf 3514795) (lf 963875879145439243)) (node (node (lf 1450121) (lf 8265096208204882935862) (lf 1450121) (lf 1450121)) (node (lf 122610110881943) (lf 8191210140623480274976) (lf 122610110881943) (lf 122610110881943)) (lf 3244351) (lf 864774695634173976)))) (node (node (node (node (lf 872488965) (lf 7084369463003828371480) (lf 872488965) (lf 872488965)) (node (lf 7449468971) (lf 8265006138411358617658) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930389) (lf 8781650069469870669862) (lf 136904298930389) (lf 136904298930389)) (lf 3490125)) (node (node (lf 11879456905) (lf 864776894657495068) (lf 11879456905) (lf 11879456905)) (node (lf 1531963) (lf 9150621005030519259220) (lf 1531963) (lf 1531963)) (lf 1594330349826490402) (lf 3473791)) (node (node (lf 119307280507017) (lf 1035927976698888236) (lf 119307280507017) (lf 119307280507017)) (node (lf 1630279) (lf 8191210127429340741640) (lf 1630279) (lf 1630279)) (lf 679987) (lf 105557411659787)) (node (node (lf 53328528793629) (lf 1035940071326974004) (lf 53328528793629) (lf 53328528793629)) (node (lf 7584096337) (lf 8191102047635353419796) (lf 7584096337) (lf 7584096337)) (lf 3277083) (lf 1117009264881107028))) (node (node (node (lf 352267) (lf 8855274908481676066840) (lf 352267) (lf 352267)) (node (lf 62126769446957) (lf 8486421113790339317824) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698504347) (lf 936857581124190278) (lf 14698504347) (lf 14698504347)) (lf 3539291)) (node (node (lf 14161240211) (lf 9150404801462079504412) (lf 14161240211) (lf 14161240211)) (node (lf 4362575917) (lf 9150621008329054142554) (lf 4362575917) (lf 4362575917)) (lf 130857387475110) (lf 954846692946640920)) (node (node (lf 102814874558611) (lf 963882476215304236) (lf 102814874558611) (lf 102814874558611)) (node (lf 180326886932550) (lf 1071931485487693832) (lf 180326886932550) (lf 180326886932550)) (lf 974903) (lf 131950455947316)) (node (node (lf 123708011454621) (lf 1080983764853276724) (lf 123708011454621) (lf 123708011454621)) (node (lf 6107619411) (lf 8781370837496880168982) (lf 6107619411) (lf 6107619411)) (lf 3309863) (lf 1117012563684425818))) (node (node (node (lf 385055) (lf 9150503878454858579992) (lf 385055) (lf 385055)) (node (lf 12550824083) (lf 8486511185782886891584) (lf 12550824083) (lf 12550824083)) (lf 6510338139) (lf 3342703)) (node (node (lf 47832447000599) (lf 9150539909450900865052) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911309471) (lf 5460866824533992112136) (lf 105015911309471) (lf 105015911309471)) (lf 7449927759) (lf 819740897712504843)) (node (node (lf 10478020867438799962132) (lf 1035951066443415596) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12249124497688531386380) (lf 7305586270103599759372) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 2040024) (lf 1035927976698888203)) (node (node (lf 10847144907794593103878) (lf 8043645207327418089526) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564368533) (lf 8781587010278994346006) (lf 14564368533) (lf 14564368533)) (lf 3424565) (lf 6715317487938654404632))) (node (node (node (lf 1695903) (lf 8855473066865280729112) (lf 1695903) (lf 1695903)) (node (lf 1107989974220161190) (lf 8855473095452583051340) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 53332689952801) (lf 3473785)) (node (node (lf 7895918115861830975622) (lf 105557411659820) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115691323553) (lf 8191029983444245594120) (lf 106115691323553) (lf 106115691323553)) (lf 62129856716849) (lf 3490021387)) (node (node (lf 6375596059) (lf 981886979388424244) (lf 6375596059) (lf 6375596059)) (node (lf 14027448523) (lf 909804097522712588) (lf 14027448523) (lf 14027448523)) (lf 3293449) (lf 1008911878707740736)) (node (node (lf 12550791339) (lf 8043744286519220420662) (lf 12550791339) (lf 12550791339)) (node (lf 135804653068487) (lf 972891879459389472) (lf 135804653068487) (lf 135804653068487)) (lf 3522881) (lf 1008889885857513496))))) (node (node (node (node (node (lf 155659) (lf 837753097467363352) (lf 155659) (lf 155659)) (node (lf 11068532865974057410602) (lf 8265123229802647207990) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8191327264458147414166) (lf 8191210143922015158310) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3293511)) (node (node (lf 2214731785) (lf 837755296490553372) (lf 2214731785) (lf 2214731785)) (node (lf 3691421721) (lf 8486466160781729382484) (lf 3691421721) (lf 3691421721)) (lf 193520556703776) (lf 3375485)) (node (node (lf 18143619768329) (lf 123151745187884) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953452704) (lf 7305631303900850290696) (lf 12953452704) (lf 12953452704)) (lf 13577312605488242360368) (lf 116553870049291)) (node (node (lf 10805829783) (lf 954868679756480564) (lf 10805829783) (lf 10805829783)) (node (lf 14966972619) (lf 7305586274501646270484) (lf 14966972619) (lf 14966972619)) (lf 3293455) (lf 1116998269764829248))) (node (node (node (lf 581639) (lf 8264961083723387158552) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 8265105217603160948794) (lf 11879702695) (lf 11879702695)) (node (lf 1008925627905638552) (lf 891809490222497840) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3490133)) (node (node (lf 1204243) (lf 1008892084880834588) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 9150566962934502342742) (lf 105015911211163) (lf 105015911211163)) (lf 57731273252903) (lf 702645106632753163)) (node (node (lf 720660063086346376) (lf 1008908577555300396) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 127008023044291) (lf 8191246156226359771144) (lf 127008023044291) (lf 127008023044291)) (lf 16510501042) (lf 116553870114827)) (node (node (lf 87045020344130017658339344) (lf 1008922871206674484) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 132506252353741) (lf 8191246162823429537812) (lf 132506252353741) (lf 132506252353741)) (lf 3473693) (lf 1008923973335646294))) (node (node (node (lf 1663115) (lf 8043645190834743672856) (lf 1663115) (lf 1663115)) (node (lf 132504104607919) (lf 8486457142587358347328) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794253) (lf 999917878088810570) (lf 1794253) (lf 1794253)) (lf 3408225)) (node (node (lf 46732801155093) (lf 8043645193033766928412) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564735) (lf 9150666050922397696102) (lf 1564735) (lf 1564735)) (lf 8121098345) (lf 981868287690473483)) (node (node (lf 120409073868947) (lf 981901273039798316) (lf 120409073868947) (lf 120409073868947)) (node (lf 12175256455500754599946) (lf 6272559594774731063308) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712130775) (lf 864791193073483830)) (node (node (lf 7084274890716363292816) (lf 1080990361923141684) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 14698602707) (lf 8781397859094644441110) (lf 14698602707) (lf 14698602707)) (lf 3391789) (lf 1117015861950873696))) (node (node (node (lf 1187975) (lf 9150539907251877609496) (lf 1187975) (lf 1187975)) (node (lf 1499191) (lf 9150666030031676768320) (lf 1499191) (lf 1499191)) (lf 105784551419033653416149022) (lf 3482023)) (node (node (lf 87421443301523) (lf 9150548916650155622428) (lf 87421443301523) (lf 87421443301523)) (node (lf 864796144030826654) (lf 5903624711100845686792) (lf 864796144030826654) (lf 864796144030826654)) (lf 16175194287) (lf 954848888546885643)) (node (node (lf 10537361557) (lf 837769590141796404) (lf 10537361557) (lf 10537361557)) (node (lf 1695823) (lf 972865489837752332) (lf 1695823) (lf 1695823)) (lf 210014640652350) (lf 963872583899070522)) (node (node (lf 15503581351) (lf 7896125297933001785398) (lf 15503581351) (lf 15503581351)) (node (lf 12618104422856248672326) (lf 8191246166121964421146) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227961) (lf 8043483061248158040088)))) (node (node (node (node (lf 548899) (lf 963853888912785432) (lf 548899) (lf 548899)) (node (lf 1433647) (lf 8855446061760190873654) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 8191246172719034187814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3457353)) (node (node (lf 5436088337) (lf 981870486713892892) (lf 5436088337) (lf 5436088337)) (node (lf 8120623129) (lf 8486484175180238897236) (lf 8120623129) (lf 8120623129)) (lf 123710025113761) (lf 3473789)) (node (node (lf 2214797333) (lf 837769590141796396) (lf 2214797333) (lf 2214797333)) (node (lf 1728707) (lf 7305658325498614562824) (lf 1728707) (lf 1728707)) (lf 16175186096) (lf 136348502523948)) (node (node (lf 12819095707) (lf 1035933474257109044) (lf 12819095707) (lf 12819095707)) (node (lf 16040845519) (lf 7305604288900155785236) (lf 16040845519) (lf 16040845519)) (lf 3211543) (lf 1035940071326973963))) (node (node (node (lf 1630343) (lf 7084387477402337886232) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 8486511182484352008250) (lf 12819226795) (lf 12819226795)) (node (lf 1794139) (lf 891817186803892286) (lf 1794139) (lf 1794139)) (lf 3424599)) (node (node (lf 10134659219) (lf 7084369465202851627036) (lf 10134659219) (lf 10134659219)) (node (lf 104466155389082) (lf 8855473100950141190230) (lf 104466155389082) (lf 104466155389082)) (lf 108203214782563847118569510) (lf 83572212269080)) (node (node (lf 972865490711117960) (lf 954868679756480556) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1035945575395639430) (lf 909801898499457032) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2023543) (lf 119855827861556)) (node (node (lf 106113677910169) (lf 981902372551442484) (lf 106113677910169) (lf 106113677910169)) (node (lf 1008921229322190992) (lf 118757188763668) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3244321) (lf 1117010364392734806))) (node (node (node (lf 918820095555379338) (lf 9150449835259330035736) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 132504104607889) (lf 8265105220901695832128) (lf 132504104607889) (lf 132504104607889)) (node (lf 1843357) (lf 999913473465630800) (lf 1843357) (lf 1843357)) (lf 3539297)) (node (node (lf 117108257235091) (lf 9150449837458353291292) (lf 117108257235091) (lf 117108257235091)) (node (lf 96111964126363120197550110) (lf 891789699885613068) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1654954) (lf 1035911484024225803)) (node (node (lf 8043618171440365453450) (lf 1117009263874179116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14698537163) (lf 7453151215494289850380) (lf 14698537163) (lf 14698537163)) (lf 16577650871) (lf 954863182198259723)) (node (node (lf 8265006124671624741008) (lf 7896044233139708969014) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14698569875) (lf 8781505945485701529622) (lf 14698569875) (lf 14698569875)) (lf 3178801) (lf 1117019160485757030))) (node (node (node (lf 1302667) (lf 8265123213309972791320) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 8043744298613848326220) (lf 34638307581975) (lf 34638307581975)) (lf 1008928926708973774) (lf 3424627)) (node (node (lf 118208171548823) (lf 8855446047466539712540) (lf 118208171548823) (lf 118208171548823)) (node (lf 35738356260897) (lf 972858892499451912) (lf 35738356260897) (lf 35738356260897)) (lf 16040911023) (lf 1008892084880637959)) (node (node (lf 1302559) (lf 963870381587218484) (lf 1302559) (lf 1302559)) (node (lf 7449747535) (lf 7305676342096147333132) (lf 7449747535) (lf 7449747535)) (lf 3252619) (lf 918839882200645643)) (node (node (lf 1450151) (lf 9150503894947532996662) (lf 1450151) (lf 1450151)) (node (lf 119311441748167) (lf 972874287273082912) (lf 119311441748167) (lf 119311441748167)) (lf 3391803) (lf 9150287705672744402968)))) (node (node (node (node (lf 1597579) (lf 1080947480969248792) (lf 1597579) (lf 1597579)) (node (lf 7449485359) (lf 9150666024534118629430) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930391) (lf 999917875672891430) (lf 136904298930391) (lf 136904298930391)) (lf 3391821)) (node (node (lf 11879456909) (lf 1116978477548273692) (lf 11879456909) (lf 11879456909)) (node (lf 8120705049) (lf 8855446078252865290324) (lf 8120705049) (lf 8120705049)) (lf 123709622460577) (lf 3383707)) (node (node (lf 119307280507029) (lf 963870381587218476) (lf 119307280507029) (lf 119307280507029)) (node (lf 1745091) (lf 7305676339897124077576) (lf 1745091) (lf 1745091)) (lf 958563) (lf 100059182432267)) (node (node (lf 14966841503) (lf 963882476215304244) (lf 14966841503) (lf 14966841503)) (node (lf 6510223437) (lf 972865490374623252) (lf 6510223437) (lf 6510223437)) (lf 3326231) (lf 1008922874092453972))) (node (node (node (lf 1138699) (lf 8043618169236979400728) (lf 1138699) (lf 1138699)) (node (lf 16040583343) (lf 7822338327135587500096) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224209946) (lf 1071961172301643838) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3440987)) (node (node (lf 12013723795) (lf 8264961085922410414108) (lf 12013723795) (lf 12013723795)) (node (lf 4094124077) (lf 8855446081551400173658) (lf 4094124077) (lf 4094124077)) (lf 135805189808295) (lf 864774700399067160)) (node (node (lf 85231410240267290920763402) (lf 1035933474257109036) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5436399625) (lf 999917873659625480) (lf 5436399625) (lf 5436399625)) (lf 8121147447) (lf 123154631229492)) (node (node (lf 106113677893785) (lf 1117010363385823284) (lf 106113677893785) (lf 106113677893785)) (node (lf 1728595) (lf 7305631311597431685142) (lf 1728595) (lf 1728595)) (lf 3211559) (lf 1080983764853276679))) (node (node (node (lf 647185) (lf 8265060162915189489688) (lf 647185) (lf 647185)) (node (lf 3959873587) (lf 8265123235300205346880) (lf 3959873587) (lf 3959873587)) (lf 1008926177527169180) (lf 3244399)) (node (node (lf 116558702747794) (lf 8265096193911231774748) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691372719) (lf 999887086058979360) (lf 106115691372719) (lf 106115691372719)) (lf 7315497005) (lf 85770967089180)) (node (node (lf 18143888236557) (lf 1117010363385823276) (lf 18143888236557) (lf 18143888236557)) (node (lf 59928551710733) (lf 666609717644263436) (lf 59928551710733) (lf 59928551710733)) (lf 2040054) (lf 1008906381149601846)) (node (node (lf 6644097059) (lf 7527136373262611120182) (lf 6644097059) (lf 6644097059)) (node (lf 186924762046484) (lf 972891878788300822) (lf 186924762046484) (lf 186924762046484)) (lf 3309873) (lf 1117024657037197323))) (node (node (node (lf 1433735) (lf 8486511163792654336024) (lf 1433735) (lf 1433735)) (node (lf 135802505322647) (lf 8855419052257054507084) (lf 135802505322647) (lf 135802505322647)) (lf 1008928926440472734) (lf 3408249)) (node (node (lf 118209782145171) (lf 9150666010240467468316) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575905) (lf 7305586267904576503816) (lf 4362575905) (lf 4362575905)) (lf 62129856946257) (lf 1035913683047514123)) (node (node (lf 6375612447) (lf 1080963973643681844) (lf 6375612447) (lf 6375612447)) (node (lf 6375989319) (lf 972886380558991372) (lf 6375989319) (lf 6375989319)) (lf 3178761) (lf 981890280943468608)) (node (node (lf 11812520072) (lf 8486457137089800208438) (lf 11812520072) (lf 11812520072)) (node (lf 119311441649815) (lf 7674737335355692335136) (lf 119311441649815) (lf 119311441649815)) (lf 3277119) (lf 954846689523761176)))) (node (node (node (node (lf 1409359877) (lf 7527091320773662916632) (lf 1409359877) (lf 1409359877)) (node (lf 4228243495) (lf 8486367067296275890234) (lf 4228243495) (lf 4228243495)) (node (lf 123709622493337) (lf 8191246174918057443370) (lf 123709622493337) (lf 123709622493337)) (lf 3375445)) (node (node (lf 14026940553) (lf 918820090991247388) (lf 14026940553) (lf 14026940553)) (node (lf 34638576050203) (lf 9150666041026793046100) (lf 34638576050203) (lf 34638576050203)) (lf 1892455) (lf 3506559)) (node (node (lf 88520954912905) (lf 1080963973643681836) (lf 88520954912905) (lf 88520954912905)) (node (lf 5839118407) (lf 855758702970912776) (lf 5839118407) (lf 5839118407)) (lf 13651122103079349665842) (lf 105562444922932)) (node (node (lf 53328528777241) (lf 1080976068271767604) (lf 53328528777241) (lf 53328528777241)) (node (lf 6510223377) (lf 972870987932844052) (lf 6510223377) (lf 6510223377)) (lf 3326235) (lf 1117009263874179083))) (node (node (node (lf 614411) (lf 9150422813661565763608) (lf 614411) (lf 614411)) (node (lf 62125695672337) (lf 9150503900445091135552) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610245001371) (lf 999917877820375110) (lf 122610245001371) (lf 122610245001371)) (lf 3277151)) (node (node (lf 7748434236364146507923) (lf 8264979100320919928860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575901) (lf 9150666044325327929434) (lf 4362575901) (lf 4362575901)) (lf 135255433986214) (lf 954846689523597323)) (node (node (lf 120407060603027) (lf 1008918473160097836) (lf 120407060603027) (lf 120407060603027)) (node (lf 180326886850568) (lf 5534689831825006821388) (lf 180326886850568) (lf 180326886850568)) (lf 7986798679) (lf 131948911951883)) (node (node (lf 106113677861009) (lf 1117012562409111604) (lf 106113677861009) (lf 106113677861009)) (node (lf 14430150867) (lf 7010510428015306260502) (lf 14430150867) (lf 14430150867)) (lf 3326247) (lf 1035951068658057312))) (node (node (node (lf 647199) (lf 7896161310237346398232) (lf 647199) (lf 647199)) (node (lf 102266796662930) (lf 8855446067257749012544) (lf 102266796662930) (lf 102266796662930)) (lf 6510338135) (lf 3375473)) (node (node (lf 84022336846697872777953286) (lf 8043744272225569259548) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7084410014100092207262) (lf 6272523563778688778248) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 7449927727) (lf 864776899422322716)) (node (node (lf 10478020867438799962124) (lf 1117015860944044076) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1495254455082893324) (lf 6272586616372495335436) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 892989) (lf 1080963975187660854)) (node (node (lf 10847144912192639614982) (lf 8265006136212335362102) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1745045) (lf 999917874599149590) (lf 1745045) (lf 1745045)) (lf 3506485) (lf 6862891440528599253016))) (node (node (node (lf 1695919) (lf 9150620972045170425880) (lf 1695919) (lf 1695919)) (node (lf 1107989974220161174) (lf 9150621000632472748108) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 193520556818512) (lf 3506553)) (node (node (lf 7896026205551489900678) (lf 112155286732844) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115624206496) (lf 675614717875765256) (lf 106115624206496) (lf 106115624206496)) (lf 62129454063665) (lf 100059182366731)) (node (node (lf 4228112407) (lf 1008908577555300404) (lf 4228112407) (lf 4228112407)) (node (lf 14027448519) (lf 936825695286984716) (lf 14027448519) (lf 14027448519)) (lf 3162383) (lf 1008911876090232843)) (node (node (lf 102266259726474) (lf 8265105215404137693238) (lf 102266259726474) (lf 102266259726474)) (node (lf 122609976533143) (lf 936836690403262496) (lf 122609976533143) (lf 122609976533143)) (lf 3547567) (lf 1035911484024389656))))) (node (node (node (node (node (lf 286731) (lf 864774695634239512) (lf 286731) (lf 286731)) (node (lf 90673421238059478307651596) (lf 8855419040162426601526) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 9076798002144061571222) (lf 855775195645329446) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3342663)) (node (node (lf 3288473609) (lf 864776894657429532) (lf 3288473609) (lf 3288473609)) (node (lf 8120623157) (lf 8855401042256591503444) (lf 8120623157) (lf 8120623157)) (lf 15101321433) (lf 3391869)) (node (node (lf 2214797335) (lf 126450682724396) (lf 2214797335) (lf 2214797335)) (node (lf 5033746499) (lf 7674566185375712411656) (lf 5033746499) (lf 5033746499)) (lf 13577312604388730732592) (lf 119852807585803)) (node (node (lf 12819112095) (lf 963875879145439284) (lf 12819112095) (lf 12819112095)) (node (lf 16040714443) (lf 7674521155976508391444) (lf 16040714443) (lf 16040714443)) (lf 3326223) (lf 1116998268757737483))) (node (node (node (lf 1122439) (lf 8486322012608304431128) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 9150548933142830039098) (lf 12819243183) (lf 12819243183)) (node (lf 1117012018962530456) (lf 118759067811888) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3539285)) (node (node (lf 1543675923) (lf 1035913683047710748) (lf 1543675923) (lf 1543675923)) (node (lf 102816351084699) (lf 8486511197877514797142) (lf 102816351084699) (lf 102816351084699)) (lf 56631493189671) (lf 83565836697611)) (node (node (lf 972865490711134356) (lf 1035930175722176556) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 127008023109831) (lf 891787499989942280) (lf 127008023109831) (lf 127008023109831)) (lf 991349) (lf 117656804573236)) (node (node (lf 87046201075363972919820304) (lf 1035944469373550644) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 132505178579089) (lf 891794097059708948) (lf 132505178579089) (lf 132505178579089)) (lf 3490077) (lf 1008923970718318603))) (node (node (node (lf 42334217805837) (lf 8265006119719660945432) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953460881) (lf 8855392024062220468288) (lf 12953460881) (lf 12953460881)) (node (lf 1794205) (lf 118760812642378) (lf 1794205) (lf 1794205)) (lf 3440993)) (node (node (lf 46732801187861) (lf 8265006121918684200988) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362592315) (lf 747672312786239496) (lf 4362592315) (lf 4362592315)) (lf 16040681643) (lf 1008889888475185176)) (node (node (lf 6862900449933387776138) (lf 1008922871206674476) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13893214411) (lf 6493920523659648335884) (lf 13893214411) (lf 13893214411)) (lf 16712130743) (lf 864791188308672523)) (node (node (lf 8264866511433774596240) (lf 1117019159478976564) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14430134467) (lf 7305766419586253045782) (lf 14430134467) (lf 14430134467)) (lf 3457325) (lf 1117015860944044043))) (node (node (node (lf 1302673) (lf 8043744270026546003992) (lf 1302673) (lf 1302673)) (node (lf 4228309031) (lf 8043735291414593568844) (lf 4228309031) (lf 4228309031)) (lf 123710025162911) (lf 3506545)) (node (node (lf 100615582834835) (lf 8265123215508996046876) (lf 100615582834835) (lf 100615582834835)) (node (lf 860289795624386718) (lf 6124985639985762959368) (lf 860289795624386718) (lf 860289795624386718)) (lf 132507192058063) (lf 963856091224653852)) (node (node (lf 88521223348365) (lf 864791188308672564) (lf 88521223348365) (lf 88521223348365)) (node (lf 5436465227) (lf 8191075021639542636556) (lf 5436465227) (lf 5436465227)) (lf 210014640521278) (lf 1035930175722176523)) (node (node (lf 15503646887) (lf 8043699250522946633782) (lf 15503646887) (lf 15503646887)) (node (lf 12618104422856248672278) (lf 891797395594592282) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3277113) (lf 8264843990133075312664)))) (node (node (node (node (lf 1204359) (lf 981868287690702872) (lf 1204359) (lf 1204359)) (node (lf 3288719403) (lf 9150593966940080570422) (lf 3288719403) (lf 3288719403)) (node (lf 123709622509781) (lf 891803992664358950) (lf 123709622509781) (lf 123709622509781)) (lf 3490121)) (node (node (lf 5436219409) (lf 1008892084880769052) (lf 5436219409) (lf 5436219409)) (node (lf 4362510361) (lf 8855419056655101018196) (lf 4362510361) (lf 4362510361)) (lf 15101272273) (lf 3506557)) (node (node (lf 1677893641) (lf 864791188308672556) (lf 1677893641) (lf 1677893641)) (node (lf 13624729795) (lf 8191102041038283653128) (lf 13624729795) (lf 13624729795)) (lf 132507124760752) (lf 136347495268363)) (node (node (lf 14966579355) (lf 1080969471201902644) (lf 14966579355) (lf 14966579355)) (node (lf 1712209) (lf 972862191839690772) (lf 1712209) (lf 1712209)) (lf 3227927) (lf 1117004865827602443))) (node (node (node (lf 9739988966106397196292) (lf 7527109335172172431384) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040452267) (lf 9150593969139103825978) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 8781541996272953114686) (lf 52232909840411) (lf 52232909840411)) (lf 3490135)) (node (node (lf 10403094675) (lf 7822239228152575868956) (lf 10403094675) (lf 10403094675)) (node (lf 102816283967642) (lf 9150621006130030886998) (lf 102816283967642) (lf 102816283967642)) (lf 135805726941383) (lf 819738704125280280)) (node (node (lf 1269787) (lf 963875879145439276) (lf 1269787) (lf 1269787)) (node (lf 1035945575865442438) (lf 972891877848776712) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 991351) (lf 119852807651339)) (node (node (lf 123705863954585) (lf 1008923970718318644) (lf 123705863954585) (lf 123705863954585)) (node (lf 1080978823360118928) (lf 1071938082557460500) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3277089) (lf 1117010363385823243))) (node (node (node (lf 112160656171146) (lf 7822338305145354944536) (lf 112160656171146) (lf 112160656171146)) (node (lf 1080969475564880016) (lf 8486466149786613104704) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1745101) (lf 1071971067906293840) (lf 1745101) (lf 1745101)) (lf 3228003)) (node (node (lf 117108525703317) (lf 8265060165114212745244) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115691405495) (lf 936825696159399948) (lf 106115691405495) (lf 106115691405495)) (lf 15973564586) (lf 1080947482513244184)) (node (node (lf 8043618172539877081226) (lf 981902372551442476) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14698504387) (lf 7674512144379207122956) (lf 14698504387) (lf 14698504387)) (lf 1117028512710705334) (lf 963870384875814966)) (node (node (lf 8265006124671490523280) (lf 8264979114614571089974) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1744981) (lf 972886381230080022) (lf 1744981) (lf 1744981)) (lf 3211569) (lf 1117019159478976523))) (node (node (node (lf 1433739) (lf 8486484142194890063896) (lf 1433739) (lf 1433739)) (node (lf 100617327796375) (lf 8855401037858544992332) (lf 100617327796375) (lf 100617327796375)) (lf 8265145767599913156766) (lf 3506547)) (node (node (lf 118209782161559) (lf 9150593952646429409308) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362592305) (lf 5903633718300100444168) (lf 4362592305) (lf 4362592305)) (lf 1080995317645164718) (lf 1008892084880637963)) (node (node (lf 2214846491) (lf 981884780365135924) (lf 2214846491) (lf 2214846491)) (node (lf 5302214727) (lf 7674611223571009454092) (lf 5302214727) (lf 5302214727)) (lf 3318163) (lf 954868679756480523)) (node (node (lf 1368201) (lf 7896161326730020814902) (lf 1368201) (lf 1368201)) (node (lf 122610110881991) (lf 8191147090228696973344) (lf 122610110881991) (lf 122610110881991)) (lf 3440955) (lf 83566373732376)))) (node (node (node (node (lf 1597587) (lf 1116976278525083672) (lf 1597587) (lf 1597587)) (node (lf 3154468903) (lf 7822284280641524072506) (lf 3154468903) (lf 3154468903)) (node (lf 123709622509721) (lf 118758396723238) (lf 123709622509721) (lf 123709622509721)) (lf 3440973)) (node (node (lf 14026940557) (lf 819740897712701468) (lf 14026940557) (lf 14026940557)) (node (lf 1405158271735988248) (lf 9150593983432754987092) (lf 1405158271735988248) (lf 1405158271735988248)) (lf 1013431976446263456) (lf 3408255)) (node (node (lf 88520954929289) (lf 981884780365135916) (lf 88520954929289) (lf 88520954929289)) (node (lf 1745101) (lf 7305766411889671651336) (lf 1745101) (lf 1745101)) (lf 958547) (lf 102263641554996)) (node (node (lf 8191210140627843104918) (lf 981896874993221684) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7583965261) (lf 7305658332095684329492) (lf 7583965261) (lf 7583965261)) (lf 3195163) (lf 1035944471588290644))) (node (node (node (lf 106507) (lf 8264979098121896673304) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 7896125303430559924288) (lf 1450033) (lf 1450033)) (node (lf 1558295504352788506) (lf 972891882009526342) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473755)) (node (node (lf 14161207443) (lf 8486322014807327686684) (lf 14161207443) (lf 14161207443)) (node (lf 4094124061) (lf 9150593986731289870426) (lf 4094124061) (lf 4094124061)) (lf 135255904018630) (lf 864774695634010123)) (node (node (lf 85232590957989897410068490) (lf 1116998268757737516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7047012361) (lf 118756383457288) (lf 7047012361) (lf 7047012361)) (lf 974951) (lf 126452897726516)) (node (node (lf 123705863938201) (lf 1008926169741606964) (lf 123705863938201) (lf 123705863938201)) (node (lf 5839167571) (lf 7674566193072293806102) (lf 5839167571) (lf 5839167571)) (lf 3227943) (lf 1117012563415990362))) (node (node (node (lf 385035) (lf 8486421091800106762264) (lf 385035) (lf 385035)) (node (lf 12550856883) (lf 8855419045659984740416) (lf 12550856883) (lf 12550856883)) (lf 1826911) (lf 3285391)) (node (node (lf 116558702772373) (lf 8486457122796149047324) (lf 116558702772373) (lf 116558702772373)) (node (lf 106115691372703) (lf 122053643272286) (lf 106115691372703) (lf 106115691372703)) (lf 1957999) (lf 85765396856843)) (node (node (lf 15944730714125) (lf 1035947767908483116) (lf 15944730714125) (lf 15944730714125)) (node (lf 1495254455284244554) (lf 8781316788803793485836) (lf 1495254455284244554) (lf 1495254455284244554)) (lf 16712122584) (lf 1008906378532012043)) (node (node (lf 1368103) (lf 7822284278442500816950) (lf 1368103) (lf 1368103)) (node (lf 1777877) (lf 8191291199919214952470) (lf 1777877) (lf 1777877)) (lf 3375413) (lf 702645107706527768))) (node (node (node (lf 1695879) (lf 8855446045267516456984) (lf 1695879) (lf 1695879)) (node (lf 135801968320663) (lf 9150566957436944203852) (lf 135801968320663) (lf 135801968320663)) (lf 1004422578034032798) (lf 3424633)) (node (node (lf 118209782210711) (lf 100059182432300) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362477601) (lf 7674521149379438624776) (lf 4362477601) (lf 4362477601)) (lf 62129856913489) (lf 1116978478555529244)) (node (node (lf 2080595991) (lf 1116992771199516724) (lf 2080595991) (lf 2080595991)) (node (lf 7449731143) (lf 8191246158425383026700) (lf 7449731143) (lf 7449731143)) (lf 3227913) (lf 981890277923356683)) (node (node (lf 1400875) (lf 8855392018564662329398) (lf 1400875) (lf 1400875)) (node (lf 122609976631495) (lf 8191246169420499304480) (lf 122609976631495) (lf 122609976631495)) (lf 3309887) (lf 963853888912719896)))) (node (node (node (node (lf 73735) (lf 7822239225953552613400) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 9150449853951027707962) (lf 7449468967) (lf 7449468967)) (node (lf 136903762026649) (lf 999917875941326890) (lf 136903762026649) (lf 136903762026649)) (lf 3391829)) (node (node (lf 11879587985) (lf 954848888547082268) (lf 11879587985) (lf 11879587985)) (node (lf 11584834534455804051498) (lf 8265123247394833252438) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 57731273482279) (lf 9060122635)) (node (node (lf 119307817394325) (lf 1116992771199516716) (lf 119307817394325) (lf 119307817394325)) (node (lf 6912925767) (lf 8781505937789120135176) (lf 6912925767) (lf 6912925767)) (lf 2023635) (lf 112159246352436)) (node (node (lf 53328528777233) (lf 1117004865827602484) (lf 53328528777233) (lf 53328528777233)) (node (lf 7583965201) (lf 972874286467776532) (lf 7583965201) (lf 7583965201)) (lf 3375389) (lf 1117009265149542484))) (node (node (node (lf 1155211) (lf 7527136356769936703512) (lf 1155211) (lf 1155211)) (node (lf 11216124835161333678096) (lf 7896161332227578953792) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 999919527894007962) (lf 118760544206918) (lf 999919527894007962) (lf 999919527894007962)) (lf 3318163)) (node (node (lf 1220629) (lf 9150422815860589019164) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 8855473106447699329120) (lf 4094074925) (lf 4094074925)) (lf 66528037642343) (lf 963853892201398296)) (node (node (lf 120409073885339) (lf 1035940071326973996) (lf 120409073885339) (lf 120409073885339)) (node (lf 180326886932488) (lf 5682263784414951669772) (lf 180326886932488) (lf 180326886932488)) (lf 7986798647) (lf 136348502523956)) (node (node (lf 123705863905425) (lf 1035951066443415604) (lf 123705863905425) (lf 123705863905425)) (node (lf 14698586323) (lf 7305658333195195957270) (lf 14698586323) (lf 14698586323)) (lf 3195179) (lf 1035951066443415563))) (node (node (node (lf 647215) (lf 8043735262827291246616) (lf 647215) (lf 647215)) (node (lf 3557187605) (lf 9150593972437638709312) (lf 3557187605) (lf 3557187605)) (lf 6376087639) (lf 3408241)) (node (node (lf 84023517438318590189256710) (lf 8265105201110486532124) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 864796144299327662) (lf 7305541231908302716936) (lf 864796144299327662) (lf 864796144299327662)) (lf 13503521126143398363182) (lf 864776894657298443)) (node (node (lf 10478020865789331144716) (lf 1080990361923141676) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1495254455284244492) (lf 7305604284502109274124) (lf 1495254455284244492) (lf 1495254455284244492)) (lf 208914994790460) (lf 1080963973643681803)) (node (node (lf 10847144912193109417990) (lf 8486367065097252634678) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1761367) (lf 1071939182069088278) (lf 1761367) (lf 1761367)) (lf 3522869) (lf 7084252369413516525592))) (node (node (node (lf 7600842271574581133446) (lf 9150666008041444212760) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1107986125593821334) (lf 9150666036628746534988) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 193520556818464) (lf 3539321)) (node (node (lf 7896026205551422750854) (lf 116553870114860) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953567408) (lf 7305604282303086018568) (lf 12953567408) (lf 12953567408)) (lf 13577312605488510992464) (lf 100064886702124)) (node (node (lf 6375596055) (lf 1035930175722176564) (lf 6375596055) (lf 6375596055)) (node (lf 14966989007) (lf 999917873928060940) (lf 14966989007) (lf 14966989007)) (lf 3211535) (lf 1035933476472012864)) (node (node (lf 26941055131661) (lf 8486466144289054965814) (lf 26941055131661) (lf 26941055131661)) (node (lf 135804653068439) (lf 999917875270238240) (lf 135804653068439) (lf 135804653068439)) (lf 3211591) (lf 1080947480969183256))))))
set_option maxRecDepth 524288 in
private def p26742 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x192c31c462f8c9618ba312c64b0c49186e325861a8c1f192c30745a78c96169a329c6650ca5186633286188c1b1994306464f8d2a193a2fcc5f90cb519062fc86408c7f18fc32c45e98c7e17a231ec6570c79179e32b85e68b5f195c2d7455f8d22157a343c68f0abd19be343855e8cd31a342af451d8cde1472327c6690a39126e327849a834b021400f81a499ef0a740bc82190599336e0118cda99a702a40108cf6994b15146694c75808632921a8c02d18e9013e0228350807f00fc027404b807e012a633c02b18cd07ae01581ea83fb010c0fe432b805a0caa07cc02901f103f601480fc81ff00a407f404d807e013207dc02901f505260208148828f01040a3414d80820532196c02d06590cbe016832e865300b41944c8d861e3232630c02b18c102460488cf499d708d468c41a5834a00ba089c1850052044c67545c78cca171a2dbc2670b6d34ce0bc802304da34ca6b5c00f002e0caa6b4c4950761359e0c4848b038d34de24581c8866300b419845f78c7e17da2dbc21d004605e42db8d368b7709ac2dd4d6588ba253a309c5f90c25358e020818f1aa535864818959052224c26afc18500fd357607380bc8b7f16fc0fc4d478046351a6adc09919e9160e2608ca28067009c01940618b060182019c41700653566011826d19c9355e0518d5586fa01fa6a9c0a31aa30dfc03f45f3848601fa2dbc5b70be5353e01d8d0c9a9b0f7c23b4d2d9a5a06a26a5c30706893396672806099b7085c66d4683814635222ffc5ff0c231a0c3084d498086088c03f4d4784ce07826a2c2490a2133e60308cf901bd350e015822500fd34fe0bc80391a7d350613685ba9a7f02a469ec26d1a1934ee13881f48b0f161c0304d2f820a34ba2bec57d00c134e6030857d0d02173417b823e99bb33740ed466b8d1219ac28e4d37853a0b32681c105010a08442dd4ce985e608fa2ddc01f0af618fc2dd81d90016000c674457b803e15ec2c98d0299cb33940ef45f58cae17d22e0c63f0b8134d603e83b08c0f17e4303457f8afe0182687c2290a15069668781a49a6702a406e4d318776116421945ed8d1217b2697c01f010a05c40d280dd1a5b33ec2d64049807e02540244d2b83320c02694c55f0cea1a243434d27858a0c022b9c5730c4934961d9847e9a471a5c319c6890c6519de33c86768b0b16140304d218c5e192c34e461f8d12187a2dbc6710b6e336a68fc53908ba159a68ec18d05cd1a16342855e8d271a543498cc49a37256422f89549a330e0403f4d17871a11ca678c0911a0916fe0308cf10b7d345624484089a27074425481e09a2319c42db4d0f8b5a15de33885769a1b00840308cf901c517ae34a85ea9a17028424a81cc9a13159c637c55f18de1a4a345c68b0abd341e34185be99cb33942db458f8046163a682c03f009116062c080608c0319c4300458f83a2076a2b6c30707c60c822b5c021010e0424030857d0b0215ac2b685750b1e340e017800101b934060228cff86f601fa67eccf900c117562ea806099f719c42c74cf98b1e339633885808bab160c64880dc8adf15bc2ea458b8d02162a66bc02f00c2335c2ba459b8cae166a2d9cce50b6533de0bb80dc99eb009c0194cf38d0216ca2cbc6830b2d33c6341857e99df022c6764ce380c2338c2c245ab80460bdc0ec81a50b661a042d54ced834a018466b85aa829701040a54ceb815a03e22c8c5910cae16e2674c0dd005e339e2c58ce58d0215d2671c1d919c315bc2dd4cdf846209fa66ec5bb00c215bc2c24cdb83a2076266cc0610b9a335e340857c99ab1a6c331c5010ae315c43314c658a5e1594170cc650aa5053e020814e85bf0b8403c82de993f0e6c2628c9e99a710442ab45738ae619f2668c19908fd333e1248cc0999b00c40954ccb833a11fa664c0ef04fd331e29884c30aa5056e098815a998b14bc2b345d98d121762661c0a1039533060cc8304997f14f418f83e4996301f423a44818abe12046588686997b32cc23f4cbb88fe14a41db86470c420f4a65cc5450832155a65bc53b0acd32d623e8cb38c3e32c634486448cdb19b428e4caf8b46188633c8620995b150c2aa4cab8c3a18c634a863099530f94314c61d0bb71a54314424d8cf2176a122c24d048a01fa653c54101b60f9a652c22d03f9328e2b184ff19431a4c34a865c993f154c64ec47d076719dc33c864687570eac03583b2993714a41db83d09933005c18c43f787fa0fdc05e4c97965e0ccc5914c9580d601ec0e34c93805a0cac2a48328823b009c04c811d0065180e3018c918cae1642647c18908e5323601683830651322e2a2846c99130e3403f4c87831211ba2acc5430ab1321600b80d49907116c24041178132061408b81c68817026401381230065073e0328073039507260e7806703911016205851f0809320620384050a9231fa63bc045061631da63fc37d08e300b4184832a88db11c403d846c98fb06242468c7b86fe11ca63cc027013a00ca63bc36106f60d4263ac37d065131ce2188c718abe18c4637c6950d0931b61028c6b8abe171c332868c98d3148c28f81e704fd319e2598c6098cb19cc1e1c6950d250f061e083c30031318e269823b0a0d318611581ea98bf116462ec3bb086131561ca8c5498b713441ab4c598476134c10245538a4e154a62bc397073629e262ac31f0675) (q (ReplayFast.packedGroup 6 0x25402546a1859e095c15442f585ea1a823adc3c30ac51ce6210855a8e170b1469546f5876e0f4a2d1c3b70b451b361db845d197a0f4a350c45d1a3e11fc326c6490d39168e68f83d30c421a621acc5470aa9057638585a306b2169c01b875b0dea00e40ae815f0c4a1a843e7864d0f7e06746f6464d8eb61bd435087cf083610843cc80c30d99168e39c87990a52168c38586868b471ce43cc869d06b215743ad86f50d421f3c01c80370b461efc21084150d9a1eac06183b702be32bc1e945a38aba1d6c37a86a10f9e00e401b85a31b6a057c0ae87810186066436684191bf5168e3ad86f50d421f3c2d186210c9a067436684191bd519362d4864d0d421f3c23f845d1bf11ce63ad86f50d421f3c01c80370e7215741ac841b0822107c3df87ab0d9a11740ce8ccb02ba168432247398e161a1c29587388eb70d6422387b30d421f3c01c803d0eb61e043b387bf08b610d431c86330d3a191423f81991bd21e642088dfb8f56349c68f4de9807a00e46f484349bf31eac6fbc5450aa91d9e35087cf088e1ecc3ad8781007200f40dd841508361eac3cc853908be36c431c869d1a4e159a3adc6a10f9e00e401e8df70f7e108420a841b0d9a1eac3cc8539076e117c6d886350c7218b434e83e70ace036406d82c5058e1d6c3b3854704ae09f26fbc6a10f9e00e401e845b086a18d431986210c8a11fc0d18ded8d9a107c20c87991bd7326c3d54dd7861e0caa6ddc6690ae2141a3c6c097009518de185831886b3375c1ac87988c2f189434343598d421f3c1ac87bf1b7637ac31a43598d421f3c01c803d006e18dc6d887b3088a1e341ca83590c2e37ae3108c9b0f56374e2a285568c6f00f401b86370c3237a43d984451ba61e326efc3b907a1375e01c803d006e110c3d9844f08921e343df8395086a18dc30c83589ba3116c23f443988be10e23e5c3b70c3e0f42350c6a10cea18cc6ef803d0d4219d431980390f961e646d887b31bae37426f2c4d70ac5375e35086750bfa00f401b8dd3872a0d623e5c039007a10d46e946a18a5e37ac3df8553098a1f2c6f28781049214441c787391bda1b343508035007a00dc6fb8799062e0f043c68dd706b217f43224df78a5e37ac3df8553098a1f2c6f28781049214441c78df90c3a190c64d83d108fa1eac1da84571bed37e62978deb0f7e154c26287cb1bca1e046f784d7007200f41e186310ac636c422b845d0f661eac1e28df78a5e154c26287cb1bda1b3412487390a220a1c63f875b1beb03bc6f9c54d081937c62a6827c9bdf09242864ded85261ce26f5c441089236ec3d987991bd318d41dc862107a1379e6358208861b0c3418c4de585221ce26f1c457198937862a680ef04f9377e6dd87be8e171c2c15f87389bbb06ec1804ddb8c3e11746ecc64508f9375e23e828708ae11743ad87ab1bab15340778413080d374e22187b2886b116c21a4dd1888a1e326e7c039007a36c46e6c3b91b9718d46e4c62107a5371e12483049b8b08b41714dc38b4618841ea4dc1873213441ad4dbf8476081a6dec0c702bd36ee01c803d088211243d98db10f3134a669485528547094c1514db9807a00dc1cc835a9b6f06641814db5807200dc15e8db3834205726d8c3b9086d347611682a51a39181601186050c0233842c08daf800e076a6cac0a11b2936b60c480a11aa1180e01083e30ada180c0714dab84260bcc1664da984260bcc671c5850bee0b322dfc039004608740bc8ce2895f12bc29242198076086414e85be9a6709b4699859103b1369e62d83189b4b0bec0c382e29b470e2c1954da187120cc26cfc029032201fa6cec26b01b935b610b81d10076008c2c085851a2217046b64d9b84ce336a6afc0291abd3666041801b005d365e03e83ac9b2b12340e54d93853a05e409a4d9185a601fa6c7c227032a354a644c19519113636271807e9b1702b407f4ceb832200a46754d89893a0caa6c3c0fb002e0ca26c2c01b02aa06926c1c3090651360610884a309f2137a644c235191135fe1358cd31afb16440ef4d7b85360b9a14bc29719b535e61358cd296f7094c14f4b7196e212945bd4d7787fa0ca26bac30907de0ca26b9c309063135c61f180e29adf08d42774d6d83b207e4132829b05b9355e1c584708bcf02b407c42978b72179c14b4d4b846a34fe1c5807e9a2709ac681ccdb0b22334a674c62f0a39339e0b78153003a0692672c45300953376087802e98b70c342924c59805e339c669469598de158a348c6870d1f192423e468d81420eb2140c61b0d0d09e613c8521050116ae04585aa8d13008c66e46818046339233cc21319d119c601e8d4a8cdf087469f466d804a344a2b6c3710ad919960168d568cb705c4681402f803e00ba09ac0390269076601181d8826f00e409b4321804a0c820eec02303b9078601181e083b7008c0ed41df8046077a071c02101c5037e01080de81c3008407040dd804203721a1c03d068519661cc8c5a84c714ac13143d58a520f521e9c52907a507e601d81f8868b00f41a243d18a520f4232bc2bb18b1194633c866c8c9719e4328462d8cf218b2305c6790c151856344866e8bfb1a2430a45c58d1217122d0c6890b41126e338849a8bcb19c42f2457d8d0215f22fdc5fd0bf517c62fe85f08bbf17f42ef45cb8bfa172a2d4c5fd0b51192632586488c73) (ReplayFast.packedGroup 6 0x3b660d08a649daf263c4ba828b13913b560c181ca9da7031c768c79b050e1d2a767c2c506053b3640b88070516200a0afc5290582031c0af4ecb8e321cfc731c28b0e2508660bc82189cbf084c73147b3811e1eca701c0231c05180e0bf86029a6708746994be38a662f8a0adc2b702b538ae0bd8e5e9bff089c6ff4e0b876e38aa6dcc1891c1510e61dd843899cf13446dc410b8216339a33cc08b0cf119b61b786708437086c336456d804a15b2755c18f1d553a7e0c78e9e9d33112474c40718a8a01c2695c2331a553b261648cb69b2b06246ca4ec585663b1273ec4111cf93b1e11581fc9d8b00e401d82a29d8708bc03f4d75871235d2760c39908f93afe15c82bf0e013af611b8302840f31ac1034ebb84ae09ea75cc0c50de93ade29c856299bb09e43b04b5f820a2d7a2d9c26b0212029c00e8cdd01ba016c02881df0b6600ba66ec01d0b263244670857903be014c66e4e578a4609fa6c5c0fd1b1604b264bc19508e5299e0e88e56928b299c26a894497c70edc1f44b6585820b0c4854b6196c22d945f14c3797062be40818aec83ab075464b4b37966e075661b81d49d6b031c2d14eb38b220382170c52f05c2158a758c30906a13abe15782e69d5b087413386809d570e1421e84729d530d242644ea783220b925c4caed02122e22734c4a91cd13a961da840c9d470c7c3de4cfd99fa1212750c489085a11ba74fc43d02913a760b8808b0f9d3a6e393831f0e6d2d860ac815316c13a66014802d080a01dc039844308e53a5e0be8b5e9d2b004422283d706313a4e00780d5083a0342748c26d0cb53a3e26c82c91c0115ce2b985528c1f183c19d4c37866a0cdc625464f83a21a222c7c2170b1d075661b8339187d074e0ea81d30c9d183e307867c9a831bdc0d0878497c318442da4b5f843a35020abcb5f17c2055c5b14b5f82b2054c5af4e8d8a5e158a745c34b0991381e0bb8e069d0f3a1c3aa4e778c921bd423f80bf03320492241c4830aaa39dc7424e89876e32fa577c029004e2bba743c39b0eb93a1601680271d06310419c8b249d070cd41998b389d0300b40148027164a04245e84e7f818a0f5273ec5451cf91bce03b8073005a00a423a86f308e539f60168029077a102273bc07700e6151423a4ca7804e2cd2241c4830ab51bce1e2840889071bcc2414aef97062bbc0868ae3820e2b8a577c0291706009c572caef02062b925c1c111021e04245c14c5383c216440714c4380ee019422283ac8de701dc039847507e21552241cc43090601dc03286f3089e0eb2379c029004e1bca621c4830202306e6fb84248f531e5c60c8c0d0942306a3cbc7971882128c6214797894a12a462946f397ae042459844838906106420f8359195a1bcc73b87588de732b41ac807300ee106423a8075005600a473d86f305ca2f243cb853f063e1ea23cbc2c90efd1bce0398077083211d473d841f0aaa14b42a18ca70f520c7c3de879708fa1914180861f036a1bd437980c70e6d1ea6039807708ea00ac3d287a908fa190c1e185630952128460c4ca7858a39f418f8ca70f4939f665387bc9cf700b4015802917a209ac6064ca78a5a1ace3478566890701dc03986c706b21abc73d85550a42151435f847509060b1465344838d8e01cc032802b00522f2416586b305560c040978199038e120c09f86450d8618cc6984e7b8d5e1b1c35a82c9194f32dc347c68f0d391b8e7398ca68d471b8c3514e798d960c7c35f4e778eaa1d3c73a874a99d314f46748cbe9ceb0edc65f847d1ce7176c3214e71898e12da6d5c1731b5539be10886888b7704242dd4e6d84ae0aaa735c3f5023603ea734c21f03b5399e069845101a11f7e3f687df05221f62732c30b009d33b60b982f119d9398e177823e9cc333946824e5f885e04da72ec1770152038a72dc02102fe161272cc3c70a49395e10b81e08d7707dc1a084ce8d471a8c35d80c70d551b8e72b86d5018a1b8a72bc0c301821c8a72ac5310aa5394e1de8e518a9a1492727c52f0aa5393616184d5008e392e334861906bd392622d84309c8f0a0432c4e45883e155a721c1c106012f165e68267178939061358c089c7f030c37a4d85872e13fa602c16f1b092f265e4826b180901c6038806d008a010428f8475087d38f667e847e9c7710546e94e39849238de0e083049c6b0f0c2b2451d8a3a18941e84e3389ae1592718c4e10a19057e2af85a902bd38be26a855e9c5b0ee41e94e2b8a82036c0618e2987ce18a41e94e278bbe189a712c6690ae213fa711c6630cd1388612482fe98df31bc2b24e1f8cd215c42814e1d89a21a1a70dc1f30609386622d84329c2f06d41804e15808a010c2664e138ae60f4a6e4cdc90d15384630b83d096cb055c5b24e0f98be1164319864508fd383601d820f0b0917fe1b78307064217fc1a24e0b891611d2704c373060e12a41904e0781521f3a702c03d06e215f2701c21d03021602700c5370ac937fe04f8dfd830e01fa6fdc09f031201fa6fcc38b065d37b611181fc8d271a4c33943fb878e0fec2924dd78052375a6f5c5710cf537a669184329baf00b420240938142024c5a74d2b896607aa67ec6490d0d33e6021822d00fd32f605380a9167d1f3e0108cf88f7f152c29247b389f608fa3d5c18b016603fa3ccc3831bad1e060b88cfd01c11d9e1528c74812b))) (q (q (ReplayFast.packedGroup 6 0xb2c4eb506585920b1c4e9506394b2116c52f5061941227b44fc9011141d411e29790469e4b150c25e41b383663c9282fca3d14b24044524421983a2086282ec02900e60b8c13c505b88ce03dc2064d9185a2364282cc81f0506202a818d03113413e062a484b89d9b154476682951f01415e29b8aaea0ab01a403382e4a0a70c24196505199ea07d2827c3b9076e2a8a826c2c51d7938ce29786971c65412e11382e4a0930a3c4d55041a0821cfa823c5390a76280a71ac3bb1c6941160358476a08710842ab50419de61e1281fc3b907762a2281ec2950e3140ee1478878a0730a5440850379a420f9a219c51b086540d61468814a0670a543f75031852228fa7f0cfd11fc13e167c289369f3b3e744de4fa989ae12ea328c2510a7619427a4cf4914793d562a68cc89ea7116c4394f2f9eaa270a793cf2f05223c9a797cf2f13113d267a9899e9dcb3b944de4f339e660a2c7a4896a9e673ccc4c24fa18c5a0f9a71ac54101b63ea4219465d9c6a197231ec0610c7a11926f4c5390776117c6f485669f1f3e847c7502f88be10e46918ec890cf27ec1428866a05b359415f8fdca0571464219502988b611745514d6588b63592813c5390a7625b2812c45b08ba219a7e1c45b1f85408e11d8206a0430a0c4114fa99f520f9a69fc02d1a7d407e2038409071211ca80ec39706ad406e2a083e6a03301ac23a501780f60eb2371c6e308f9387e11d82bb1c3d3d8e32286971ec540561788d089c4708ec7114ff798e23fda6edcddb1935404e2aa855b0a8a1092808c395201f32d46ef500d836a049a7b1c53908ba3d8a805c6490ccd402611d8500a00f0b1470b50058c2a1a5c2b445738a6615cc64d50039f7a40066f58f229fff03147164ffd8506294a7fdc1b51b8d376622d8dd91c913fe61ca83d106ae18643114ff7877210ca7fac5191c2138661dc8e189fe713146944f979f2e264415d890a9fe3134c6944fef8a761592766cfd11d993fb61db8e109fd70a1c3574fe98052009c0944fe7804e00ac0fa4fe59a6211646ec4fe38a6a14cc4b64fe1902e25dc14489909fbf131426089c69fbb117422d89ac9fb713144e04fd98f5604927ebc2ab055a010c7eac25b00313f467e88f8d85d23e34141828f10553f467c68fd113c53f4e1cd8c629fa30a144264fcf9f9e209414789dc9f9f0a0c14288469f430ae47d04fcd850a1b427d9c2871f653f2e20f855a9f9311646ec8c5e9c8b150c7224fc78a96079c25c4fc5850e281a7e1c45d14953aee1678eba9d6f117c75b4fc18a8e39127dfc38107613ef626c84bf09fd3eee7aa8287052227727dcc4bd09723ede1c583289f6b11741704fb3852620927d8c4c51db93bf61dc8efc9f5f0e64023835a9f5b0b3c1804fab833a38f23adc6850a6e136422e875a9f5318b431a4fa788b634227d2c5a90abd3e8e15f89349f430afc4994f9f8592347a7ceca59051e21ca7cdc2bf11293e6650482c914b13e5e15c82bf126d3d567aa8a5e9f2b117c22d8aaa9dcb3b9452c4f93852a204a7c8c98d0576241a7c7c9050576262a7c6c291050e0a4c40d4f8b872a11f27c4c2571ca534a62938d289f0f0a144f64db3808e36ca7c2c283123d3e0e2a485249f030a344b34f7f84ae151c2924c9d993a393a7bec3b9076e2a927afcf5f11020aec44d488785720b0415f88869ec7158c7b1847c9ef70a544074f79877238427bbc2cf1eaf079c7ab4f7588ba158a7b9c29111753dc629889729edf0b3c7104d0f9a1e14427b6c62519353dae12b8f698a9609fa708c5291c213d9e29486870c4a3ae27b2c245060917ce12585f29ec70e3c26b850a9ec314842aa4311862214921aec04706b938ce719850a9ebf0b0c15e88fa9ebb0ae415f892c9eb70e3c2884f5984ae0b3c1554f578a963aea7a3c55f008e16a40b04de7808e379a79ac0470d0e186c1ae4f299e5226ac7a38a489e533cd47944f179e2e098a777c8cd1dde226a7aac283141d3d4e14189ec9ea30a4451d450f86f6143a7a7c2c505fd3d3630b83d49e97117471e4f49852227e27a3c28313f13b961418a088ef73b943bd4f45818e373a7a1c1a117fd3d0614988469e7f14e422f8d089e7b03346ae4ef580f60b921d9c47f0766154a765cecb1dea3cee3c282870e893ce6293852b0e7d37663198dd89e6f0ae41598a1e9e6b0a44799c28713ad3cc614988449e5f0a1c4ed4f2d85162632795c53b05921592794c985051625aa789cf1313153c9e145896e9e4b06ac03f4f23897e3952790c29114c13c7e2a484b69e3b13142a94f1b89b212fc6324f1984fa062c05981489e2f146c1e94f1581420ec2789c28b12e13c4616082b911993c3e45582bd13213c360d081609b9b37347804f0b873633f2784c53709b2158a783c543096d3c1610e85ba9e07116c22e8a809e030ee47244eff8032096c59bc3c90a4907560ea8b3699570ee46558db09dfb3924655ccab07a13bee22f8aa69df30c7c61e4ef78a420aaa287c3870a1d362e6c5812a85470acc1514ef585223bce14187609cc7398c38c4ef18c4a19f47274eef850e22b2776c8f5018e2a72775c5270a5226aa774c4d91c013b9e0c1807e9dcb0a443e24ee385660b0445e478180421e02770c4a505c13b7e421831f10913b7630a86751c9d1b7636e8719057a1b5236ec2c105721b7276dc0af01a9) (ReplayFast.packedGroup 6 0x1dc01480270a8a153405584a70e7e1d8414286d1082604ac6eb8443191d129e05585490a9a129c3638029004e0a1c14987590e3e1aba253c6c70052009c39b84a70e3f104c6eb8457025606646928cc6894f1c4c14686aa815700a4013800f0156129c38f86ab01a62e2238fc029004e19ae0078754894f02ac253866b0e3d1ef614387588e3f153401480270e3e04ac7f5471f8a9a00a4013800f0e663faa335c293094f02ac2a685450ec2129c7f48fcc894f00a4013800f01aa034c1f8c1b5025502ae2a4854d0a8a14b4363807700ea019401583f101561cfc3b087cd0f360a1436884a70cd61c7c08f8dc70fa613bc1d884d90736304a38fc2850da21b1c0158029004e04940da86f7018e2e6c573845b066a1edc6218b988cd71e6c3b0873f005a00ac0078e7b08b61edc22386f701aa031c5cb44a78e7e1d8414286d10f3600b4014800f04d6099c2538bd108b61edc22386f701aa031c5c244a78f361cfc3b082511e7200a4013800f094e12a42b286970c3e19ac1dc87b70e3e1e96092874b888e035238fc1b50ef61bda055c5490a9a02ac38986c70e6e00a4013800f051a1aac663867d0c921d2c06a8125033211fc837845b0e3e1114396474b8d8e1cdc663867307860a34355807700ea019401481b51b8e1cec27783b109b23c6c7848269177502ae36385490a9a0ba403b807500ca00a4013828705261d643a586af198e19d4339867d0c3e0f0c32487a502a206d46e381250eba13bc74383b1017e13647848bbb166612141e980ab1a5d1e963a586d90ef7031c1ea475582561cce09481b501a91b1e399877b0f7a00b401586c7216e1d523bdc7330ef61d54363c6c7050e1f123bdc7a50d8e1dec39947a5805600a413c82c5004e07d436387c504923c6c3e046c7978a120c22b802b004e003c7928ea30f4a39f46eb84190d8e040c08480d315cd3c965e2802d005600a40138af1177e0cdc5e14ea3978a120c03a8073005a00ac01383e306b21d541348c031e4a1ef40fa8c0f05ca130412487c0978b3f84135904320221b1c1ac87550056009c0fa807700ea01cc032802d0052099c75183b10492142417284bb178a2f2c25087bc9d4700b401381d508321e947928ea2a0870d643aa802b004e07d403a8073005a00a45e98267178e0b9465682490f7a13043e050118e660a147f0c3590ea9384e70985529e4b00b40158f249ebf08dc17f4f0f9e223c3a3d9c2150f65221e4438f5e9fa3151c82145d5804217526d4c1731b5116ae10885aa9e6716e42bc802f0006076a703c0391c0d3c4e05f81249bf7028468c4cb7845237ea61bc1a108fd1a4e3498e4e9847116c65b401588a60052610c0f5081242542034b3598a230f419b8b3497e341dc8424bed8a3e148405e401588a200523c6c54b03ce3ee200ac0150c6e42320d5cbed18420bdc5f84015889a005209ccfbb1e25005609c90bd0c6e326400883190992133400a830909c6139485a8fd103563ccc8398257088e316c7f080d30a22405c3c6868d18f203ec61b816b17e60a945f78c23108d3f860d98e33025609dc0fa41ab82720c6431b84c9061206aa7e8c1ab21663cce63081f51c663b367f08fd11d9938ce0189078835707cc28481d48273108c21590bd0c6e004418c84c9099a005427184e5027206ac8598c60835706cc0fa90bf0062012c84d807e827342f42158319002a18dc26484e50022138c0d98dc709ae1334211824b03da142404a8d49088e42c409c816b017e10ac21180ed1dd606ac7cb905f20c2425c83490110d2e187c30a83d509aa29aa0d5cf3307aa187430f83c31c663a34162845703553f667ec816aa18707b413c50578a5e415a860c4b10a4942fe09081f48023004418c50bd8c6e422a85dc1e71ae642da85cc19505c542de2a584bc837306e418250b5849241e40dc8dc69e073e547818ab6a167095c72c4fd7803204ec7eb50b184ae3d5272cc54d1cb142be4d28ddf136d42b622e8690a1570ac447c4b378a922cda854c4e12116132c7638f8085030e541408356a0f7011483d50a7832a0aaa852d0771ca1428e1bf84749f0312ec7c08c8c9ca30f1472850a1844608a4265509f8c6e132280bc067202d42760c580faa13704e40b54b899712043c0818af8a133062c05980f8a0f70c2c00c4bdb857e0acc4924bbb97b611ec5dd4b7b85662dea808c94112b2253483d9010a12f257415d8a79152e2adc26a8f78a0c3417c7cc82c9141e116c830504580ce4112775c52b1dd5415e29c90568de71bcc6eb509587120caa491c45d1245424e1f18e06a1230d3c264508f93b6116c4ee508d89c2132283cc51120f21432838c54b20ee1492832d06520e1422e84184c8a11309fc843c0b70a4931366208e83189942162a68b36a1071334840c4e503f941fe015807520b941f66b28f8ea0f7257422d8958a0f30e041d6507784b2006283ac37f075941ce223846ca0e3287c16589e2a0df0e542424f0388ba2a92545cf03151541b62a683c904b21492835c3bb08be32fa82fd05f14bd41a62b48e011576116c56041ab8356065a833c0ef04f1418e2158df50845273616382c91399417e831905ea04b203c22f880c97db0bbc1788bec984720fc420901110892a2e541845f15152fce812886d08be21a25f7cbef05de0bdc5f94bef98460bc45f74a17942e)) (q (ReplayFast.packedGroup 6 0x1b1c0a4816788ba059c01580291799059e016802b1a3e1a6433b84bd198e1cda0a4c075005600a4148828702ce1d140a4905c82cf1b1c14982870a6611740b38c1d023e371c64f875c82cf1174016802b005209e41628d1f0d261a6433b84bd098a331c01586cb0f92092485f4163819200043938551005600a4013842905220a1c3b8874f04f2058c09282fb03e9058e2a883d90845032606487ad003a15520adc2850e9d03260ad80c9020200042148483170a0404039806515de111c0e3415b819204040078e66826b0a143b040c9800201dc03984750d8e00ac0148135017e0324241815b0ec209e416285a302c5056e05f815b02c70f6c3cd415b8e3e168a064c0c9000204d4363800f170a1f1420f874a826b032403b807308ea1b1c0158029004e04940cc81350f8a11fc32183c31a3e0b1438f8cdc8293095c13f413597761b1a064c1350d8d000603b807308ea1b1c0148027000204a40648b89026b1b445998482819300a40138129005a00ac5c48b33194e30f460a8bdd17562f042d940ab89a2391a000c07700e611d4363800f0002035406980ab08ba329c0148bdd005630540808027025609ac0b1816717d22dfc041801b18b102ae007800101a60354363801d0e4e04d40558029004e032209ac029004e120c3d680c985220fc43b84001803a110c5c2848300021c9c3d687a1017e00ac014802705220a1c14987710e9e1afc13c8ebb019e04ac16287650dce0664662815b0b421a5a000c443170a120c03b807308ea0074032802b0052009c0078ca700021edc06486d1019e04ac37b8149039604d460a8be904d604c43b08ebb0ed104d60148bdc819304245ee4001994e14e4039802d005600a40078c3d182a2f745e083e1177a00040a880d1029204045f48cd30b2633846bf81dd00a6000c62c40018a7200ac60a802917ba00b461e83e1177a2f0406484831e7201d4039800f000203440a4810117d205dc0548cd30b1a164c2cb8ce1026a299c14d81fd183d000629c802b182a00a45ee802d187a0f845de8ca7019e07340828171052234bc00081a4839b14e4363802b182a00a45ee802d187a0f845de8ca717fe058c0b38be916fe020c0e682930d85073629c8e0f08fe0dbc32183c303a616fc2b340c9994e14e4241802b00521cfc39683bb182a2f745de871301921b540678bc481931cb43638073001e05440a48be902621c5c7ac81cf1e861c62055c5570f89007667983df01561ccc5878483172e108c5cd80ab0e662c3c679807707be01cc23a84830eaa1b1c0168029004e00745fb81a31a82323c368401d879e00ac587802d00ee33cc1ef807308ea2e6c606802917a2009c59280ab0e662e5c2418065039a072c08f810102a22e94820801d014e032413c84470b120b143db858b1af237a25cdc0ab0e662c3c67984832082152c18f87cc972f01dc1ef807308ea120c3638755005a00ac0148b97187a30545ee879b17361a743248c3708a21bda679c733161e120c6794b0f81561ccc3aa86c7161e33cc2a385450f820a0c3934cf381561d5439f87ad0a9a3bca587c45d0d8d1d56363878509061514679473381561d5438c87330d8e15445878cf388ba1dc2587c54d1e751d5614887330d8e02ac731854d08ba1c9a399c0ab005600a43aa829105161c4c2a582790e661cda3aac02b00521c6414387450a9609e43bf8733858a130c3494297852640f2055c0ab161e0a5c399828700ee01cc23a86c70aa21d54679854e8eab14b462182c50ea933ce016802b004e12ec0fa84d704920b84262875c991f033c0924c43805600a413c4c1d850e0a4c3574c1384a60acc15047bd998e1ef2587c0ab170a0a5c39985510d8e0a4c5998b0f0886108a587c029004e003c094812b036a110c06a4afb876e0f9214bc6c701561c9c03b807308ea117457d82971d021aaa14bc101005600b4606802917a20ba41358713052e09e460e82cf18e92bee36380ab0e4e117403b807308ea1ccc0158029004e2bec58783370d262f36162871f04f21c4a5e2c1090d552bee2968029004e2f0439b854b0e262ef41f08afb066e1c4c38f8692978312a47704bbd8e3e331413590368e6702ac36387330e7e1c9c5ddc45d09052e661348c02972f00b40158029182a2f7461e8b9b0eb33db434e47338d8e1d6439980ab0f8a01dc03984750f361eb4016802b00522e6460a8bdd187a2e6c34b8b970c3e3ae43684b9b8a5a159c2b1826d09521d842a587cc97331d6439980ab08452e5e01480270d2e1a7430f8e768e6702ac36384830e663a545c2c6c708ba116c3d047338a8e1f040398029004e003c1428b330e66362a599c45d0d7d2b9e016802b00522f345de84a9178d1d6605587588f8b11743d6475980ee01cc23a87590d8e1f143d6845d15ce0c7c3e6854b16652b9e22e8e8115cd2cce295852d0ec21c7c2288d0905821bda573c45d05d200b401580291cf62f44606876104f20a6416282cf0bc2347c3b4858b19e61a5c6698cdb0bda0a8a3acc6c700ee01cc23a87c508a21d623e2c6c70906117422d84430f411f0622e874e8eb31574039802d005600a400787ad08ba1d643b0854b04f21f3416282cf063e347c3b4814717a23a046068be50d2e094c68185ed053d1d663d6845d0a5a1c7c3aace850d651c7e0158029094f09a41338bc08157) (ReplayFast.packedGroup 6 0x1f41ef8d51167a00840be81e1168608ac5a28dd71c1907860be802104da00142c08d0d1a22002c0f04005800a001c6294d51864a35427f0c03b03a239ba7e6c20d044a089c5a18b4903a209b472ec1e10b2239727dec17516a63b845a84fa9816a421a7b0cf2516953d5e0ca8cb708ed09ce13985249cef16e4648826b01c1026e013809b00fd09c613282711cee2cf27a1c335169e3cf62448b509e4b0cdc5aa4f1382e6084c2be4d7196a20d940778d71169e0da4779cd83169535c61b280ef01d6360c5a583751ae22d4a341c211042e2d1c3418b449de3383c11a8b569dc700ac62dcc5b00313b860b6817102de2cf459f811b07e602cc07d4ebb85ee06a2751ce850125383e1ba8e0f16a53a562638b4c9d1b3a145a74e8780160762742c3351d032b6c73dc40b16a139de0838cd29ccf008c2c386890c2600341a2464f8076193a731c03b007a2d145a6837b19f1075e10f84a906ee135c0eb831b013a12ec0ae8cf516a2102c08d8b41167a022c0b8826b0d01391e1998b549c1f0dbc1b48b4d169e01140e64df18422008c2c28dd78c7e137a6eac33515b5372e11f82f71681362e0c88d8b01fa0fcc5a84d8b9b162b6c6dbc11b16a1362e0c8833516a22d3c1f9837f1ae3122423a4d519a820ca227bce1509ee13e45a78b47044e19926a0c3fd1a5f15845a9483f907e34bc149828f147934be4c18295133d287649082b5057625e24e8ca1d05920b1c4e84a1b93ba0b2c50d4d2d9492233406389909a4b10042924d03a0ee37c267fc0f70a9a101a679ccf319fe2224062888099ff030406188fe99e71fd43eb80c70fdd248615c82bf0566248241fc85b10120a4441f4ce3814e175266ec0e501792f2627084b8894f129c5e44497835e125a66cc7e911ae03144534487890e1552218c3b91b9610c2645c2c70592273a572c2cb0d65121e2438cd915c9306e1dd83e4973742845c1c4e50a192b962a2837f191611d42229016890f156c2438b9b18351ece5c187b315c9306e1eb8c1a9737142c2718ce30842107c20c847519ba422c7b08b9a99c7108420c846c99bb0d2c31b4c3996620cdc61c4cd98912156a668c1c105f933161cc848496c30afc02380c702c1231e5b088c6899f011402184ce86bf011c1af4b298a7631ba45ec4a51651055e0ab88bc80e311040384cb7888211d2654c01704b9329e06680e9082604a2647c2c30c2931ee135874e989f0d1c2644c1f873626ca60ac43d190d04fe09f8f5897ff031c4cf4bf1935e0a445264be991de031c54b4bdd91b603144554bcd836a04b25e2c24303c607d25ddcbbb0a151e8604787a097830fbc6464bbd97e200625ddc38d196d2e961c6838509912e6e0c790a6828b0efc12b81451e792e661de854d01de10225cbc45b1d192e361de8dd4853f326c1db8ca884ab0b2c12a829e970b14a4295880a9667099c587c21d03bd287650e82cb13bd2be61be832e95c7116c1e186312056158a476c5290c2923ae0c98476917b22f45a548cf897a13ba463cb51171e05545ca48bd972205545c645d38b5e174a45ac10702222be23f3d0a11aa51f2619b8bac8f8b0b146db47c1808e20023dec19301f91ece086819917062b8a3d0c21519b21eca3a7c1710e9d1d960b881070e9f34b406e420f841e08fa3a5c26b17311cce408845d10191cb60c98c7a8e3f02cc84e471781fa1bc60338cf48ddb0e0c18783308dcf002400686888d871b0c0d181a10fc51b0e421819d11851ad626984de8d5f0de41b6847c8c1f064407e46098c12275414889688c130a2c14389828b7f03bc09545b3846607aa206c2d120ee3d52168c325097908f61db8ef107a5045e45288c7047a22f477182d111da092408b88ef06b2144428688b5050a1f9c7e58323a1060d8485e4117850e0a4c45a87e70d8e1bc4129852f0492120c6f7851109ae0e0408b82c505aa15946fd807f0d2e02742ec81f504c609c4789411785fa37ec0f1811685a33b8c37886c709e216cc4778287052622d43f382d1111e134c2df82c50c12078c0f681e71d8e120c17e88eb037a12fc03f860f11be15346f080ef0a4641dc1918313081a0eac467838d072e313a307c4bf05c2117c473834d0999182647782930fce0a1c45a86f10d8e09e483380e711be006418a8fed11a916fe297852b18dd0b4626b84d91f8e23aa11ec8c70de21b1c11e88ef05a223b42d9c5b31bee237a168c2491b8e3884288850d030e0b446fd45b38a56156c44784d3057e1a2c1eb86211936235211ec8c705360a1c45a82cf0d4207dc71088ed1eae23ac26c84bf111e134c2d984bf09b21bbc376888f047208f48008fbd1e360b840c0836b19c516ce280865f0b8a223c15f82048b13143c27184c88aaf138c2654483835a120616b82fc87e3075c13d43e1858a3d7a1e7c60f0aa5045e13c82fd022e07d20eeca1314c60a0c4e341d3830601040508cfe839f060c0a341cd813a009c0ca8d50838f010c115807e82cf05fc6b84163873212020a4c61f0c1103260648285051e1d12064c6af05061ad2000c1630192000403b807308ea0074363814902ce14cc363802b0052071c13c82c50d8e154422e8d1f0d3a19242148029004e334409241c7850e00b40158029004e1f0460e8125033211fc32386430cee0f0c3de8fa90ac505260b180c9000201dc0398475003a)))) (q (q (ReplayFast.packedGroup 6 0x16c2328b57044208745a44465802e34ac259825908c90876009820d001e00bc10e8b4d070601fc10a8b470b3a091c82a459d843a2d341c1801704b24002232d0850661087e0078013013a355210ec05b0682005c02f8b570966368a02fc4d70991016e5a18217168a08745a48c75054a005c009800f1faa32f402d8b531eae0f2477f83ff0179016e5a18217168a087c5ab84c7169a08745a48c75054a2cfc14d8211168e004c65e800f1bfe2d043418b4f00be016c052801708f610bc715859d0c2619041a28465060e0f7c7db8b4a98eb2d0c10e8b49042e31d45a24cbd801e2d0c3418b4f04222d1c10e8b49043e2d5c029820d014a00bc1c68b53197a0b9c6d282e304ca09645a082e908f6422413a8765167932f610f8b57070e2d341c58b4b060e0e345a98217168a08745a4805f014a0a6c1528b3f085e38ac2ce861306891a0e10f8b57005e0e043414c7b843e0f8c2548e5c96bf2ccc56d4b0f86da08842c0478184523462378c1191a15162e0f884ba83270dfc04e8b5109120ec4013802f1c2a01fc0c98243168d064e5aa819306fe02745a88489076208dc2864193804e0dfc04e802f1c2a01fc5a884891cf62d047708191169608cc1178b43168a11d4252858f07be0fcc73b8b3c83230c241c48329031f0fbc5a8418384da3acc58740a999c2299a017c16d01522d0c0178b4f0aee2d7c56d8e7b1682060c5a98193032a063c59e8b49167e32f410e826d007206442ea83910de106465af8adb00ce06420c1cb5f15b6019c0c18191820233d20c1c02f169e2d7c56d8e7b168211ec1b5857701522d0c011816d03062cf40c8818b16922cfc10e803900c216bc17881a8830700bc5a7836b16be2b6c73d8b410aee060c5a580a9168601ec63d818d16920874136858b093a0cbc3cc83df169a00f43c04c7b81522d0c5af8adb18f608442ba4c7b967e00e465e802f169e0dac2bb80a9168605b413585d496bf00bc5a78b3386722d52378c2f10e9d162e0548b43005e2d3c2bb858b02da08746ac458b805e2d3c2bb8183169602a45a1807b007a00e402b8b4d167e0c3c0c5818d167a2d240f083df065115de044808d1d01060e0178b4f1baa060c59e8067097f2d4408d8cf4830700bc5a7836901522d0c0b681831682023425f83e316a606540c78b49167e32f410e826d0072175408081050de22b6a25fc02f169e060c5a0808d06d215dc5a4818d167e12fc0838e06897f02a45a18211168e00bc5a78335097d15de0178b4f03062d041b4808d01522d0c10e81e1094a2d520c1c02f169e0da40548b431cf6060c0c4818715b62cfc5a98b4901120f8c33744bf83e62b6a017c02f15b612fc2bac1f3168d12fe0178adb1cf62d040458b5501522d0c0b6807b00ce15dc1d884790b1604042ba8b5f18f62d2417981a90b5a17941338b33097e0a6263dc10108f239ec5a0808b01522d0c0c8818d167a32f417b8c7a96bf040473d8b41011605b42dc85af1d75162e0178c7915b515de2788575805e2b6c73d8b41011602a45a1821102da019c67a810105ee08fc2e88cfb1a222d4408d8b3d04d63a1c06e402f96aa02a45a1802f010a2d040c28183030e2cf459f8b4904da40dc6698d330b2632440018ce10af2417424e8b0e87db14241d8402fa02240dc8438b4d007a02a45a18b5f16a641cc0b6807b00e601b45a88575005e000c6c1830918fe15241f6849d0a4a1a247378fd5042e2d1c6f68b448aeb00f40548b430aea15dc2c58e03169206440c68b3d1af22cfa843c361202e420e2248636a0e701ec033805520d22d5c5af8b5306ea0dc45a58b4d0f320d8427083ae96bf02a45a1816d032606540c48b3d16be2d22834ce5b16a12d7e5af8b40a0c301ec03383b0a0bf022c0438e819d022d02054c0a9208707bc56d502b842a40aa054cb55208601ec03c833716a22d2c0f584b31b062d5c1fa80a91679410e0f381ef15b62d5419c9042a0bb00bc0449043866e2d3c63f8b4a99a706140c18b3d19a62cfa820c10915b540f60838b40a06f04445a0818502122cf272dc37706f20dcc5a58d4b96a62f045a640a98152061c0c6819516822cfc5a98d4b007204146c08ada81532d2411080a91cf607c45a08b55168e041c17984f9011609a411f85d119f6334c59f8561206d02a656d8109169202a45a081891a5d02a60548b549a9706340ca8b3f16a600e46a58d8186f207c45aa8b47042a13e404582f71cb615bc11f4d4b832a2d4c1bc818d167e00e403d8adb010a36048498d4b1695206e1348b48815302a45ab8adb1036404281bc18f16a5404619b8b4a81532b6c04280a9167e063c6978b489037206c1328adb010a066406c8b4902da12cc0f68b4705fa04942bd82f3109215bc2f48299097e397a054cb491b0240445a58377015140465a48d8101520dcc8088b4ca05713e411f5011861e01ec0398e15103641ec83b9001a10a0ca240dc19901b22d240f68b4705fa04941798269103502a6054803902da09a42ea4d81842a07b45a34d4b9c0e0f7c6c141db805a385403f8cf9041a08c41138b4516862d1c0e88d4b03b616f42fc8d8086630e2c1984feb832203fa7f4c33715b5357e04f8d5e9baf09a459e448d891a11d26bec56116ad03866be80e09aa3385403f4d4b9c2a12942518b4b1a962d5a629cb5709f60db4047849d041a) (q (ReplayFast.packedGroup 6 0x1754080806b19ea4102070c00d167a016c00b802f06520cac1ef849d02f62d3c10c8adb1cf6087c04e8b4119ea05c40f2810101c22d0a10cc219168e005c19483c907be0cac0068b3d014a2d441f78b5302fe038c648810920be12740068b3d00b63ccc5a184b5096602e45ab8b3f06f2381a10cc17b169e003c009802f01461e046a484ca82f7005c194817b031f063c5a9417b8aee005c195849d06520f241ef800d167a016c052817f06d6343401c8005167e2d0c05c84b482f3164453340b7801a375a059c38907062d4c2178b4c810f166468881d104da0762006c087001a2d5c1198b43046a2d241178b451b36021c0068b5704662d0c0598b3f046a2d241178b45053a074402d86ec801b021c0068b47044e088c1128b49168a2d0c05b85b502f212741338a6682f302dc2da8087001a2d1c1128b43044e2d241118b4502f22d2c133821a82f3021c03e8d6a816f02cc59f8087001a2d1c1138b4904462d1414e82251686074402d8400801b02dc5a5800d1686021c03e801703ca0caa05bc00d168602dc56d801f01662cfc04382311692417c0bc803900b60ddc2c2856f05de417c8158b54816f00340f78b42801b417c0bc808700fa02cc59f803900b6005c05b8b5306f2003456d817b1696362482f864f168a08b47568b4882f7391c0eb8b4e801b05e401180b3167e00e402d85810c021614670802f02f62d2c2548e690d02003400182650642335c1ef810101f905ee043807d005e05ec6c381db87ea2d420bdc01701d20ca205bc017016e0db41bb8b4f07fe2d2a05bc02320be05e404380b3167e00e402d858519c202dc5a4817901662cfc01c808700fa005c6bb83f6816f01f4034822d168a074473480b7169505e6043807d00d202cc59f800f002601740bd816f02f22d4c5a08b49191239ec5ab8adb016e2d2c19a8f43169e2d4483a83f3088a23aa05bc02f03b62d52043c0b3167e005c0438275169602dc0bd8d7716a502de009800f005e021c03f82191682024c05b8b571abe2d1c27d836d0102162c5a180b3167e00e41738df0843302dc5ab864104310ffe1fe835085cf09d45a58087002e362210cc0b3167e05bc04382751696005c6c4858b1686008c0598b3f0072016c009800f005e021c03f80810b0a18fc13a8b4b016e2d5c10c8b4909be13dc5aa4275816e2d5c009800f005e021c03f808104322d242c58b43004602cc59f803900b6029425483771d462d040b780610de21a0430286890b362d4c132800d0642117c6bd8136816f02dc05a8525010e12bc27784f1005e02cc05a80b704322d2425f8b4d0026003c03f8081167e016c052827505ce0b9414d82e9048a2d1c11f85cf0b2e38ac5a983ff1ead12be01780b3016a02dc10c8b49097e2d3424e84af0ce22d2a25fc4c7097e1492338c013001e00bc043807f010208645a4858b168602cc59f805b014a0dbc3388b530de205bc7518b408de300e434082651b1519c6011803902f61a0403082650b360b9c14d8e2a897f09d4757437387060e2c264408786e608645a4802f0aee2d3c25f8adb010e02145a38b4105f61bc45a844bf9cf62d04045857486e702cc59f837302f605bc5a98b4107120dfc7468b4a86e70dcc1c1837b16962d3c0358335097e2b6a1b9c0b3167e00e402d83650b162d0c01185870c261324198c36507160e341c38b4b16a60cc45a642198b162d0c01180b3167e00e402d817906e6158410c836507160e341c3858716962d4c5a68613066310bc338421986e615840598b3f02f2162c5a18039016e02d402d802f043212742578b4b18ea2d1419884c716a62d341ba842f1ccd31d602d81d1053a163c376c5b50803341c0fc43318a4a152465b84008433004c007802f00fe0dcc2b080b3167e162c5a180b7016a005c63a833104322d32198c01706e60cc43768b4b0ac202cc59f803900b605e42c58b43004602d405b8013001e00bc03f8c750b0e184c183802f068a10b4292840187fe11da198c3730ac202cc59f803900b605e42c58b430046005c05a80b70026003c017807f18ea161c3098b53197a2d342178525068a0c1c5a58401066132f659f82198046131c10c8b4498eb31d45a98375169634941984c75805e1bb45a58369169e13bc1d4852507fe11d2376c3fd066115860078013005e02042bb807f07022d3a1b9c00f002600bc5ab8373010215dc03f8b4f06fe34ba1b9cb5701662cfc0bc858b1686008c01c805b0ac20dcc2c2858119c2180437683df1a822d2c2548321001a351a376cd2f0b162d0c0598b3f007205e41b980171b420fde5a584a91d590dce05a80b306f20ddc1b98b5316962d341fb86ec8ac32d5c2c58b43004602cc00b802f1f5215242a580fd0ac20db41bb8b4f06a22d2a2b0cb57167e05e401c805b00c2166c2d7856116a62e940808179014a003c009802f00fe11dc23a842d08f206fc09b8b41058e06a2320c0b50166005c1bc836d06ee2d4c5a78b4b07ee0d422c5c58b016a02dc13b85248b1702dc05a81eb0b162d2c25ac4b50a49162e05b80b503d602cc59f805b218216745ab8377004a0c6c01c8e7b0b162d045a38b5502de0bdc04585850ade40aa06ec02f02ce03740718b5307be11d45a8848b207908765a7809d1fd1016e10e8b4b00b63c9482141f1968e07c42cecf2515b5119619c8b4e843b) (ReplayFast.packedGroup 6 0x86010809b168601545a5805b09521a040308b5300ba2cfc0078013005e00f45a68385087a411403f402180c22d4c02e8b3f005e01f4010803d169a10f423b402181362d0c0068b3d0042016c2c08d11013e2d5c1178cdb1689027e02a8b4b00b612a40ef409b80c22d4c04d822b168a00ec02d8225168e417c0068b3d004208c45a4817d0b0e184c05c807d014a00bc04f8b411a9a05da05cc05d167e01545a5842d087a19b45a6409f813608ac5a2803b00b608945a3905f001a2cf40108231169205f42c3861300fa01845a9805d167e01545a580b907be2d44245809f190e02ee5a6842d0cd902e673d8adb013608945a3905f001a2cf41188b4902fa08ac5a2803b00d201845a9805d167e01545a5805b014a1f3c0808b511ace0cd409e8c7d169d026e0f2809a816f0e346dc409f870a305204dc06116a601545a5800f002600bc5a7837f01c102060078013005e02042bb807f06fe2d3a030c0551696026c5a1806120be07c2030c05d167e027c030826501362d0c11881eb1a3a2d1401d849d001a2cf40bf805516960f8c010805b014a003c3e785871c8e181c5a7856d169a041c0e98b4080c3026c5a1809f0462003459e817f00aa2d2c1f1805d167e02ec05c805b014a059c2ca860700c234340048321093a09cc0f5406180aa2d2c2b08060813f026c5a180551696003c009802f169202dc04f80810aee417c5a78b470f020894030cb5700c212845aa409f969201545a580a5001a2cf405b817f07c6016c68680df1af9026e13a809b168e01545a5809f16ae12a406e800d167a05fc1f1805b014a01840028d0c81bb01545a5800d167a02941118227168a2d24136817902cd027e04d8b47001a2cf40bf805516960f8c02e8b3f00b6029401782290ac2037c3e78d0d01ba0404132826d16822d2417d809f05ba04ec0e240dd81362d1c1148561001a2cf40bf805516960f8c02d80a502ed026e0068b3d02fe01545a583e300b6029482f809b15b639ec5a080dd16ae037c0bbc1070f9d037e01d803d1d2a2d1206ed05f001a2cf40bf805516960f8c02d84a9010d026e82f800d167a016c0bf85ba810f1814373832080bb021c06e8b5700ba2d0c0068b3d02ee016c009802f0452158406f809b0b762b6a06fc0dd16ae01545a583811c8e2d3a043c00d167a01745a1826b168e021c02e8b4300aa2d2c0068b3d001e004c01780df169205ec1b283691c1e01fc0498adb0cb62d020bdcb4701be2d2482f80dd16ae003459e8177007201545a5805b014a34341ef83e316a60e347ab40df810e417c06e8b5700ba2d0c0068b3d02ee00e402a8b4b0042016c0078013005e037c2bf866f02f618441ef83e3168a2d4c198807f098e2d341838345085a411206fc0551696003459e800f002600bc1b2836900fe2d3c04e809315b63a445a04087a0be03745ab805d168600340978bed167a05dc02a8b4b00b60294017807d046a08bc5a48b4504da0a74043817b026e0dd41b4842d16a62d3c23b8d170792345206ec05d1686003459e817700aa2d2c02d84a906ee087410d8b4720be037413680df1691086e10e807d00aa2d2c02e8b430952003459e8177014a00bc1118227168a2d240e88fcd053a09b463d83df043603745a98b510b6a15dc2cb8b4f1d4204da10ec055169601745a184a9001a2cf410e826b00c108760068b3d00ba2d0c13580dd80aa2d2c1bb800d167a05dc02d803900ba2d0c254868080c301545a5800d167a02940078013005e02042bb807f169e0dfc1bd8b530c062d3202ec0551696003459e80a5001e004c017805d00c202042bb905f169e2d1c1128d430f02354c0f5837b16ae2d4c1328b4d16aa12843014061825e017406e800d167a01841158231044a2d145a48b4704d205ea030c039001a2cf40bb805b004204bc02e80dd00c2324402a8b4b014a00bc0f5826504b2391c6868167017a2d3c1ef8b53079a2d441bf848908dd037602a8b4b001a003c009802f06ca0ddc1ba8b5716a608cc0f5807f04b202f41e683c920890176097800d00aa01740f28b4f01ba08c402a8b4b001e004c017838101c303845aa41e580aa391c5a540dd81ba2d520bdc0551696003459e803902ee029402d8d0d16a20f8c5a985d5020200842c285f70afe165c6c9829d19ee05446d482e91a6e2d0206ecb49025e01545a5800d001e004c017805d046603741b2836901c3087403f40dd801a0154097805d0466158459e817700722d2c010805b014a018464880b702ce2d4c1c680dc80bb2fb425b405581c2015405b8b4880ab003459e802100aa05ec02e8b4305ce2cfc0bb805b007207942c2863f16aa12cc5ab849d005e13dc26f41e582f601745a181e5001e004c01780810aee01fc1f7c37d169d0b9e05c80bb096909d6006826b1679037e113822d168e2d1482f864e80bb003459e826b01c10156070800d167a206c02a8adb06ca003c009802f00ba01fc67c82350995017604e8191169e0dac5a94055801a2cf4084805500ba0d940bd849d001a2cf402d80a5002e0ca41ef80df19223ccc5a184b320d22d5a10fcb4919f22d1210cc00d167a003c009802f043105ee00b817b065508666c780a31692350c1368b4282f70384132800d167a01f40f5826b16850386070838916a6003459e836502fe0df45a78577014a016c1c18b4d007a))) (q (q (ReplayFast.packedGroup 6 0x7440108023042200342c785b50b7a341c30885f903f2137c14d84f1075e0d4c1a1842d0266016a001c061169a00f40288b4b06fa00840168023004a2d0c108905f005e024c3278003043d024e0288b4b010f127463f40038042008c0128b430422001456d905f003e003401786890d02000c132826d19ae026c59e408196920df4017817d030205cc59e8b5316820ff4246406180a22d2c3cc849d16ae01845a4805116963234010802320be00945a1821107be07846a08b3c80c301445a5830f06fa00840168023004a2d0c82f802f19f22d141a88799093a3f845a883f517822cf40bf8b5280432d440308b3d06ca01445a5802d0046001456d802f1cb62d5c0408b5306d60dc45a78b4d1a021e6401084e91ad22d02040c0511aea2d2a030c05116960034017808700a22d2c006802f1ae2076c07f4025804a08ac02ac233099500960128051169500960128b4f005600bc1be8d5080a300142ce4025800a2d7a011cb4716aa001456d802f1c2a00940288b430056018402a8b4b0942008c5ab4055800a2b6c59983ee80a3009470a802f094612945ab8b4b045234fa012c025000a2b6c0169010804b00945ab8e15000a00bc0498055168612ec0408d4900fe2d1402882270076163c5a48d1116a235d472d8e0316a501560028adb00aa404204dc10101f101560028adb044a385401780548127001456d808108e24042040ce15000a2b6c017807d066e2d2c02ac66508c9009670a800515b600bc011c05508c900162ba8b551c2a39ec5a08027005e417c0028b4f013a00941be807f041a02045ab81ef1686008c25182f7013606448158b530ba215bc1bc8d111b5e1612040ce7b168238540138005169e0274017802506fa01fc11a8b4902e60bcc1198b43045e2d140e8820d001a33d408082670b6e07642d58b3f0b7205442fa8081028d00960028b4f013a417c70a8e7b1682009c006802f1696024c012809f16ae0e0403f8233045e08d45a18b45169200ec0e8858f05e605cc73785b906de0dd42d78b4d16a6069c0a88e9f0b6e2cfa04fc025000a2d3c5aa8e7b168213e410a8c790202064c5a98175016e174c04f4025800a2d3c5a5809308f200940808c78812702745aa8e15004e00bc25284a116862d5c1198d18804b2d2c0498b3d000a2d3c04e8e15004e00bc0548025007600f40ae8b45169a0dec03f81c7045e12ea054c37503262d4a012ce7b168202a45a482f30426009404e905f16aa3c4c2e680b7205613c47df8b568153009404e905f16aa385473d8b41004e00bc7318ceb16ae13e410a8377016e173c2e686110afa05d40b78b53167e1cb475580ba8127417c11b8e7b16820bdc04982fd03de2d241348e7b168205c406c8b55168609e425287471d5a0c740c140939cf62d040b88005169e027482f8b55004e00bc731809316861a0c252826b03ae3bc43404093805e009c04e8e631c2a39ec5a08231039a01fc5a983811b022d5a002cb551cf62d040028b4305ee024c59e8171020e02a45aa84fd20be39ec5a080b9035216b42d88cfb0ade083c33c902b168a2d245ab8c670ece09c459f40b99cf62d0423d819116a5024e5aa8db7012602a2002cb55001a00bc0028b3d06662d2c7358b50816f417c73d8dca800b2d5400280a986662d2a002ce7b168205c4108802316aa13f482f800516a234e41b3836b1a95001601e8b4d00722cfc01d8b4500b239ec5a081710422417c646879907be127400281e104ca34745a4409fa0be3aea04dce7b1f7a2d02049c00d005e021e0ed80fa80c300bc0308d4281030a6c6d5406196aa028c232405d80c203ea028cadb20222b6c82f8b4704522d5c1138b49010a2d04028805d00c304645a8405d801a00bc6a080fa80a32cf482f8b47044a2d0c1148b570946089c5a48577169e0144084818307be3ac202dc14f167d01560518780804308cc11a8b431d222d22006c0551696017459f800d06ea0dbc1b48b53169a2d3c79e8eaa801b017459f800d167a016c052800f002600bc0308b530042027c0438b5701be0e3403f8081169e024c6b1809d16822d1c56d81051d39020604f806116a6021c5ab80df010200840068b3d00b6029404d8b4102e205da04dc0551d0a2d2a043c0551696026c5a184a900c22d4c04f80810042003459e805b001e004c0438171016e2d0204fc02101362d0c02a8b4b001a2cf402d809f015202e45ab84a903c22d241168b451c8e163c5a785bd0c0e382463b8b4c815301f4010809b168601845a980551696003459e80a500a215dc82f8b4f168e0864114822301c62d5c5a28593095202a205cc02101362d0c0068b3d00b6029411a822f16922d140be826d1a9d027e010809b168601845a9805d167e003459e805b014a10f45a6803d013e02e45ab8235169205f469e40b980ba2cfc0308b53087a2d34216802101362d0c02a8b4b095217fa04fc07d004201845a9800d167a0294028857720be2d3c5a3821901c6163430880b88043026c5a1806116a601545a5802f07be2d44010857720be02045a78b4700fa122410c8229044611bc5ab8b450952299c5f080b8804301545a5800d167a2d441ef806116a6003c009802102e22d0404f80b79b5a3a3204fc07d1b7100860068b3d01362d0c135800d167a2d441ef806116a6016c052802116ae037c05b903d0ba9) (ReplayFast.packedGroup 6 0x1e142b78e3b0ee215d42a1854705ca1dfc3a2831f0aef1d2c5e38267177d15d62aa87848adf1e143aa85548adb224c1608908854f149415381fc8acf091c0de4561824a3fac18041bd837a0c12117c4c9099a08bc0fe4523991a132228ec2c109ed13f62688d84892f105c24b44fb91ce117c46f404180823b9a24acfdd092a26da27cc047000513de3bd80c706cd13b661e8c4909bf0ccc628408f811e02345f5408b8116137a272c1311bd1137e17b8764897f15342048523079b39645de43cb879a0f2c00c43db830e072a0e9c3db03a50d961b2884b0526263a1b2c29106c912d643f8a65051e2722257ca0b063e27f2006c2ff060a06f4006449588be26ba246c26b1795122e159888488ef0f1420341ff80062e740ff8b9e88eb02e43f580c7102911c648f890b050a2002237c08501062d8a232cc9b02920cea21ec64308f90e1e1c38e6488670eec22c8ce884b309646ae44018a6e116c2b343ff9c4e38b21fec5ef0c4238b21fbc47d15c6190a1facc7709910fce798898887df0e1c02743ed88ce33fa1f2c1f709950f6e27684c8871b031c218409b813608c411a406f80de41dc1c643cf9ee6225a1d7cc9901a90e362a68cdf1a050e2e03782e287070e0c5ee80c3018226aa1c1c8650fda031c40b437fa076270a0acc8ed0c8a14a41ca8177090a0564725437d878638021bcc5290a5626121bbc1a11c790dd646382958fbe0dd4455829511350dd63ef8293051e23321b8c3a50a21088e1118ec886df18247a4436b95863b6447a405598c201540f54369852229721a1c5eb06850d9e713826286cb0a5440a4351890a32cc3bd430f880a101c187838319250d0e1638c1286630eec22f83e4865711741ca8a6c865313141e740cd819a0062190c4d3201107c605081f0863b14e47ba41df8146077a06fc54901bd002e051800a860f104c5cc42d18a920b42140c52905010bce294851c85cf096484442dd89a6387a14ec2bb1b6509f62938edc84eb14ac3284273858236f2138c54d20b509b626484cd07163b0a12ec5270a5626f211fcf271dc9014e084826b18b2014c6bf41ad835a0bf211ac51f1cad08ae7fa8d28844f117435942238c9a30da0dcc2470371087e22d86b283a313640e8421d89ae37ba071c4d101c5086e2948dc884330bbc331420f858e3cfa105c5651942140a05dc529017507e616184d30d1507c61c0800c83cb18a41f441e19dae07844f0829114290786141828714c9077e1c083ec83b7152420441d98586011c635820a816b02d412e41d789aa323a0e9c4cd099208bc27741d18cba13fa0e7cbbb0a21073624a868c838f0f6c64c80d2838b094c15982628353106c2ad41a782a638f20c9c2cf04ae37820c8c91506b225520c7c10502e206920c1c3f30f7905f618f8c4082f7378412b8259078a37d422387990602073c21f41798d2e17b43198433054105de2948f4c82df33640b780c3018e204a0b7c8610182269a031c06300da072a0b5c1bd1999059e0f182d520cd053e2a481e7199203bc2918409064a41c20a3c9cd13b104e609c8f2e827b29dc26a8958826f116c571864308fd04ce60f89ae81f707f41178ea881f3048463c40e3873213fa070c4e51b19037e19284b681bb134470840cf872e389205dc0c31b9102e605c80c3018a22a205cc8d9018226a205bc96312ba0e644a040b381662e1c0878af68167040c0848aea81532a8422e8ab2813f40a455a409b8a3e148c13e4097863e12b2049c2c309aa3cd2043c2c309aa379a040c4d70995017622885490a86108c2a5854900ba27f44f983b712e23ecc2a18139036a371c5068527010202fc48c82bf09a6372202ec287051a0a2c408898b036a371c2a4854b0a8601740408451084502060da8127179a1eac0188ce502d501762a489af017e033c4d283b71fb60172030c2b512f901762968e1280b7065423a405186961332017c0971a0900962948ff680473c0c2b1402180020074379401f86d606042be400d846a37f2005c2290a12093a002c4ef070e1332001c00300ca018c0028adb001a00641848f608007003401780511696000c00f838916a605d40bf8b41167a002c02e401f80160144779400b800601445a5800b167a05fc0c7400b80a2076c5a5400380b62d140218003169e00840288b4b005a008c0128b430422001456d905f003e00bc184800b0b0200f45a6838319f201fc5a4822f00c2314c646406180a22d2c01e87991699002e02d8b450086000c5a78051169600b4011802f00160cac67c807f06522d241178c52801734440028adb003e008c82f8021004a2d0c108805116960e0c5a6803d0afe165c1c48b531c0a17340018b4f07162d5c27d823f05d201f402d8b45005e01845a482e51b8a099414d82a503b22cfc00580b3026d018601180251686084482f800515b6007c0288b4b07062d341c48b531c0a17340018b4f07162d5c27d8e5e80b7000c5a7802100a22d2c0118025168608440028adb20be007c017803b03a2193c706849d0b820c246d1832b16ae01f43d081f905d20b1c6b68b48800700840288b4b005a008c0128b430422417c017837d0006385403f822f168a016c043864e80b7000c0288b4b005a0df40178e1500fe08d4040400380a22d2c0438061169a2d5c0288b4b06fa00bc0168003010233e45a280251686)) (q (ReplayFast.packedGroup 6 0x33d45e282f909020c8c0008f5887b7385417d40f58742076c70a83db01ea100e189801887b73854248830908050e860168551062e10aa016c02d03e614441898e150032039c01681ef04f200c41b083a104f6422a016c551002a113c70a8313005a108c273801901ce04ac2c3851107b6430a2c3c551005a113c21183131c2a0064073812b03b6414c00a84e71b2a11142618b35092a0a447e18a5a89cf09246f7851109ce38821edc24b07b500b622781db01de3854016831308061242016c1db005a15342a88e15062603247aa801903c637841e4840320c60a9485c440398fe368c28542f9874e0e84015402d862600b41d08d4483b738541fc90bb03b60be213fc06b00f6072a0edc5511c2a09fc2c381da87f30c5416d42f986261e320edc1db062a0ef417c41db8a960c64186842b05a2037c19281db080509fe70a831300df03242a587bf20da3b8c1fc827e805b385406480ef1bc201bc16b802c8b5b2124149898c8b570af4453459d85723e4210dc2c1018e086a2cdc1f7010d0fee5c6830707f642522ccc2c51bc5165e1488f9287970f2c21f4595852226c22c9c2f108fd16462978c6e8b1f163c5d544e785aa120c70a8381005605ac04e8d3a837b07c4182402d9c2a00b40de802a896f139c19384b68b1f2fcc14984948b1b019c80c458b89c2142a16dc02905f10b66075827884f70b6416d802a84df095c13d827f05b2367a0edc4b303b603dc1378e511a2d0fe61fc90b68b0f079c2a58e1507810dde15e83768b03095c1678f191eb10da61b489c083b313540ec457f85aa09046684367876e031c1b383d28adf03241e6456b857a23b21e3c3c71f05070e0e182470609136e1cc8e4c82f30adc1658c2308b604c40bc44bf89c237ba25dc4d304f9010612382410055000600080408923000425f43cb80020f2a1e6c00107990036000800c819b0004066406f800201ba136c00104d907c600081f0839f00040e7440d800217ca0a7c001029d0f06000840c81c3000407042fb8002316a17cc00120e10a960008efe852f00043f34245800237ea0d9c0011fad056e00081b28297000483d413580024292068c0011b210326000907680ff00047b2407580023f52032c001191100b600082448057000403f401980020062014c0010781009e0fb80808043402c0714011854a052a007cf1d098a37ac27e4001804200040078027002238ec73e9012804f1afc0ad8726801f00442a3802a8003003c1ef84490001003e1ef8021002200b40148027001e0004069844d0d4600ac2a1806500ea12445c48e79174501d60088543004200b457786cb1cf21b3c2608ba68057155400840218b16004200ecafd02222ee2008c01d08a200742298010803b003c00e80d10192007409a800f003a0344149801d1fce008401580290b0e2bbc03a8712846b109c5c44135826a0084015802904f20b147f38249003a00b485b8296826b307435540c98e7e00743688fe7004200ac0148aef05f609e409a40778212041c584407585f609e2039c3b70435007600e8fe700421c3439f82bf1e7209243e984d3046e1a2c2af824d0b9608140fb8073017e098c0e282510ed21a843b04073803a00840138f39005204940da8fe700421c3437b82c304921f4c26981990382160200ec235003a0be42268e92803b03247f380210052009c0078423003a310c03982fb0f49007600e86c70b1a01d403b852f050e3f9c01082490ad61d7203bc01d0d8e3f9c0108713049214d42b5873a80eb00747f3802100ee01d4016802b0052009c05f812505f606d412488cf0976136c76987130e761cdc2bf856e8b1b3b443914235846a008401480270cd6032606480008b0f0a3414386aa8ad700b401484c5193e384c22b8ea489b71b6414386d485f30084014802703820492171c1b5060903262098e9880e701dc039847301910a5e36886cf1e361b2a032c02100ca00ac2ad82490842414211ac0210052009c0e0812a836f30d460484a5185d0326016802b005208d46f94021819200b401580291d9608d42c68021036e000400e8408836f009c01480c90e7e0a5c355812b03320b8c34f802b04f20b14132802d0b0e06dc39386dd20fe3dac39b8e9b0986331c5918bcf18ca1a4c33f84dd09b6118c2fd856b05f10086013858d005203241718291051e1b440958129001e00840db844901a91636014802b01923b2c171907f1ed6095c13f852d0a9a00742c7828f05221b443e687ad083a0c7c3cd858d0dea18742ed833108821eda2c7c73f0e6e1c9c14b8cc70d5619d420e861f19361c8a2c6c029004e02fc0638125036e1bda064c02b0052032411a8f7f20fd15be01584d91c822b9a064c07500e60b94016802b005203242bf856f0b1a0cdc3a58bc68b1b00ac0148027161609ac579457f805a00ac01480270afe09a41338af1066e2efa064c7130192162e2ad8cb9084200022c3c02b216241fa2c0cf0b0d8d15fe01580290aeb09a41338bc28adf00ac014848d891a301a171c56f0aa215fc2ba807500e600ac014827f04f2095c17145758ade15442ba877f0a9615fa2bac01d0ade15442ba87710a9a15fe79d87188aeb15bc261802b005215d413c82c50d26117c22087748aeb0c7c2b784c3005a00ac3a28c0f0ade0c7c261802d005209ac5e9456f80ea01cc016802b0052) (ReplayFast.packedGroup 6 0xc7c54347238cb2038c02fc34100bd1c665358047129905e64728a2702f2280a389c173161d1c3626a83b71ff11bde4448c9b11150d1e1a3802a8de71bcc53484d512951bce26984d112711bc60fb86ed86821332373c91d09aa27aa36ec955008e29c236cc04714ed073e6ca81ce8dab1abc4a084d112c500860108cc48d07134c34146d19efa0f4a367ca89063e2a6a365c4d718dd155e2ab908a8d8f117c34a41e383c609ea140ca7f153a0a0456146bf929a29ac02388da8d5f13542698a7e8d57038426546a383da1432350cc8b14351a7e26a868a8d27011c564468989ae3a2a341c2bb1c451a063cc8d57099119fe03e81ea8cf337e457c850a8ce307cc719466f99ea07cc336c3a90a21128e03e8ef486fb0df430e44a1986a30bc19b8b1e8693128c2508c0281f703ec1a4466b80d201ac27742298452093a0a3c1470596273450c466598720ce47418b248cc72c7461883351859196e50b82c70592272a328cac108ba2aba327c9e5059228da0c5c07d031519062128df7085518fe03c8067049d18a66f680048c27430c17f41d18a6e0742307ca7d010e23ca304c42b0811181e1cd89ea86930d2426646058612324a301c42f165918065fe833517f10f1e59b83c7003117fe3cc8da3099107c6286830503e20bfa2abc557009d007600e85ff00ef01dc58684a1162517fe00e811102122ed42528bb280ef128c45e401d80ee00722fdc40b060917e618b83aa813f40a404f45f5872a29fa04fcaa908be027a1afc39706bd17ce0648e528bdf14c42998a4e8bdb14cc69442ef85de14022dcc4750b72259a2dbc5cd0b6d08561cc84d101c6331476085070d5e08540ba8cee8bab0ae415d87ee8ba707dc12a45d1872a267223ac2b9057623da05cc4750172218a2e7c7f3052623ea2e6c2bd0576220a0a0c25b02810cc629c833083ab0ad40ea4011831a004224bc467092d0f062a683c08b83149c7d841dd8ada07722dec4d51f5d0a5e70a82968b730afc48745b7915a0b0c487459d8b3a3e8c7c845b59eba23fc15d89848097114c02545b1a09a140a025c1b51fb2159c02545af81fa183c0c28300897b12f444082b5113116ae45382c3120d163e06386f48b1b067424243cb91720a1c454412ba09e0f42056c12d015a04aa0a1c1430795162e0f581f48aff14d47b840a98152116c77d456d8ada0a1c796456d93be0a444b94231849207d40f5823105fd06560ca830089ef13dc15a82b311ed13de48682bf12c913a64908a1d215623ea273c29113b112f616182b711f1091680b824486073854124851109260ea41d180d1060512de26b8b96883b08dc7ad43db87b60a1c81a43db92ea0a4c4144141828233721d0c0d700050dd66ef89ba86cf15b41ba82c311510b6e0ed83d084df0b041b341d585860afc44c418b80d6093a078c3c90741000613781d50002062c07883150f19062e262818a84df131414984c3000238540ea831505b603dc829826f10f50dd615f856c84df149c228831711e229ec01f895f1c9a011c199839516ea107455f41d5898a00040ea826f0315075626281d484ef134c268893e83ab0a4c000826f03aa130c13b42fb8ffe135442c427784ee09bc000887b1e4207042bf8fad04f707f4002427784de130c00080f70a5e2ab455f845d19360a7c30f8645066611f2137c0f7046b152c0f384bd06121e320eac4c31531062e26189c481ef153470a906d02960bec12b822e81e3079c168906d1c2a0062002c005099503ae22f829e800303ac224800081d700042448551002a3854225803f01d614442858d0f049607b407884e3217a03841d7827b031609e2078c00101d614440f6824b0a16112c70a854d09c609bc85e40eb8aa2005400081d5089600fc2448e1507520e8c1ba850d01e242f40708c99075e095c13d83db01ee03ac13b905081ef154413c81ef046903c61d183a91c2a03c407780f719ea0fee5e2802a86eb0e8c24485511c2a090c0f9840d01ee0ebc0c5823587f608d42c740f781ee03c20c5c5511c2a357c075818b084e0dd2244ce15037b09246f78e21037a14420eac54b03ce42ec18981d51f710fee0d7812484e30ea41d18d9e81e315341d2830d01e2122463f8df283ab162c0ea854d096e38541d283a9061a0c64015832504e10b662718e6485af265426a890083b70ee41db81db135907a616b82d883b7146c1dc83b709ee23720eac54b09d207a425c40f1861a35cc204400181e2076c000807f0986165c0ea43a18a9a30820eac4c30b5901fe70a82491bde144480b83810d1a01fa094c1a120dd03d6093812900623b52078c1db1c2a075418a80c9000203c42a880150052006407380cd017a0fec297812f0a4e130c07a8291133626fc4d88395044e3f9416389b9028a25fa07aca4f1192263452d8a3b08ba0b041ca80f50d2107560ed800101e2154400a84c303aa0a442d589a71336229c4df815909aa241a0eac8c9148a263452d8a3b0582056407ac4d5126903c6124856720f100b680b8cc28003076c07a8587002e0cb42a88015005a0e8422780010392139c38f80f1015a0754048837483ab38545e282f903a9139e2a88015005a076c1d0844f0002072407a80d70b1e1ecc67a858d088a139a2c7c4c310260a4442445879c2a100a273c58f098605ba000ce15049237bc2888381074e))))) (q (q (q (ReplayFast.packedGroup 6 0x134c15f852b07160ba44ae84d30f8e1f0c278826505ce1854560865f0d2e13043d684d90a023c24774846b073e0e4c11c81810b0a17dc166829b20da03ec00c438b95560e2c7f68a96871714ac27882e7158213043d6844f08d50c961f982911ef505ae0b583f100020e6c1ac850509a6134464e845b1ac20e2c22e81e7216e2304836832500310e2e1cd84d31c9e19f432484850ce60f0c33d857109e20e2c77482f1088a165a1c5c38b12691416000839b0a0a3f1c26b84ff0cc219dc7274505873612ac801859c8957000413e43f182d60b9c1ac8f970736194428285130a2a14ac4c88fdf138e242c63181d109b2160c33082c5058e11743258981136a12ac12b854d07e1194627884d30daa258445e844508b63582282c39b0f36298c4b0827785ba157c26b85cb099607dc32b417b838a28aa0b5c2e707360d640b58fdf02f6134c13b890a82f73f7c0bd839b0b82400c64e845b120e26e42d582b5027e25fa0bdcfdf0736271c26c81d10a6e13fc1628ca30cce115c22d845d0c9226f44da817b102e12140ce844711550b9e0f3854b05ce42dc184801882d70e6c0b580010ca209de2698e4f193a19f422d8649090a06642828277088a255a282ce4f0cf615c42828f1a8ca300041cd85c12006327416082bf0566116c4488927027e255a0b5c39b09e20d640b584d30daa2584222877912b113760b3819304f505ae26e852b07360d6432884571196116c5c681930f9e1e6c2af8abb146217c40b583c502f6418c1628799182604bc21f48cb88b6232c3e98889057e04fc4ac48cb8a560e6c67e879b10fa2aec0ce844711e51e6e1cd889e8ca314ac45e8691057e258226ec39b09ba00042978c9f0aa619d433d867d0ae2192424281990ca2134c268845d1aca24ec4a9879b0a0b13641628ebd0a091946000852b0f42141c11b82fd059e185415f892289bb0e6c1ac84dd09a6194226ec52b0736194415f84dc8ca32584109895489bb1a4444f865088ef11747b684771cea1a74315862d073a0e4418e8d1f0c3e191c26e86f508fe031c676477988b622f2109c45d1179007e26c85370982232c29487ad0d2a31bc3348615073e15c417785010ef21df414c8213003e1782465c9a5148614ac10c48c1888a24ea45ec47d0c9a3c222c1c4d90b05164e34e862d0c8e164a44fc4c10f59227612b83cc913333cc26980b88c53428431445a3926e25744aa85a31299224e070850a911b2a6c06388f291132d947cd4885929a031c44a42f5876e14e422e82f48d9b0b047d545a38b460bc436642f585ea04340838e2885eb0edc23f8cbb0c8e040c7d042eb8cd60bac17a421985720862441c45d0a723d2c3858d0891030ac4159899090f72d943e982cf1bba206e7cd88aa900b11b47818baa8fff185471e869715863c2456047e792ba20040ce88948a1f00ac070850f09911f7e1a0822e85df197c34b82ee8d8f14e436347dd90fa298c14789c686ff0dfc52f47d79002242c14789368cbb21948248a4884e311343b341e983ce07a42a580ef082e059c13843218cba0c823e9c7cf12160ad44c047cf857e0acc49447cd818e07123e2c39b044d1ef62a581e717911ede32286970b25086629b84d90cd2086463747ad89b23892179c3b70a7a0bca3d2c5370d570c7c22e829e8b2711742c98d1e85df1364177466b8a72117480a8f4a8beb2b142008445157916fe1ca8dda88ef0edc22e8cbe85df0bbc77442298cd608a2235cc570bea2b0a1a3c6ab01c207ec1a384c888d329c418f8a7c854328bc4e18253054110263a2827c87db079c7b4427198d209c20b5c54d01de059c23b816b08d211ac015438b852226fc4838fd313890e260e486c318010c1e5c683070712104c3ba8c970312419c0f785be864f3d444cd414f83ce105c0779067216231a41f6838b029d09c60b58409064e00aa116c3a9045a09c22f9c7c508fd16b614888cb14a2163c52342af8b5a17ca09dc13b055d0b4e1698e1501a2038462747a18566185210ac67d0c9219ec2b886750bfa339c10a479b8d1231923c6cc2d0952301a3c2cb9700be39223b2c76505821d9415f888c82a722a44dd89a9138238b470c81531ba11e0622e88dc89c338c484684e103da3e0211ec8c1146a260c11e8a368be73d044c544e78be60a1c27345f3930e0a2c4b6422d80f208b435542b78be60ada11ec0c704791d9e20b876701e203523bfc901058622820e9c25304dd01865ed806081e3005c078414380da050a03ec07d03a5089e29c8226856f1f6415b88048be70b0415987dc89fb136427e45ef8e1637422d6c2912071165e26984d11255165627e805f203912f62cb85ac85b3133416c84ca891714cc29885950bdd04b606a812c89030c542f941b1836212020eac4bd03aa0b042454775877a104c2a680ef203d1d9e0e0841701de049a2c8c5270b211b9e3b386e68ee31d54345437586ea26a2030c06112091c8e33d85710cea17f439147558eaa242426a899c8ed30e6c242476789a61344488476592060b0c451476185820afc441475d89a2134c49e475589a2134c47e474b8e960b0415f88888e9723fc161889e8e6f1cdc44e47458e8a0b0415f87d68e8b1fbc16187d88e7f223c15f88a48e770b0c16089048e6f0b0c16088fc8e5b051c18f89d0837f152415241af835e06fc07047279532) (q (ReplayFast.packedGroup 6 0x414c09588870022108c61f8d2901ce111401f86371702311c1aa8327047a0c7c06640e788da31447ee82911f8500462218010819b0a444ca4011801a0d6404f844f062a006400a82350256000429785530cfa192416c816b019a05ec073801104f207bc09281990766121422d832a82d714bc2a986730bb60c9425e842920d60e22095c2491ede37bc28883231ede110c18a8def2102113c2ab409f846a007c00680010a5e154c33e8359013e110c211812b20a611141d58c4b187e0e5418f8a6e82572ab47b68a98813f007c00680010a5e154c33e86490ce6176c33a861f06b211b404f8f8b028a113c211812b20a630f2095c12b0e4d051653d8a6f20d629d2064c99d05262162006c3590192007c561800d02d60512037c1e705a201ba0a2c359002a2574094837f060e227447789c3152e031c52f8ab7057e28bc163813107fa0a82094cf6f0ade0c2c117400d81920d6400f8ac3046a04a41ac8aab1386257415f800d14be0dfc0a28a971fda13542228a78828b257415f852b077e0c5422780cd003229e412c814509aa04bc51783430d090036221800c825303241ac8aab003e2b0c560831f08da0d64781801520a604a42118c3c825323bc4ae844f007e29e40238b768193007c1ac80c90252272400a88ab02d6242c16189b508863bac09f8445133d056626a8158827f135409bc395215904a60648137025204fc0b5d06d1ca2052c12b908a827f0d64094801f12c60afc2228e510daa095c3ef8280825308d41ac801f02520054006813f20a60054211852b088a18dc1d784cd03ee183c0b588e5010e29c20b5c52b063e2e8c69687a50f6e236c0eb8a6a827f22142d1400d802a108c1248f6f1bde14440178381210204fc006838301ae07fa09fc94d12aa22540e9892882532ac40948a9d1eda1a74344831c826f110c06441298a56258c55882bf08d61b5485640c9803e0d6409489c9137a04dc00a88ab132206846e886450c3e03246ef89aa81930c540148019019241b44c889b503361efc4e34137802a22ac4de845b04923dbc6f7851102d62602094c01f06b204dc7cb8129027d03d618a80190052033407380f504b104a60cf812904fe04f4189844f00321ef4073906d1e060daa13fc01508b609fc1bb90bb217a00fc12b83cd0c6e1a042368423188a30f45bf835508d10dde22d827f0626032400c80e707da41b41b5c46d0846414c82b836b166a0e3c35982c503de09e213fc015062a00a4066844f0032096407387bd20da17fc16c846d002209e40f7812504fe1a3414dc665189904a600a852b0c2a191414d8a5911d219ac0948aa514ee0c4c2b7429b8a561854322801508b61a447c5838f05360c4c064801901ce0fb4227906d06d711b4211905309d90a6e51e837711a1067e2958963157a116c0cf829b08a61aba14dca650c2a1a4471e866b0d2e11ac1788ab1059a17d20cfc45b12c614ac1b58dd11c7a1914357861f089e3bb47168a9c833741ac3178592827f0d6400f84b506b2005414a8f9d08b61f5c09f84d5107e113c18987bd08560e0c06b801901e211b45d5413f8a561b341bb884c826f0d6400f813705d2099408082990bca14ac1f882bf027e3fec3e887d5157a0b9c562853703361abc2278a9d08ee1374558419b88b61a443ff86951f4e0e74389417b862a03340148259003104fe1ac801f026e0ba4132810105320fc415f85e1027e0a6c22d817b08b604043e887d505ce23d43578ac5089e2a741c6847706822ac4266807d032607f209fc52b0d1609340cd82491ede120c09f8f0308b61dd44748a2b0f9a2a420cdc6150d2e19143e887d5157a0b9c47a845b1ba22b14348819f033614dc20083910afa088434a43f192c6256400a82491ede37bc22d8895125214440b5c4d702620e3c1fb413f998238f209bc359003e04dc09f829b08b605ac00a82e70d5e2b14189845101ee0cb4215846d1df22ac20b5c45b02d610ac1c180d701ee20121e0c61d06820f0c1c5cde509910a6e55e813d04923dbc6f78511062e0c8a0b5c16b02f709246f7851109ae0e3c23e864307863d3c2b4416b889e1aba09fc137057e14ac09f8015157a116c348845308d504fe295868b049a04fc55e887311d23dbc060817a827f1854322845b1ba20664182824910fe332c47a413792c6256400a8f6f1bde22543f3892909ae04c409b406189a61702011cb6508a2206a00fc16b003e008c7c7800100c20a4425d890480c3000425d89328047008c173829b137e2414269838b198e12ac33a80610e761cfc30f813f215d0e2e2558f8900c10a6e278802305ce0a4c14d84d309ba1fea14dc29b057e12aa14dc0010ff6064c030827c80470004173829b004626fc4828cc709a619cc1e18d2900c21cec39f813f092a3c22011c2e7053600041ac829300461d7426987fb12a2256c78e831f0cea19cc30f85db089e108c4a383b71c26163c5f180bf111e036480640238002008c15f827c853714cc2988aa68047000429389510a66154c33a867b0f4215c44928f7712b609f427e873b0e7e114c49e401f82d60d644e1829b06fe008c24082cd003e2b02166c1e70781007e4ae89c3057e134c52f828f04ca007a011c95d1556134c15f852b1fda185454b86970886008a10cc52b09820862011caab0a723c0c0118f0909ae3f1c560429b92ba) (ReplayFast.packedGroup 6 0xe140ca804084e310b42364259910a242a11ec88916ca22aa11cc3e704d2347a11ac52905d507a6264850b06c207a2117c55b1b8e048c11842198a960fe412b8da683cf148c783406b95ba2db419a8b6e809f01140f4830b03ce013c035807b112507fe3ec87ef03b220220fec601161107a61bd8e6503cf110c31b41e38596089a0eac0010a9d073e0008ecc808700542268453008606be0f9867102d331e42884043836207ec2298451061a3dfc31b908d03d6132427184d706320c2464c8487089a111c02181cf017e05a40b280d31972156c0d790bf022a10340cb82c5053602a4545837d07a9074e24a82bf20f9073e8098cb902b607d404a8fd8836307f46f68b82835f3fec0fa800b0991067e266807d03f9066e1db80dc830314ac160866882f73d7c281416b862a0a920b3c6750ce618cc1e1878482a720941648846829f0ce41998b16829b01a46cb4145865e01ac67a4135870213ba094c0b909b205ba000ce15000103d618f80a8812f13641db831f0a7a326c14f84650c461874231839f0c1a194c1e185db067a025c7748f0507d103c622d878081df116c65a8e2c81cf14bc64f40cd8bda3ed427a8c9c817737446598e2c813f220479b898080df1174006c39b11790006006809f0002105c066814f01cd000600680bb019a01bc0008551046a005424588870896112407785530cea18dc264861f09ae110416d82e1128a117c81840ef910e12aa05dc00d089a03340378001001a02ec2248e4f0cea187c07787550522165c2d640ef910e09f2066c09f001a033422681e908921d9a066c00d013e38e4006844d001a027c03780bb03823eb40ea82e70a5e112400085530cea19cc2ec861f0bb609f43aa86f31e2e031c37b84d509a611040a2409f801a1134037809f019a15440008887017620fc26a827c819b173c1489032813f003404f82490362144433783a9025103261248370813f0034226800d0882027c2a6858103aa01bc00684490176032204fc06f017603d40ea809f0193000429785531a5219d437987551132176430f8f168177112c006406f819a01bc05d80c9019902ee00680cd0176105c073c0f101de105c00c8309092102ee0068359017603347cb84b50fae1f7426984c101ce20fc1cb84491dd61eb2073c4b50fba1f5c1ef8f9708f2113c775865d09b214dc26084d30cd21a1c3d686950d0631bc2b88625073e0e4c4c887830f0e21340c08501018a08e409a40cd846a033404f800d06b23bac05d8f9708960534073890b136a267c1db84d51c21039e7cb8eeb029a0054073895514e2239426a80c70d0e189422086d081cf00540738f971dd605340a98167002a3bac31b83af099a13240fb84d720a6326c7f6861d09aa0f0c30788d1147a11a470080c705e22e420b3c539029a258418f829f0882346a0a9c1af213d053600a803f20a629244a68a890d9e236c5358719029a2d8c17b81d8829b073c5bb845f08822a42073c44b0299033617380cd06b202ec04f89ab139226444e380111f2e3f7c47682ee819b027c00680bb06b23e5c06680e702a6114c36a415395623fb454e40e795622a741db88f501ce086a066c3591f2e03344b08aaf1536134c7f640cd86b203344aa816714a503361ac8eeb1f2e054c269844b019a059e269821882a70d6418f84411ac2346c1988d211e11053641f87d7052a035c1c1812a819b298c53280cf147902ee00680cd019202ea094c3a307f502ee2268e3b10f60b9c22482711dd60e0c06b844b0daa04a422080ba825323cc47a88d1019f130426c80ce817704a438c80bb07721b644ac40bb8daa053402380bb10b5053605d8800826b38b431e40cd801a033412481b11bde14441d480e08257011c094c03f000503d67ac82cf0e3e184a066c00d05d2099406681010532178c308844d1fa2112477582e703823eb443d844b0daa03d44b18ab1139223d45628a7f153a28cc29c831f1936094c14f82f30c46117c23084990c320d141ae40f583821a1c3428625078603d46938ee881eb2abc64d8a9a819b00341ac82e710f6027c22680cd01cf112c36a40cd81ae109c1c19053174605dc367409f8892003204dc4c109f9007e0fb8c6c8023242c26989c8801b0044006809b003e0da404f80c9913a032204fc00d0022026c5f883590002393c33a861f046a414c04f8423187e0c7c64d8a92813f0044006809b003e0da41ac8015055e0f5c07a409b82560044006801f13820a4c43b82e7157e000404f81931caa19cc1e1809a813f0b9c55f80011552395433a86730c3e176c8358ab51936110c54a401180222274008809f019341b40a5908a813f004404f801f001a0d942a680010192095c6f082c518ca135c264906d06220062064c00d0002393c33983c30022027c00f8365059a026e077827b03c601f404d90670f3216646fa409f802204a4008889d001a0004727867d0c920b9c008801f013e09ec314816705aa032417e819920dd027e22980110a9a027c1e28525026a095c1a7822e813f00340008e4f0cee007c1b382e700221534293858104fa027c3b8829304f6059c17d409f802215342c082e7013e059c13d409f803e0d9c006800104fa393c33e86490cea18cc30f8359089e41b421581531132035c0a68293171e21c43f581311075004604f800d00020d6411a80150a5e))) (q (q (ReplayFast.packedGroup 6 0x113402380dd06a600fc091844d06a600fc26a8047058601340d485550a862e1406b800302de070c40582831082033c0a241c3889a06a406b8047000638ec26a82c3009a031c7f6880c828b15542968543035238ec0238353009a113400081c310ba2184431831f046200fc38b814516b609ac0f78b68838705844068813063e070c14f416184a2147206ec0dd050e0134000844b103a11343f881610fb507fe220882283cb12fc41341618582149c1438551039e00040b080c70892207a06ec44b01b9070e220902481bb013422687d9101215443a287ef09aa073c29381ff010e08dc0fb82ff058a02042c84091852a26aa026c0dd012238ec0e781c3089a112c000847102d201340958047024504ae0008f87133d048e2248383074103760488e3b039e070c226816900020a4c1468cf511ee112c0268969008e037426184c512e612fc1ed40dd812211345708b81021e103c1d040918246024406e8285121603740918091050a11340b484490706035c225812b133d03762248001024602444bb8001024602442268169140627e471f86270bbe03040f283b7058200040e289d30606112c50a80dd13d9048e226809102d20004149828d0246035c179844b11ee04ac4b44123851a0a4c2268001024602440b48fe3062e23dc4b482c309aa3fcc27083da82470004183821b0526048c224896a82470c1c000821b052625b44b9844d012205a471f86250cfa3c8c1ed866f0245086e183844d012205a400089770182112406b800114060b3c213831f04350c1e142828d012226d4167844d063e1124213838301ae086e8298ba282d305a4142828d115505a600088bb0526225a048c1e5089a00040d48cad01ae024410d88b7116222bc44b831f018a414c5d384c1117209240b482308437024422681a903ca035c2ad8cad00020bcc18383110582086c50089ef122a134c0bb421b80020794656844d0352035c04882f30ab60c1c1888325142227d41db821b064f134c48d432580020794656844d0352035c04882f30ab60c1c18f9053174e13044fb86f50c3a176c8358441140d0c464b9896d12ea0c2618f84c109b22e9c6fc8bae860f000412485fb04610bce06180c112d50246142844d0352079417988a11342030c294809113660f5431081f91201024622688a10352035c6568001049208c41b88901012213e44ca42fd8c3a0f0c3118653098213642b2826709590bce0d481e5195a0a1400082f3134e11044d1845f20d618bc34e8f091352070c67a823085e70a142268cad05e60c7c4538e0b08be11044dc42f3876e036c2aa852d07d21f2c31541e5889a073c0d485550a8614b40f2800105fa0a3c44b897312d625b418f8e3f0c3a176c57d844105e50bf6000896713b2275c4ef8eb9063e18742ed83310882276a0f2c2850512226c4c28987131a0edc71f80db063e0792179c96d08be25ba13cc09d0b15053e331814f18520cdc58c423384f220a20f0c7591f3d05660f082f3135205644dd83b9089a0bf44e041e19212154429388a9060e00040f082331c6e112c11b81d913390c1e17989c1135205644dd83b905fb0bf434b83750c3a18c43c242fd85e6056430f837482b30bcc4d48445133a242422089c105fa111c0ac88a885fb111c1b341678772059a179c44f08a222a422489c1133a149c1ca8e4d121108ce00083da835b00040f040c99e3a000429a88028057112c01581cf0002200c2aa8545100e2044399822308a61f62015c0c902ae205c6f784d70055055e2aa855b0a8a03ce18b8424805700043568551049214446f78403071e0e041d283a71022414467a827b1a5608cc091880d00560c5c25883c901e61822091c0010462073a066c45d019903e64a3800101f20afc4d240f993e6048c07c8157152d03e607c8a9509820bca091c9f3134a048c17e8a430a5603e454a84d30cd218542b8869705e6136477483e10a01055e14389a481f300044f989a501f2048e1438a9681f30bf452184bf1526000412487950ab615542a28231173614442c48a83013a03e419786410a1e0c7c7fd8123035a063446a8cf102ad0bf600089f30506269217dc1eb04661a8a17bc34b033d0bce6568a9285df3bb44e442cf859e00040ee42e798de157c26b85f10ba6132a16ac53b05963e9a167c2d5059e113c53e42cf86a60b3c17380010492144483c809d04610b3e16782e71582258456284d305de29f41cc89c70a5625844798a7d008e0b0c72542ef889e0b5616a89c685d713547a342d5859e223454d88f305ce2b044b082c305aa056453e42d5859e23cc1738ac112c20b0c0008a130a76111455d82d508b6373434c834107150b9e2258a7d12c20b3c47984d5138e14ac16180011426112444682db8d160b5612882d1849a098a167c44d08a22a6c4b089c7057e14ac2298a7d09aa2b040008a13050a21f47fd8ac51c3a18e429d82cd088e2aea166c45b1e02017c34a4161808e13542af81d90b5208dc6608160855f07dc376843685430e6c07180210cc20444305833e852b000414289f885030004794427f9176031c4fc427b88ba1a3c18e4279902a0a0c4254247870235bc09a8233008907f600084e7136a3ff45014195898226a2032c1fd00ca0cdc1998b0680cb2fd419c8b04808b15d424640419c2e091c0208e1500ca1322020c1b5008a) (ReplayFast.packedGroup 6 0x130406440e389a20d7a06ec81701a602d6404802b016a2052069c80b005620543f784d3088a203c7bc84530e8900ae01580d301ba00cc80940dd81a620245c28033102200541ca87d91c9a1fba069c02b1012034c2288353072a037440b8ca5101a09ec26b804f099103763ec852701ba19140eb87ee81bb3e2c22d8443101d034e0198810819332b440940b589a202d42628408816b032433d857110120e5c26284d10a0e034c05a880681a708ec3f740b5898a054435482e9089a204410a80c881671c640238bfe81630d6417d408388de02140418b6707c62d6204dc27f12ed026616f8147029d0136000836e8067112c0268e150a2207c40268449061a110416c8511091e2e6c71880330ab602640ea82a681330004026851107521134682848f0ab6112418c84931c2a32140e78127045a231c0d58eee8123216c3e087ec809b420c84682490066000400184490e723ca40ee81fd0882415c18f80eb047d00ce70a8e3b0066013426484e30a1210341248497039d01362208e650746138c28540338b1200cc2208e64806738c4000804d1c2a133426481fb0cda03842248511061a162c233803318f203b4640404d888206c416c40238202073c3a18023009a06f4022809b08060b3c12d8317078e024417a89b4809b040400089770a76073c4c082cb009a092400a85111bde01140b4838f09ae16343268564809b00044bb89810596008c080853b139201141cd821f05ee26f2011c101025600044bb853b08e2008c3e989810596034c4e483970e860134022809b0756089c167821f136a15244de83c50a4a00046548101003202d405880990165034e26a8101039e092400a8511009a011483c8169007e0374050819d0d25008e3a18101039e06f4095810101c6270c1ca80230e8627241d58111022610ac64c810d01a62ea2089c54902d504461678fdf09b20a82071c1010099008e080804d136a04ac000810108e225dc4e1839508ba1b8c28b83b7027e008c04840dd8d96143204dc49d008a019c142828d1392136404d8ee90d361a742b8864901ba038c095839b0b1a114c0b440dd80ce0a1414684c11391026e0338285051a0b2c4c0826704d20b144e48045000600047ef839b013642641568c61182e10ac0c18443137a116c60c409b97be091c5ec404580ce000c022809b050a0a344e1409b800221e47d98810808b019c001800101363f3c1428cad0aaa21d429080dd058a0b2c41b82a905563884630909910ee130402240dd80ce026c142800300023f3c2aa854510d232b443a831f018221dc77484c10d321a6c3168571066213f4436844510a9030665680030002092411885110b1202740ab83ac8137000c2aa855b0a8a1094001806710220a244c5809b0aaa15142ad83170182351204dc00300ce2044144898b195a26fc4e084d90aaa15144d780db00020c7c26085af17a637e45ef40678006000406e80670222283c04d8fcf12e10446000829312e1026e001800100ce026c087c919057e25c204dc0030002019c48c80670002000c06e89710a5615542a289fd195a282c2ad810f0c2a3d9c32f80f9062e27a40608d4501362832087c00109aa055c4f44109888a2822083c5290a5625aa033c0670006040e80980cf87ae156a060c0030002405c07e8451038e31e43d98c950399019e06780c1000601fc06e80cf000600041d580d70206041c0868ba90212179c088806719ea2cba086c10f021a2cbc6ad8bfa820f000c1eb842a8207000c1d580dd0226026667a8099023a071c0838bb702062e4a083c107021a2e1a08ecbd5020e2fea089c0030756037405980bf038e22d4084c00117f62ea4089811d17aa042459740d7872a181a067c0c101ba000c0008453019e055c0b4819d062e035c179842b175a2e5464a8d5b1e2a2bb419c8ba8819f0374001800102ae05a46f782490a220e9c67a9051046212cc18b80d705e619045d187c915d903060608451019e073a060c1cf01ba000c00081c9024605cc65280c103460a3c2e6896912da11741ca81c3027e23da0e1cad315aa405c85140c18246037400089d512ce0004456819d0a5603040e1417382460374000817313aa275c4568529018606740e1c8ad0b6e0bac487417381ba0a3c0d18003039200044b580d7112e030c3208b948247073c18b80ce81bb03740e780011056048c29381730c2a19d4663882704fa131425f882881bb000406e81c3062e20720e1c00101ba000c4128ca5104211740b983951f1609ec32284d70bfa06a6264834106ad05ce06e8001062e207426a87f0828b14e422e83b70a523d2c03990ad0d0e1a546848173011a18bc1b6822119c60f9a091c0010246200a06ec0030002033c0e7880301ba048e15f87f081bb10ac415881f01ba0924288812309860792091c7f11056309c11584d5040220745c08015074e341206ec829098a12ec3f840cfa026000e000804d01ba000c4158e3b035215542a18821103e14b4413831f053e117c0ff4003809a113400180dd0fda15542a187e91c761f8c18f852d03521f8414f845f08821f92001c04d0006033c71d81a90aaa150c296844b10ae2144026831f109e0a7c22f844110a5033e02680dd0006112c42d40978982025a001c0dd009a000c4008e3b035215542a187f70fea14b43fe831f053e117c22087f88007)) (q (ReplayFast.packedGroup 6 0x845f9405980b200e401e871b08a21dbc0af8db10d6e18d43108cb919361dca02cc4470eed015e14186b0801300840154007800e113400380090ab6108402b805900561b5c06184411b9e1cba02cc55b0842110402c86a51e8a1b1202cc039006e03146e78e7f0dd6189c2d4827280af001c004855b0842106c01086bc80131c3c003844b0f1e135400486f9058600e401e844108921ee43ce8db10a5231c2004c44d000f055c06981cd0e8200f401c815701a607343dc81ed0f3a36c431c869d04420084369822b0ed608fc3d781930ec614ec2b18635077209d41238009000e1c3c02b849b0ca9015e02c805700720afc35a8024848f055c06981cd006e00e401e87b903da1e746d8863b0b5209cc37c86390d3a088478480150fa908fe0698157039a00f401c87b903da1e746d886350c42326a115c03d0072055c06981cd0f7207b43ce8db10c7617c476287408443055c06981cd08b61ee20f6c15701a607343a0852b0f7200e401e84350c62114437c82c10d0a1c3c26a844f0f1d07362ad803903da088411580210d7a104436083bb08b234c431a862d197e0732117c4530e4108ae01e8039195508860f680210d8907b6110855b083e1e4c65c87a308da11747b6869d1a3e0b141ac82ff06021d4c08c81ed094d08862ad841f197200e401e822119561e42110ccb90ab6107c0d886330c8a00e42f78de8843706c431a862d0e521c9422c8e89039b32b40ae41b1807200f46d88c5f0f21034e0ab87c70f62156c1ac875700ba034c3d38411197203e4364815f818a373a069c55b007200f422f84391c6a18d43648621083e034a0abc039006e036c2ad802102ae01743648cb9083e1e9c07c84470dde09cc6578c9a82af00840ab8447088a057c35286e1197216fc374415f888e110c3724157888611140ab852b0582057c35e878919721e4409f870482bf00e401b80c71b8609ca0abc7250e4200ac65c85bf0e51037e01e803716e22daa028c1b12116014402740db81b6111c37c40dd80021d8a06dc741007200dc06e815f01b5037638784d5088a1e3a06dc4430f39030600086da8047010c265402184360a1414680230042036c08080c081b7086c142828d004615542a2852d195a0374144898d130e036c22e80df04420c5c4c140df81ba086c1428289051a008c2aa8545130e0bd44c2402182ae037410d8285051200844c7828d0046040423c80df131a003422d84451311037e29d80df0e3a0c4c2ac831711f60de421284d3037e25e427482cb18dd055e10d828505120084146802302ae37dc4c340df8e3a135c26c80df1319055e06e821b050a0a24010898f130613441cc845d1d821b8c3228517076e18544c28451110d008606e847904360a141468023020232b42aa854502ae1d54115839b004201bc0e6899a845b414c61d41cd81ba11e410d8285039900864d8899509b213040e8870b00410736109845d039908ae06e821b050a0a340118cad138a15542a289b308ba036c296899d04430c7c7c58e7307d5086e0808066840336d436b41ff880a181420341fb89960fbc26641f187be117427d406980d234d20f2c4d30f35075633f832e839f1dfc15f82c11115073602e83990dc60edc1dd89b90886269a0e3c1c703aa150c2a388391032073c41d81cd00550776141806683ab15540e341cf83ba075402281cf038e13640f2845d10661044418839b0a5207c441784d100421e6c0e8819905da0b14180882c83e3075402281e508b6111441a41e583aa003402241dd8ab6071a0eac1d5089a0ada0eac44b105e07540e780331076134433486190ae216520eac52b0055073e0e3802b039e20e4260883b06b2073440c41cf995a071a0e6c1c701820a0c41641c7907a00040d5881883870afc34f41ab850e00aa0d1c45b2009060e1658fee82e700041e741138576044a0b5c4d506b905a6000856c82b300047e7413980023eea095c0011f19048e0ac89c8823b000411f411389a636fa088ccad045d04360008138812f14fc26c810c80bb044c4e08111137e01744e185550a8a26bc06e88111f96025c07c4113823a262c08889bf00ba270c29b835912e2048c2aa8545135e0c7c14488111f9603e431b8113053d048e08e898b00ba270c1ac89710992135c79586990c5a1a5c30f8111137e15542a289af20d626dc22180d2823b1cd40de4113888a125206fc54303ce132c25c80df037e3b1a088c05d195a270a086c2c906410176482852700ba229408680931331043602e88a50e7624142a88317021a111485786250cfa331c0008139097e26fa086c9c11fb612ea02ec05d08a6266202ec52f0aa20d4c02e810d099501760888905133213542a8801513822664297839720060ca44df831b00ba39c2088c9990a5e1544264810d802a135c00789c08127021c378809281db14ac15f84d30d0d03ae161869e808b000402240d3993603e2022c9cf12fa01141438a2f01a6156a06ec1010089034e65c8a25083e03e46568a2d01a6187464d40d3944a176c8358a29088a42f431b819e81931b7447240b5838a00044e9402b816a032405a80d3194a00ac40a80dd10220e6c109880c81bb112406940b5902e034c18b80b481a7037407580c9005620545c280d310120e5c3f78e4d0fb2134426c81d10d060b144038ddd202503ae06e802b102a) (ReplayFast.packedGroup 6 0x7b631b81fb075d039618d80e4815f07b40578587006602c412483590636156c0f981ed015e10941218cad03d6080410d812501aa111c072c14f001612840d580a901c9086e07f9017029d08060588555006609241ac855b03e607b40578425029632b439681fb075e04943d58ef683f7010c26641ed8162156c1ac8cad049208dc20f8317004200ac2958edf0506114440e87db03b21fc2072cb1b066e30ca057c55b0066109464c80130162090c0f980af05f2092c44940af81ca065c0578124816300cc28880b1013a0d8c83c40b1995a02c40fa40f181e213ea027c04f211507362089012838f00540e541b980ba2714000857f037216ac22389b908b6327a0dcc0010afe241c4e284d31fe506c60d88a4f037226c20d8c1b10ab626c429581c71f9610845428aa7039a2ab41cd8953057e134c07686910c4a02a4223877b11c107360d881c71f962a140e689b10a3a3fec47041cd936206c4128835913fd06c64d881b1059d071e010886a8373000414189fe8363000414389fe835f05f44c68a4f14b63ad446441ab86921e320bec02110820a0401b8a4719721ce451f80f900de0e6c522827b027f135c0f3403785020d644eb803701f206bc51f845d04ca06ac02a817d130a09445229053090e0c7c606849f027d06be01b81ae82fb00dc0be81af9972404a0bec03701f206ac5228a3f08ba414c243817c827f0de40d58a45006e03e42aa8545147e24b42da813f086628d42228a40806f00dc52480210e7221020d5ccad0501057e01981ae8217042c5f340dd929a3bac0af88db0502351406e836314d5057e1408ffb00422192003c00719c505160038144826317ac3188131055e0a8a0aec2e903f9055e1cc84d3057609da095c0c707fe098a089c39b0ba1037e65c802a80b7128c02d40dd9c9a10740ec40db800e11da069c001204103060008fc48123217c14289f080cf279c02cc28510a5015e5888b2709522cea01ec067035600ee01e885b007621fc2688001105600ac2958057089a1fb422482c107060b6a02bc03b10fe00f442d84d1005621e402b87ed0302171c30c802b0fda0b0401e885b007621fc2688801012216f4378820880af00ec01e8879000220ac29d887f10b61344015852b10020afc0768639088e21cc166845110c900f6000882b0a7600ec43f844b10f22004269802b057e1114015852b0d0e18e443982cd062e219201dc03310f200ec42d83950076216c015852b1002005415f84d50122392a01dc317005600ec0e3825310ca147422987ec807700ac01d82bf100100ee01d884d006621e412484451ea621cc000882b089e00f4015825104c60e0c71081b905a500f62eb85dd078619242f98c22807704ac01540398a52157a01ac99f1156011c4854007800200e401a800705221c5201cc007051600d201bc551050100d60008037000e00d402c4037806e00e478e8006807314bc003403580ae00d40de403780ae030400080d30cea18cc2d080070aa2005401b8445089e00f414380da806f001c2a88015007200dc01d803f01ba0c2c06f81fb08762d7206fc0dd098e37ba06ec0070aa2005401f908d099205742d98d5701bd036e01c80370db609cc3a640d3800e016639e82870ebd00f601c803d00b1030606086750c6600e401e80d30e0e36c438280db089e1c0a06dc03d007219d43198db10e0a17f467384490e11034e33a85fd088a1c0c67384410e11030606084d3057e001c33b85270d15030626986750bfa171401e80370076082416186d7089a01746e0822e80b31c946d8872e80af1c6c0038001050e1d1a003c00700ae016401086b680b3015c02c80db1f96034a02cc00700ae1c6c29580c10e020b0c06980390b3e169c3188cb90e721dcc3be8d310eee1a1c26a84450ed9015e02b86fb00ae000414186fc80af03040698039006e00ec06e805700b2044c2e185c90786169c6da805d04e603e4722815d1d1e3f043ab405980ae0374069805902ae017439e82010b4232e47b1872882af034c06e8157050606c20abc001018236d42d285c7057a00ec01b82830412135402b810101a6057c3a48cb9088a3d140ab405781a60084015835900ad06c61ac875681bb034c06e802105060d6439c86b082bf1ac47e5874c81bb034c39c80088183016436b8059000e030436f40db80b2001c01c80370dbe1c6c139876e81830a0c06040d381b6001c3c380dd0faa1ee438780370076044c06986310b850376003878700b21be401c803d00661f1c6da859f0c62037421a87b881bb016437c80070f0e00cc3e38db5088a1e3c2d285c7000e1e1c02c86f9057a00dc01d870f09aa0822069c039007a057c28b843680b3016406980dc82bf0aec01b803b0399034e02c8741000e0164141878680b3001c2268001088e01640d880d31ba6057a0e6c4d32045057e0008059007a07340af85b90dfa1c543a8845b0a560eec63984d508a61d220afc2c902bd073601c803d0eae40bc3d340d388a2034a0d8c75305061cba0afc039007a10d46918c2281a700042238059007a0084069841908a6057c0d887070f261e8c386878a836300e401e81b1043618e42958ebf0d0e073426a8cab0e090736141874882bf00e401e87b1195603e20abc75303c21e8a069c039007a1a9c2ea86c5170a1af46d884530c721ae426a86868187)))) (q (q (q (ReplayFast.packedGroup 6 0xec01189bb00da26b4033807113721ce4037805c80e301c42ac803a80e3019c030806d135a00ec000896f0842107c02e81e1134501b601d8cb900cf0024030c00b08a20a0c01d800100ea27c40308101057200ec005845313ce13442268a05028a01da030c02101a500ee01d8001023a0084033882312de002c48b82bf1ff601845034067804214bc174800b02a20a1c395873100563fec48189bb09a6019c15a897b089a01742628c9f0736154c8169003042a26e44cb854906260a92033c287001600840158ffb00e226ea01dc00b089a024455e8959007628ac15a8067027a29dc55b825d0cd218640cf83410cb100ee0488abd12b2019c09e8a77072e09744de82bf00760b3c03687ac807702641628959012226f415f8067027a1eec00581b304320c541858a091f322a4403e84cd099200e414281f709d6172c01d820502b63af204cc95901222af44de82bf04ba019c09e8a770f76002c10c8a090a76113455b80ab00be31ba048c01500150216142803a80cf114c005c08500ce002c39c811c810b002c010802b01a6211203ac023140d019e03a802300cd01de65c89fa80cf002c03b806714aa0a0c02e406780ee01d40058067131226ec164802100561f1465c89ac80cf01dc128852b00ce002c3b2828314ae24c40fc8093049a28e41318317018e05f203bc075000228143b2896f0016276c503852b0042208c65c891713f6134c0ab814513ce0c5c4f8407580160472033c0010016228c46282831165002e000800b00ea01dc53b806712b226f450488e904ba1d942278a91018e134c16d408385a21a2a03bc00b00ea23a40338959137a03b430d80e280eb019c2978765098a01d41438ff1122d01d63b2807180c2240a033c00b00ce2af402b800b11d209740198ab712b2003453b406780ce002c12e807101820a1c01988b3140a245c00689e680e3019c02b80c080cf002c12e89bb00ce015c019845480cf00cc02e89031146113c4cb800d872a3932005c00d0ab6002c2108021004621c2006c0670ab6002c210841b082a219c00640678ab6002c210841b082a0034048800b0eca066c2ad842108361054006844b00cd00363b289a3135a066c22589968017002c65c800d00e226b401189bb195a01bc4dc4071801a002c65c810100e201d40118cad15461ed406d8ab880eb002c00680710a5632e43b28cad00ea06c40f2894e80eb3db403780ed12ad01c665c8fcb1502008c6568a8f00de2a32006c00b1f9632e402e88e7140a03e454f8541018e1bd46568ab3063e008c17e8ab4801737dc00588671359002e038846d08ba0084656886f001a002c4384071804221b2036c4c1098a0b3a035c2692035018e02f81a280af0d8c6a2405380424162027c8ad018e259a012c459004a069c039404389a2058a020c0ad025900b602082e28053008401e4023890e002a00ec07700ad004e0d581b6801700cc2ad800b08320732005c00b088a02c42aa800b00e2156c125804f07ae18dc0f4814301c1002e1ac8cad0cf2008c058824303d6092c124801320963a9c0c6802903e6398400e829b16ee2c945e88c0d17ca002c00d879700a500a6058824900ea002c0f4401d806602c412481d3092a0d64009904b02da01b40c6802d04863a9c6568679004607ac12582370aa204047e581251cc207b4229840301e202940318065008600740fb8051010a00a41358d9d151615ec648877b0bd215e431182991b32171c0d082031231014657f815515bd007600e8aff162a344c586401d810a0074014404396b605545d84029981e0ce4605401d9b3a16ec64882170af23664035401386b232b433c80230162090c0f5824b049200cc021801d1f9607cc0418125005207b42298edb01aa065c0098346805300a41c7800b00a2196c0a38ddb0d41020e00e8555016207cc2908fcb06b232b433c824900661eac04182ab00530264014814e810702c41248062803b010c1ac8cad0cf2008c058824303d6156c12582490066109467a80750016014400e80fd089e405a00ec01d17e6054c5928bd117ee303473084510d86020c74b401d815e007405440af964a2f440828bf680eb02c4656824b006633d433c80c30535010e05882430ab609240198e1500c6142c27180750086056c07982d880eb3854058824b0492156c1218359195a07ac0318893030a07cc33c8023006607247e5811f053612542bb807504be2a2c28e81f1116101d65d08ae906722e9a031c00b07e901466178c2b035602a2014c65b13a21e943504023816209241ac855b005200b42aa824b0066008c0288ef7088e3b52011c0b104920d642ad8029005a155428f81f3048632b40f5824b0066008c18b842501ca047c39684530396018c0a08402805b061c8254023816207cc2ad80290332090c1ac8cad03d6092c12480330046142c1c381fb0392221c0e58fcb030e039418d829b151603d424a81db0c9e0f4430f8645005a0a0c83784ae805b230c0b089d8804700cc0058023005900a605780b104920d64825818d00da0b7c1218ea7017e0c54014807500320f6405e40bf816209241ac80af04863a9c162831b195a00cc21281f3024a02fc0f68453088a221c0f4800b043608040be81af07aa189c2ef831f04c609444ec42018506080210dc4950535080618d84af0536019407a81a11161) (ReplayFast.packedGroup 6 0x3864227811c847b02bc02e80b103c200440af8fa50539002e005807d00ba02c40578011191e1a5c22d821b9d92086a005c0b1015e01740d08011191e078433486190c8a04bc0af803500160e54641400b80ba004412b823d00160d04125425780ba07840088f4b0319092e1ca835a848f10b4239400b887e002a122c34b0015090e1a6800a847f1104005423d878a002a095c2c1025508ce0a68244838714ac0e1403b804200ea06ec02301b908be000822e846314a4363422f804208ca111c0230029026615e8f0c8023004404c80b109aa015c0af40998456050405884d502be00cc02e80990446086a115c0af0456048c268845302bd08ae00a80ae84430e640af407180e2158a10dc001025908661f28206842f14ac01a8ace82e70a0c0b942158286068407541c780c202c2069c25304a2034a09dc25b0275028601980a1038d082e14180d2801b00345f44061801a01820bcc00d02f1037600680dc821300340844035801a00d2101c00d0d7d026e006809a816b003405a40c9801a0322059c00d01650806006825883f7003413f41f1801a0bba0f6c00d059d027e006809e8023003400841e9801a1f4a0f2c00d11090786006823c83bb003477641db801a11aa0ebc00d0da9074e0068382832300340c840b7801a02da0e6c00d20c9072e0068d2c8393003481f41bd801a3e5a0dcc00d1f2906de0068f108367003478741af801a1e7a0d3c00d1511068e0068ab0833f0034501419b801a289a0cbc00d1555063600689b4830f003450f4185801a297a0b6c00d14c905a60068a6a82cf00344f64163801a25020afc00d133d056e0068a7082af003451e4155801a29e20a9c00d11a1053e00688ee828f003447a4143801a22520a0c00d132104f60068980825b00344bb411d801a26aa087c00d13c5041600689f881eb00344a640f3801a258a078c00d12b903ae006893681cf003456140e5801a283a070c00d1441036e006892881af003451940d3801a274a066c00d14450316006891e8187003450a40c1801a233205fc00d117d02f600689548163003448540af801a22aa056c00d11c902ae00688ba8153003446d4093801a2a72042c00d0a7614ac63782c51c86021203fc2570a490036000800c80eb265426d890080cf0cb4646908c809f013c2ad406180023e1202cc52b05721a12027c421000500de0fe802110861ce452681fd009e00dc65681b0809f261c15f892e806f00dc52889870a561e6c269892e806f008c0fe400f818a03ba006c551001a00cc007844f002a010401b8291050e0182020c03300fd00de2a8800d0066003c02e8029089e005418a80671c2a006427086810a5e393c33d867d0c1a192401b815f046100de443816900b234a462a8f8b05ae115c20980e90809003e00680670aa200540078e4f00820a2c244803700ce00342a88015001e00cc2708e4f00820a2c02e852702ce002c222815f0c6e08c426680591136166c47d40418cea00cc02e852712d623dc44b816703ae002c2228968801f00342a88015050e1d8414880671c9e19d42ec861f001e135c6f78037009e3c5a007c00d00ce154400a82870ec209f4148800f09aa385417081bd050e0a440198059088a423a007c90f0dfe06f2006c0670aa2003403a8449008206b402c82810a5e0e5c26885730652400c00781fd063605a426b8f1e8083003403a844900ce113404981c10152010420b81c1089a32641d78560815307cc71b4093804200ac3a282870dce09f203ac44b001b003403a8535050e01740498c9f0133116c03e409380ce01d429a828700ba154c33d8571001a0e6c3aa84ff09ae132431b806700ea14d4143805d0aa600341cd83ab004200ac62584130e4611444ca8737019901d6006806700ea1b9c13e810f07363854727827d193a400c33d84f708b611742b8800b09fe111c26b8761039e42440df81b880eb01d400680671c9e024c26989131232059c03e409384fa043c727867b0ae20e6c07384ff08b6024626b8e8b001501d6227800d00ce1b9c03a40778886002a03ac0210a4e393c13e867708ea01d44b488f700ba1c44075821480eb11443b0400d80ce154429785530cea187c0918287141a00344fb807707aa002c130827d088a1b9a006c55102460a1c5068527062e114448e800d13d5019e2a884c500ce048c143891d057e024403a8a0c801b00341e540918aa2048c1438527089a0f2c049844b13d501d603a831713ee01dc03ec445001501de77e8ddf0682187426483c3096d01d648e852713d6035c373800d0d2222e4038c45b00db111c00540678aa200a4261803309c205a411880570ce1018629388ad13ba2754006890e80b31544026403b83ba00aa005c00b00c2016401d8cb900160184525803b00ce05f40118a57131224c47b680ec80b30084422400b80da01d4033807100b200ec00585550a5a151480981b51c2e0b8c162823700fa024454780771545024626884d9041501f6005803b00ce01c48098e17058a15542a28cad00da01d45598227036101d6038807500b101de03880590b7e371c55a4075872a0e5c55a4071889a002a02cc00b089a0162036c0230075016601d8023001600ec2298a7500da32e402c406d801600ec2298a7300ce156c2128a6d1c2e0b143e2406788a2002a02cc00113ce01644cb406180c2)) (q (ReplayFast.packedGroup 6 0x19c086807d028606e413884df201d050e0dc82711879031600884d301ea13c40eb8001018a094428e84530285052664d814901dd04ae0b4815300e503be18f84c106750386070813d017e14ac04340e98002082a023c0e709a20552006c00f001a00cc0068489008d02ee26b8e21058a2ca2030c1e101560414030805702cd0186062852b09aa1a1c2d38ccf16c1011e00080e903c214ac00c8061018a043c05d804702ce16a471740bb80320004030809b0156039408781a1020a02ec084406181d20064030828303950186074825103c20184077804d05a2070a077c0e901e600641408251025601f2006c00d0032024c07481dd03c214ac077823f0896075c34386251c5903be00680e90002030c128801903ba078407780838a56020a077c001001a030c29d80e70032024c07481dd01de0ee422d843107820f4a006c00101d20034030801901d200340f08071020a026c269852b0d161884093c24d1e2d01c6269852b03c21a2c126801904a20a0c0e58262801b01c400680e903c2134c0768625003214ac345824d04c6094478b810480e3003427880e903c2006407a80c504a201c40bb80ef80fa075a038c52b010603d40eb844b01e201c4077400d81d2078400c81e50032000c00684d3013614ac29d86690ae20534093415382d2031c0a9414d89ae13640f684cf09920c2c0df412798de0b141cd817a81d3049c074821d0022006477581e1000204b429d8c6f058a049c71080e8824f049c0748019015e078400880b11dd61a1c324814d00ba067401e8193025a14ec0b1802908f9058e0088eeb0cd215c434283c30332048c23d845b02c600442d8856482c7048c0088eeb0122021c0af414d80320784074823f00060044775868b0c4238b408e412780323bac10381e100ba004400c8eeb0d0e19243b4812281d3006477581410016115c08e81e1002223b4018c697043500a602e839b024500660a683dd0052385418a8413077a00c400c80e9024e058c03d8ba5080a0c3c1364163805201dc2098449077a07fc0c48246829b00a470a8315194e0062014cca5005104ee595842f1661028612a80270305021e33486190b7a1bc4043409981420552023c0ab01ca026c023809881e705cc06040b788a603cc05b412f81c2134406b40f3809a054426a8061045502de228806d016e3de4140407f80fe017205bc00f013d010e294845b0d21003e00a8043089a11440074043837a0054000806d08a2010c2948063016e05b408784d30a761a1431882cd089a061205bc01500c602dc2698123002a018c05b800109a6053205bc015000203cc05b80c281e7114402185290cd2171c031823b040a07dc09d814b099902de141812280ff08840914063889a03c40318453072a058a038c0f1073603ca031c06d08a203d4078845b201d010e226801500e201b407c845b01ea024c269852b057e1a141e180430682132426b85630ad22b8c29d82c5025e39b4082404381ea024c269852b00da0afc07c845b18e60ed428c81c91f4e01fc082800f059205f2007c00108a601c4775806d03ae05bc00780f5012605a408282bf08b614ec021870b1f4d003e0b78453000201c4775806d00c60afc05b80c5001e14ec01e81b506020b1410f406380da075c34386250c723ffc01e81b506020b140318f0082df114c0eb800100e23bac0368e1501ce03c407282bf0a760a14342803d078606d42b38301058a03446378f3f1dd20dcc26b81971e3e07b2038c06d08a604741dc805d08b60054091815f07320004096853b1d82376432183410786132426b8070825303cc09182bf18dd03de31883c301ce068c07b83410992135c18e40b983be2b3a023c0c5008e059a001c0b90382000a05cc44d089206a4656873902de14dc6e38305060204a405c8899046e0b142b284c119a906a6224844d03a6390c1628e3903e2000404d8203040208540f08eeb0a7619a4637861909ae081c063844b02a60e5c0d44203889211341008215023a02a41198249030215c40f8823703c23bac225816904060e5c28184d7043108ce224844d1c6e074a10ac4d3006607c20efc123072e057a0d9cb390c062c0a0c8c191066a0ccc5844191960a0ce45fc402f889200ba0a6c283018500be01785f881ef039c62f81a2805f1384017825703da11241c784c101ce0c5c02e801502aa14ac0a780a19c9a03c2017c2570892028418b85f9002a00bc0a68c7f1c2a07840c881df01ee06cc07541df829a055c0d9c24920f2000413c4191802a07b42958141006a09245669079066e12940008055013a2b1a07bc4d5002a07b429b838f1c9a03046f7824909ae08cc7678c6e81430ba412b8317009a095c18b84490bf2005480b82e9014200bc0c881b303be07b463f80f6832314ac057803503422b2207bc38f032203dc0558e4d018906461c790a30322117418f90ad17ee135410a4191815a39340c841df85920994174825703da112463f8317029a405c17281eb00260e040ef83ad013a07d212bc023089217e2125d05509460ec2121c243099101fe2a6807e847b1a1431882cd1e0214dc1a0908d03d9081e019844b02be02c40578123072e3932005c0b103c2004411e80350016048c11d8685040e0f0c0fb8001025a0204795400b8066002a11ec44b00170784008805d001608f4342863100fa) (ReplayFast.packedGroup 6 0x2c019800d0072017403e83591bbe116c813861d201e176c1cd8133002a271201cc04f001500d61ac81108067002c01080de8063033c005402f82762c02014caf504d22c5a013ccad0015007e5e9833517b100666088335181d003e2ad800a801b008c005c029001600340138156801b00a400581410a5603ac0068019006e06f426a800f006600e2007c00b005206f4075800f00860302007c02902da0504295800d001e11240c2400f89aa021a005c00d00ee0034005844f0099002e013800b044600c401481bd001e1a1431883c3001a006401981b91d6e017c62e400f801a006401981b904e214ac01a803f15a1002e0058027007a003400f852b001e00fc01a802f0171007e0228029037a003400c80410476007c02386c70319011e0228029037a010411d801f001a0064342828307863adc04f401f89ae007c2654041801a00640d183bb0081002e0138045007a00a40de800d0032011c0c6845f0016048c11d800f03be00d401f8dbb15962b4410b863f052d002e0068019031a117c019822304e22b5c0054047805206f4006801902ba117c1dd852b00b20f0c639805f1d6d011601481bd001a006405e80450161010622f8539008100f601481bd001a006401e819b027a011629c83bb08be14ac020c69500be31ca01ec029001a00640fe82c709ca01ac2958043015d00e609b8184806300a4006801903f900a60068449001a006401c80010062011c0228029031a065c0cf81790a560acc16a8453007900a6022800d0032011c0dc8001208e00e4020805d025a00a45724041806200040f48045008e00e4295804101ce039407884d305963cfa020c52b00c20e6c061804105a901160068019008e00c401c80d7008a066c1cd806184f6017c7e4404780ee0032021c451001900f6006801903b6011c097803d09a2068c0f180c2807b003400c815b03c6059a018c0270072076c01e8039004e075c00781e10062010c0068019215a032472540438132053a01ec027001e00e401e4041801a0c5c0eb403d8a5601fc01f83ab042d00e60068317008100c6006801902b642b40aa4027889e0032012c05503e9005618f8c1a802301e4658400d807202040188039004e00340c6811d002200540018072802b009c0c68539002a13c408e8eeb00220174007861508ba42b405786970ac601fc0128090801b003401cc1e9004e04f47758011000204b429d82cb05cd009e01e803901b600f4013852b00220784006861700c100f6021800d057e00f4013852b002a00c4008806301f202a40d380ed03f2185431c824d0d2e1d6c18e81ed09ae3ddc082825104c601c4264834118be0912038c0270022060430c85c7057e0054059812b1b821aec1044063804e010c0068063015a0edc01e814f057e14ac00a801101da1854010862f0d2e14e422e82390289018e15f852b002a031c07681f90c4a049a021c039007a011400a8027057e00440708039019a00f40228015057e00441cd804300f900f6000802703c200c40018039007a036c0068062807b009c0f08031007214ac0088071035e0334082800d050a069c01e8e430ace021416280d109ae3cfc12140718022009c0f0852b0d160934018800300e20034069826280e300c4008802703c214ac334861900e2000c00a80730896038c0ad4071804e078401880030072004405480bf001a01cc0564063802203d403980bc807314ac00882b30d0a17ac30a86970072000403840398002009c03182b3002202ac29d82cb0071018e1298011018e0acc0414061804e03d410086f50179009e22680610a560054008800f03d21a142f586150d2e0004031839b004e01c6050810480c702840724027801e07a4008802680c30054008800f03d20334022839b004f010c03640158062009c00a81e100c63bac0088def00e23dbc05d806080e300c40138def0646351200ac015004d018e03180710103003c0f040718062009c031800d031a3bac008803311060172031c02703d204740588eeb002200cc00a908b00ba02bc1a0823d0cd2091430c816b02bd009e013812305820afc0318146804f024c29480110d0e1894091807101ae0004061853b0abe17c41658255004e04a2038c00f001a051c2c781a28063026c0d68001010202dc0088031036e05f40e580eb021e01cc038803681030a0405b8031036e14ac0088001050603cc0e381fb0d1608ec0ec824d18da059c05a81f702120034040823102b900c608e80b7015e050429480b70016115c008856b0061027e000819e807314ac01c8c6f0be2135c1f28b7a81370044775809f013606f430a8697016e3bac00584570435026e00080151dd6027c15c8011018a157c2ef828301360712062c033013e0044062800d050204e411a81fc818b03a404fc033018a0044775817d01ba027c0c381850d0e189416a806d03960f5206ec17d002206f40068fed006d0316000810e80d70ac41074011802201360eb806b09aa0104026406b8082071a033c06b1a3d015e6598c9a8023004402b80c48023000403e8067001a031416f81cd002200cc85480fb0bfe07b406e908b00aa06ac1a08e010d2e18cc7808138818b031422981470126019c2ae801103e2003406b825300fa0ee409885d704c5019e225807d018a019c04981a3193603dc30e40678066108c02b831301ba))) (q (q (ReplayFast.packedGroup 6 0x640258049009a3a5c0094011811200e401583df041a0044620817f0b7601546074029805614f418f803907be003459384c100461174592829f00a200a44fb4037801a00e401b4021801a00e401e8021006f01a401b400980560f7c00681d5065e00240fa403d8072003401accf5013a0082015c02b007600d201bc0310b1500ae013800f005600dc0d8403b80820052015c00f005600de022803a805700340158037001a00e426c84c1073600140348003026a2b6461a82c9007900de01c805300b9008601080048063028c018402380460172017c047005e0a0c505839b142100be017839b006d011e02e839b1389008e5068283004500ae01a8a01050626ca010c021009e00ac1cd804680a70a0c4fe40038006092a028c00300b5013e001822e809b000c825404b800608a2024c0030c7d011e00181588017108400540458832002a021c415001501062a2800a807f150c00540378006296a01ac003006d00ce001817c8063000c127402f80062982016c00313bd008e0018a5c8037107c00540098006062a002c02d005e0024141801b059200d4011800500b9008e11389a08013002c017802d0036008c65680088047002c0168001005e006c4b582b9020e00c401189f6806313043d684d31225006e0058fcb003500be005801b005a00bc141800d0592009c65c873900ba089c4d981b10982025c480402f8016008c0058001003600c44ba8cb9001600c400d802f0e720172017c00112da09ec10984d7005e25ca018c00b195a002c01f8001003600cc01682b90a520104210803114160c9c335403187be00c2020c00b007e00cc01682b90a52006c000873918961304505866b09e609ea01fc033005a000401a8529007a06c40058915027e0b7201ec4d909821a0c48a4035801632e400d40338016008c0058001003600cc65c8a008067002c00d80010e7200346ed8a0c80130004004402d8006002c00d800f083e05f420c8037076e003401980350006000401689e0806b002c00180330036009c0078419006e107c0be83b700060004016821313bd00ce00580030036009c0078419006e10840068a5d14b600c6260831f045900be0f3800a805b00bc22e843c8037002c0118003045e0084015852b0076009c424801b113e000c26987f28037000c010803b00560afc3f940158aaa002a004c9f50506269a002c00b0e72000c000805302f9000e00580310072404c0058009007200c400180f9008a0b0401a8005033232e4013852b0aaa14b400d8a87153211747a5847f0de6191c316801500f9006e00580390062000c07c8cb90079000e005855b000a047c08c8cb9000200e4013801b001214ac0168041006606c40e784c109b200fc001895113fa2e2c269826918dd00fe01f8040806700140cc804300160edc020855b000a047c65c8039004e006c004852b05d2000c08b83d30c420c2401940418016001400d8199006a32e4000803900120ba40208043022e2834128826e8087117402b847e8083000400d800911c60584500403f801600140cc8cb900120e6c1a88040807b0e6c018801b0e96009c004852b008e010a002c00b009600c401f80350072006c013803d19722a1c22e804d072a29a470d8727008a040400082e920a601540c881f504820124002830100fa0b1468e82711bd201446028b76809b00c422e8027153200044fb853f1a4e1aca025c00b0062006c01f874b007a32e401380090a560e6c02580438362010c4a1404b807a00fc023c39b0062006c3a58027001214ac03790ad09a62522022c00b006a32e401880270036236446b806f11a500fe005803d006a32e4013801b0aaa14b401f804111e21aac4714041804e006c004852b073601040d881cf1116010e26084d30f590106013801b0012326c0a4862501da224201fc00b007a155429680351972000401380090a561dec28e861f0c420944322803f073607e423e845d122900fe50886ab140100f60058cb9006200e400d800905d2000c07c81170aaa14b470d83d50c3a176c01e812501b214740008039004e002428d825113fa12bc1f4403d8016000c018803901f232e401e8e1b07aa18742ed80010aaa14b400d82e9022e04040138009190a0cb40c880d5011a1474052851b04a227f4257874f07d100f6005801b05d200e408b803101f2000c01a8cb90002009c00483d50a3a188c128860d13fa282c0778a0c806707e44ad402f8bb60f0c22e80668007000c00d800900620ba407c80c7022d006e005801b037600c40da9012805b14dc29c81b080370034229844d0756002c18281f308a60254226803f19720084000855b005a012c065811502a201b40b2803105d2052c6b98065005e00f40198339003e2de400d818e806700cc5b9403d866a0cdc5be8033803600f2017c1b300660ccc017403380662c9201fc103001500f60d2818f02ea2f5a019cb21085e2bfa004c00b007a00cc01880090e7201746568035022600fc4d08995036226cc29484c109a201d40e89007114100fe00580090e72017401e8035022632b4018803f133a264c0a4899a806b00d4005403f8016002439c805d195a00c401f89a90f4a271201fc00b00121ce402e83950016002439c805d195a00c422e821308fa015c4d3403d804e002c0198031007a26844d38023135201bc01c805c807b) (ReplayFast.packedGroup 3 0x42c5d34015804e001c0f582250049004600180fd002a00fc03c80070092162a003c003001e046c003804300690026196832f002e01ec07f400782361c5a001c0270056003401c8009000601a4003800480130f7c82940038012003c20581ef03e600ac1ef800d0072001c00283ab20c2000c851813500fa117c25387a917de00b2003c00f00420024090840b03de07cc01c801b020200ac006802f063e14f400384c10046117414f803313ee0a0c0ca4007811e2f4c6128c0f17f22e9c135821102e2029c003839101150026007802100360404015800d0072002401b8005005e0c7c01483390112007c00881eb0b16)) (q (ReplayFast.packedGroup 1 0x440058007000601a401881f48007000c0078011004e002400a8119022a002c003800500ca00bc0fa804900121eac026804b003a004c19a833905e2) (ReplayFast.packedGroup 0 0x2003401d8015001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26742 : (runProg 6 (evenMask 217) (s26742,get4 s26742 0) p26742).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h44 h46 h63 h64 h84 h94 h100 h114 h116 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u98 := (R (R (R (R u114 (R Z2607 u113 113) 114) u116 116) u118 118) u122 122)
  have u82 := (R (R (R (R u114 (R Z2608 u113 113) 114) u116 116) u118 118) u122 122)
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u18 := (R u82 Z864 82)
  have u81 := (R u114 (R u84 (R u82 Z894 82) 84) 114)
  have u86 := (R u114 (R u84 (R u82 Z903 82) 84) 114)
  have u90 := (R u114 (R u84 (R u82 Z905 82) 84) 114)
  have u34 := (R u98 Z1712 98)
  have good : Claims4 f s26742 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4782 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1092,Z5478,Z1092,Z1092⟩,⟨Z2235,(R (R Z7484 u44 44) u116 116),Z2235,Z2235⟩,Z3645⟩,⟨⟨Z334,(R (R Z4921 u86 86) u90 90),Z334,Z334⟩,⟨(R Z1392 u92 92),Z5753,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R Z2478 u46 46) u64 64),Z3866⟩,⟨⟨Z546,(R (R Z5199 u86 86) u90 90),Z546,Z546⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z6774,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R Z2900 u64 64),(R Z4203 u86 86)⟩,⟨⟨(R u7 Z725 7),(R Z5338 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u71 Z2013 71),(R (R Z7032 u44 44) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3385,Z4451⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4804,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),Z5540,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2287,(R Z7701 u44 44),Z2287,Z2287⟩,Z3710⟩,⟨⟨(R u71 Z369 71),(R Z4943 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1470 u61 61),Z5791,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2619,Z3955⟩,⟨⟨Z587,(R Z5222 u86 86),Z587,Z587⟩,⟨Z1791,Z6863,Z1791,Z1791⟩,(R u121 Z2957 121),(R Z4271 u90 90)⟩,⟨⟨Z774,(R Z5373 u90 90),Z774,Z774⟩,⟨Z2059,Z7153,Z2059,Z2059⟩,Z3452,Z4590⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4828,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1213 84),Z5609,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z7830 u116 116),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3757⟩,⟨⟨Z452,Z4980,Z452,Z452⟩,⟨(R u62 Z1519 62),Z5845,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u36 Z2672 36),Z4015⟩,⟨⟨Z637,(R Z5266 u86 86),Z637,Z637⟩,⟨Z1871,Z6886,Z1871,Z1871⟩,(R u57 Z3034 57),(R Z4307 u90 90)⟩,⟨⟨Z803,(R Z5400 u90 90),Z803,Z803⟩,⟨(R u121 Z2117 121),Z7224,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3524,Z4662⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4863,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1300 28),Z5644,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u63 Z2418 63),Z3828⟩,⟨⟨Z518,Z5024,Z518,Z518⟩,⟨(R Z1602 u127 127),(R Z6729 u116 116),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u117 Z2852 117),Z4079⟩,⟨⟨(R Z678 u46 46),(R Z5305 u86 86),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u98 Z1951 98),(R Z6928 u44 44),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u63 Z3231 63),Z4362⟩,⟨⟨Z943,Z5440,Z943,Z943⟩,⟨Z2204,Z7300,Z2204,Z2204⟩,Z3581,Z4741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4788 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1101 u18 18),Z5486,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2239,Z7604,Z2239,Z2239⟩,Z3653⟩,⟨⟨(R u7 Z341 7),(R Z4927 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1400 28),Z5759,(R u28 Z1400 28),(R u28 Z1400 28)⟩,Z2485,Z3875⟩,⟨⟨(R u28 Z554 28),(R (R Z5205 u86 86) u90 90),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z6791 u116 116),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,Z2914,(R Z4227 u86 86)⟩,⟨⟨(R u71 Z740 71),(R Z5344 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z2021 71),(R Z7049 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3412,Z4515⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4810,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),Z5559,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2293 u100 100),Z7777,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3716⟩,⟨⟨(R u1 Z398 1),(R Z4949 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5799,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2632,(R Z3985 u90 90)⟩,⟨⟨(R Z596 u92 92),(R Z5233 u86 86),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1813 u100 100),Z6868,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4279 u90 90)⟩,⟨⟨Z783,(R Z5379 u90 90),Z783,Z783⟩,⟨Z2076,(R Z7163 u44 44),Z2076,Z2076⟩,Z3458,Z4602⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),Z4833,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨(R u84 Z1226 84),Z5615,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z7843 u44 44),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3762⟩,⟨⟨Z462,Z4986,Z462,Z462⟩,⟨(R u63 Z1560 63),Z6041,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z4023⟩,⟨⟨Z647,(R Z5272 u86 86),Z647,Z647⟩,⟨(R u117 Z1903 117),Z6892,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z3058 121),Z4327⟩,⟨⟨Z807,(R Z5415 u90 90),Z807,Z807⟩,⟨(R u121 Z2125 121),Z7262,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3533,Z4698⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4869,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1347 28),Z5714,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2438,Z3833⟩,⟨⟨Z523,Z5034,Z523,Z523⟩,⟨Z1606,Z6741,Z1606,Z1606⟩,Z2858,Z4087⟩,⟨⟨(R u110 Z691 110),(R Z5316 u90 90),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u7 Z1984 7),Z6964,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z4414⟩,⟨⟨Z961,Z5457,Z961,Z961⟩,⟨(R Z2213 u44 44),(R Z7392 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3586,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4792 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1135 7),Z5500,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2271,(R Z7625 u116 116),Z2271,Z2271⟩,Z3663⟩,⟨⟨(R u71 Z361 71),(R Z4932 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1407 28),Z5766,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R u110 Z2493 110),Z3879⟩,⟨⟨(R u28 Z563 28),(R Z5211 u86 86),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1703 65),(R Z6816 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z4253 u90 90)⟩,⟨⟨(R u71 Z748 71),(R Z5350 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z2035 36),Z7075,(R u36 Z2035 36),(R u36 Z2035 36)⟩,Z3427,Z4555⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4816,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u71 Z1172 71),Z5579,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7789 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3733⟩,⟨⟨(R u65 Z421 65),Z4957,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 Z1504 62),Z5814,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2657,Z3991⟩,⟨⟨Z609,(R Z5239 u86 86),Z609,Z609⟩,⟨Z1817,Z6875,Z1817,Z1817⟩,(R u57 Z3020 57),(R Z4284 u90 90)⟩,⟨⟨Z794,(R Z5385 u90 90),Z794,Z794⟩,⟨(R Z2081 u100 100),Z7181,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3473,Z4623⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4850,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1239 57),Z5622,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R (R Z7849 u44 44) u116 116),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3787⟩,⟨⟨(R (R Z487 u66 66) u90 90),Z5010,(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨Z1581,Z6089,Z1581,Z1581⟩,(R u62 Z2786 62),Z4042⟩,⟨⟨Z652,(R Z5278 u86 86),Z652,Z652⟩,⟨Z1919,(R Z6897 u44 44),Z1919,Z1919⟩,Z3071,Z4335⟩,⟨⟨(R u1 Z823 1),Z5426,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z2157 u34 34) u44 44) u46 46),Z7275,(R (R (R Z2157 u34 34) u44 44) u46 46),(R (R (R Z2157 u34 34) u44 44) u46 46)⟩,Z3547,Z4721⟩⟩,⟨⟨⟨(R u71 Z326 71),Z4880,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1384,Z5723,Z1384,Z1384⟩,(R Z2450 u127 127),Z3854⟩,⟨⟨Z531,Z5048,Z531,Z531⟩,⟨(R u28 Z1612 28),Z6751,(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2878,Z4096⟩,⟨⟨(R u7 Z710 7),(R Z5320 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1992 7),Z7016,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3335,Z4434⟩,⟨⟨(R u84 Z1002 84),Z5465,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2221,(R Z7457 u44 44),Z2221,Z2221⟩,Z3596,(R Z4769 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4799,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u7 Z1143 7),Z5512,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2278,(R Z7630 u116 116),Z2278,Z2278⟩,Z3675⟩,⟨⟨(R u71 Z365 71),(R Z4938 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5780,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,(R u57 Z2521 57),Z3883⟩,⟨⟨Z579,(R Z5215 u86 86),Z579,Z579⟩,⟨(R (R u98 (R Z1760 u66 66) 98) u100 100),Z6851,(R (R u98 (R Z1760 u66 66) 98) u100 100),(R (R u98 (R Z1760 u66 66) 98) u100 100)⟩,(R u57 Z2940 57),(R Z4262 u90 90)⟩,⟨⟨Z758,(R Z5366 u90 90),Z758,Z758⟩,⟨Z2044,Z7102,Z2044,Z2044⟩,Z3445,Z4571⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4821,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1186,Z5600,Z1186,Z1186⟩,⟨(R Z2321 u61 61),Z7824,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3739⟩,⟨⟨(R u65 Z430 65),Z4963,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u62 Z1513 62),Z5829,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R (R Z2661 u113 113) u116 116),Z4007⟩,⟨⟨Z628,(R Z5258 u86 86),Z628,Z628⟩,⟨(R u36 Z1837 36),(R Z6881 u116 116),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4295 u90 90)⟩,⟨⟨Z798,(R Z5392 u90 90),Z798,Z798⟩,⟨(R u57 Z2089 57),(R Z7200 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3503,Z4643⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4856,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u121 Z1277 121),Z5630,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2402,Z3824⟩,⟨⟨Z493,Z5018,Z493,Z493⟩,⟨Z1590,(R Z6709 u116 116),Z1590,Z1590⟩,(R u63 Z2830 63),Z4062⟩,⟨⟨Z663,(R Z5290 u86 86),Z663,Z663⟩,⟨(R (R Z1946 u34 34) u46 46),Z6902,(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,(R (R (R Z3121 u92 92) u116 116) u122 122),Z4350⟩,⟨⟨(R Z938 u20 20),Z5434,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u110 Z2175 110),(R Z7285 u116 116),(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3564,(R Z4735 u90 90)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4887,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1388 u92 92),Z5736,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2454,Z3861⟩,⟨⟨Z540,(R (R Z5194 u86 86) u90 90),Z540,Z540⟩,⟨(R Z1630 u64 64),(R Z6760 u44 44),(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2885,Z4115⟩,⟨⟨(R u7 Z719 7),(R Z5327 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1997 7),(R Z7020 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3355,Z4441⟩,⟨⟨(R Z1049 u53 53),Z5471,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2230,(R Z7472 u116 116),Z2230,Z2230⟩,Z3613,(R Z4776 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4784 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1097 u18 18),Z5479,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2236,Z7598,Z2236,Z2236⟩,Z3647⟩,⟨⟨(R u7 Z335 7),(R Z4922 u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1395 28),Z5754,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R (R Z2479 u44 44) u64 64),Z3868⟩,⟨⟨(R u28 Z549 28),(R (R Z5200 u86 86) u90 90),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6777 u116 116),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R Z2902 u64 64),(R Z4211 u86 86)⟩,⟨⟨(R u71 Z733 71),(R Z5341 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z2016 71),Z7038,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3386,Z4461⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4805,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),Z5549,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2289 u100 100),Z7702,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3712⟩,⟨⟨(R u71 Z370 71),(R Z4944 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1472 u61 61),Z5793,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2620,Z3974⟩,⟨⟨Z590,(R Z5226 u86 86),Z590,Z590⟩,⟨Z1802,(R Z6865 u44 44),Z1802,Z1802⟩,(R u121 Z2963 121),(R Z4274 u90 90)⟩,⟨⟨Z777,(R Z5374 u90 90),Z777,Z777⟩,⟨Z2064,(R Z7154 u44 44),Z2064,Z2064⟩,Z3454,Z4591⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4829,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1215 84),Z5610,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7831,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3758⟩,⟨⟨Z453,Z4982,Z453,Z453⟩,⟨(R u62 Z1520 62),Z5850,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u36 Z2674 36),Z4018⟩,⟨⟨Z641,(R Z5268 u86 86),Z641,Z641⟩,⟨(R Z1895 u53 53),Z6888,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u121 Z3046 121),(R Z4308 u90 90)⟩,⟨⟨Z804,(R Z5401 u90 90),Z804,Z804⟩,⟨(R u121 Z2119 121),(R Z7225 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3527,Z4665⟩⟩,⟨⟨⟨(R u71 Z318 71),Z4865,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1313 u18 18),Z5645,(R Z1313 u18 18),(R Z1313 u18 18)⟩,(R u63 Z2420 63),Z3829⟩,⟨⟨Z519,Z5026,Z519,Z519⟩,⟨(R Z1603 u127 127),Z6731,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u117 Z2854 117),Z4082⟩,⟨⟨Z679,(R Z5310 u86 86),Z679,Z679⟩,⟨(R u110 (R u98 Z1961 98) 110),Z6939,(R u110 (R u98 Z1961 98) 110),(R u110 (R u98 Z1961 98) 110)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4363⟩,⟨⟨(R u84 Z948 84),Z5441,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2207,(R Z7303 u44 44),Z2207,Z2207⟩,Z3582,Z4742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4789 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1102 u18 18),Z5489,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2240,Z7613,Z2240,Z2240⟩,Z3654⟩,⟨⟨(R u7 Z342 7),(R Z4928 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1401 28),Z5761,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2487,Z3876⟩,⟨⟨Z557,(R (R Z5206 u86 86) u90 90),Z557,Z557⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6809,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z4235 u86 86)⟩,⟨⟨(R u71 Z742 71),(R Z5345 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2022 71),(R Z7051 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3422,Z4523⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4811,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),Z5564,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2294 u100 100),Z7779,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3718⟩,⟨⟨(R u1 Z402 1),(R Z4950 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5800,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2635,(R Z3986 u90 90)⟩,⟨⟨(R Z597 u92 92),(R Z5236 u86 86),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1814 u100 100),Z6869,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4281 u90 90)⟩,⟨⟨Z785,(R Z5380 u90 90),Z785,Z785⟩,⟨(R Z2077 u100 100),(R Z7167 u44 44),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3469,Z4603⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4835,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨(R u84 Z1227 84),Z5617,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R (R Z7844 u44 44) u116 116),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3763⟩,⟨⟨Z467,Z4988,Z467,Z467⟩,⟨(R u63 Z1566 63),Z6057,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z4030⟩,⟨⟨Z649,(R Z5274 u86 86),Z649,Z649⟩,⟨(R u117 Z1905 117),Z6894,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z3059 121),Z4330⟩,⟨⟨Z808,Z5421,Z808,Z808⟩,⟨(R u121 Z2126 121),(R Z7263 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3534,Z4699⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4871,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1349 28),Z5715,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2440,Z3835⟩,⟨⟨Z525,Z5037,Z525,Z525⟩,⟨(R u28 Z1607 28),Z6743,(R u28 Z1607 28),(R u28 Z1607 28)⟩,(R u117 Z2863 117),Z4091⟩,⟨⟨(R Z699 u94 94),(R Z5317 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u7 Z1986 7),Z6965,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3318,Z4415⟩,⟨⟨(R Z969 u81 81),Z5461,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2214 u44 44),Z7437,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3589,Z4748⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4794 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1137 7),Z5501,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2272,Z7626,Z2272,Z2272⟩,Z3670⟩,⟨⟨(R u71 Z362 71),(R Z4934 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1410 28),Z5769,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u110 Z2495 110),Z3880⟩,⟨⟨Z573,(R Z5212 u86 86),Z573,Z573⟩,⟨(R u114 (R u98 Z1744 98) 114),Z6817,(R u114 (R u98 Z1744 98) 114),(R u114 (R u98 Z1744 98) 114)⟩,(R u57 Z2933 57),(R Z4254 u90 90)⟩,⟨⟨(R u71 Z749 71),(R Z5363 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z2036 36),Z7077,(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3428,Z4559⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4817,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u71 Z1174 71),Z5584,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7794 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3735⟩,⟨⟨(R u65 Z424 65),Z4958,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1507 62),Z5818,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2658,Z3994⟩,⟨⟨Z615,(R Z5240 u86 86),Z615,Z615⟩,⟨(R u36 Z1824 36),Z6877,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u57 Z3021 57),(R Z4286 u90 90)⟩,⟨⟨Z795,(R Z5387 u90 90),Z795,Z795⟩,⟨(R Z2082 u100 100),Z7189,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3498,Z4631⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4851,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u57 Z1242 57),Z5623,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z7852 u116 116),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3789⟩,⟨⟨(R (R Z490 u66 66) u90 90),Z5012,(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨Z1582,Z6329,Z1582,Z1582⟩,(R u62 Z2787 62),Z4043⟩,⟨⟨Z653,(R Z5280 u86 86),Z653,Z653⟩,⟨Z1924,Z6898,Z1924,Z1924⟩,(R (R Z3092 u44 44) u64 64),Z4339⟩,⟨⟨(R u1 Z825 1),Z5429,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7276 u116 116),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3548,Z4722⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4881,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1385,Z5725,Z1385,Z1385⟩,(R Z2451 u127 127),Z3858⟩,⟨⟨Z532,Z5049,Z532,Z532⟩,⟨Z1614,Z6755,Z1614,Z1614⟩,Z2879,Z4102⟩,⟨⟨(R u7 Z713 7),(R Z5322 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1993 7),Z7017,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3337,Z4435⟩,⟨⟨(R u84 (R u82 Z1008 82) 84),Z5466,(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z2222,Z7458,Z2222,Z2222⟩,Z3609,(R Z4771 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4800,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),Z5514,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2280,Z7631,Z2280,Z2280⟩,Z3677⟩,⟨⟨(R u71 Z366 71),(R Z4939 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1447,Z5781,Z1447,Z1447⟩,(R (R Z2530 u50 50) u53 53),Z3884⟩,⟨⟨Z581,(R Z5217 u86 86),Z581,Z581⟩,⟨Z1765,Z6853,Z1765,Z1765⟩,(R u57 Z2947 57),(R Z4263 u90 90)⟩,⟨⟨Z762,(R Z5368 u90 90),Z762,Z762⟩,⟨(R u36 Z2047 36),Z7104,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3446,Z4582⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4823,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1197,Z5603,Z1197,Z1197⟩,⟨(R u110 Z2330 110),(R Z7825 u116 116),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3741⟩,⟨⟨(R u65 Z431 65),Z4964,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1515 62),Z5830,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R (R Z2662 u113 113) u116 116),Z4010⟩,⟨⟨Z631,(R Z5259 u86 86),Z631,Z631⟩,⟨(R (R u36 (R Z1839 u34 34) 36) u44 44),(R Z6883 u116 116),(R (R u36 (R Z1839 u34 34) 36) u44 44),(R (R u36 (R Z1839 u34 34) 36) u44 44)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4302 u90 90)⟩,⟨⟨Z800,(R Z5394 u90 90),Z800,Z800⟩,⟨(R u57 Z2095 57),Z7201,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3505,Z4644⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4857,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1280 121),Z5633,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u63 Z2404 63),Z3825⟩,⟨⟨Z503,Z5019,Z503,Z503⟩,⟨Z1591,Z6713,Z1591,Z1591⟩,(R u63 Z2842 63),Z4063⟩,⟨⟨(R Z675 u46 46),(R Z5293 u86 86),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1948 u46 46),Z6910,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z4351⟩,⟨⟨(R Z940 u20 20),Z5435,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u98 Z2177 98),Z7286,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3566,Z4736⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4895,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1389 u92 92),Z5744,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2463,Z3862⟩,⟨⟨Z541,(R (R Z5195 u86 86) u90 90),Z541,Z541⟩,⟨Z1640,Z6761,Z1640,Z1640⟩,Z2888,(R (R Z4191 u86 86) u90 90)⟩,⟨⟨(R u7 Z720 7),(R Z5332 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2007 71),(R Z7025 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3357,Z4442⟩,⟨⟨(R u117 Z1064 117),Z5473,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2232,(R Z7479 u44 44),Z2232,Z2232⟩,Z3619,(R Z4777 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4785 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1098 u18 18),Z5481,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2237,Z7602,Z2237,Z2237⟩,Z3649⟩,⟨⟨(R u7 Z339 7),(R Z4923 u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1397 28),Z5756,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3873⟩,⟨⟨Z551,(R (R Z5201 u86 86) u90 90),Z551,Z551⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6786,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R Z2903 u64 64),(R Z4215 u86 86)⟩,⟨⟨(R u71 Z736 71),(R Z5342 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z2018 71),Z7046,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3388,Z4462⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4806,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),Z5552,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2290 u100 100),(R Z7716 u116 116),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3713⟩,⟨⟨Z387,(R Z4945 u90 90),Z387,Z387⟩,⟨Z1487,Z5794,Z1487,Z1487⟩,Z2623,Z3975⟩,⟨⟨(R Z593 u92 92),(R Z5228 u86 86),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1805,Z6866,Z1805,Z1805⟩,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z4275 u90 90)⟩,⟨⟨Z779,(R Z5375 u90 90),Z779,Z779⟩,⟨Z2070,Z7155,Z2070,Z2070⟩,Z3455,Z4594⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4830,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1217,Z5612,Z1217,Z1217⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z7837 u44 44),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3759⟩,⟨⟨Z456,Z4983,Z456,Z456⟩,⟨Z1553,Z5866,Z1553,Z1553⟩,(R u36 Z2683 36),Z4019⟩,⟨⟨Z644,(R Z5269 u86 86),Z644,Z644⟩,⟨(R Z1897 u53 53),Z6889,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z3047 121),Z4318⟩,⟨⟨Z805,(R Z5409 u90 90),Z805,Z805⟩,⟨(R u121 Z2121 121),Z7226,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3528,Z4666⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4866,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1341,Z5650,Z1341,Z1341⟩,Z2423,Z3830⟩,⟨⟨Z520,Z5027,Z520,Z520⟩,⟨(R Z1604 u127 127),Z6733,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u117 Z2855 117),Z4083⟩,⟨⟨(R u110 Z685 110),(R Z5313 u90 90),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1977,(R Z6942 u44 44),Z1977,Z1977⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4386⟩,⟨⟨(R u84 Z950 84),Z5455,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2210 u44 44),Z7380,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3583,Z4743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4790 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1129,Z5491,Z1129,Z1129⟩,⟨Z2241,Z7615,Z2241,Z2241⟩,Z3656⟩,⟨⟨(R u7 Z343 7),(R Z4929 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1404 28),Z5763,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2489,Z3877⟩,⟨⟨(R u28 Z558 28),(R Z5208 u86 86),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6811,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z4246 u86 86)⟩,⟨⟨(R u71 Z745 71),(R Z5347 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2023 71),Z7061,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3424,Z4535⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4813,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),Z5567,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2295,(R Z7780 u116 116),Z2295,Z2295⟩,Z3719⟩,⟨⟨(R u65 Z415 65),Z4953,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5808,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2638,(R Z3988 u90 90)⟩,⟨⟨(R Z598 u92 92),(R Z5237 u86 86),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1815 u100 100),(R Z6872 u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3018,(R Z4282 u90 90)⟩,⟨⟨Z790,(R Z5382 u90 90),Z790,Z790⟩,⟨(R Z2078 u100 100),(R (R Z7168 u44 44) u116 116),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3471,Z4614⟩⟩,⟨⟨⟨(R Z297 u86 86),Z4836,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1228,Z5618,Z1228,Z1228⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z7846 u116 116),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3764⟩,⟨⟨Z470,Z4989,Z470,Z470⟩,⟨Z1574,Z6073,Z1574,Z1574⟩,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z4031⟩,⟨⟨Z650,(R Z5275 u86 86),Z650,Z650⟩,⟨(R u117 Z1911 117),Z6895,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z3060 121),Z4331⟩,⟨⟨Z809,Z5422,Z809,Z809⟩,⟨(R u121 Z2128 121),Z7264,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3545,Z4702⟩⟩,⟨⟨⟨(R u71 Z324 71),Z4876,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,Z5717,Z1358,Z1358⟩,(R Z2448 u127 127),Z3837⟩,⟨⟨Z526,Z5039,Z526,Z526⟩,⟨Z1609,(R Z6744 u44 44),Z1609,Z1609⟩,(R u117 Z2864 117),Z4093⟩,⟨⟨Z705,(R Z5318 u90 90),Z705,Z705⟩,⟨(R u7 Z1987 7),Z6975,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3322,Z4427⟩,⟨⟨(R u84 (R u82 Z997 82) 84),Z5462,(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z2217,(R Z7440 u44 44),Z2217,Z2217⟩,Z3591,Z4749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4796 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1139 7),Z5506,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2274,(R Z7627 u44 44),Z2274,Z2274⟩,Z3672⟩,⟨⟨(R u71 Z363 71),(R Z4935 u86 86),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1413 28),Z5771,(R u28 Z1413 28),(R u28 Z1413 28)⟩,Z2498,Z3881⟩,⟨⟨Z576,(R Z5213 u86 86),Z576,Z576⟩,⟨(R u114 (R u98 Z1746 98) 114),Z6822,(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,(R u57 Z2935 57),(R Z4255 u90 90)⟩,⟨⟨(R u71 Z751 71),(R Z5364 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z2041 36),(R Z7078 u44 44),(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3430,Z4564⟩⟩,⟨⟨⟨Z194,Z4818,Z194,Z194⟩,⟨(R u71 Z1175 71),Z5598,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7796 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3737⟩,⟨⟨(R u65 Z427 65),Z4959,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u62 Z1509 62),Z5820,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2659,Z3998⟩,⟨⟨Z620,(R Z5242 u86 86),Z620,Z620⟩,⟨(R u36 Z1825 36),(R Z6878 u44 44),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u57 Z3022 57),(R Z4288 u90 90)⟩,⟨⟨Z796,(R Z5388 u90 90),Z796,Z796⟩,⟨Z2083,Z7195,Z2083,Z2083⟩,Z3500,Z4637⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4852,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1248 57),Z5625,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u110 Z2396 110),Z3821⟩,⟨⟨(R (R Z491 u66 66) u90 90),Z5014,(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨Z1584,Z6337,Z1584,Z1584⟩,(R u62 Z2792 62),(R Z4058 u90 90)⟩,⟨⟨Z654,(R Z5283 u86 86),Z654,Z654⟩,⟨Z1934,(R Z6899 u116 116),Z1934,Z1934⟩,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z4342⟩,⟨⟨(R u1 Z827 1),Z5432,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z2162 u34 34) u44 44) u46 46),(R Z7283 u44 44),(R (R (R Z2162 u34 34) u44 44) u46 46),(R (R (R Z2162 u34 34) u44 44) u46 46)⟩,Z3550,Z4723⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4884,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1386,Z5729,Z1386,Z1386⟩,(R Z2452 u127 127),Z3859⟩,⟨⟨Z535,Z5054,Z535,Z535⟩,⟨(R u28 Z1618 28),Z6757,(R u28 Z1618 28),(R u28 Z1618 28)⟩,Z2881,Z4103⟩,⟨⟨(R u7 Z714 7),(R Z5324 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1995 7),(R Z7018 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3351,Z4438⟩,⟨⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5468,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z2224,Z7469,Z2224,Z2224⟩,Z3610,(R Z4774 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4802,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1146 7),Z5516,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2281,Z7670,Z2281,Z2281⟩,Z3707⟩,⟨⟨(R u71 Z367 71),(R Z4941 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1461,Z5786,Z1461,Z1461⟩,Z2613,Z3885⟩,⟨⟨Z583,(R Z5219 u86 86),Z583,Z583⟩,⟨(R u36 Z1770 36),(R Z6854 u116 116),(R u36 Z1770 36),(R u36 Z1770 36)⟩,(R (R u57 Z2948 57) u61 61),(R Z4264 u90 90)⟩,⟨⟨Z771,(R Z5370 u90 90),Z771,Z771⟩,⟨(R u36 Z2048 36),(R Z7114 u44 44),(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3449,Z4583⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4824,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1198,Z5606,Z1198,Z1198⟩,⟨Z2336,(R Z7827 u44 44),Z2336,Z2336⟩,Z3754⟩,⟨⟨Z436,Z4972,Z436,Z436⟩,⟨(R u62 Z1516 62),Z5835,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R (R Z2663 u113 113) u116 116),Z4011⟩,⟨⟨Z632,(R Z5261 u86 86),Z632,Z632⟩,⟨(R (R u36 (R Z1842 u34 34) 36) u44 44),Z6884,(R (R u36 (R Z1842 u34 34) 36) u44 44),(R (R u36 (R Z1842 u34 34) 36) u44 44)⟩,(R u57 Z3032 57),(R Z4303 u90 90)⟩,⟨⟨Z801,(R Z5395 u90 90),Z801,Z801⟩,⟨(R u121 Z2112 121),Z7218,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3506,Z4654⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4859,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5635,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u63 Z2407 63),Z3826⟩,⟨⟨Z514,Z5021,Z514,Z514⟩,⟨Z1600,Z6719,Z1600,Z1600⟩,(R u63 Z2843 63),Z4070⟩,⟨⟨(R Z676 u46 46),(R Z5296 u86 86),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R Z1949 u34 34) u46 46),Z6920,(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,(R u62 Z3192 62),Z4358⟩,⟨⟨(R Z941 u20 20),Z5436,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u110 (R u98 Z2180 98) 110),(R Z7287 u44 44),(R u110 (R u98 Z2180 98) 110),(R u110 (R u98 Z2180 98) 110)⟩,Z3569,Z4737⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4896,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1390 u92 92),Z5745,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3863⟩,⟨⟨Z544,(R (R Z5197 u86 86) u90 90),Z544,Z544⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z6762 u116 116),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,Z2897,(R Z4195 u86 86)⟩,⟨⟨(R u7 Z722 7),(R Z5333 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u71 Z2010 71),(R Z7029 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3382,Z4443⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z5474,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2233,(R Z7481 u116 116),Z2233,Z2233⟩,Z3620,(R Z4779 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4786 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1100,Z5485,Z1100,Z1100⟩,⟨Z2238,(R Z7603 u116 116),Z2238,Z2238⟩,Z3651⟩,⟨⟨(R u7 Z340 7),(R Z4924 u86 86),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1398 28),Z5758,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u110 Z2481 110),Z3874⟩,⟨⟨(R u28 Z552 28),(R (R Z5203 u86 86) u90 90),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u1 Z1672 1),Z6788,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2904 u64 64),(R Z4223 u86 86)⟩,⟨⟨(R u71 Z739 71),(R Z5343 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z2019 71),Z7048,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3390,Z4463⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4808,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),Z5557,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2292 u100 100),(R (R Z7728 u44 44) u116 116),(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3715⟩,⟨⟨(R u1 Z389 1),(R Z4947 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1490,Z5797,Z1490,Z1490⟩,Z2629,(R Z3983 u86 86)⟩,⟨⟨(R Z595 u92 92),(R Z5230 u86 86),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1808,(R Z6867 u116 116),Z1808,Z1808⟩,(R u62 (R u57 Z2966 57) 62),(R Z4278 u90 90)⟩,⟨⟨Z782,(R Z5377 u90 90),Z782,Z782⟩,⟨Z2072,(R Z7156 u116 116),Z2072,Z2072⟩,Z3456,Z4595⟩⟩,⟨⟨⟨Z267,Z4831,Z267,Z267⟩,⟨(R u84 Z1225 84),Z5614,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R (R Z7838 u44 44) u116 116),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3760⟩,⟨⟨Z459,Z4984,Z459,Z459⟩,⟨(R u63 Z1557 63),Z5977,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u117 Z2761 117),Z4022⟩,⟨⟨Z646,(R Z5270 u86 86),Z646,Z646⟩,⟨(R u117 Z1900 117),Z6890,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u121 Z3048 121),Z4319⟩,⟨⟨Z806,(R Z5410 u90 90),Z806,Z806⟩,⟨(R u121 Z2123 121),Z7258,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3531,Z4667⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4868,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1346 28),Z5709,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2434,Z3831⟩,⟨⟨Z522,Z5029,Z522,Z522⟩,⟨(R Z1605 u127 127),Z6735,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2857,Z4086⟩,⟨⟨Z689,(R Z5314 u90 90),Z689,Z689⟩,⟨(R u7 Z1981 7),Z6943,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4403⟩,⟨⟨(R u84 Z952 84),Z5456,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2212 u44 44),(R Z7381 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3585,Z4744⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4791 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1132 7),Z5492,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2269,(R Z7616 u116 116),Z2269,Z2269⟩,Z3658⟩,⟨⟨(R u7 Z344 7),(R Z4930 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1406 28),Z5765,(R u28 Z1406 28),(R u28 Z1406 28)⟩,(R u110 Z2491 110),Z3878⟩,⟨⟨(R u28 Z560 28),(R Z5209 u86 86),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1698 65),Z6815,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2928 u118 118) u128 128),(R Z4247 u86 86)⟩,⟨⟨(R u71 Z746 71),(R Z5349 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2030,(R Z7064 u44 44),Z2030,Z2030⟩,Z3425,Z4547⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4815,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1171 71),Z5570,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,Z7781,Z2310,Z2310⟩,Z3722⟩,⟨⟨(R u65 Z418 65),Z4956,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5809,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2656,Z3990⟩,⟨⟨Z599,(R Z5238 u86 86),Z599,Z599⟩,⟨(R Z1816 u100 100),(R Z6874 u44 44),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4283 u90 90)⟩,⟨⟨Z791,(R Z5383 u90 90),Z791,Z791⟩,⟨(R Z2079 u100 100),(R Z7172 u116 116),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3472,Z4615⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4849,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨(R Z1232 u86 86),Z5620,(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z7848 u116 116),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3769⟩,⟨⟨Z479,Z5005,Z479,Z479⟩,⟨Z1580,Z6081,Z1580,Z1580⟩,(R (R u117 (R Z2771 u113 113) 117) u125 125),Z4038⟩,⟨⟨Z651,(R Z5277 u86 86),Z651,Z651⟩,⟨(R u117 Z1914 117),Z6896,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z3069 u127 127),Z4334⟩,⟨⟨Z810,Z5424,Z810,Z810⟩,⟨Z2136,(R Z7274 u44 44),Z2136,Z2136⟩,Z3546,Z4703⟩⟩,⟨⟨⟨(R u71 Z325 71),Z4878,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1381,Z5722,Z1381,Z1381⟩,Z2449,Z3840⟩,⟨⟨Z529,Z5040,Z529,Z529⟩,⟨(R u28 Z1611 28),Z6749,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R Z2876 u127 127),Z4095⟩,⟨⟨(R u7 Z707 7),(R Z5319 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1990 7),Z6977,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3326,Z4431⟩,⟨⟨(R u84 (R u82 Z999 82) 84),Z5464,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2220,Z7441,Z2220,Z2220⟩,Z3593,(R (R Z4768 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4797 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1141 7),Z5511,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2275,(R (R Z7628 u44 44) u116 116),Z2275,Z2275⟩,Z3674⟩,⟨⟨(R u71 Z364 71),(R Z4937 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5772,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,(R Z2505 u128 128),Z3882⟩,⟨⟨Z577,(R Z5214 u86 86),Z577,Z577⟩,⟨(R u114 (R u98 Z1755 98) 114),Z6849,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,(R u57 Z2936 57),(R Z4258 u90 90)⟩,⟨⟨Z754,(R Z5365 u90 90),Z754,Z754⟩,⟨(R u36 Z2042 36),Z7100,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3443,Z4570⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4819,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,Z5599,Z1182,Z1182⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7823 u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3738⟩,⟨⟨(R u65 Z428 65),Z4961,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u62 Z1510 62),Z5821,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2660 u113 113) u116 116),Z3999⟩,⟨⟨Z625,(R Z5245 u86 86),Z625,Z625⟩,⟨(R u36 Z1828 36),(R (R Z6879 u44 44) u116 116),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4294 u90 90)⟩,⟨⟨Z797,(R Z5390 u90 90),Z797,Z797⟩,⟨(R u57 Z2086 57),Z7197,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3501,Z4642⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4854,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1274 121),Z5629,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2401,Z3823⟩,⟨⟨(R (R Z492 u66 66) u90 90),Z5016,(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨Z1585,(R Z6701 u116 116),Z1585,Z1585⟩,Z2825,(R Z4059 u90 90)⟩,⟨⟨Z657,(R Z5287 u86 86),Z657,Z657⟩,⟨(R (R Z1945 u34 34) u46 46),Z6900,(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),Z4343⟩,⟨⟨Z917,Z5433,Z917,Z917⟩,⟨(R u110 (R u98 Z2173 98) 110),Z7284,(R u110 (R u98 Z2173 98) 110),(R u110 (R u98 Z2173 98) 110)⟩,Z3563,(R Z4734 u86 86)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4886,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1387,Z5730,Z1387,Z1387⟩,(R Z2453 u127 127),Z3860⟩,⟨⟨Z538,(R (R Z5193 u86 86) u90 90),Z538,Z538⟩,⟨(R u28 Z1623 28),Z6759,(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2884,Z4114⟩,⟨⟨(R u7 Z716 7),(R Z5325 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1996 7),Z7019,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3353,Z4439⟩,⟨⟨Z1023,Z5470,Z1023,Z1023⟩,⟨Z2226,Z7471,Z2226,Z2226⟩,Z3611,(R Z4775 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4803,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),Z5519,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2284,(R Z7682 u44 44),Z2284,Z2284⟩,Z3708⟩,⟨⟨(R u71 Z368 71),(R Z4942 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1469 u61 61),Z5789,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2617,(R Z3911 u90 90)⟩,⟨⟨Z585,(R Z5220 u86 86),Z585,Z585⟩,⟨(R u36 Z1773 36),Z6855,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u121 Z2956 121),(R Z4270 u90 90)⟩,⟨⟨Z773,(R Z5371 u90 90),Z773,Z773⟩,⟨(R u36 Z2049 36),(R Z7124 u44 44),(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3451,Z4584⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4827,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1207 u20 20),Z5608,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2347 u125 125),(R (R Z7828 u44 44) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3756⟩,⟨⟨Z440,Z4977,Z440,Z440⟩,⟨(R u62 Z1518 62),Z5844,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2671,Z4014⟩,⟨⟨Z635,(R Z5263 u86 86),Z635,Z635⟩,⟨(R (R u36 (R Z1844 u34 34) 36) u44 44),Z6885,(R (R u36 (R Z1844 u34 34) 36) u44 44),(R (R u36 (R Z1844 u34 34) 36) u44 44)⟩,(R u57 Z3033 57),(R Z4306 u90 90)⟩,⟨⟨Z802,(R Z5398 u90 90),Z802,Z802⟩,⟨(R u121 Z2115 121),Z7220,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3519,Z4655⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4860,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z1291 28),Z5636,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u63 Z2413 63),Z3827⟩,⟨⟨Z515,Z5022,Z515,Z515⟩,⟨(R Z1601 u127 127),Z6724,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R Z2848 u53 53),Z4071⟩,⟨⟨(R Z677 u46 46),(R Z5304 u86 86),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1950 u34 34) u46 46),Z6925,(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),Z4359⟩,⟨⟨(R Z942 u20 20),Z5438,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2189,(R Z7292 u116 116),Z2189,Z2189⟩,Z3570,Z4738⟩⟩,⟨⟨⟨(R u71 Z333 71),Z4901,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1391 u92 92),Z5750,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3864⟩,⟨⟨Z545,(R (R Z5198 u86 86) u90 90),Z545,Z545⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6772,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R Z2899 u64 64),(R Z4196 u86 86)⟩,⟨⟨(R u7 Z723 7),(R Z5335 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u71 Z2012 71),(R Z7031 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3384,Z4450⟩,⟨⟨Z1079,Z5476,Z1079,Z1079⟩,⟨Z2234,(R Z7483 u44 44),Z2234,Z2234⟩,Z3644,(R Z4781 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26742 ok26742)
