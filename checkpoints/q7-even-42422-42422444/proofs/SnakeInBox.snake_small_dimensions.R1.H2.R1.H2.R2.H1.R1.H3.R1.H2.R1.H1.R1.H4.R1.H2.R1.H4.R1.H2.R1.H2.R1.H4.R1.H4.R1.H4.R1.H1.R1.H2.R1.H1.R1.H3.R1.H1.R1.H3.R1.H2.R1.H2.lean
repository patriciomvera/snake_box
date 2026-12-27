import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s37221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 57349) (lf 57349)) (node (lf 10805829787) (lf 810740299956912168) (lf 10805829787) (lf 10805829787)) (node (lf 12819325087) (lf 125358956118106) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 7674728322658879438870) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787525) (lf 3506545) (lf 112709673787525) (lf 112709673787525)) (node (lf 100616656707747) (lf 8043600165833586163756) (lf 100616656707747) (lf 100616656707747)) (node (lf 119860593524939) (lf 8486529212276024311894) (lf 119860593524939) (lf 119860593524939)) (node (lf 15638249700) (lf 7969930282029413957674) (lf 15638249700) (lf 15638249700))) (node (node (lf 14161207443) (lf 15704580202) (lf 14161207443) (lf 14161207443)) (node (lf 11879686285) (lf 954862085102796852) (lf 11879686285) (lf 11879686285)) (node (lf 119311307530437) (lf 8559964864919107715080) (lf 119311307530437) (lf 119311307530437)) (lf 811059)) (node (node (lf 1677893641) (lf 756690507358601244) (lf 1677893641) (lf 1677893641)) (node (lf 34638307680295) (lf 1035927977907241014) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909840411) (lf 8781442889593360089100) (lf 52232909840411) (lf 52232909840411)) (lf 3293453))) (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 10625756950164884619280) (lf 837761897184313384) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907840311429) (lf 15436021862) (lf 125907840311429) (lf 125907840311429)) (node (lf 56631493189671) (lf 7674737332057157451802) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385031) (lf 3416479) (lf 385031) (lf 385031)) (node (lf 57727649128487) (lf 126455380754476) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 125352379449440) (lf 1695823) (lf 1695823)) (node (lf 130857656139978) (lf 7969885257028256448574) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 99516339626131) (lf 7822194189957278826520) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 1035926878395613236) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 7674638242969750470664) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121147447)) (node (node (lf 972861642219094152) (lf 819740901605031964) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107986125593821334) (lf 8043735281518988918842) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241869909) (lf 7231799298206673846292) (lf 6241869909) (lf 6241869909)) (lf 3195163))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 12013854883) (lf 918826691014000680) (lf 12013854883) (lf 12013854883)) (node (lf 5973270597) (lf 112158239883340) (lf 5973270597) (lf 5973270597)) (node (lf 127008828350631) (lf 8191237162221244547104) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187857) (lf 819747500218302504) (lf 1187857) (lf 1187857)) (node (lf 15637749897) (lf 1053936877919010860) (lf 15637749897) (lf 15637749897)) (node (lf 14966972619) (lf 936825696562053132) (lf 14966972619) (lf 14966972619)) (node (lf 62129856929871) (lf 8781560015069509140550) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7822230220957683957892) (lf 119856968712216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11216124826914795094032) (lf 128655075131446) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076770979996205891734) (lf 6272559594774731063308) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007709)) (node (node (lf 120409073868947) (lf 8412634117704157593628) (lf 120409073868947) (lf 120409073868947)) (node (lf 33539064422427) (lf 1026922977138868282) (lf 33539064422427) (lf 33539064422427)) (node (lf 12913153249393756454942) (lf 7305703368091958116372) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260711))) (node (node (node (lf 92919001325701) (lf 3457383) (lf 92919001325701) (lf 92919001325701)) (node (lf 12148121733) (lf 8634103139577201721384) (lf 12148121733) (lf 12148121733)) (node (lf 5973352457) (lf 981901275053113428) (lf 5973352457) (lf 5973352457)) (node (lf 66528037642343) (lf 7674737338654227218470) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879456905) (lf 12214919222) (lf 11879456905) (lf 11879456905)) (node (lf 129205167022243) (lf 116560312827956) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107603027) (lf 972885279906660420) (lf 6107603027) (lf 6107603027)) (lf 62129856913457)) (node (node (lf 6715326495144419672198) (lf 1026904284635856920) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170899) (lf 8486457137089800208438) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332377) (lf 7231817308207136849932) (lf 53332287332377) (lf 53332287332377)) (lf 3187075)) (node (node (lf 88521223348365) (lf 1053928081825988636) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124085) (lf 13691191372) (lf 4094124085) (lf 4094124085)) (node (lf 12986944728738600517664) (lf 7674566193072293806102) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3522869)))) (node (node (node (node (lf 548869) (lf 3342663) (lf 548869) (lf 548869)) (node (lf 10671579287) (lf 7896026211044618059816) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 14630715482) (lf 4765294659) (lf 4765294659)) (node (lf 13134604255219359170628) (lf 7674737329858134196246) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 112710479093893) (lf 3506547) (lf 112710479093893) (lf 112710479093893)) (node (lf 127005875314855) (lf 819749697698054188) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 1035945570093285462) (lf 1679437) (lf 1679437)) (node (lf 15638233256) (lf 8781623050071129653290) (lf 15638233256) (lf 15638233256))) (node (node (lf 1220629) (lf 983051) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 981883681256456244) (lf 3288719399) (lf 3288719399)) (node (lf 118761551708308) (lf 7305631303900850290696) (lf 118761551708308) (lf 118761551708308)) (lf 2023603)) (node (node (lf 5972893705) (lf 774704905868115996) (lf 5972893705) (lf 5972893705)) (node (lf 65425170161703) (lf 116560715481146) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825608357357895706) (lf 8560172032700990390284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260687))) (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (node (lf 725166411895472272) (lf 117659019165736) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 125358017388676) (lf 7896161338824648720460) (lf 125358017388676) (lf 125358017388676)) (node (lf 108203214755541699262988326) (lf 8781415878990712094752) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 81605370723245044590002182) (lf 3539325) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288670217) (lf 918828888426643500) (lf 3288670217) (lf 3288670217)) (node (lf 7449747535) (lf 1035953266137808996) (lf 7449747535) (lf 7449747535)) (node (lf 7584194667) (lf 7674737355146901635140) (lf 7584194667) (lf 7584194667))) (node (node (lf 99516339658901) (lf 810731503327019032) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 102266795671606) (lf 12819226791) (lf 12819226791)) (node (lf 122610110881943) (lf 7969876220142187741192) (lf 122610110881943) (lf 122610110881943)) (lf 2023655)) (node (node (lf 50031738724379) (lf 8633913981795782049820) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691421721) (lf 8043744288718243676218) (lf 3691421721) (lf 3691421721)) (node (lf 6510321741) (lf 7231817312605183361044) (lf 6510321741) (lf 6510321741)) (lf 3440925))) (node (node (node (lf 73735) (lf 3440993) (lf 73735) (lf 73735)) (node (lf 11611218083) (lf 954855488033030184) (lf 11611218083) (lf 11611218083)) (node (lf 7047094343) (lf 1035940071998275660) (lf 7047094343) (lf 7047094343)) (node (lf 135805189808295) (lf 8191246169420499304480) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5435957261) (lf 92366493253639) (lf 5435957261) (lf 5435957261)) (node (lf 58827831877675) (lf 1026915281094344748) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040845519) (lf 1044923082332766240) (lf 16040845519) (lf 16040845519)) (node (lf 13503521126143666798638) (lf 8781587036667273412678) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 84022336846697872777953286) (lf 128653061865496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318457409704) (lf 7896125297933001785398) (lf 97318457409704) (lf 97318457409704)) (node (lf 53332287348821) (lf 7305577262904345001996) (lf 53332287348821) (lf 53332287348821)) (lf 14020074998952721350716)) (node (node (lf 981886983818403986) (lf 8412670146501176623132) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 94905178124558541550665754) (lf 1035930176930496570) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070935) (lf 7305793440084505690132) (lf 14967070935) (lf 14967070935)) (lf 3195179))) (node (node (node (lf 756683911430455428) (lf 3457387) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 810742502202294404) (lf 1035920281325846568) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 12101532535098593280008) (lf 116555749523540) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 66527500754985) (lf 8560262118987189125158) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14027202705) (lf 1035927978913873974) (lf 14027202705) (lf 14027202705)) (node (lf 1053944578930204834) (lf 125356405981236) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14295916691) (lf 1044953869060997208) (lf 14295916691) (lf 14295916691)) (lf 13577312605488510992432)) (node (node (lf 7896026205551422750854) (lf 1026904285441196056) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824099) (lf 8486466144289054965814) (lf 12550824099) (lf 12550824099)) (node (lf 8120967257) (lf 8559982881516640485388) (lf 8120967257) (lf 8120967257)) (lf 3285391)) (node (node (lf 87971467526284) (lf 1035913684256079900) (lf 87971467526284) (lf 87971467526284)) (node (lf 4094074909) (lf 125358553464916) (lf 4094074909) (lf 4094074909)) (node (lf 1859683) (lf 8560036930209727168534) (lf 1859683) (lf 1859683)) (lf 3359035)))) (node (node (node (node (lf 548875) (lf 3195211) (lf 548875) (lf 548875)) (node (lf 14966579351) (lf 102265856147496) (lf 14966579351) (lf 14966579351)) (node (lf 46734412128323) (lf 917600) (lf 46734412128323) (lf 46734412128323)) (node (lf 15638241507) (lf 8781623039076013375510) (lf 15638241507) (lf 15638241507))) (node (node (lf 918828891648401540) (lf 3424633) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 6715398561535624495238) (lf 8633913990591875072044) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100344827939109294114897932) (lf 119854284406874) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 58830516477995) (lf 7969876242132420296752) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 46732801155093) (lf 125352379449351) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 1053941275965521972) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 6494001586253917896712) (lf 1761367) (lf 1761367)) (lf 135255098540210)) (node (node (lf 119307817394327) (lf 810733702887145500) (lf 119307817394327) (lf 119307817394327)) (node (lf 100617327796375) (lf 125356808634426) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 8560181039900245147660) (lf 122610245001371) (lf 122610245001371)) (lf 3227925))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1409392645) (lf 1409392645)) (node (lf 88521156264080) (lf 126455112319016) (lf 88521156264080) (lf 88521156264080)) (node (lf 6912925767) (lf 954875279242330188) (lf 6912925767) (lf 6912925767)) (node (lf 128108608643239) (lf 7969786161343779700768) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695889) (lf 10201653272) (lf 1695889) (lf 1695889)) (node (lf 11879653543) (lf 918828890037256236) (lf 11879653543) (lf 11879653543)) (node (lf 6375989319) (lf 125352379547748) (lf 6375989319) (lf 6375989319)) (node (lf 7584194661) (lf 7969930296323065118788) (lf 7584194661) (lf 7584194661))) (node (node (lf 117110136316053) (lf 8412535036313332006936) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 837769594302578742) (lf 1450033) (lf 1450033)) (node (lf 122609976631447) (lf 8560181037701221892104) (lf 122609976631447) (lf 122609976631447)) (lf 16577781943)) (node (node (lf 85232590957989897410068490) (lf 117658213859356) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120623129) (lf 981886979791339578) (lf 8120623129) (lf 8120623129)) (node (lf 6241755165) (lf 7305631310497920057364) (lf 6241755165) (lf 6241755165)) (lf 3178785))) (node (node (node (lf 1122439) (lf 3391845) (lf 1122439) (lf 1122439)) (node (lf 15369347235) (lf 981877084186689576) (lf 15369347235) (lf 15369347235)) (node (lf 7047012361) (lf 112158240014412) (lf 7047012361) (lf 7047012361)) (node (lf 9076843046387410583718) (lf 8781587015776552484896) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288604689) (lf 12080701492) (lf 3288604689) (lf 3288604689)) (node (lf 102816082665643) (lf 94566053969964) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192781) (lf 1044926381270302758) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407411994831) (lf 8781650087062056714310) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 84023517546408279781031942) (lf 954846690329395224) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97318323159184) (lf 8486421108292781178934) (lf 97318323159184) (lf 97318323159184)) (node (lf 6510288983) (lf 8191020978444014092300) (lf 6510288983) (lf 6510288983)) (lf 1958111)) (node (node (lf 18143888236557) (lf 963856089681149980) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 116561923440716) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967038159) (lf 8560181044298291658772) (lf 14967038159) (lf 14967038159)) (lf 3457325))) (node (node (node (lf 221195) (lf 3285391) (lf 221195) (lf 221195)) (node (lf 1026919682631024772) (lf 98967589650476) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 99739700883462732043010058) (lf 1035944470581657684) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121032805) (lf 7305703380186586021930) (lf 8121032805) (lf 8121032805))) (node (node (lf 1812111379) (lf 14228185172) (lf 1812111379) (lf 1812111379)) (node (lf 26941055131661) (lf 12080578612) (lf 26941055131661) (lf 26941055131661)) (node (lf 981902380739747986) (lf 5534689829625983565832) (lf 981902380739747986) (lf 981902380739747986)) (lf 958547)) (node (node (lf 18143619768329) (lf 83570937692184) (lf 18143619768329) (lf 18143619768329)) (node (lf 4094074901) (lf 981884782378696758) (lf 4094074901) (lf 4094074901)) (node (lf 119311441764505) (lf 7969714092754625363980) (lf 119311441764505) (lf 119311441764505)) (lf 3178761)) (node (node (lf 4228128799) (lf 7527046293573482151976) (lf 4228128799) (lf 4228128799)) (node (lf 34638576148511) (lf 14228062292) (lf 34638576148511) (lf 34638576148511)) (node (lf 6913024035) (lf 8781415873493153955862) (lf 6913024035) (lf 6913024035)) (lf 3522875)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440973) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53328528777241) (lf 837761896110571560) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042086981) (lf 15301738596) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 7674566195271317061658) (lf 1892455) (lf 1892455))) (node (node (lf 647185) (lf 3187075) (lf 647185) (lf 647185)) (node (lf 8486322024707295297670) (lf 117659287601196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362968260804) (lf 1035947769116541018) (lf 114362968260804) (lf 114362968260804)) (node (lf 131407411962059) (lf 7969930285327948841008) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 83418980732527781374738436) (lf 702645112806801432) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449600047) (lf 8634103146174271488052) (lf 7449600047) (lf 7449600047)) (node (lf 65427317907527) (lf 8560036922513145774088) (lf 65427317907527) (lf 65427317907527)) (lf 958517)) (node (node (lf 119307817394313) (lf 7896026204447548293148) (lf 119307817394313) (lf 119307817394313)) (node (lf 135801968320663) (lf 12483231802) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060489179290) (lf 8191291194421656813580) (lf 122060489179290) (lf 122060489179290)) (lf 3277079))) (node (node (node (lf 1122437) (lf 3490139) (lf 1122437) (lf 1122437)) (node (lf 1400995) (lf 7822338313941447966760) (lf 1400995) (lf 1400995)) (node (lf 126457663250566) (lf 981896877006602316) (lf 126457663250566) (lf 126457663250566)) (node (lf 135805324288199) (lf 7674701306558673305632) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1433759) (lf 83569326358535) (lf 1433759) (lf 1433759)) (node (lf 128104984289447) (lf 8043744281021662281772) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027448519) (lf 666609718516678668) (lf 14027448519) (lf 14027448519)) (node (lf 7315693613) (lf 8560262135479863541828) (lf 7315693613) (lf 7315693613))) (node (node (lf 117110136283269) (lf 837753101628162072) (lf 117110136283269) (lf 117110136283269)) (node (lf 62125695672337) (lf 119858981978166) (lf 62125695672337) (lf 62125695672337)) (node (lf 135804116066455) (lf 5534689831825006821388) (lf 135804116066455) (lf 135804116066455)) (lf 1007723)) (node (node (lf 120407060603027) (lf 126454307012636) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120508441) (lf 102262098362426) (lf 8120508441) (lf 8120508441)) (node (lf 53332690034719) (lf 7674611227969055965204) (lf 53332690034719) (lf 53332690034719)) (lf 3293473))) (node (node (node (lf 1122313) (lf 3539301) (lf 1122313) (lf 1122313)) (node (lf 15369347241) (lf 981877085797302312) (lf 15369347241) (lf 15369347241)) (node (lf 7047159877) (lf 963886876543598676) (lf 7047159877) (lf 7047159877)) (node (lf 62129454243941) (lf 8560081975002093977638) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10805715085) (lf 98965107114036) (lf 10805715085) (lf 10805715085)) (node (lf 129205167038635) (lf 819754095744565300) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027440272) (lf 972874284387729456) (lf 14027440272) (lf 14027440272)) (node (lf 16040911055) (lf 8781623070961850581072) (lf 16040911055) (lf 16040911055))) (node (node (lf 100615985504407) (lf 8486466127796380549144) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959873587) (lf 7896161326730020814902) (lf 3959873587) (lf 3959873587)) (node (lf 5973401625) (lf 7231799293808627335180) (lf 5973401625) (lf 5973401625)) (lf 16577847487)) (node (node (lf 85837127663780156267462668) (lf 981870488190664732) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 104466155454618) (lf 125358016593996) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690018337) (lf 8781587009179482718228) (lf 53332690018337) (lf 53332690018337)) (lf 3309873))) (node (node (node (lf 42334217805837) (lf 3408241) (lf 42334217805837) (lf 42334217805837)) (node (lf 88858040197222780681601030) (lf 810742498980167724) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 981902374564741206) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642281) (lf 7674737340853250474026) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013707411) (lf 1106016) (lf 12013707411) (lf 12013707411)) (node (lf 11068532865973856059404) (lf 918833287546896436) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102762974726248130400632900) (lf 5903633718300100444168) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 974899)) (node (node (lf 48929945346057) (lf 7822176177757792567324) (lf 48929945346057) (lf 48929945346057)) (node (lf 1499191) (lf 100063611977782) (lf 1499191) (lf 1499191)) (node (lf 14564376728) (lf 7010555458514021908492) (lf 14564376728) (lf 14564376728)) (lf 3178765)) (node (node (lf 6375596059) (lf 774711502401011752) (lf 6375596059) (lf 6375596059)) (node (lf 11732412989545260630046) (lf 126458199326806) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772475619) (lf 8781442895090918227990) (lf 15772475619) (lf 15772475619)) (lf 3309887))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 90117) (lf 90117)) (node (lf 10805829783) (lf 6863008542915004121128) (lf 10805829783) (lf 10805829783)) (node (lf 12819292335) (lf 126458467762266) (lf 12819292335) (lf 12819292335)) (node (lf 57731139264581) (lf 7969876227838769135638) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 95118293082253) (lf 3359091) (lf 95118293082253) (lf 95118293082253)) (node (lf 127004935774371) (lf 819749696624312364) (lf 127004935774371) (lf 127004935774371)) (node (lf 128656686547147) (lf 1026938370301657174) (lf 128656686547147) (lf 128656686547147)) (node (lf 128108541542568) (lf 8560226092389193351210) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12013756563) (lf 1106032) (lf 12013756563) (lf 12013756563)) (node (lf 96768634470540) (lf 963869282746941492) (lf 96768634470540) (lf 96768634470540)) (node (lf 117112149942421) (lf 5903651732698609958920) (lf 117112149942421) (lf 117112149942421)) (lf 111830139851395718072385586)) (node (node (lf 2214797321) (lf 94568469331996) (lf 2214797321) (lf 2214797321)) (node (lf 34638307680279) (lf 1053942376416755766) (lf 34638307680279) (lf 34638307680279)) (node (lf 50033349713947) (lf 7305793435686459179020) (lf 50033349713947) (lf 50033349713947)) (lf 3162383))) (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 88521357631641) (lf 837761897721184296) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377182341) (lf 15704391786) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 7969885237237047148570) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385055) (lf 3441021) (lf 385055) (lf 385055)) (node (lf 2751782921) (lf 128654404042796) (lf 2751782921) (lf 2751782921)) (node (lf 5436465227) (lf 126451891093600) (lf 5436465227) (lf 5436465227)) (node (lf 130857656139946) (lf 7969930293024530235454) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 117108525670547) (lf 98966247473176) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 1053941276368257076) (lf 11745452199) (lf 11745452199)) (node (lf 103367511405016791359471638) (lf 8560081958509419560968) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 7986798679)) (node (node (lf 972865490711134344) (lf 819740902141902876) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1107989974220062870) (lf 954865382027067450) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241869901) (lf 7305586274501646270484) (lf 6241869901) (lf 6241869901)) (lf 3277083))) (node (node (node (lf 1220741) (lf 3342687) (lf 1220741) (lf 1220741)) (node (lf 15235080355) (lf 7896161319033439420456) (lf 15235080355) (lf 15235080355)) (node (lf 7047012421) (lf 1026932872743518284) (lf 7047012421) (lf 7047012421)) (node (lf 135805726941383) (lf 8781532972581023940640) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1140957193) (lf 11274616839) (lf 1140957193) (lf 1140957193)) (node (lf 128104984289417) (lf 94566053838892) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040714443) (lf 972859990736568342) (lf 16040714443) (lf 16040714443)) (node (lf 62129856897103) (lf 7969930297422576746566) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1237015) (lf 10201333784) (lf 1237015) (lf 1237015)) (node (lf 97318524526761) (lf 12214730806) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798002144061472918) (lf 6493920523659648335884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 893021)) (node (node (lf 837756402579759250) (lf 918820093944234012) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638576050203) (lf 1026922977675739194) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393488019486) (lf 7674638249566820237332) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3309863))) (node (node (node (lf 92919001391241) (lf 3359083) (lf 92919001391241) (lf 92919001391241)) (node (lf 15369412781) (lf 1026913081534218280) (lf 15369412781) (lf 15369412781)) (node (lf 7047094281) (lf 1026937269984690260) (lf 7047094281) (lf 7047094281)) (node (lf 7584161895) (lf 7969930279830390702118) (lf 7584161895) (lf 7584161895))) (node (node (lf 14026940553) (lf 12214255627) (lf 14026940553) (lf 14026940553)) (node (lf 837765199746654370) (lf 117659824472116) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6107619411) (lf 1044943973456347206) (lf 6107619411) (lf 6107619411)) (lf 62129856716849)) (node (node (lf 7895918115861830975622) (lf 83570400690200) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550856883) (lf 8634031089679745056822) (lf 12550856883) (lf 12550856883)) (node (lf 8120901717) (lf 7305604284502109274124) (lf 8120901717) (lf 8120901717)) (lf 3195139)) (node (node (lf 87971467575444) (lf 85769423945756) (lf 87971467575444) (lf 87971467575444)) (node (lf 4094124077) (lf 117661971955796) (lf 4094124077) (lf 4094124077)) (node (lf 12986944728738600452128) (lf 7969714098252183502870) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3227961)))) (node (node (node (node (lf 548871) (lf 3408201) (lf 548871) (lf 548871)) (node (lf 12819095707) (lf 819747497601056808) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 15301640288) (lf 5033730115) (lf 5033730115)) (node (lf 13134604257418382426180) (lf 7969885235038023893014) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 112711552966797) (lf 3252619) (lf 112711552966797) (lf 112711552966797)) (node (lf 127005338427555) (lf 819749698234925100) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388872717) (lf 1053959968602800214) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 7674701315354766327856) (lf 1925227) (lf 1925227))) (node (node (lf 46731190509587) (lf 116557293027412) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228259887) (lf 8634058110177997701172) (lf 4228259887) (lf 4228259887)) (node (lf 972894631594852500) (lf 7674566185375712411656) (lf 972894631594852500) (lf 972894631594852500)) (lf 1859795)) (node (node (lf 84122774184073) (lf 98966515908636) (lf 84122774184073) (lf 84122774184073)) (node (lf 65425170161687) (lf 117660227125306) (lf 65425170161687) (lf 65425170161687)) (node (lf 104576584816600607743361050) (lf 8781532961585907662860) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293455))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 88521290514584) (lf 119858042454056) (lf 88521290514584) (lf 88521290514584)) (node (lf 125358554259588) (lf 8043735291414593568844) (lf 125358554259588) (lf 125358554259588)) (node (lf 108203214782563847118569510) (lf 7010555469509138186272) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1187975) (lf 3383707) (lf 1187975) (lf 1187975)) (node (lf 7046832169) (lf 8412634126500250615852) (lf 7046832169) (lf 7046832169)) (node (lf 5302214727) (lf 1035953266674679908) (lf 5302214727) (lf 5302214727)) (node (lf 7315742821) (lf 7969885260326791331908) (lf 7315742821) (lf 7315742821))) (node (node (lf 117108525703317) (lf 810731503863889944) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 7822257256844736544822) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415303) (lf 8560172030501967134728) (lf 135804250415303) (lf 135804250415303)) (lf 2023639)) (node (node (lf 50031738740763) (lf 837755300651417628) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120623157) (lf 963872581281824826) (lf 8120623157) (lf 8120623157)) (node (lf 6510321693) (lf 7305604288900155785236) (lf 6510321693) (lf 6510321693)) (lf 3473693))) (node (node (node (lf 188423) (lf 3490145) (lf 188423) (lf 188423)) (node (lf 12148088995) (lf 963862685677174824) (lf 12148088995) (lf 12148088995)) (node (lf 5436399625) (lf 1035940072535146572) (lf 5436399625) (lf 5436399625)) (node (lf 9076870068535266394310) (lf 8781541979780278698016) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731785) (lf 92366493253643) (lf 2214731785) (lf 2214731785)) (node (lf 90067113590792198824411146) (lf 1035922480349102124) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 1044923082735419424) (lf 1712209) (lf 1712209)) (node (lf 13503521126143398363182) (lf 8191327255104513048646) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 84023517438318590189256710) (lf 10201464856) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 797232803100295312) (lf 8043699250522946633782) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5973401685) (lf 7453151215494289850380) (lf 5973401685) (lf 5973401685)) (lf 2023663)) (node (node (lf 981886983952621714) (lf 8486457122796149047324) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 94905178124558541550600218) (lf 1053944574903140410) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610245099679) (lf 8781532965983954173972) (lf 122610245099679) (lf 122610245099679)) (lf 3260715))) (node (node (node (lf 756688309476966532) (lf 3506539) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1026919682631073954) (lf 1053934679298490408) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1663051) (lf 116556286394452) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 8781695105466144456742) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7674638256168252833928) (lf 100064618807350) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1053944579064422562) (lf 126455917625396) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14698602707) (lf 5460866824533992112136) (lf 14698602707) (lf 14698602707)) (lf 13577312605488510795824)) (node (node (lf 1253401) (lf 1026904285978066968) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 963870383332311094) (lf 12550824083) (lf 12550824083)) (node (lf 6510288921) (lf 7231844329804901122060) (lf 6510288921) (lf 6510288921)) (lf 3318163)) (node (node (lf 1302559) (lf 85769960947740) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 126458065109076) (lf 4094009373) (lf 4094009373)) (node (lf 6913040483) (lf 6494019608349008805910) (lf 6913040483) (lf 6913040483)) (lf 3391803)))) (node (node (node (node (lf 286739) (lf 3260747) (lf 286739) (lf 286739)) (node (lf 14966841503) (lf 7527109343968265453608) (lf 14966841503) (lf 14966841503)) (node (lf 5704884293) (lf 983136) (lf 5704884293) (lf 5704884293)) (node (lf 15369789637) (lf 8781695096670051434518) (lf 15369789637) (lf 15369789637))) (node (node (lf 918828892453707908) (lf 3449251) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8486285992611741450374) (lf 837764096744439852) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082885) (lf 119854821277786) (lf 114912724082885) (lf 114912724082885)) (node (lf 109412288176133265261609034) (lf 7674737344151785357360) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 46732801187861) (lf 125352379449355) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 98963563479092) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 7231871349203642138632) (lf 52232775721031) (lf 52232775721031)) (lf 991349)) (node (node (lf 119307280507017) (lf 100066027552796) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015642742935) (lf 126456320278586) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 8781541968785162420236) (lf 120410684874907) (lf 120410684874907)) (lf 3162391))) (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (node (lf 1335331) (lf 128654135607336) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 8412679180088710447180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726957799) (lf 8781442900588476366880) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1302663) (lf 10200743947) (lf 1302663) (lf 1302663)) (node (lf 11342766217) (lf 7896161321232462676012) (lf 11342766217) (lf 11342766217)) (node (lf 7449731143) (lf 1053968764695822438) (lf 7449731143) (lf 7449731143)) (node (lf 7584194637) (lf 8560226106682844512324) (lf 7584194637) (lf 7584194637))) (node (node (lf 99516339626117) (lf 819738703118647320) (lf 99516339626117) (lf 99516339626117)) (node (lf 62125695688749) (lf 112162400469046) (lf 62125695688749) (lf 62125695688749)) (node (lf 118211661586583) (lf 7969930263337716285448) (lf 118211661586583) (lf 118211661586583)) (lf 16577650871)) (node (node (lf 102815008792731) (lf 119857237147676) (lf 102815008792731) (lf 102815008792731)) (node (lf 3557105689) (lf 8412697184591615311930) (lf 3557105689) (lf 3557105689)) (node (lf 1826911) (lf 7674566191972782178324) (lf 1826911) (lf 1826911)) (lf 3211553))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (node (lf 15369412771) (lf 8486484150990983086120) (lf 15369412771) (lf 15369412771)) (node (lf 5973352517) (lf 963886874932985940) (lf 5973352517) (lf 5973352517)) (node (lf 9076870068535266164902) (lf 8560262115688654241824) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5436088337) (lf 12080021515) (lf 5436088337) (lf 5436088337)) (node (lf 129204361732267) (lf 100067638165556) (lf 129204361732267) (lf 129204361732267)) (node (lf 7584096337) (lf 936842189236469802) (lf 7584096337) (lf 7584096337)) (node (lf 131407411994799) (lf 8191291228506517274698) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 87421443301523) (lf 954846691940007960) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466419) (lf 8633995060882726027318) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 8559955859918876213260) (lf 66526963769431) (lf 66526963769431)) (lf 1958079)) (node (node (lf 15944730714125) (lf 963856090218020892) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 117661435084876) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967038111) (lf 8781541973183208931348) (lf 14967038111) (lf 14967038111)) (lf 3178801))) (node (node (node (lf 352267) (lf 3309935) (lf 352267) (lf 352267)) (node (lf 1026919682631073924) (lf 7527082324569524437036) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 99740291179273090748661770) (lf 1053958868554301524) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500738601) (lf 7674638261661448142890) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812127763) (lf 14362402902) (lf 1812127763) (lf 1812127763)) (node (lf 59926672416811) (lf 8043699249423435006004) (lf 59926672416811) (lf 59926672416811)) (node (lf 1744981) (lf 5682263782215928414216) (lf 1744981) (lf 1744981)) (lf 1007735)) (node (node (lf 2214797335) (lf 6346436651858344083484) (lf 2214797335) (lf 2214797335)) (node (lf 11363716799950764785684) (lf 1026920777310273590) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14564376788) (lf 6494019602851450667020) (lf 14564376788) (lf 14564376788)) (lf 3227913)) (node (node (lf 6375612447) (lf 7822194198753371848744) (lf 6375612447) (lf 6375612447)) (node (lf 11732412989545260630046) (lf 119861129461846) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15504023779) (lf 7010555464011580047382) (lf 15504023779) (lf 15504023779)) (lf 3162431)))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 1106053) (lf 1106053)) (node (lf 53328528777233) (lf 8412553059507934543912) (lf 53328528777233) (lf 53328528777233)) (node (lf 46734412128261) (lf 15301804132) (lf 46734412128261) (lf 46734412128261)) (node (lf 61029942616135) (lf 7969714100451206758426) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 253963) (lf 3219847) (lf 253963) (lf 253963)) (node (lf 1384489) (lf 119858310889516) (lf 1384489) (lf 1384489)) (node (lf 114362968260748) (lf 1053962167626055770) (lf 114362968260748) (lf 114362968260748)) (node (lf 131407411962027) (lf 8781587024572645507120) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 86321931657363) (lf 92369177608216) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 1026919678603984948) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 7674611221371986198536) (lf 52232641372183) (lf 52232641372183)) (lf 2023543)) (node (node (lf 720660063086346376) (lf 8043600157037493141532) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 855784546461073558) (lf 8043699252721969889338) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 120410617757850) (lf 8781587004781436207116) (lf 120410617757850) (lf 120410617757850)) (lf 3293463))) (node (node (node (lf 13221568645) (lf 3162463) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 8043699242826365239336) (lf 1466531) (lf 1466531)) (node (lf 126458200121478) (lf 1026932871938179148) (lf 126458200121478) (lf 126458200121478)) (node (lf 128108608413863) (lf 7305793446681575456800) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695903) (lf 83571944194072) (lf 1695903) (lf 1695903)) (node (lf 128104447402121) (lf 963864886311043116) (lf 128104447402121) (lf 128104447402121)) (node (lf 14966989007) (lf 666609718919331852) (lf 14966989007) (lf 14966989007)) (node (lf 7315497005) (lf 8781623064364780814404) (lf 7315497005) (lf 7315497005))) (node (node (lf 6641530511650192507012) (lf 112160387203096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11215841098488869093392) (lf 12214599734) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571270) (lf 5682263784414951669772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1007707)) (node (node (lf 120409073885339) (lf 128653330300956) (lf 120409073885339) (lf 120409073885339)) (node (lf 1405152774043533336) (lf 102262635233338) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 53332690001999) (lf 8781415872393642328084) (lf 53332690001999) (lf 53332690001999)) (lf 3162407))) (node (node (node (lf 2751602697) (lf 3359079) (lf 2751602697) (lf 2751602697)) (node (lf 12148088965) (lf 1026913080728879144) (lf 12148088965) (lf 12148088965)) (node (lf 5973254153) (lf 981901273442500692) (lf 5973254153) (lf 5973254153)) (node (lf 66527500755045) (lf 8560145025396877279270) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879456909) (lf 98963563118603) (lf 11879456909) (lf 11879456909)) (node (lf 102816082649251) (lf 102266661453876) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027423888) (lf 972874284790382640) (lf 14027423888) (lf 14027423888)) (node (lf 16040911023) (lf 8560289163674697580624) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782161559) (lf 963853890657894424) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282405043) (lf 8043735279319965663286) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882073) (lf 7305586270103599759372) (lf 66526426882073) (lf 66526426882073)) (lf 16577716415)) (node (node (lf 85837127663781805736230924) (lf 981870488727535644) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 104466155389082) (lf 126457528238156) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332689952801) (lf 8781623037976501747732) (lf 53332689952801) (lf 53332689952801)) (lf 3391797))) (node (node (node (lf 80999653353768227677749252) (lf 3441009) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 88859811084653856798556166) (lf 100067101294636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509478091) (lf 1026938369496318038) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584161833) (lf 7969885246033140170794) (lf 7584161833) (lf 7584161833))) (node (node (lf 14161191059) (lf 15301927012) (lf 14161191059) (lf 14161191059)) (node (lf 11068532865974057410572) (lf 918833288083767348) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 102762974726248130400632852) (lf 7231799291609604079624) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1007715)) (node (node (lf 5972893719) (lf 8043537106642709839900) (lf 5972893719) (lf 5972893719)) (node (lf 4228309031) (lf 8486529194683838267446) (lf 4228309031) (lf 4228309031)) (node (lf 14564360344) (lf 7231916387398939181068) (lf 14564360344) (lf 14564360344)) (lf 3195149)) (node (node (lf 4228112407) (lf 98967321215016) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309471) (lf 14362214486) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007331) (lf 7231979443291280621590) (lf 15504007331) (lf 15504007331)) (lf 3350935))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 155653) (lf 155653)) (node (lf 12819112095) (lf 100066832859176) (lf 12819112095) (lf 12819112095)) (node (lf 12819292319) (lf 128657491050586) (lf 12819292319) (lf 12819292319)) (node (lf 107598678076773038304280644) (lf 8560172038198548529174) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 112710479126669) (lf 3424627) (lf 112710479126669) (lf 112710479126669)) (node (lf 100617059377319) (lf 8412535047308448284716) (lf 100617059377319) (lf 100617059377319)) (node (lf 128657491853515) (lf 1026938370838528086) (lf 128657491853515) (lf 128657491853515)) (node (lf 128108541542568) (lf 8781587021274110623786) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 14161240211) (lf 983047) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 963869283820683316) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 7674539163777948139528) (lf 119311307415701) (lf 119311307415701)) (lf 2023651)) (node (node (lf 48930482233353) (lf 8412490002516081475612) (lf 48930482233353) (lf 48930482233353)) (node (lf 30239992635415) (lf 100063612108854) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961290) (lf 7674728317161321299980) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211535))) (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (node (lf 88521223381137) (lf 112161460944936) (lf 88521223381137) (lf 88521223381137)) (node (lf 125358554316997) (lf 15704457322) (lf 125358554316997) (lf 125358554316997)) (node (lf 108203214782563847118798918) (lf 8781541976481743814682) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 647199) (lf 3473789) (lf 647199) (lf 647199)) (node (lf 7046766631) (lf 11543642156) (lf 7046766631) (lf 7046766631)) (node (lf 5436465223) (lf 128650914381920) (lf 5436465223) (lf 5436465223)) (node (lf 130857655943338) (lf 8781587032269226901566) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 117110136283283) (lf 7896017195049270280216) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 1053941276905127988) (lf 12819226795) (lf 12819226795)) (node (lf 119311441748167) (lf 7305793433487435923464) (lf 119311441748167) (lf 119311441748167)) (lf 7986798647)) (node (node (lf 972865490711117960) (lf 102265050841116) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 9076653868811560468630) (lf 8634031091878768312378) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 7674521155976508391444) (lf 6241869853) (lf 6241869853)) (lf 3293467))) (node (node (node (lf 13221666949) (lf 3375457) (lf 13221666949) (lf 13221666949)) (node (lf 12013887651) (lf 8043735271623384268840) (lf 12013887651) (lf 12013887651)) (node (lf 4765294601) (lf 1026932873280389196) (lf 4765294601) (lf 4765294601)) (node (lf 135805726941351) (lf 7674737335355692335136) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214731789) (lf 11275395112) (lf 2214731789) (lf 2214731789)) (node (lf 1044931881915957384) (lf 8634103141776224976940) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14966972615) (lf 972865488294707232) (lf 14966972615) (lf 14966972615)) (node (lf 62129856897071) (lf 8191291226307494019142) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 47830836387863) (lf 125354526933016) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318390276241) (lf 12214796342) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798001593970114710) (lf 7010429357724455305228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 892989)) (node (node (lf 981871590655615122) (lf 8043735265026314502172) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 32439015923739) (lf 8634112156672061128762) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913148743045081579550) (lf 7969786154746709934100) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3326247))) (node (node (node (lf 6198790635083801870468) (lf 3391851) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15369347205) (lf 1026913082071089192) (lf 15369347205) (lf 15369347205)) (node (lf 7047159817) (lf 1035944469373648980) (lf 7047159817) (lf 7047159817)) (node (lf 62129454243881) (lf 8560226090190170095654) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11879587985) (lf 963870384875814966) (lf 11879587985) (lf 11879587985)) (node (lf 1053937981860438178) (lf 119858847760436) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14430150867) (lf 972891876976427088) (lf 14430150867) (lf 14430150867)) (lf 62129454063665)) (node (node (lf 7896026202252887867526) (lf 83570937561112) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282388643) (lf 954863184614424630) (lf 12282388643) (lf 12282388643)) (node (lf 5973385241) (lf 7674539165976971395084) (lf 5973385241) (lf 5973385241)) (lf 3219847)) (node (node (lf 87971467575436) (lf 85769960816668) (lf 87971467575436) (lf 87971467575436)) (node (lf 4094124061) (lf 119860995244116) (lf 4094124061) (lf 4094124061)) (node (lf 12986944728738332016672) (lf 8560009908611962896406) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3277113)))) (node (node (node (node (lf 155659) (lf 3457353) (lf 155659) (lf 155659)) (node (lf 14966579355) (lf 8486322021404397453352) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 15435874400) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418583777348) (lf 8781541974282720559126) (lf 13134604257418583777348) (lf 13134604257418583777348))) (node (node (lf 774704907479523460) (lf 3375481) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 127005875298467) (lf 102266124582956) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114947140) (lf 117655798153302) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 59930564976683) (lf 7969849220534656024624) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 29139004497941) (lf 117656804655190) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 981883682330198068) (lf 7449485359) (lf 7449485359)) (node (lf 117112082825364) (lf 7969714090555602108424) (lf 117112082825364) (lf 117112082825364)) (lf 1859763)) (node (node (lf 119307280507029) (lf 7822230220953321111580) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642841255) (lf 119859250413626) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066955) (lf 7674737324360576057356) (lf 122610245066955) (lf 122610245066955)) (lf 3326223))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 88521290514576) (lf 11275075624) (lf 88521290514576) (lf 88521290514576)) (node (lf 1630279) (lf 954875277631717452) (lf 1630279) (lf 1630279)) (node (lf 131407277777123) (lf 7231916398394055458848) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1302673) (lf 819738704125280280) (lf 1302673) (lf 1302673)) (node (lf 57727649128457) (lf 8633995055385167888428) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989323) (lf 1053967664647323748) (lf 6375989323) (lf 6375989323)) (node (lf 7315742797) (lf 8560181070686570725444) (lf 7315742797) (lf 7315742797))) (node (node (lf 99516071190661) (lf 100065759117336) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040583343) (lf 7896044233139708969014) (lf 16040583343) (lf 16040583343)) (node (lf 119311441649815) (lf 7674737322161552801800) (lf 119311441649815) (lf 119311441649815)) (lf 2023607)) (node (node (lf 85231410240267290920763402) (lf 112160655638556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3691323417) (lf 963872582355566650) (lf 3691323417) (lf 3691323417)) (node (lf 6241820749) (lf 7674539170375017906196) (lf 6241820749) (lf 6241820749)) (lf 3490077))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 15369314467) (lf 8412679160297501147176) (lf 15369314467) (lf 15369314467)) (node (lf 7047159879) (lf 1053954470507790412) (lf 7047159879) (lf 7047159879)) (node (lf 9076870068535266394278) (lf 7969930276531855818784) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473609) (lf 11543830572) (lf 3288473609) (lf 3288473609)) (node (lf 90068884478223274941366282) (lf 1053936878321745964) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223437) (lf 792724801734443046) (lf 6510223437) (lf 6510223437)) (node (lf 13503516619794991923246) (lf 8560262136579375169606) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84023517546404981246148614) (lf 10201530392) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 97318457409680) (lf 918834385984782390) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426882133) (lf 7674512144379207122956) (lf 66526426882133) (lf 66526426882133)) (lf 2023647)) (node (node (lf 1286173) (lf 8634031075386093895708) (lf 1286173) (lf 1286173)) (node (lf 94905178115550791936065562) (lf 1053944575440011322) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967070927) (lf 7674737328758622568468) (lf 14967070927) (lf 14967070927)) (lf 3309867))) (node (node (node (lf 756688309946753158) (lf 3162479) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1026915284316078212) (lf 1053934679835361320) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 58829174317131) (lf 1026937271326900308) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584161893) (lf 7010555475006696325162) (lf 7584161893) (lf 7584161893))) (node (node (lf 1204243) (lf 12483354682) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 128654940913716) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 5682227753418909384712) (lf 14430134419) (lf 14430134419)) (lf 13577312604388730732592)) (node (node (lf 18143619768341) (lf 1035911485232824344) (lf 18143619768341) (lf 18143619768341)) (node (lf 6863008549520194945170) (lf 963870383869182006) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769369) (lf 7305631306099873546252) (lf 66526963769369) (lf 66526963769369)) (lf 3482023)) (node (node (lf 2214846491) (lf 6862963506918730334248) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 128657088397396) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 7305676347593705472022) (lf 7181475939) (lf 7181475939)) (lf 3440955)))) (node (node (node (node (lf 548883) (lf 3342667) (lf 548883) (lf 548883)) (node (lf 1318945) (lf 7822257249148155150376) (lf 1318945) (lf 1318945)) (node (lf 6778626117) (lf 126459138850916) (lf 6778626117) (lf 6778626117)) (node (lf 15638241477) (lf 7231844337501482516506) (lf 15638241477) (lf 15638241477))) (node (node (lf 253969) (lf 3473785) (lf 253969) (lf 253969)) (node (lf 8486322021408760414342) (lf 112161729380396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724082829) (lf 1026940569861783642) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288176133265261609002) (lf 7969885249331675054128) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 46732801122309) (lf 8053981195) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228243495) (lf 98964100350004) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 7305658325498614562824) (lf 48934106488855) (lf 48934106488855)) (lf 958565)) (node (node (lf 119307817394325) (lf 7527091322972686172188) (lf 119307817394325) (lf 119307817394325)) (node (lf 135802505322663) (lf 128655343566906) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489244874) (lf 7674755338759085572108) (lf 122060489244874) (lf 122060489244874)) (lf 3211543))) (node (node (node (lf 9463472261) (lf 3440987) (lf 9463472261) (lf 9463472261)) (node (lf 2886000675) (lf 11275206696) (lf 2886000675) (lf 2886000675)) (node (lf 127008023109831) (lf 963882478497087564) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777095) (lf 7231979448788838760480) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1433735) (lf 954846692946640920) (lf 1433735) (lf 1433735)) (node (lf 15637749927) (lf 8043735273822407524396) (lf 15637749927) (lf 15637749927)) (node (lf 7449862223) (lf 126451891175526) (lf 7449862223) (lf 7449862223)) (node (lf 7584194605) (lf 8781587035567761784900) (lf 7584194605) (lf 7584194605))) (node (node (lf 117108525670533) (lf 102264782405656) (lf 117108525670533) (lf 117108525670533)) (node (lf 62125695688745) (lf 116560447045686) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804653068487) (lf 8560226073697495678984) (lf 135804653068487) (lf 135804653068487)) (lf 8121032793)) (node (node (lf 120407194837147) (lf 10469769244) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120606761) (lf 8634058113476532584506) (lf 8120606761) (lf 8120606761)) (node (lf 53332690034775) (lf 6494019607249497178132) (lf 53332690034775) (lf 53332690034775)) (lf 3244321))) (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (node (lf 12148121769) (lf 8634058103580927934504) (lf 12148121769) (lf 12148121769)) (node (lf 7047094341) (lf 8412679184486756958292) (lf 7047094341) (lf 7047094341)) (node (lf 9076870067985174806694) (lf 8781623044573571514400) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436219409) (lf 981883683873701940) (lf 5436219409) (lf 5436219409)) (node (lf 102815948431523) (lf 7896026217641687826484) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027440332) (lf 936845487368699952) (lf 14027440332) (lf 14027440332)) (node (lf 16040943823) (lf 8781587038866296668234) (lf 16040943823) (lf 16040943823))) (node (node (lf 100615582834835) (lf 963853889584152600) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691421747) (lf 918834387058524214) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348761) (lf 8781316788803793485836) (lf 53332287348761) (lf 53332287348761)) (lf 1827007)) (node (node (lf 18143888187405) (lf 981870487116922908) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 119860458373196) (lf 102816351084699) (lf 102816351084699)) (node (lf 1004422578034032798) (lf 7969930269934786052116) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244337))) (node (node (node (lf 614411) (lf 3342703) (lf 614411) (lf 614411)) (node (lf 1368103) (lf 8633886968994110799916) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 1053958869091172436) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7047258153) (lf 7969786166841337839658) (lf 7047258153) (lf 7047258153))) (node (node (lf 10134659219) (lf 14630838362) (lf 10134659219) (lf 10134659219)) (node (lf 33538393350157) (lf 918833286473154612) (lf 33538393350157) (lf 33538393350157)) (node (lf 46734814781461) (lf 5903624711100845686792) (lf 46734814781461) (lf 46734814781461)) (lf 974947)) (node (node (lf 48930482233367) (lf 6862945485923151052828) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148170901) (lf 1053942375477149750) (lf 12148170901) (lf 12148170901)) (node (lf 119311374647448) (lf 7305676342096147333132) (lf 119311374647448) (lf 119311374647448)) (lf 3260681)) (node (node (lf 2080595991) (lf 7895981175048344272936) (lf 2080595991) (lf 2080595991)) (node (lf 1432179320012783646) (lf 14362083414) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15772459235) (lf 7305703369191469744150) (lf 15772459235) (lf 15772459235)) (lf 3244351)))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1204357) (lf 1204357)) (node (lf 10625473221738958618640) (lf 8486340035802906968104) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125908377247941) (lf 128658296356966) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616103) (lf 6494019610548032061466) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 385035) (lf 3375485) (lf 385035) (lf 385035)) (node (lf 3288670247) (lf 11543511084) (lf 3288670247) (lf 3288670247)) (node (lf 112713499443340) (lf 119854821408858) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407411765419) (lf 8560262124484747264048) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 99516071190675) (lf 756688308335345688) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 1026919679140855860) (lf 11879702695) (lf 11879702695)) (node (lf 65426780905495) (lf 7231916385199915925512) (lf 65426780905495) (lf 65426780905495)) (lf 8121147495)) (node (node (lf 7969714099905612644488) (lf 819740900531290140) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1107989974220161190) (lf 918836586618650682) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 999919527894007962) (lf 8781623033578455236620) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326231))) (node (node (node (lf 10000375941) (lf 3211615) (lf 10000375941) (lf 10000375941)) (node (lf 1859747) (lf 918826689403387944) (lf 1859747) (lf 1859747)) (node (lf 1035945575865442438) (lf 1035940071327137868) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407143526599) (lf 7674728328156437577760) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695919) (lf 83569326358539) (lf 1695919) (lf 1695919)) (node (lf 11879653513) (lf 981879283209945132) (lf 11879653513) (lf 11879653513)) (node (lf 16040730831) (lf 720652914045222924) (lf 16040730831) (lf 16040730831)) (node (lf 1957999) (lf 8560289157077627813956) (lf 1957999) (lf 1957999))) (node (node (lf 7822122132367603810436) (lf 116558433779736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91882494582086001678942224) (lf 125356540198966) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8191327264458147414166) (lf 5903624713299868942348) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007675)) (node (node (lf 102815008776339) (lf 10469900316) (lf 102815008776339) (lf 102815008776339)) (node (lf 1405189058061467672) (lf 8486529196882861523002) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 53332690001951) (lf 7010555462912068419604) (lf 53332690001951) (lf 53332690001951)) (lf 3211559))) (node (node (node (lf 2751668233) (lf 3408231) (lf 2751668233) (lf 2751668233)) (node (lf 15369412777) (lf 92367030583336) (lf 15369412777) (lf 15369412777)) (node (lf 7046995977) (lf 8486484175180238897236) (lf 7046995977) (lf 7046995977)) (node (lf 7047274597) (lf 7305793449980110340134) (lf 7047274597) (lf 7047274597))) (node (node (lf 14026940557) (lf 98965107179572) (lf 14026940557) (lf 14026940557)) (node (lf 129204361715875) (lf 837768494790950964) (lf 129204361715875) (lf 129204361715875)) (node (lf 1728595) (lf 1044931878425788464) (lf 1728595) (lf 1728595)) (node (lf 1076488969238724782) (lf 8781695128555888640080) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 100615985488019) (lf 963853891194765336) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550840499) (lf 954863183003811894) (lf 12550840499) (lf 12550840499)) (node (lf 6510288981) (lf 7674521151578461880332) (lf 6510288981) (lf 6510288981)) (lf 16040845503)) (node (node (lf 88521223397517) (lf 1026906483659112476) (lf 88521223397517) (lf 88521223397517)) (node (lf 102816283967642) (lf 128656551526476) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332287299617) (lf 7231844335302459260950) (lf 53332287299617) (lf 53332287299617)) (lf 3424565))) (node (node (node (lf 81000833945388945089052676) (lf 3457393) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88859811120685952419553286) (lf 7527091331768779194412) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129207314784459) (lf 117655261151318) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121032745) (lf 8781541985277836836906) (lf 8121032745) (lf 8121032745))) (node (node (lf 10403111059) (lf 15436144742) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 954862083492184116) (lf 11879686315) (lf 11879686315)) (node (lf 102762974726246480931749908) (lf 7674521149379438624776) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1007699)) (node (node (lf 18143619751945) (lf 756690505747988508) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228309015) (lf 8634103147273783115830) (lf 4228309015) (lf 4228309015)) (node (lf 1794139) (lf 7305703363693911605260) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 6375596055) (lf 8486313014205142695976) (lf 6375596055) (lf 6375596055)) (node (lf 12819325111) (lf 14362280022) (lf 12819325111) (lf 12819325111)) (node (lf 15772442787) (lf 7674701301061115166742) (lf 15772442787) (lf 15772442787)) (lf 3547567))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 286725) (lf 286725)) (node (lf 14966595743) (lf 7822239234749645635624) (lf 14966595743) (lf 14966595743)) (node (lf 860289795624386718) (lf 14630649946) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13134604257418583777378) (lf 8781532967083465801750) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 95118293049477) (lf 3473779) (lf 95118293049477) (lf 95118293049477)) (node (lf 127005338443943) (lf 8633895976193365557292) (lf 127005338443943) (lf 127005338443943)) (node (lf 128657491869899) (lf 8634112172065223917654) (lf 128657491869899) (lf 128657491869899)) (node (lf 15638249640) (lf 8560262121186212380714) (lf 15638249640) (lf 15638249640))) (node (node (lf 7748434236364146507923) (lf 1106040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 963869284357554228) (lf 3288719403) (lf 3288719403)) (node (lf 118761551708356) (lf 7231844327605877866504) (lf 118761551708356) (lf 118761551708356)) (lf 2023635)) (node (node (lf 5972959257) (lf 8633850931400998748188) (lf 5972959257) (lf 5972959257)) (node (lf 34638307581975) (lf 112162668904506) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961242) (lf 7969876222341210996748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244303))) (node (node (node (lf 89070240841860) (lf 3490133) (lf 89070240841860) (lf 89070240841860)) (node (lf 725166411895472272) (lf 116559507521576) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 116561924366468) (lf 983152) (lf 116561924366468) (lf 116561924366468)) (node (lf 108203214782563847118798886) (lf 6494019613846566944800) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647215) (lf 3506557) (lf 647215) (lf 647215)) (node (lf 57727112241161) (lf 11543707692) (lf 57727112241161) (lf 57727112241161)) (node (lf 6376005711) (lf 8053981280) (lf 6376005711) (lf 6376005711)) (node (lf 129207784521898) (lf 8781623061066245931070) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 86321931657349) (lf 810731502253277208) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040452267) (lf 98964100481076) (lf 16040452267) (lf 16040452267)) (node (lf 122610110881991) (lf 7674728314962298044424) (lf 122610110881991) (lf 122610110881991)) (lf 7986667575)) (node (node (lf 1269787) (lf 8412553052910864777244) (lf 1269787) (lf 1269787)) (node (lf 3691421737) (lf 954865383637680186) (lf 3691421737) (lf 3691421737)) (node (lf 6510321749) (lf 8781325800401094754324) (lf 6510321749) (lf 6510321749)) (lf 3326235))) (node (node (node (lf 1613957) (lf 3408225) (lf 1613957) (lf 1613957)) (node (lf 15235113123) (lf 954855486422417448) (lf 15235113123) (lf 15235113123)) (node (lf 5973352519) (lf 8634112166567665778764) (lf 5973352519) (lf 5973352519)) (node (lf 131407143297191) (lf 7969885240535582031904) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473613) (lf 11274616843) (lf 3288473613) (lf 3288473613)) (node (lf 1400875) (lf 1026915280557473836) (lf 1400875) (lf 1400875)) (node (lf 16040714439) (lf 972865488697360416) (lf 16040714439) (lf 16040714439)) (node (lf 110620845065368920025317422) (lf 8560226107782356140102) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47832447000599) (lf 126454038577176) (lf 47832447000599) (lf 47832447000599)) (node (lf 797232803100295312) (lf 7822338321638029361206) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1777753) (lf 7231790286609372577804) (lf 1777753) (lf 1777753)) (lf 761917)) (node (node (lf 981886983952629915) (lf 954848889352650780) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 94905178124558541550665770) (lf 1035930176393625658) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245099727) (lf 8781442893991406600212) (lf 122610245099727) (lf 122610245099727)) (lf 3162411))) (node (node (node (lf 684626317392527492) (lf 3441003) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15369412741) (lf 1035920280788975656) (lf 15369412741) (lf 15369412741)) (node (lf 12101532535098593296452) (lf 1053958868151566420) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 8121032807) (lf 8781587019075087368230) (lf 8121032807) (lf 8121032807))) (node (node (lf 14027071633) (lf 100064618610742) (lf 14027071633) (lf 14027071633)) (node (lf 1053944579064430763) (lf 12080382004) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14698586323) (lf 1044949471014486096) (lf 14698586323) (lf 14698586323)) (lf 13577312605488510992464)) (node (node (lf 7896026205551489900678) (lf 8634103130781108699160) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282388627) (lf 963870382258569270) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865689) (lf 7969687071156861091852) (lf 66526426865689) (lf 66526426865689)) (lf 3252619)) (node (node (lf 86321998758028) (lf 1026906485001322524) (lf 86321998758028) (lf 86321998758028)) (node (lf 4094074925) (lf 14227865684) (lf 4094074925) (lf 4094074925)) (node (lf 12986944727638820388896) (lf 8781370837496880168982) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3309881)))) (node (node (node (node (lf 286731) (lf 3490121) (lf 286731) (lf 286731)) (node (lf 12819095703) (lf 819747499211669544) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 15704342624) (lf 1613893) (lf 1613893)) (node (lf 128108474425541) (lf 8781587010278994346006) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 918820095555379332) (lf 3408249) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 127005875364007) (lf 8412553061706957799468) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114947084) (lf 1053962166686449754) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 61030076604459) (lf 7674728336952530599984) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46731190542357) (lf 117656804851798) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 981883682867068980) (lf 3154468903) (lf 3154468903)) (node (lf 118761551593620) (lf 8560009900915381501960) (lf 118761551593620) (lf 118761551593620)) (lf 1728691)) (node (node (lf 88520954929289) (lf 810733701276532764) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642841239) (lf 12483035194) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 7969885229540465754124) (lf 122610245066907) (lf 122610245066907)) (lf 3195157))) (node (node (node (lf 4630585349) (lf 3490135) (lf 4630585349) (lf 4630585349)) (node (lf 88521290481808) (lf 125355600674856) (lf 88521290481808) (lf 88521290481808)) (node (lf 5839118407) (lf 8486457149184428113996) (lf 5839118407) (lf 5839118407)) (node (lf 128108608643271) (lf 7305703374689027883040) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1433745) (lf 10200743943) (lf 1433745) (lf 1433745)) (node (lf 7046766601) (lf 918828889500385324) (lf 7046766601) (lf 7046766601)) (node (lf 7449731147) (lf 1053967665184194660) (lf 7449731147) (lf 7449731147)) (node (lf 7315742765) (lf 8781541999571487998020) (lf 7315742765) (lf 7315742765))) (node (node (lf 117108257235077) (lf 819738701508034584) (lf 117108257235077) (lf 117108257235077)) (node (lf 8781505959783715651750) (lf 837769592691966006) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976631495) (lf 7969885227341442498568) (lf 122609976631495) (lf 122609976631495)) (lf 16577781975)) (node (node (lf 85232590831888008332066826) (lf 116558702215196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120623145) (lf 963872582892437562) (lf 8120623145) (lf 8120623145)) (node (lf 6241820701) (lf 7231844334202947633172) (lf 6241820701) (lf 6241820701)) (lf 3522845))) (node (node (node (lf 581639) (lf 3375461) (lf 581639) (lf 581639)) (node (lf 12148121763) (lf 963862687287787560) (lf 12148121763) (lf 12148121763)) (node (lf 5973270537) (lf 1053954471044661324) (lf 5973270537) (lf 5973270537)) (node (lf 8781695141208057757862) (lf 8191291205416773091360) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5435957257) (lf 12080021511) (lf 5435957257) (lf 5435957257)) (node (lf 90068884532267569981440010) (lf 1053936878858616876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7583965261) (lf 936839990213214246) (lf 7583965261) (lf 7583965261)) (node (lf 16040943847) (lf 8781623065464292442182) (lf 16040943847) (lf 16040943847))) (node (node (lf 84023517546408279848181766) (lf 918817894920978456) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 97318457376912) (lf 8412634131997808754742) (lf 97318457376912) (lf 97318457376912)) (node (lf 48934106603545) (lf 7969660049559096819724) (lf 48934106603545) (lf 48934106603545)) (lf 2023615)) (node (node (lf 18143888236565) (lf 954848890963263516) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276715) (lf 102262635364410) (lf 105015911276715) (lf 105015911276715)) (node (lf 14967070879) (lf 7969885233938512265236) (lf 14967070879) (lf 14967070879)) (lf 3391789))) (node (node (node (lf 106507) (lf 3260783) (lf 106507) (lf 106507)) (node (lf 1026919682362589316) (lf 92367030714408) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 58829979623499) (lf 8634112170965712289876) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454227497) (lf 7231916403891613597738) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1543675923) (lf 13691314252) (lf 1543675923) (lf 1543675923)) (node (lf 33538393350187) (lf 12080513076) (lf 33538393350187) (lf 33538393350187)) (node (lf 14698569875) (lf 5903588682303826657288) (lf 14698569875) (lf 14698569875)) (lf 958563)) (node (node (lf 1677910037) (lf 1053925883205468184) (lf 1677910037) (lf 1677910037)) (node (lf 1482805) (lf 981884780768084022) (lf 1482805) (lf 1482805)) (node (lf 8120901657) (lf 7674566187574735667212) (lf 8120901657) (lf 8120901657)) (lf 3514795)) (node (node (lf 2214846487) (lf 94569274638376) (lf 2214846487) (lf 2214846487)) (node (lf 34638576148527) (lf 14227996756) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181492323) (lf 7674611229068567592982) (lf 7181492323) (lf 7181492323)) (lf 3506491)))) (node (node (node (node (lf 548899) (lf 3391821) (lf 548899) (lf 548899)) (node (lf 53328528793629) (lf 8043618178033072422952) (lf 53328528793629) (lf 53328528793629)) (node (lf 6778691653) (lf 128658162139236) (lf 6778691653) (lf 6778691653)) (node (lf 127558718603460) (lf 7305631313796454940698) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 385041) (lf 3506553) (lf 385041) (lf 385041)) (node (lf 8486322024707362447494) (lf 116559775957036) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 112713566560397) (lf 8634112174264247173210) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288167125515646877738) (lf 8781541988576371720240) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 83417800140907063963435012) (lf 85772107743256) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468967) (lf 8486529193584326639668) (lf 7449468967) (lf 7449468967)) (node (lf 52232641470535) (lf 7674593206973476683784) (lf 52232641470535) (lf 52232641470535)) (lf 958549)) (node (node (lf 119307280490633) (lf 7822239228152575868956) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802505322647) (lf 12483166266) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489244826) (lf 7969930265536739541004) (lf 122060489244826) (lf 122060489244826)) (lf 3227927))) (node (node (node (lf 10000343173) (lf 3473755) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 11275272232) (lf 1368227) (lf 1368227)) (node (lf 117661570228358) (lf 981896875395989580) (lf 117661570228358) (lf 117661570228358)) (node (lf 131407277777063) (lf 7305766425083811184672) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695879) (lf 963853892201398296) (lf 1695879) (lf 1695879)) (node (lf 97318121824393) (lf 954857685445673004) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027448523) (lf 128650914431082) (lf 14027448523) (lf 14027448523)) (node (lf 7315693645) (lf 8191327254005001420868) (lf 7315693645) (lf 7315693645))) (node (node (lf 117110136348821) (lf 8043618169236979400728) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695672361) (lf 117659958689846) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609976533143) (lf 8560262102494514708488) (lf 122609976533143) (lf 122609976533143)) (lf 13872496543863466164312)) (node (node (lf 102814874558611) (lf 125354795368476) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120606745) (lf 981886981401952314) (lf 8120606745) (lf 8120606745)) (node (lf 53332690034767) (lf 7305676346494193844244) (lf 53332690034767) (lf 53332690034767)) (lf 3277089))) (node (node (node (lf 1630343) (lf 3506533) (lf 1630343) (lf 1630343)) (node (lf 11611218053) (lf 981877085260431400) (lf 11611218053) (lf 11611218053)) (node (lf 5436383241) (lf 963886876006727764) (lf 5436383241) (lf 5436383241)) (node (lf 1908841) (lf 7674611237864660615206) (lf 1908841) (lf 1908841))) (node (node (lf 9731940489) (lf 98965106982964) (lf 9731940489) (lf 9731940489)) (node (lf 129204227498147) (lf 819754094670823476) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912791199888) (lf 936845487771353136) (lf 114912791199888) (lf 114912791199888)) (node (lf 16040943791) (lf 8560262142076933308496) (lf 16040943791) (lf 16040943791))) (node (node (lf 118207768879251) (lf 8412679151501408124952) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959857203) (lf 918834387595395126) (lf 3959857203) (lf 3959857203)) (node (lf 8120901719) (lf 5903633720499123699724) (lf 8120901719) (lf 8120901719)) (lf 16577847519)) (node (node (lf 85837127663781805736280084) (lf 8634058096983858167836) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 104466155454634) (lf 13690994764) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332690018385) (lf 8560226080294565445652) (lf 53332690018385) (lf 53332690018385)) (lf 3260721))) (node (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (node (lf 56628540153895) (lf 810742498443296812) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 116556286525524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121098345) (lf 7674728333653995716650) (lf 8121098345) (lf 8121098345))) (node (node (lf 10403094675) (lf 786439) (lf 10403094675) (lf 10403094675)) (node (lf 11068532865974057410602) (lf 8633995059783214399540) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 51132995510293) (lf 7969660047360073564168) (lf 51132995510293) (lf 51132995510293)) (lf 974931)) (node (node (lf 1677910025) (lf 92369446043676) (lf 1677910025) (lf 1677910025)) (node (lf 12148162708) (lf 100063075106870) (lf 12148162708) (lf 12148162708)) (node (lf 119311374647448) (lf 8781415867995595816972) (lf 119311374647448) (lf 119311374647448)) (lf 3293449)) (node (node (lf 4228112411) (lf 8412490009113151242280) (lf 4228112411) (lf 4228112411)) (node (lf 1432179319744348190) (lf 125358687682646) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15369789603) (lf 7969786155846221561878) (lf 15369789603) (lf 15369789603)) (lf 3277119)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 8633913988392851816488) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747289221) (lf 15435956326) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 7674701303260138422298) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647179) (lf 3391869) (lf 647179) (lf 647179)) (node (lf 26940786663433) (lf 125355869110316) (lf 26940786663433) (lf 26940786663433)) (node (lf 114362968211596) (lf 125351842578528) (lf 114362968211596) (lf 114362968211596)) (node (lf 129207851638955) (lf 8781623053369664536624) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117108257235091) (lf 94568200896536) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 1035926877858742324) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151174) (lf 7305703361494888349704) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121147479)) (node (node (lf 972865490711134356) (lf 8412535038512355262492) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1107989974220161174) (lf 7896161328929044070458) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321755) (lf 5903633724897170210836) (lf 6510321755) (lf 6510321755)) (lf 3162395))) (node (node (node (lf 1155205) (lf 3277151) (lf 1155205) (lf 1155205)) (node (lf 11476983971) (lf 918826690477129768) (lf 11476983971) (lf 11476983971)) (node (lf 5436399685) (lf 1053954470105055308) (lf 5436399685) (lf 5436399685)) (node (lf 131407143526567) (lf 7969876233336327274528) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 927837191354318982) (lf 10470088732) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15637815465) (lf 981879284820557868) (lf 15637815465) (lf 15637815465)) (node (lf 13893198023) (lf 720652914447876108) (lf 13893198023) (lf 13893198023)) (node (lf 62129856929895) (lf 7674755370644922777670) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7822230218758660702340) (lf 117657945423896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11216124826914795126800) (lf 126456051843126) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076798002144061571222) (lf 6124985642184786214924) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1007725)) (node (node (lf 120409073901723) (lf 10469965852) (lf 120409073901723) (lf 120409073901723)) (node (lf 1531963) (lf 8634103149472806371386) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 7231916391796985692180) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227943))) (node (node (node (lf 79790579942186610048679940) (lf 3424615) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15369314437) (lf 8486529186987256873000) (lf 15369314437) (lf 15369314437)) (node (lf 7047159889) (lf 8634058127770183745620) (lf 7047159889) (lf 7047159889)) (node (lf 57731273498665) (lf 7674728331454972461094) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10805715081) (lf 12214255623) (lf 10805715081) (lf 10805715081)) (node (lf 129205167055019) (lf 112162266251316) (lf 129205167055019) (lf 129205167055019)) (node (lf 5839167571) (lf 1044931878828441648) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 8781650096957661364312) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782145171) (lf 981868289704280088) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170915) (lf 8412670160794827784246) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 8781325796003048243212) (lf 66526963769429) (lf 66526963769429)) (lf 135255903944894)) (node (node (lf 86322065875085) (lf 1035913683048071196) (lf 86322065875085) (lf 86322065875085)) (node (lf 855786745484361882) (lf 13691125836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12986944728738600517712) (lf 7305631311597431685142) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506485))) (node (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88859811120685952352403462) (lf 7822239236948668891180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 117655798022230) (lf 129207314800843) (lf 129207314800843)) (node (lf 128108608659625) (lf 7674755355251759988778) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 12013723795) (lf 15435874315) (lf 12013723795) (lf 12013723795)) (node (lf 11611234445) (lf 954862084565925940) (lf 11611234445) (lf 11611234445)) (node (lf 102762974726248130400518164) (lf 7969669054559328321544) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 811091)) (node (node (lf 2214797333) (lf 8412471988117571960860) (lf 2214797333) (lf 2214797333)) (node (lf 3691307031) (lf 1026920778652483638) (lf 3691307031) (lf 3691307031)) (node (lf 51133398212635) (lf 7969786150348663422988) (lf 51133398212635) (lf 51133398212635)) (lf 3260685)) (node (node (lf 6375858207) (lf 810740299420041256) (lf 6375858207) (lf 6375858207)) (node (lf 12819325103) (lf 14630518874) (lf 12819325103) (lf 12819325103)) (node (lf 1053968771944571042) (lf 7305793441184017317910) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p37221 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc80245178a32145c78548018f42200281dc0492075405e80b8220a0a310341c54fdf9fbe02a2827c30f1f794136074904a91372004408c89b1021412e18d80bea0930dec13f4fe181523f840a5504780aa0c7405f504383ee01c48215045870e3f2a821c0f320830e1c802503f81620d3a81ec02b00fd40ee14f83411eae3ef27e1cfc301511e363c680a8a07301240b8814a87171a3c23b438387160e0c785501982e2406281bc7830151400e05487831132400a81ac27304f540ce0bb8fca9f9b3f34054503182e2032c14f83091f9540be05680b9069d3f2e0248feb10821f0c13c8013000e3f2a7f5c0490eee1e6c7f54fdf9fbe09f2816c0a907ee3f363c487f790e21fda3b2c0a91f9a08823b1c2ed068d006600c80a90eca1d8a3e6c8410f9940ae05e84d8a053014c108852902c520263fd8808a04f21043d24ff99ff202a2812c03f05fe408e11c82688f0b1e14054502187861da6054876903594026804821ca03f08dc134501d8ee61df2165c3c30595406e2cf84e30b6a161a7aac0551ea91fae45087eaa033012406581ef043a052480bcfe50f69405618e82909f631d2444788a1113d1dbe3b788269eab0c747d84833914220ca448c89311211e2e3c580a89043228441047c78f8e3d5419d5013850a0e720f0c0d903c1404625e80bea01f00dc0354ff781ae3fda3e4c0a90eca1f227afc0391ebd403611a862304fd402e44587bea0131ed43b9c88b0ee5401e0b8821ca00b012c0548fe102a1400e3e98340a003035405447e991561fa27ffc0e7045d1dee44d877a867b3ee419e4f0b8e061d2478588829ffb181c7e2c7031f8a213a7fdc89b0f913f7e7ef87be9fe301347f84ff98f0622643bc4ff7806a02327fac7870151200e44588029fe71f0c42088069fe308d413d4fef881a146c2194fed82ee3eda78ec0f31f8d1d9e01c8f1c8ec3012c06682a902ee02a43c187870ec21d9c3b887971fd7017c00281489e5300e47944fb59f6a02a27f4c4b7017d3f9e7f080a89f8f3f1c0544fe591161e5a7f1c0d11f753f863cb8fdf91161e1a7e3c7891e9a05227dac78b0fb30cfc3b5c76b0fb107860f08fb48f2722643c94fb780be02a47db87708f4721c43d147bb9f8e1eea7eec1f50291019e02880669fb722643dd406580a201923d0c89b0f411ffe44c87fe9fb302a43b4c7a10ecb226c3c2400b835e1e843d187650ed21e1440980a9001611c27ebc7610f62087a7eac073060e3f4e0688fce9f873f0c3c54fd1809a0a7413c821d0f7622643d84fcf843a02a47e6cfb70f611e663cc88710f813f2e0a4805f1f931e4c7e3c8990ee11e3e44d878e9f8b22ac4414fc384f23f063b587c29f7f3d742a2486591422192139c7c301521dac3c5426b84d6007c1394fbd846a09e27ddc33b1f7302a43e98fb791321e0a7dac03d01193ece02a83291f6308dc148406b80a201aa43ec055065208dc149476d8eda21f27d7c03b1e393eb626584989f5715a426986771ed93ea612082430e211dbe3b788969f4f056c1d04fa5810a127a7d1c71d0cce1cda0ebc1a903ad1f6e45087da9f4304a47ce4f9f8e4610c428f4f9d86b60dda7c8c7490bc63e4444f4f9b9e86009a7ccc03f04d93e5e0948f929f2b04dc2844f9386ba0dda7c8c8a1108d3e3e1128f8d8256078a7c5c4e50ae23e2609585089f0f0d747c2c13106ed221644287028f531ea4411c89310453e0e08187108fdf20e442687ee9f03207c418c8ab10613dfe381883511262212415c8ab10553df61ec83db06d20b923eec8930fb93dee01285fe9ef3091c19382e49eef1c9c2aa81470a413dd619282e29ee70c8c1724f71883a12627b7c47d09313db639b85df09b72244449884889ab135405884da9ed71c5c2a584df09f13da600e8426847708ec11c83dc9ecf0f641ee82391ecb0c941724f638a6e14bc0834f6180a2038415e80649ebf0144160806a9ebb12fc2434f5b9eb634cc2248d2e9eb73d4c69a844d1a593d6619e8f578f763d5644c87d2845302c405d82289ea7117c2238d309ea3015c21c872f086d3d3e4028f4d90e21e6231cc4390c5f18bc31c87109e9702dc0134f498d623d1e38a860d1e8b1d24429889311453d0e11d823d0e2114f6397853d1e83015c25f84389e7f015c25f84369e7b13042434f3b899202fa79cc0fb09e13cde382870b0a7d3cd610385d49e67037c028819900cd20ee44c883a9e6303d409e4231815602cc116422b846202b41154f2f89761362796c34f017208b2795c05101c20af40344f2980a20b040344f27823a093c0134f258e521a02791c4bf0901150e2a187070a793c8625c8f1f80ae10e278ec05101c601a278dc05101c6019a78cc493096e120278bc4b9086d3c562768f1384ce094c0134f118b461cec23786ad1e1f1614786c74910623c2e455889c9e1308fc1714f07911e214645088509e0b1d243e8887f11493c0e38787070412082c1cf4f018e76168c237858a9dff191c77a4efd8b3e161a77dc0fb020a078a77cc1050389315e62b8c690a9a31f262bc5530abe315a77bc4e9004d3bd611f832305313bce2cf873b0b6a138c2c24ef18aa213347704eef8d6616a42464eed8aae15a45fa4ee79dce0ebc775cb371dd3154c59d4ee79452154c5164ee597fa154460947378e261cda771c4cf09a63102770c43108cd) (ReplayFast.packedGroup 6 0x143287ec5f7004d43ee431889ca1f3157c27d84f90212103c0f4849f042a132c2f350f789ce165286fc5a121bd43d616c86a2a1e343c444e50f3913a0d5c878c7e907993ec67d88736a1df0b641eb50ed903620da875c35d07ad43a61ab83cca1cf08e417250e580ea01bc268848ea1c71d6c1ec50e18bda1a5a86fc4e10b151eae40d87aaa1bb1cac3af4807809a201c4018fc11fea436e007827a910f21844434d79861a0c646bc4ea59d360c2c75250d9840e039c3cb4f4f8096146c4548f4f02a1435e018804b018a43540b687798f261de286ac1d500f5434e18583f2a1a317e43504fcd86163f322e3c5c7219f13ac2ca50cd841203f40e1509386fa052210fc07b2126087a85bc0e1007642da865c1f12011432630a8428a18f05840b4852903494316135826d06be0dda861c1c3038e04142ca4fc380e2013418a81f71f85430628885c28c8717f4013463d8c7a190c38850bf8bfe1c4285ec38720d94086039831120411f26039831107861f2285dc4e50a0d42e643988350b0942de1618068a16b13842c250b381d20d3a858c4c5087942be253884ca15b17d430b50ab8ff20fda854c59f1111429e14d806887eb1fdc1fa50a586f6413a82fc05320bd428e2be81b0a1430f0c0fb81ac8eff01ec3bf909f8f6e087284ec31f04263fe23bec2130ef9426e07a8168a1331db44435097808e109a832c20f00a6419284ac6191e3d424e3bd87b29e7700e4034438f872e0e3c38847918612187437086c68efb0cb479d411780f6045c3c8877ca1231e6413e508f8dc61b22846c4c5086d41d683a904ea1170d5c1e35089891601f2843c537086d42162938436a1073d0c1364f59861218743708f5904f5420628d8150a0ff04841258026a0fb08ec134507b86f2101a83ccf4304e141de2638f1ea0eb1f043f283baa0e70cb4838c4c7017d41be7a2860a8f8f08d403987c6a0af18542155051905e1c0a821c0d700d11e7e07981ed0efa1de47f2879f029206b41bc83bf080d40f60c0805ea077017c7e48fdca073229442585dea06f0ef43308f2ca06b207445250318072019a1d1c1711fb90e6e1cd87090745403639a83bc9fdf1fdc836478780aa1e1a7e8c0d11fa1002e03a800a8f8f0c1c3e3407f80de01fa7efc04d20693d6e0268fde8c73015c31c4f53861240ea29ec53d0a7d3c9e0968f26859701cc1654f2d86160d021c5c07507153bf603a90509ddf12d42e24ee5862a410a455c04f201922a62568fee914f195c7ad48a181ca3cb244fceed1dc905b60f7816c9133015c82b489383de40e2445c1ef20612216037903c910711847a9405f8092017a34bc7390d2d1a5639c86948d271ce434945898e7616222c2c73b0b09182638a86088c171c5430541ad80e206b213cc04d04f10b3603982cc835f01c40d741b180e206c203dc06f00f511ce03a84728867013c219427f809a09fa13dc04d04f509f6026827c82a3012c0a8414b8096052a0a6c04b0299053e025814e8293012c0a4447180ea11c223ac07508e901f6037807c90ff134477743738e320dca27fc71709fd13f638b84fc89f71c5c27d42cf80e60b3a23bc07508ed0f1e39e83c68b171cec2c545878e76161a43ac73b1df90f3639e83cc87971cf41e543c98e7a0f2227cc71709f1183638a860c8c0b1c5430246078e2a181a439c8931109217e449885e905b224c41648539126214a436c8a1113d205e45088168f9f22843e747e391161f8a3c8c88b0f21213644c90368ffb226443647f18ffa1fc23f0c7fd0fc11ebe3fe87ae909721344254839909a20e2417c84d105d209e4268826903b213440e480f909a203a3d6c84d0f5921a643f886890c321fc430481b90fe206a406c87f1019215643f885490e322ac44148639156218a42dc8ab10b51fee3fd887490871fec4214841908221ca3f3c8410fcd20fe438883e8fcb21c43f247b790e21eda3a4c8a90e9122964538748913f227c3a4489d913a1d22451c8a50e91222645187488e0722243814887910e1c0a441c8830e0540260658049201141b61e181f706220fca827c04d209d3f76079804b1fb941ae06b803500c9405602a9014a0371cec80d4f1780ae3c5a834c0e71e5d3bfe02a8efe85230154148429980aa0a6214ac05505290a4e02a8292852f015414b416180a605820b3c05302cd05a6029816880db0144036416580a605920b1c05302c510ee02b843a886f015c21b506781c63ca2799c03b1e653bd602a8ef4a0cb0cb48085009a012017a3e3c7c705991fce44c87f307ed1f4643f87d0a0c717d4353503381a20cea813c37b0f7d10e601084389f9b3f341fc443d80ae10f27ebc29f1fad40067f287f48ff321043fc4fd7819a40ca3dfc315009a1efa3e1d0270f853ef61bf8fca8f7f07dc1e18fbd07f21efc44587f4902b1fec40a4f6180723d823cfc8990f3d1e0e0688075200217747eb878282db03bc0b68148a0c308347fc406980a201a2795c0391e55417e10180bea0bb0554083505b846e09b23e4c7c9059d160e01d8f1a8aff160c2bf8f0aa093131432a4ee9809a4122596cee916591e2606f806681531e240545059875e2e62800c4a32001415e0749055897202fa829c4df1e153fe60748797897602fa03fcff900fd1e1e02480a900921e0c3c3889911161dc43cb805f02920a6c1bc82908a33)) (q (ReplayFast.packedGroup 6 0x41da7b9c23f1ee54a3618a837b1eb545a6061916900bd4a2e0c180cb00bd4a269448be70a9a304a944c5490aa62fc2943c23705314a16382870b05723ea418e82928a9f153c2aa855b18d54a0e35b8604a45b188c916528183ba023a93fc5a109c213e2939c88f0b4213849395167a2ce179a93ec1cd230549ee2be85d4a4f316440e2527783de03447f0527586f245423bfc0c50efd49ce41084f89acf07540e78d66a4e349c422b845d1d8d49c675484631d5949be0ea80c500f949b62a1890ea4d7185c385850ca4d315ec2bc926789ca1432932c05700aa1cbc328524b8892492a931c38711151dbe3b78736a48b491423345c38f3a210c2e15261819a0a7c184884d1fc21dc4002805ea4bf113422c8d24a4bb497475584651d59497622d845d1d99496e2228451089e3ae292cc44f0896114476b5257846a3f7a7f8c30f1fe14676399919ca4ab34c42208d2aa4a705d40f78220a46306ec91852418e5a4902928d25108c2118c76652519d861194763524f90e22232926c80510063d347fa800d0295492e2218d26a49317b43558606a48f1c2c3828540a48b203c44b518b90221ef2329c3152089193e32987050c9d415e00d90569f3f00442194d639ac6385c0e98d6c9ac707540e78d629a0713948944cf588fa1a82679c08b093d33be0fa918a99db33b467a8ceb03a233ca676cced19de074c6814ced83aa073c676490b816602ac0b5822f1215367e35c860c99e3137c7cf490b80a6014467848bb89be13e245ac8b5248a367c48548b5917649146cf855d1169491692285590ad62432922c8bb0aa222da6cfc05700a613942a0490b8aca15ac485417b82f633e2678c1811b3e05fc0b98cf09b3f014c0c0805119f205bc67a4181830606040bb8d9ea48709fc3cc8150a483015402983fd06c60e92685c05500a60d6c1d04cfd80a601449208cfd02e6342a920c18302ee378291fc05700aa17cc328523da3e64432828c72320a23e7a91dc4df1f3e177c4158844a473007c14850d383e2434a91bc3091fbd3ef60bb8fbca46b040c07c81e2a4670bac918c36307b148be296819302c548b618b827aa45700ec03552299e963c7a913c63b231d489605d80b1032208ba911c6d10bf2192a7e7c1f11f9d48862c781caa43f3ea4148521d85560d0290dc581036148660ff831907f1485e0fa80f302a1485602581fd0f15484e187827ea4230114214520f83f60542906c4790b8d482e60f86cf184521a64348836a413223c4288604a40f1c7439b52058d761232901c4e524031ccc38851f78d6e47da8ffc41723fb17b430251fb82b61ccc8fcc4eb0b2a3d042a251f7882a19c430251f5840a45928f9c6b10b4e157433691f1882e44c227ac6ff09ea182a8f7c8790dd947b623e849ca3d7207442b51e98bea0b4c35151e79146206c24851e58e6614ea8f1c47b093547862d4903510fd477e0c181890bcd47760458302a3b7214c43d45e38b66178a8ecc72523af17bc78551d58bd61c5478551d389a240e28e8d1670bc1473e0bb8d26a39b1c0c8e5c82709f147262378ef2a38f04240f351c58bda181a8e1c46f0d2547063378606a37f11bc2c251bd8e7a44d2414c7e1105146ee273859aa37300ac02f462d8c5a1c428dbc8a30eda1b9a8dac8a310aa181287dd0fb0d29465e39e83e3232d46ce35988a4a363209c27d51af8ede13ea8d6c1d5039e35928d5c4e1220b441444451a9a26a13e28d3c7130e6e223c8d2c85110da1bec3034d7183a635c28d1c323047e0a4a7e4cfc90291468618e823705620a4a8cfc041012146760ad84e5233714fc2a09199898a3c7a8cbc6af059222743f483c6848b09141238710a32b0da48c9c711048e0f728c8c073060e1e2a8c7c237056a0a4a44dc4ab081a10cc44d8476a31b12bc20686230865462e0798fe0a3134504243518780ea12b44265185862a07fc7fa417982f2053a2ebc5d70b853ade75b85d70bba390275bceb70bb638fa8c1c20b07a6070a8c0c0e5040a02fa8bfc0e522fb081c05f517b898e10f272cc31b05fa348e11c82e29a33346469182a31cb145e606f806c9a330aac14e82a91a3145de358914a8a87014c2a1517589d6441a7cac4e51f2945ce2f6860aa2e3011c215516f9a9e05e469c454380ae150a8b6c0e701b235328b5c647053145a680e807aa2cf212c4525165864a02fa8b1c0ef01e634ea8b0c10303953f860258fe0a2bf011c013515d8e621c428adc0bd01624566149801f00d1455e3718340a2ab082407e8168a2a7149c8584fe783de3f9c0a7515184160f4c8a7c325080d1eae1e98f7486a31eac0ec434986a202bc1a4514d811607a28a5c5eb0c0d452626f854909f5451e42d884e9ffb17ac7fe514582520dda8a1c6730e6d45062758596a27f03dc0e1513d89ce141a89dc85310cd44e6451876d0dd944de0208497084d44d641388a4a267139c28451319042214430286ff09f144be273850ca25b022c0dd81e6a257139c894c41d0a19449e0ad91258e661512891c733073d4486272850aa23f228c4348696a23b1c2c84bd0970c2d446e2728508a23311f42cd51178e66056c1cf511585b20f72889c5f50d41444623e8594a21f1eb4452510d908e177a885c40f0a0d4426399815b0ae214fa883c1bb0b2d441641184faa2071344359848ea203103c30250ff826a) (q (ReplayFast.packedGroup 6 0x14fa9bbcf730f1d4dd63389088a6e700fc0495371875629f29b7c7310c954db635786ad14e54dae1f58a70a6d30f9c54b536786aa0dca9b2c7310f1d3c1678282f8a6c72f9c2d589aea6c3014c2a2408f807e023a9afd35f17a216c44d7535f8b5a16bc4d6535d97e24d6e98d8ae0a6b31aac5ec5357876a28b2960d2c115d9270635686ab13814d5641384fea6a70eac59951e595a60ebc4fd5125a24a47940ad857aa6a30ed4512534f89de07042cb4d6790a6359a89ad13509fd4d36650854919094d2e25f8482a6930f5c10581c4a68f1ce42f686ab268b3d143035343892612dc28384e7090d4d063958710a67f223c4198ef2a67b12dc26c533b8e5e195299cc3b712854cde77b85090246009a99ac36b004d4cce24384b7093d4cc610c9166a57b4af44db44db89b61cda997c0b1090d43fe20f90fea65b1c4c38a8b1ca657241c1d588e0a653010c28653278fde0f32992c3e1172d4c0e0129302a64720cc886532187c22e6298fc3b514554c761db893ca6370eac59a5319876e250298bc3ab16714c563358c16a6271c845a044f589fe13d427c50e18d564382988c223017d4c3e112813ea61b02dc243511f87fa447a95dc4b7090d43e644788971042212c87c526fa4de4aea985c88926131f741b9511f8e5a1d7a487c7290be6195227ec4fd0de3209c42b46ef8986121a34bc90f0dde1bc434b88690b15243e44e911f1062243a983c7290ca94c1637c8736a6070bac05e8486a6031cc41ce52ff8cc2481a29dc70b0e0a14ea97ec6770e6d4bee1cf92f9841203f40e252f787562d0a97ac7dd25e71c041b952f181ce1362977c3e9137d4bb6429860683b7443c0ed52eb8bd6196435891b4a5d3134c8b352e790f21b9a972c5ed23814b8e1f489bca5c30c547de50df804e0dac453c4ed0e21220e45388829f03138486f8f8109f14b7e276815f22494b7620b9131111d4b6e1d78a32908b20c442252d99062437a874c3e121d14b5e05c822ea5ab10c431252d3882e3daa968c0b5004d4b3e0a18520a59b0eac4c952cb8e261c5c58052c98842127a963c047093d3f9e0258fe6a23f1ce488f52c5927e10c44a3513ba276181a961c6a919614b0661283b5146549b62a3855f0a9249b295fc88f0e6d4af610c8944a5772b6c1f2898aa5732b841f489aea4f31c5493c52b78cda422295acc1b25470eac59e529d847e0c8c1755285815e02b41758025038549e639c86ab24f143ce1f090f2a4f317b488f50f38e7a43ca937c3e107d2269292ec3ab1681496e65b86b1195d2c6692d8b190d522c6a92dc6b10d562c8a925c2010459432602390c8843f031410f50c78422431a83fc25b20fd40860fb90208f9307dc3e44fbd85463ef290ec30b2439455e06a9156a30b01348c245d7894e175a8cec57123393d3e0fe8f4e9eb30a847ac4fd786123f5a7a9c0cd1ea5470635891c09acf1aac6b345238e3e148a910c4cb2545075e1f281d6916b151c45a521b88a2492a8ffd25b24b946060fc921aa1131aac8ff40c9819242228bcc31f2301435601890d4a12707ec84950e58d664392165c31105953cb60688f2ca2ef12bc1c54efd89563bf2777c1ff1ddd22ae18988aa9153013c454501f8566407a8b9c047253945ae0cc9178a293083493c5043806249ba81ec6ab22e53de632c91769e130cac8b54e838b4e45220b6c04b02d9221606188849d0308349104e778c624a1272bc035208537be34d8f789a370c8c78448e991d2346c0484db9807e09c2114c1910451346e00f82e5017a120a487c6ff0b1524360dd859891d7165c38783dc91d302c424148e7864e02fa472c4c52109230626885de916f1c6439e83e1114522b639b889110311eee0dd92988f1f0d8c1ce465f8cbe1ae48a545e5804a0074137451d846e0a52279c6b10c09046644b9206812f006c02a80531bde395c02b8e7900a2346c2278451088a39dc15181771d023a0c28e839b012e188c2188e85023222dc39983a10e1e1d7489240979d06014c6f780551cae014468d8e77012e36e42829056812f0dfc0bb82a301de00b404b81490146025413e87bb00bd025e01682a30f363d347e0877504fa025c81e411980ae39e402a8e570c463a140298def00a2346c2278451088a39dc15181771d023a0c28e837f0bca13cc28285711b72066c486890f01de00b410a8fa3029a225c3ca884b0f1e179c2d581188bcb0154029839b00ae1d742b9872d2196151228ec37f118222b428e88e50ae2415a28ec05300a210c428d851d11d219fc475842b0e6e141444b819b11ce212c10a85e4a1971c3c1d0417d82fa00b4865501f8072407a959c35d07b13d561588f54a563130c193869d0db9484e11a9212a55f1cac27585c90a754ab62e49140a5570f8449152a980860502953c3e51361386e138834304dd35c633586611779359e20c91728a47153426f852299ef0fa41f58a788303359c6b88e1a82df060467f816f19ed4a9633686630cee32aa951c44b24e1494639885f30c95229e92888a6a4b30f7417e8f669107494469a88831a6d494692c9250a5431ccc29b83a0a2d319ec33b8a649b131054623402b9b1234ac0159168a4430414910529f8f32053a94ec2bf05fa185494dc23904d94a662738596a52f083489f41d78b4a075a94ac711252717ec01352918b4e157c8d3528f8c6a) (ReplayFast.packedGroup 6 0x7749f5c50727d614320eed3770e1e50ec0ee544f86ba2b6609b8376925324a41d88ad8a89b02d41724925924a249c2ad8b02924b15b42a98924a8973e3c1ec820503c5510633b867d13fd50be33c8669163d2d5e33b8b1295ef1aec57b4af38b52167c57943a996ae0ea4902c4e70f7606ec2e6942f0b350ea65ab842307521394395942d1e23511c920932a875348147888b57083a51141d453dba66a0f621d4c89f075148165ab841d081e4812788cb57083a2ab420787191f1650fc44f92051e224fa46048c25184e51045f04f11a8123c42902caad0e324fc49ed943f181e2ffc5eb8c11153a229423784cf103a4812a24c4e52681511e99a8027036e3d92a22d40d036e51124aac56f0aae2552a22d40d27c206cc0b154438162175281ad0351925510623791e0a8672afc80d8abaa66b0da499a5415844a07a406b819c96af2d5c27381bb0a1a04aca068fbea7b31c8438f8b3691d33df41ed80af11d208bc0f24f1187563c425abcb5726ee1d54a19850d24d304ac7df4b5796ae143409593771f7d0ea69ee83a91e213efe9ee83a916893b4e0d981df02c23efc24e4b579da649a427284dd26ee505438c93d927d20ea45ab53d9a6ee3b4c9ee4f8f83c6079c06c822e9e234f6459c8b33166e2d0ca1e8b409da749a42428aad09ca1c3c26e9377282a1c6426a8f8f034e3b4c9f493ef170622744188f109da70eac92e8b3916662cdc5a184d308de3b4a7c7c12b03ce3d947c7801f01213c466128c091e02406c61a4b838e761ce464d4b5796e22db45ab8b830b6a3c42a1fc73b0e723012a1ec4d3287311bca1553338b52167c5a552698e1e4ddc0eecf6703ba1bbc0ef92690a1d0ea61d4894c8ddf4ccc24e41dd83ba121c7b8849d01ba13620eec12b09ca4554385861701621bbc79481dd09394dde1b183fd0e5a50341eb81b328720b949bb8244a8730ff41b183d727c202f4193911f286617542948506a82b5054609543389ca50e2968c71f0e422d9a8cac1bb0e9a1d548ca92d11ef95056a19943d0a0e1434091812b205250549f0c36307fa1cb49f083a4a87b4ddca0f54398e1e50e2a1dc70f0eaa50e67b383d7041a439c05e85d4a6ef1c3c38383fd26ed50cea19850d02565054a1bc363223e0ff439683d71bde1c42a19d41f0e1e447c1fe83d7064e50caa1ac89d10623c02a19c70f21ce0f5aa18c3fd073d1bbe095850d0e16185c377848722aa02c425b8f29093e07760ee819aa3a716a48e9542f883a120aa0ac3ab282950b61b485f70e2140d638c93ef194e3104561846f07ce133c81a92049da716d4769542b8b6a4c8c7794aad955a50a635686af0d522aba78ec04b1e39500ea0186af0d522b42a13d4270d5a1abc5585427959e1aec62754258e620a242f9867f0c994e169c28616a84712f426c54219826507e1d58b3aa83b1944326941b898e10daa0ccb6f0b462d32a0bcf4304d150561db892ea827069c2c5541186c64dda8e3c7191112228c3ee87d106e6471c17c540f80ee079a8e3c077238d1bbe377911ea81b0d8c1fe83d8a8170d8c1fe83d6a73f1cec9cf540986c60ff43969376a80f134403c848ea80b308c35a8aa2a80732dc35a8ace98bf169c2cf8c5e989b1ca494a4acd804e0da494a4aad955a313435d8acc905b20d44168f76955b1acc35a8aaca7ff147c98ac82d106932b698a867119592b169ff86b50d622b12a00c30d1f754ffe65686b915994ff638e8fb0a7f71f3c44753f982c215129fbc3b71291275e2d5859f13ad4fd6607859f18094fce1f38aa0a7e30f9c54e53c987ce4f226abc1471aad4fbe9f785a30b3e31029f7cc930b5230e29f6c3e713114fae0958578a6ef4ddc1eb53e987ce2a9a9f3c73127cb17ec38849db93b6324c2d289e493b7167c2d589daa7c72bd42d18b08a7c33dcc1eb53df8112107c24f4f6587ba3d941ec53dd87560edc49653dba7b22f5c2d18bfea7b3167c2d48bd4a7af19c42b4860727ab3c1c39b53d39366167c4da53d186c6480a7d8c7131f614f3e22f8459089a3aa29e6c70d07ad4f2e2d285ab17fd4f2644493c18fba214c1b993c10c1548462739210a77f4efc60941e183c2127a9e3c3b712894f163978710a71f1aac9c752118a0e4844899538385124e0a9e1c3b115a54f0620781090a194efe2d589bea77b4ef44e185a913c94ef62d885ab18814eee9dd8bd70b6226d29ddc5a90b5626b29dcc73125294ede2a38508a76b139c55bc04726512ad65ad859f16b92ace55a859f156d271e2718ab2938b27142cf85a5138d271662d85ab13894ece1b183dea7631ae443653af882e4eb68e591fca113105c84491cba396215a9d5c4e118f3137c63c536ba6d6262a9bfc3e926fd27562d789d4a67f4cfc39b53a9822213ea9d3c5a10b4e323a9d2c6b7083246a29d1c55d082e13e29d0c10906e527562d085a713a94e7e27091a8a73b104c8d4539b87562a0a540c3ab15014e6620c9130a6cb0a249b2539787ce4d1a9bdc3e726f54e562d085a716114e4e2d085ad0b4e30da9c8c0d901194e3e3578a9e90e3137c4385355a6aa215a9c6c3ab14f54e2e2d3899ca7130d543928870a70f06ec2cb870f1ecd4e163868f66a7070d8c9c0c7310741164e2c98710a3531c5c8d4537f87ce260a9bec5a713694dee3389346a61f02140f2930f03cd4de6275873302b6)))) (q (q (ReplayFast.packedGroup 6 0x69c83e495f98262ab41ae826703ba09748a2895f1872318464e856109a2257c52c84d50af601ac57b4aad955a439a440c8810bbd439e1338f9704ba308c87384d117b9439e4a48349154628cc19b8a3309aa01ac02e8d2095ef01746994aad955a07745f84aad83ba10d45568af717c13eb62358faca0fb2c44780cf01106940d62cf93230b093e9619b86e89efb0d747b381b71e253c064118f0109f53dde1ae8f669e2320c42c34f0182120dda440c84b11013b4e5928c5b8082079a61fc4e30b6a3dda616c4d10dd521de313885b90b621da615cb2516a700fc0f3411982320ea40dd93871ece1c3c579c59b15831304241476f8e3e1dbc7b54a8188263daa53ac4eb2839236626585b30bbd10d69c988d887530ea408c81dd15ce3dc421a8ae515e629d456f84e1150211bc57644358752077457043a9a81204640ee8c5b27260ea4560874507ce10d455f8acf15622bde270846f0aba2a0620984cd15ee13e221ac3e71502157c1f3874527264dc41d584e1150e104c266846f086a2bde246881b10492b060ee8c5b07524e4c5608c09284e30fc5f04ac1a7264c5c9a98b530abe30b21d4cc2b15820ea457b8c41194a104c81a4af795820ea457b4c5b83ba50b261fc55d185b104c9cf4b5387562d4c35d86ad150d2d4e5a986af14f930ae1f3939b15852bde87393930e32229441383ab169a2dbc209927e94eb4db457b8a74964b078c0f380d901212c462708f0095af007c2134ac18e761ce46474aa98a621c4246cc8d90b52167c61548d9985a168c62d48d58dee46a2456c5f322b90ea61d486ad0d5e2aa21d4cc3f0d762b0216dc5c922e904665928af103ba2c947b888ad05b60ea495693e31f4a046432b94410c2e2b5c207926511aa236208cc1dd164a3dc445682db07524ab49f1940d1f4a1cac769840f11aa046458891e49da70b6c1d492ad27c650340ee8f7d1ece0d4c7694b2585b60ea495693e3281a3c445924f7da70a19fc83e48ad83ba2b840ee88ad17e12b5e11d9446915b07741d4940d26350ea616d872b03ba06ec9f183a9081e22b47be8ad716223c447b888d515e2236608c8677049a2364a2348d589ba13849a088d5266904669ca84f915d6209c08c4f11849a3c42588c67f247e2c4256bc1dd15c2077456b942da6362fc256bc1bb27c62b5aa0fd3e915e14c362b28af4915b1cac385870d0bee17cc45689250eaa0f5a7bec1bb27c62b5c7be91d7964a2bc27bec1bb27c62b5c8f281bb27c62b5c5924435a4fe13e42d38b6e875306ec9f182db07522c4421a4ed39efa475c7698f7115de2bb4575924f09c22b92927c7130e3a17bc92792fea3af1c4ca1f941f0b4e0eac92e8b43167229ec59f86a909c20f9c38e91d69efb2b849b48f811ef92d86390871d16c13df6a1f8bef166a2f9c5f68be50d523df221ac1bb27c610d430b85f704d110d60dd93e303661a1c134930d046e0ffc3a986ef121e021421a80bea593022496453e3811210843775377866e44e29b0c33705ed4c368118269240b0da41eb51958aba2de2873c3ab0abe314a7d2c70d0bee3d92649c5a70b42324a7c0c56917cd3dc67b88b150aba2c027b8c5690ac62bf2629c56316b92d5e2d385a117fd2c965918b45074e28da591c3b507562812588c24d288d2c261da891a95eb25942ae8952915b06dca16922926c2511a16dc2db03764e1c3aa83d90e1e0dac8ca80890086079a17ac3b5144d0b6e0ee82f50ae6108445682db15ea014402b80ab016e13644414af5a66a511c1eb874f15e92b5e1fe872d15ae1e3a456c61505e9152e2a5855d0ad222b2582c5a11f012bd601284f128592b5e02a8f7311bb4cd41eb454f8a9615742b489530a9e31622a5c8dd0ac6152a494c59f18c12496a26944691bb314c2ab8c6a91af10dc32748b580a601440d0455581ce3e92247c59f091d0bd61d482f48a97152c63f43a98156155217ac1dd0dde0bd404487090e9e0b6c1eb42f58dde0ea404482f4915b154462c4555816e4c3426c849885b7439c05a82db288d0ea638784f1036e3d9a17ad42d288d0776a2781dd240a108c20e83a90aaa13943958f8b285a0bd445a944685eb22b4a23924105ea2372456c8d7288d15560ee841d240a0ea42078aad115a24945798adf0aaa134c4948b25161e50e458349298aaa502456a867715ad22b65848b0315ea2c449f18b1516262d5c237871f0aae133c456848c924b15a42a88b068aab2bcc5828af9161a2c8c23784cd2855123e80d85b526450776a2781dd09ce1eec2e493ea83bb0ea49bb81dd0aaa13947c585070a8e249457882f585ea19dc49442f595e63b4c5568aef15a61c8457287371f62223c44a8aed102e1db456f84d108de1bb424782f514e115561d485551ee12b5e39b888f15da20cc5718ae51de611bc56f4925962a2b5c1d889268aab151c287812b124a2c54583855512553dc61d481dd26ee3dc4573543b8bde1afc34a4f7195e63dc45928b0f164e2beca1e8b069ee32b545798aef28763eaa769c73b0e722c2a56ac7210e3e2b520eed37703ba3b4c68181231f161cac2728f71093a021426c80bb0ba212e49fc4ed383ba13941d4937715ce340c0918f8b1eba3b4c2d98af126ee0ea45778ae50b3e2b4c3908faa9efb167c3908fb09da71cac2a28ed302c202e42008f7ca8772b8c2da8ae483bb) (ReplayFast.packedGroup 6 0x20d41ae83850e1e06ec88385cd0b364c4c09585cf0e122344011875511d149a697b93e9070a17b43558739106a0d4c3878715278222242cf8c09106a1c3c1c283630f7606ec2cd85cd24d24c4e28681e7092e120a97bc83506ba2bc2944c66d194d2b6639c85a3286920d656c883528125082932c72f2529207e40f84fa980b06ec1ec4b038aae2c0a56cc385106a2b645734a8b89ca14340238428906b2a2c6028835075650245a04a7f92420ec453f4a8b980a2a2c41a859f262650249c6513ba726406a602d13b070a20d48738c051f16471e9e18922a2775024545883521ce2b5656a859f15c616d47d58aee980b49049018f8b281630141238135288d2a2ea048385106a439c89d8e6a906b20d45458385106a3e2c87391c59f7e2bc241ad409238a0e148738af1106a069c8e348358b3e15f493288750dfe17b441a8c8aa4cb167c39d93e910ea1c544448b4527362ff28e3d0e7238a0f741638af10b3e1cec9f48875154e471c1aa8b44a38b0e1489d8c0895171ccc545513b83760f6427387bb0eb6464a873cad907093c363558f76980b4f84a2284e5223614a4a1b4b718496096c013487190e2213a556c7331f4d21d635c86ab159d0e1643a8119070a2ab457483ab28122cf2556c11928120d7459e83b1228a251243ac3850232306a416cfc522950e1643a8a9d10ea2ab45b88c05070a0b6c38a8c0f17fe2b9c2d0882d272d2ab6602838510ea3c34395941115593c361fe8aad86ba2cec1d88aac980b304c43ac38516e221d46028f0d21ce29c439594112719439e1fe938d14e13c365b88c05070a3c3439590e728221ae494450e78e56504443a8aed0abe2b4c3908aef0d724712786cb710b4e30141fe8f0d07564c4c5a04f0d96e20e1416d887502321ae49324e6ba62e2b92602caa7070a2dc443a82db1706169c5788c2507ce17b435c87151112214c20b860a90eb3c347358c0505b621d454d4c059e1a39ac60282db10ea301a602c87505b6439c6024875a566069c875855f06ba169c270823905ca0c9c43a90dca1cf19ac2d389250d7a43742d9923c9cd739ac552866b0d620ff42af913b21ce29ea735ce6b184639ac35c83fd0abe19c47bb924f8e422d0a43ac5b310e939ae1fe82db1cd644ee33583fd0abe2d04390873723e6223a735c66b0d72169c735866b0abe1ae459c90e78e423dda786caa7184a3c3435c82db0b4e3024735c4e11cd5249635c8715124a4d1a786c66d184d2dc61c28bf116e23c32492d13b124a21e2786cf0d0e5650449ad4f0d87fa4d6a5b8cbf1070a1cac545835d166a0ec48734a8b87fa504241acb830e2a20d42f68acf19360f9c786483596e20f9ca19883515152dc644488a5272a20e480d8b70906b4e5441a4385870a304c54e8c0f17ea1ae4a1c482d8cd630421c2c119070a1ae49c78aa2870b20b4927838525ed4c4e38a937aa5ef502497b928927194bde2af8aed15de2b548e252898b4e1c541f392f70cd64a449cb9312a49f20b42d383850e2a2ff46128aa715e2137c39c86ab0bda0f9c452888910724e545a28363281a493c0d3901b181120b65f88be3152e2fb4944871f0d723ddc3358bee870b0e1408c8ac5105a303c5fa943998224a2438f91c58cd63dde39b888f124b21448e2482d870a304a290c82b11190e161ae9145105a0e141ae94451eee069c290855f28722492290c1a70a422d12492cb39124a2cdaa1cc55f07622504492893e8a43169c604894d17fa16d427085610e4e1482416c35d228a51141c28f77034e20b2290c1470a414fc627185218a42161a876d0ed0919008e0dd84e7004643fc99a53e3a7e22b9a9d7c08903d14e6e1aa8715272a13749e0539586aa1c9c4395393834e078a91ec55d2479203e4078856a70f16d428f5385882e46a29b8c4d122cd44ee2f686e905de44ec9914ac5a71e2b129b6c40f0c153c36786901aa6a7169c55953238bda1a5298dc59f10d94c561f38a9ea327464c7b2530f8e723d148fe52e7824e02240f352d9a3b61bb291ec4d3247949b68f992e6a4cb2bb45728ae915c22bbc2ae84170cda167c27093ac905b20b45f2524f83763d9a313c5ef0e4a1afc13b86268047493c7b283dd07b2007c0118025064a091420080bf09ce4c3a927c5cd08f21662290d3150a4141c626085d490d321a43494f0180ae41c243acf0110e948fe32e914aa37706ec8dd517588de12328aec857101e11a27bec1bb289539ae2ae93ae9c271c549cb482d966a24f45f184e30b6a20b480d4a33a03620c442743a98e2a4d1a0eec32b243d046608c81dd070b06ec7bb41dd83ba240451941dd870a0ea40ee88f11ef90e161d4838511ea3df21c2c38511f228ce7be83a892bf1aa43578aa4924b16842708f0120350e162ae895f07520e141ae8f670b4213841ae81a706ee185408481df09f6127440f846b25b10e16270873927c63df4011805300aa015c920892521d61d543a9926d0c9e240c48388fd11c2198435f924f1c260e14735495f823209744af8a3306ba28b41dc8aada28a250a519c95f155a0d748ae825d146545761dc914512912ab64af8aad06ba097451583b9228a2502556c95f155a0d740ee825d144e0ee4873d145127941f61d78a7a955b257c556825d144a0ebc5998fa1077224ea57bc3af12592ab64af855f09c20d740ee84351ece)) (q (ReplayFast.packedGroup 6 0x1fbe2e490ce8ed31fbc2c3400180e20004002876885bf0b7c1688022a9eb08040738fe8a9e718ec78f54f184d23e4c7ba54ef856653b611b8290a9d7038c02882130f2d53a619180bea9cb0b9c17182470d41420607e9148a08707f48404779a0861de40b64495896e125424054818bea1a8a920c90711a223cca7288f900aa014c2a9871f07562384920839b29b20e8447683ed0e1e240c33b92fd09a6223c44a87eb10661db4a6f9481034e0b1ca7594e9120153ae02b80550d521b9c35e86bf260e23f2a74c6a30d4e1d742358ef30b2e23d2936c4d30d6249b2a73c5f921e9478635991e0a1c71c2438381bb21c6441aa72d4e5120d538ea7188b0a9cb23441d5872d11c1538e1db88d0918316a446054e18352406aa6fc35707c20f22a6ec4451d65536e2d784fea9b30154029870d0e0a0e828d7d1af0e6d342e3988d0aa9af43d416c93cca9ab191c98654d39f3a09ba9bfd2ef15e1455e18691569faf0dfc7eb5323811612724eac6ab264527164ea89c4a6d74dfc9b551fd8d5647f286ac0c521a943962d490e4a65b1c6499651d98e7247622bfc73b0afd3f1e0258fc69f9b07c47e64fd186123f42926c04b24993fce311918d1fe609f2a68c7c10eea017c003827a99df01c467754cf80723e6a9d8c7152761469638a91a4a99b168c4444a818b5a2a02a65c0e720214f7633093dc88f311e42ca47a98b4a138408784fb0f52075a8bfc32122fd5326a648cb70d66313aa64c6a90d5a3142a63c6a31a36195263cd1ff1a5231e469b54c59e823c8424c54c382be491a8cdc15f23355306a2a9460a97f05541d054bd9806167c60654bb8e0e1c2408354b9883a185aa5bc5f3296b1cc4144941c81af035c048508b8592422aa4bc0ad044a525aa59d42115cd47168e391c4a73f16849cf54b18e1a1c141cf54af806207c43bf46458c8a1c42a56c5f5212d512e3988650a32b4cd4a254c5398a64652a37c7311dee51baa55c4e709d2072aa25cef72896009a96bc0af25ad52a610081ca827f011409f54a78372046c0f354a586ce072aa51c027036e4f6aa50c3631559248e08d905c8767248c1d9546384ce518aa4fca05293b0ec448d4af787722bda9a8d35115bd526e11b8aaca63f4c7c57250f3859243ca17bc2c905ed4eb62b193aca857167ca1548a78e5e229a886c86d0b664432a4cc6bb099a16a48b3549783960792a4ac1b70242079aa49d4552401524654b85a71539523e09081b903cd29d63838a74a7d306e49f4520189d6480246bd39711ad0d1e05e8346a91b0b241e3548b8412058aa2ec5f528ba52260238616868f02c41a340c980660322a43c3e31f61521610480fd02c1520e2b48563174552061f0908a859b1a3c166547f826e1434a3ec70f06ed51ee1d0839d28f3083c0b14c538ad2314aa3bd4611e254b2e38c92caa8eb056c556912316130ca414949239612248c1dc89faa8e7146c6774d219a423a3c2228e9298f3110c697495789de06e457985950b2e120c0dc8f4a8b97255c63c8c60836b172c0da8596a8974cdc09181b7020e078c0c8944aa8c73c4ca2d9462a8e31cc4a37d4550e2151b6a2d871092ab15a44aa546b95c651a61da8a2885eb0bd45705467874251960808710a8c704841bb54618e66229aa2fc121004d51762fa90230d4d516e1af8361004d51561b29454a8b302ec78f419d82aa0672a2bc157033524864908af4a8ab0d9c013530d86560a4a930c04d24c12bd69868af50ad631aa9abd35715cd514e0da822303c5514639984ed06ce1c42a27c1e903ce088c0e5544d8116126aa23c15b07355116387839ca87b1c648795195a32a2d92939cf8117e215746094f818ac63e0268cd2731f450ece5788a37076625321d6cb45146e0eb44a64d119a320abc15582a51a2103e607c80fb0e2150e605880bb045d4c461129310832b07940ca81e696130edc584543781fe1502a1ac3b514694d5e9ab8c12a86708d43e453e1899a4f82a08ccd522714fa62778596a7bb1acc7d851d79646475a475c5f505b21a8c9ee81bb11d61d741ed53dda7ba17d416c86a30d4e130c24053e18826157475853dd8bea0b64351808b04ca4774190825904a20d3c05580e5004e06dc0f251e58eb21c42591cb2323c94f2626c849ea7870f9c7a349218ac615bc49053ad8aae2f8a9cdc417261d3c4627085a11e214e5e397864ca727380467d844b1bfd4e362f691f6a6f7196c3358b1ea38f4f748e353478cba32d292ed25d15d94c5e38f8fb0a627138426f8bf2a5ef1afc96a4f119e222272951c4170cda4eb2934cfc51ef1439e20081b307b1414e7bc8c209f7f21547bc49c789c2271a7ccc72720a5255e27084e318b1249632c86bf124923a64b0855b18f504662a98118906b08e47cc41198ada255a011c8e90232008c41a836306ba2b569518ae891d3502447488350232008c95148e9804604648738ae8906b046460d802391d2008c41a8363284123a641a835d00462b9a1c2c5a116dd008e41a8023070a23a41b1925c91d3008c6124385804620d41ae8aec8047008c934883506c60e147c58fbf06c60d745698f8b06ba0ec44914023870a008c93485ed0d561ce441a836306ba0d4c38788e91cd6167c9c68715279123a60119269106a0d8c1ae8ad51cd5008e41a83630e1e06ec1c291070b361734989812b1f7e) (q (ReplayFast.packedGroup 6 0x14a402980fd0baa1d6c2c78f9aabbb060ca6887b71f7a087469c81cd2aea0dec6a295dd00e601c46a08d3b01fa460aaeec84d1fbe1dc4003928aabb701cc03a8d411a9612dc8b2557584fa3d6c7ed80032ae95766aeb83170c4612cc35e8275085a00e483380e31aa6193c47f8443089a019c6a38d4f1e66064c69e8d3901a207bc1bf8f5aabaf0a8414f8d5319d63d5caead0671a993d5e14e95c71aa6112c67582c100720c5c311844700d6353c0c98d3906fe455c7ab827caba703440f982e6aba30144071877c9eb31294a758d4c872f0e5c6a08ff10f8a1fec363868b0d1e352c2c88f5c872f13141098051064a45941e980df1d0234f40f78d390a6e43348aa83972b7e430a173c6e10c3a0a8418495cf00e601c40078d411a763d6413d83d3064a0bb43e282e70ff61a2c36355cf861201347ef878b067a08cc11a884105da350436387ab1eea1a2c1e78f64ab8312fc02b86e10c3a0a8418491651a823fc43e287fb0d8e1a2c9a584931a8e1174ae08ceaab9b1fec365521d840e131402b86351aa6487486c80bf1a9a037c2318cea9faf3f5c69c521d8c6a354c3238d3f0542186419683271a8a35047f8900b0faa41a46a686e52439411669c916f2089572e10a81ef03da34e4840cd3b03d24202864d0c91aa5571eae382ab22ad5726159905aab8f186c18686e3094a1ff63e987fd0d953c6e42086ca8c1f083c307816702c214a400e8d4f088e113c6a68f1b19d5183e0d3860f19d6064c6a78447089a3534ae2d0671aa5183e1078059089e111422584511a9e351c6a68d53032214a425d90c70baa007407f81010eb61c4430784290926166aae1c319095210dc78f85110a6e14b430c8d511a9e07fc36585d7107e21baae0c0e30972136236fc6df0dc235346a1831f113118ce3118409096610ca316c6330c5956fe04181e8ab7b56f4694844b1d6156f621f84451a652ed639c8bb495eb2bd44a8c5630ade15a44a855bb9f3a56e6021813c9bc724ec56f83b717c13436ad883e315b5062629585250e2105ee0bd8d0d02ee378a0bdc18902f5401e0659006ab6f2fc44df811315e156d629c8710ab67515489155b187ce0f845464bb58e761cf45da52aba55624d2ad7c18302ee3772ad6c1ef0a2a053aad5c0ef1f8d56a60ad8572828301140a0415382a6041aad3c03b00d106fe0df92b2ab4b0f7410583d6ab471c441e786a6ab43169c2d58978ab3f040c0e1559d889610fc695559b88aa3b0a56cc6ad15b1566627293c4a6e316a49b8559789a2179aacac4df0a9a13eaac9c4e1021e13ea434c46f0d5a21a42c255918e121c34325558f80f21242938c65708a249c26d5c4e30b0d358e6b18daaab1b14142154801915220048c0555b8e5217e4aad558b9e823c8424d536d89ba1bfc9b6850cab1317cc32586550cfe5472349c6ad0e721c64271846f272a219c34955878e721ab42d8886ca7cb1ca49f255858ce21c7cac155278b36549c2ca51c1937a47044bb5583a7aa47f2ac0c6712a9d4f4e4e785a713c927262d585a713914f2e9e593d2a7b7323c16a88dc991f009c0e093da93af275c4f085a5191d55fe7c980432ad155f61f585ab10d955ee32a8f3f0d4155e63388c18a6f710648fe501d86fe405a442d01d11093c1e32a868096373c1c7bc4b17a6f62c5c3308b1aa8d351a45fe55778b223cd27e2cfc50c0955d63b8805eaae717ac8da530f8d564c3aab8cc6d0aba3282ab7c5630ad2318a088c9cf022226427dcc0d51f7155b61ab82c907994e5e3449396aad717e4351556985b20b8413655678bf21b3c351521f8caa487c1c68710aacb149c79f521f8652487aab1c0f9004d4d961fe9364a52f166c94b859485ef0f8c17b4245848a0b92ab0d131257d557e16a83dcaabb1af48db555b8d9e192aaacc01f0851555e01e8092aaab107428354c1a982009a8bfc4c922fd4b6635882a925b21832486c47d1219554e39486cf0c994bde33192f6aaa32a8460e82c917253db627285418e66056c2a040d78e3e16d47b64035806a035a884c4e52211553e9ba856327a955360228506aa97138c8df45938b260f72aa4c0f701f6165aaa3c3272995551618a827ca88b1c1ca225543856608dc1c983290521550619382eaaa7f12e421e553d882a4a0aa9dc7170b5e21b26b0cd6103a6073c6b54d619ac2075470a4dab9a9236c40e88daa94bf19d4a9d953d14c6198452f553d8cb619ac533553b8cd219cc33c8ca88ceb19d4532866d14dd19d633d8675196133fe0b98183030e33faa9cc29f29a1430e12282e29baf082c1e990c29ba3375c2258dd0aa6f18dc14955358c2a541aa99c2451ee954c60808168aa5f11ac2ca552d838654ae00e8428aa530d641e45527841a070aa92c4a909663632a91c6132a0d3ee61868fb922ad405e0f79016aa4307bc0b99017a02e0522a8fc3070681547611f83230521546e7c7820303c5522e07e948aaa33037c1175517897e10f2a8ac011002e3f7a49fc93f043226c2a89c4b50952177a314c6610c51544625a86ccaa1f03d40b2550d86560a5aa85cb3307562b7aa84d4551559541e0238270aa0b0a1c05f5503a8b6009c08e8376a9370d6ca4d9474aa0319ac35894ff8e2a469c37a86f3268953f609b8f9ca9f713042404887910e1892922d2450e6d53e61f2886ca9ef17b4867c8550c0d) (ReplayFast.packedGroup 6 0xde40a7879d101210cc02d8011002a3f1c18683131a86578c6a05663855e33aaa6ac0b9052618dca6a8d491aa657346a980ad2b4e59862218d46acbf080c0c38d3c900b20fc402565d830634f410181771a71596e69c8203030634f2a39c4b3096a12bc6a490379aa255946a5502fa05e350a3f9c29b0fe6081410582131a7a34ec6a8947300e205c4ae08cea8fe70a6c0f58d45063240dc22682bb056e34f46a98d430dc203441be83410fe61f4a81bcceb02ee33ac6a28319206e34f410082071a76354425a82b12c8603346a15037a06e590615a8d52a8e7082c1098d3b1aa201c4a3995c1896a0aec15b8d531a860c3437080d1242a1dac1a054738426354425a820b1a7601c405d8ceb01965904a3995c11a9159661bc9657817253b2b2ac37d1a89591e14d90aba06e354c67580b9046e591c9138d49088a351c023861529a540de8558d5519d640dcb29c4511a9142ae6759641055e35141be8d45019607ac8555037ac8e0de467580cb042a08dc0a18d4503d6191ca6a91a10536350c0cd8feb128e1dac3f39036aca31b841a0564fa8c210dab23c215028635140cd837d1259590e079807103d60df47e3564186260c641868d411a8a350cb1acf5507f63962ae0ccef20e7144421b479180ae02fc8b2830506520c7c6a08d3f1a8608d4839827b0f8a1fec23187911a9a1a3cae08d4aac5301a467556279eaa350aae6c45119d54a562248d52a42f038415b8f3aa0bf039482f516b80aa0e4438881011dee13c285bc2b70576350cae38d52a01b42dc799c43f1a8d235e1be8d388f13037c79d444dac8e063e06f818f2c82353a0c7d5cd1aa6063c22c8d46831f57346a9818f08be35320c7d5cd1aa6063c2268d48831f235c3c4818f1a7245ac0b5803b0a8e0a6c69f92171e423c5c6a086190a2240347f896291a8607acb1a889891af45ac14d8d3f2b9a354c0288d550c3a590c799803b1a9e1e240b5818f1a720dfcb13845f089a1f046a68d491e9a3c8478b84b90e5e235c288870b0e1a053407692948f1300ec3c45643ab9a354c6a3964308b2353ab26c2bd1a85592e7958d42a2d757346a9916b1a9e117c6a684591f5e351a806c235061257346a982a102d6063c69c837f04f21f043f2900cac930c841a7564781be00e41598068a12342440a756459e82352a855d0ab1fd5590e06f9641833240c290bc4c701be01448fa83271a8a02fc82f831503d6080469c8d3b070e485c855879aa42f485c288941aab9b037c79450738c3e18746a490731aa9570e37195cd0f193c6e1e181b081ab355437184a901aa186418280bd0a22570c69c804b03f6490c69f83231a823c6c8c8524383f6012c1c3800f1fea4014805801304fd003e006800f248558fe194963d9eae34fa91bc073046a48dc14d829f1e7633aab1dc305063a0c7c69f8d45046a0e1cb1cc27f0f32485ab1bcd55096612d42578d491aa2352cab585c91eb958d669f81799a7207f46a886190a2208d46a781790eaa35120bcc305015e07ec1c3827f0f823d340a7817902d6019c675563383de07c4b18cd3907263512b17c39302d2519607f9464ac5b05ac0b881611a7157be288851b2bdd58ae1948025020658ac38894610e5e0a62b15c025065218fc14c90770eba4b7a77fc7931dfe0de41c98d3902ee053a77fceff1dea352431b932f88a2354a842c5371aa11e0e2548d4c8a6b0f4c7408057042613148b280c10a6a350c0708ceb0f063e0e7de8d3e8f07346c1a2951d23461cc41c686410e2114d61e98e81098a084c8b287831a963cfc2c8932f0a6a072c34f8f828f0746641e98e81098a084c8b28783210a353a942c68b05d51e0e02583d302ea1e0c0e69183250a454400e85f928e1571628896292c4e1874ae256298f823d341bf814eac4f0c5c1bf827cac4b004c13d562385361d9a8add15b1e3d588602880e1017d57861bc83932bc234e2b0fc3bf2c3b07340e1561b8a5a10dab0cc1f106162132b0bcd430552085402c80eb034a0304057928b0052001c2c78615246e34fc11b82b529a60a42b0ac1f100e60c440548fcf0fee073483683f31a760efc0e1561380e60c447fa5611abd2354a90ec4651aa545fe04c84a50946129c2548d491a9635446aa951722fe48746a1560f886e3522b06c4a102b610dc6a4960b896212cc6a887511aa958262278d4ea09b0c241878d43209a3502b03c4b109663544b02c75d1aa9580e7ac832d1aa9580615482af1a8639dc6a95029832240a2affc05500be00a4afec237004d57ce02784a300ea034c21f84472bea351c6a78d51007642dc6a195372bfa21343d887d31ebe57cc2698341067e0a741768d3f0c2a5722afec1eb03de07b469c8d3b032614a407e8162abf7353c0c99028abf30e4c69f55f781c23ca2afac0750892354c21f8d47216e350ca9b95e71a7a034c252804f03e62134afa5537860a0c1c184830d1a8234fc6aa823f057654daafad5e71a7a176c0f984491aa6034c3d88f5f2be705ac11055f18326353aaf7c1691a7157b611b82b305253d662588f591aa157ae1fb8d44abd318dc8c755e78896111c21f8ceb1a9e3ccc6a35239a47201a2af2c159073d578e18d834eabc305cc7ee55df8816569c6a35257809a1e347ef8815002e11da3adc07324ad163e02381eb03e607c40f781ed1aa2351469c8d3b0976))))) (q (q (q (ReplayFast.packedGroup 6 0x20062df8305004a016c40082eb1a820c1c6a1962119d61b7431b86472ca6354a400c305004216fc00e933510021b74322c63f0c892006010801d266a0efc2df830501da009408084ef020a34e42438d3b1a9648cc30c86471a920f6440087a6a4670a641fe9233276516fe00e80211a7e0c54184830f1a8a350c6a09545266a0f4c92c8d3f062a351418b8d550b7e1e9e3ae8d508b7f34fc1878d41062e355434e8d4b0d160c546a2954507a634ec1df83091a86541401091791a7a41346a680a7014603b42ed858123021e9c40a884308ee16fc206851128363522aa2cd3f0612350c02d83052a0a588467583151a8a00848268d4d061e350418b8d55004a0bac34d840706ce5184367917b1ced541669f83171aaa0c3c6a083091a860c1401286d505fa0b92826c3171aaa016c25e904ca9ab1d6434d8710a313130c34c9188a8b30c5c28d86232c714b86025804d2bf234e294fc4a90966353444c8d48a51f0164075832b29aa5842814c17103de03b400291632c3a402273bc44b1a910626225846308c235246a98d4f1cee18ec0c4843a9f87013411a8073019e0a8c1bd8fc3209e34ec80591852c2635440f881fb1a7a34e407e902922b311846a75073898e016c1909620a03b0c848084ee583223ffa161c2c3056e193a166c313059914d625d80e309b1063e262805100b6466421b85271a9e063c69f863b1aa6117c6a680e32a0a1d9a109c05b060a0c34772418f898a10dc29b8d390a5e14448cc861900b6063c6a68213019e14d46a986350c72355418b8cef248634ec6a283d1020617240e545358426063c6a684c5089a34f402d82050a6a0c141848ee5ac42350a29ad1990c32131421b85110a6e34e40f782091a8a033c3ad8cef1a8214d469d4213831e35342268d3d098a10dc29b8d3903de14448cc8619014e12a46aa928f1aa608141bf909084130e1c94f9544840b0a84b25418f889a34f426284370a6e34e40f7851123321864028805b01c6063c6aa95d11a8a0e1c05f814f064e1e6c6a081eb9f82484a0c7c44d1a7a34e40f796232b8902769478d5280b752c46a6809d0946352c2538d511dca352402d95651a9d016e02d8d3f2962353404e84a71aa2084c6a282111a720e1c1038d3d041a458c06785dd02ea405a04ed4b11a9a033c0c78d3d013a35141078d3902e6084c6a885db0416458c02d901d1a7d0276a588d4d019e516404e818f1a7a3b946a4805b1a7e01340f580bb062a02a43db82051a7208446a885db0442586cb2f8d4e840b016c69f94b11a9a033c18a8ee51a92490c2889158813b52c46a680cf1dca352402d8d3f017601c404e8d3b0412082c69c8d4520e6490a101c52d1a71063ea588d4d019e016c69f81eb031e080c1028ceb1a724b846a240cf819e034c91c54598c323b94a2c8d489dcb52c46a68ee52c87112c6754ee59dca34e4b2381932c85591ea588d4d2c83111c6a74ee5a9623534252805b1a7e07ac7728d3d01a6590428d8d51042608346a28d3b22c60c541c380711f8e05ac0b88ceb2c8702b48185641a96235347728d3d01a61294b208d45041634ecb21817319dd590e02d8d3f0612350ca588d4d089658d2b20d4b11a9a3b9469e84a501a6112c675805b1a7e02b418a92430c3e3ca46a94ee5a9623534252805b1a7e063c1008207040a33ac69d8d511a8a033c28d8ee4ac6b3cac67554ef896a12c46aa94eda51e352272ccd431cb23502851c2eb090e0efc85154d588a235243238f20a96302ec05684d8a6df034406692399a7a11346754241856a4cba02dc05b048242ae1598cea8fe70c34b28424180b65904120805b017602e423284511a9e35249438647086e355429687f31a71090602d8289048233ac15a8d5308c611446a6834b9e423522120c2b300b501b621e8d4880b7090402d8ceb00da0d2a02dc241040634f40c180b929da090402d815912350906120936f1aa60d2c1bc844d1a7a42ac6aa8d3900b607ac90b8d4301a20c3437081732472053c1a0876b0f354dbeb2380b9046e3f2631d8292848334e405c8ceb2cba09047e48d4f08ca113c6a992271a9140be0bb8cea848334f41028d45040e35441008d3b048253546aa84b50632590c066902e848334f41028d45040234ec02d8241047e35041ef83c314213f267e48d55215708dca6a4fc999d605c406581eb28e659647e48003000a3f1c18683132156350cb1a8d409f9305c402d9659019607ac9b7805f001a3f229b7d65d0092016c0f580cb2cb240ec7db8d3b0632082c6a252398696050c28880ad017245646a4851b1aa2084ca5882372bda3ca4a6a936ea2b302ec21b434b815a02e491c405b81720a6c8ac805b29de0a6c8ac805b069634e4036c0ad02b201b28acc29b015a05ac8ac806d19d54566b2d834b85360d2c675817700b50d2e1a5829b22b218ecb23cd49015a569c6a3843f2ba945666a9921705570aac6a1434b853602b405c915882bb12cc6aa405b8172598c6a9918f2cc6354c675804903d602b405c86190c6e18ec6aa8d490966016c69c820f0412080c6a28d3b1a7a0c6403880cb088a1e143c58d471ff62104365815d052254741198d4105960bb419b834b1a850576059828d02ba457a02dd6631aa618dc6aa863b1a9212cc675965700b6354410982072c8e34f202dcd490a36355430c81eb015a) (ReplayFast.packedGroup 6 0x128400e847708ea102c24484291a8d0b0e25080ed004a131c26484c31a9235446a58581230210341614229848234fc02680fd1a7601c407f82b701da00941f681f704520e641fb87a30596128426384c909861e346a48d511a9620542c09181081a0f0c2e0847685970fdc3d18229073203f469d81f707da090469f8071020203fc15b80250596186431e862d1a92354c1c485391a820fcc1c0868b0d3a35446a584b10b02495a29cc1f7056e03b411a83c30eb63fc40d884ab0f7a15f46a58ffb090e1a2c167438980b60a841538d432c4233aa1c0c3f30d362012165c3f70f4608a41cc80fd1a7607dc1f682411a7e040407f80ed004a21bc29c82cb1a9642ac1f98f3d1a8215f478d42cb845214e41cc80fd1a7601c415b81f7048234fc02680ff020221bc3c587cd07ee1fdc3d183ed01da009465c8f5d07e635043ab82350786408483682cb0e221f240d883eb07120e042f486af0afd3d76026868b0eae1c4434d8f5c8a7308a41cc80fd1a7601c415b81f7048234fc02680ff020221bc3c6881507ee1e8c1f680ed004a354492c8d4b0b0246041e18d4107e61a6c345871108ee10346a4853922f5496669d90ab2313165c24350ab809a1a2c34e8f5da8663502437c86f1aa212c42568d491a963ba68bd91892b6921be2898d4910de12ac6a545138a6e45ea1fbc229073203f469d81f7048234fc0268071020203fc15b80a90a2635441fb84a5094635246a585370c7a545a1fbc0ff020208a407e8d3b03ee01c415b82411a7e01341cc80a90042016c25080bf0a2635443e083ed004a35347fc80e31a8633ac14f83f71a9212ac6a5886f0c323fc46a0869d07e521be36e88138d3220163ab87108a2712c46a483f78c7a41da1ccc02100b6030406780bf097a3532114c0fd1a7607dc1f682411a7e03fc15b80ed0042009402d8d550732030406780bf1a9a12e425d84b71a9235446a586230b020fdc2898d4f045221bc40995111dfa170634583f31a8108a60678d4d0976354425b8d4b0b0202643d1883f035e17040e6821b045234f21fbd18d100a3bba1cccd5501fa34ec0fb82411a7e013403882b707ee3d743c580a91fea3f0441f8803073214448558d490c4610cc00b8ee8a157144407e8d3b03ee14dc2968d511a9e175c7f7cf211a990e6607e8d3b00e20adc0fb82411a7e01347ae878b10823fbc6a883990c4610ec6a44399856e544434583989fdf090469f80fd1a7601c40fb8f5d21623524311928d1ee7575c15196351a853d7607f80fd096a12cc2578d511a92352c7b1951687ef35541208d3f009a03f430c83f70e5e0e647ae84a90966353478b8d489ebb1a2c30c8d551a7607dc03882b70f162104366439981fa34ec1f682411a7e03fc01283f31a820dec1cc43f78c32355407e8d3b03ee0fb41208d3f009a040407f82b7003a009438885f90be60fcc6a0823507860fdc16582ed0f961d6c14d826c8f9703fc07e84b5095212cc6a88d4d1a923d8c78b43f780e20adc07687cb1ff61e8c3c281b1096612bc2be8d491eba352a1f9c3d905d50e669098fef0f81090607e8d3b00e2040407f82b704820de41cc815507261c446a281f71ee6352402783f3051219142fc8d5524b24a742598d4107860fdc3c587f920d90fde94e8d41003a008402d80c1019e02fc0328d4d096e33ac6a596010d1e287a1f9c24107260e64010805b07e6030406780bf1a9a12f425d875e87e73dcc6a4804f01fa34ec12083931a8a07dc07f810107321c441bc8071056e0fdc6aa90ab1a9a12943c587f903ee0adc012906d07e635041df869b2a8142ae07e8d3b04820de41c98d451ee635241fb8d5502aa057c010805b299612f469e80bf01c633ac0c192c487ef013c0fb8071056e12cc3c587f903ee0adc1fb500da16e590a7b9c241072603fc08083990e22057c320917b087a13143af4241820203fc012829904823524324c6410c921c42120c10101fe009414c829101fa34ec15b82409cb3112c6a642c388ee0aee1df92848483191415d824119d50aee6aa84b3009e10b414d8071089a0b0c15d8d3d1a86354c0f680d10f161dac3f9480184820a422dfc4490623353407195cc856f0adc6aa88010d9e0c446a485bf060a009414990ab231e4cba15bc3111a9220042df8305004a1af41868d431cb2434414982b705724cbc6754e59861a350c18888010b7e0c140128e5905320a4415c955a9cb320041898d410d3e0c346a183191a8a1af41888d490b7e0e548d0864b1cb233ac833900d1a99396622291731a8d0c4640085bf0622352c7b98d55063239646a24f73804a3c24323869906ce518272cc3050042016c1888d4b097e02fc40085bf003a0094189830d042635046a1869f22f2396414c82910c920d1417190df1f2658bc0cd91c49cb30c446a584bf10020c4c6a0869f06ce593a188c5bf1ee60d9c1888d450726506caa28d5506260c3472c55458c8e45ec276962b020d0c461b388010b7e0c641888d551a82191c34d9461a8c245eaa82c02101c64152a0dc5bf1f2611aca0d8d550c8e41daa0dc801003a009435e83132226350416c82709ee711ac40085bf060a009414c8f0921a120062df88011aaa0c4c1868d411a860bf47b94801900212f426384c9098635346a493b39aa2352c22595f519d549661b380fd07260f62919c6372529)) (q (ReplayFast.packedGroup 6 0xa5418e831f063634fc6a28d41086e3c7c2888619241e0aee3cc9212852b005c69c82b701da008402d80bf1132588406080e51a9a33ac69e817103de3f1c0388d3b0206041423186391aa507e600b88d683ef192478f41af8f4a1fe485e4017856e03b407e80ff020234ec03881af03ee005c6aa8321065a0c9c1958d431a8a350469f936f0786013414a81f91a92144c6a88ee91a9646042568fd883f306bc00b8d550642350c1958d3f053a0cb46a283271a8242940d780171aaa0cac69f804d01fa34ec1968d45064e35041e182350642350c9b781f7017a01c415b80ed0f7a402c7fd87a11fea0b3c0d884ab0d1607e214ac1af002e35541958d3f064e350411a83211a864dbc1968d45017a03f469d810101fe0adc30c863d0c5a35246a982a10a721f0c13d4017835e005c6a1831f06360c746a28d411a7e0a543de82bb0c320dec90942bb852a1ef40d780171a860c7469f831f1a8a0c6c6a082bb1a920dec45542bb835e02f421c429581fa34ec0d780171a860c7c6a2831b1a820f0c18e8d3f046a07dc05e82b701da3fec3d082cf03621a2c34781f98afa121c6a54017835e02f408080ff004a005c69f81f91a920aec324843d02be0a5215dc1f91a92005c69f81af017a0a1c78f41f981fa34ec0d780171a7e0ca46a283231a820f0c0fb936f00e20adc0fc8ceb009212cc1fa80a883f303f469d81af002e34fc1948d45064635041e180ff07be02bc00e90a70566284200bc1af015e007400b829b053e58a200bd36f03ee06bc05e80fd1a7601c415b81f91aa212d400b8ceb02ce352484a936f0eb63504192928d1a89059e7ab95d91a99005e0fb804d01fa34ec03882b71fea200c3c58fc100b60aec6a48623245a3d6c00b800706f210cc7db851102d6059a15dc1af017a040407f8639086e354c296822988ca353a0fcc1f9095212cc6a684731a9107e6026936f03ee06bc07e8d3b00e2040407f82b70f163f040fc8d4503ee03f469d8071035e02f48438d490c464a320fcd36f017a02bc19282e71a82354c11a8f29245a33ac1148d4883ef06bc05e80af01fa34ec08080ff004202940fc81ed03ee354469e8d450efa11348bc83291aaa33ac6a18d3f053e08a46a4844b048313646a6422980b61e4429b8d530c5e10f20d7c0fd1a760af41e08d49035e07e48438d50835f008402d82bd017e0aec69e916d0596355482f8d430dc612a40d780c1045235141208d3f01fa34ec03883c52b9d0aee1658d550f960aea239c5371e2d0aee07e8d3b03da0f1415d8d4b059635540d7802100b60af405f80c1048234fc0268071056e03b401280a90f161e8c420875b0d9a350434590a2878b0f046a482bd21290f0615d8d4b059635540d7802100b60af405f80c1045235141208d3f009a03f469d807102020adc31184b3078a34f40f6878b078221048c4840b8d161b3215dc2cb1aaa06bc010805b057a02fc06082291a8a090469f804d01fa34ec03882b701da0094257840b1a92188c1e28d3d03da02a43c583c10eb61e8c4208d511a82460415d86cc88170af421b82cb1aaa12bc010805b057a02fc06082411a7e013407e8d3b00e203fc15b85111ec635440fc8581015220fc2e243f39a7a0f16af3916c878301c47ad83790c1d0b2e0d7802100b60af405f80c1045235141208d3f009a03f469d8071020203fc15b80ed004a1d643ae87111aa207e41658d4b095a1604054878b0f1a1e8c41f8fc1102a46042e283bf0a220f041758d4120f6413a1e0c68b0bf211dc8bd840d1a9106be15e82411a7e040407f83891aa606bc31c8d48835f016c15e82411a7e06bc6aa95d71a8658841c041af848234fc15e83891aa608a46a281af1a8203fc080862d004a1d64a6a87110c2217fa0d7c0fd01fe040415e802100b602fc1208d3f0712354c316886f018208a46a2804d1a7601c415b80ed0eb21c443ae8d5103f202a43c687a3107e20540d78d4b05971a648c441af83f232e465d840d0b02460423b8471035e0f041e286910d1a16c428b85c4857b08a46a282411a7e02c416582bd1a923dcc6aa90650992130c161d3b31a990af6165829b048234fc15e82c31a821284058804d01fa34ec03882b7098a12fc2638d511a9635540fc85810f1a20548bb95df07030a8c67542cb848234fc15e82c31a82128402680fd1a7601c408082b707e6352426284bf098e35442ce8d4b1aaa07e42c0868f0f161e341c08fc1102a295482782cb04ba2c2c1d58c9a87e7102c6a6801d07e5102e15e82c31a82128405882291a8a090469f80fd1a760adc25c9065097635246aa8d510c4607e43ad42bd848234fc07e810100b6033c1cc8d4d1aaa12e425d84b71a9216747b982bd19d6032c69e8ee52c110af669d80cf1a9a12dc6a584bb1aa2160425c8d55057a419c32742bd889a34f40688d431a7e033c6a684b91a92188c15e8a52858703f469d82c303f207b46a88d3d098a12ec6a483f7abce3532161c01d058612fc25b8d491a9a0fce058844b088e33acaf88066858703f469d8071056e12841208d3f009a02a43d1878d102a0b0c05882291a8a03b400e80251a960e0417583bf2302354426284bb1a9235342258ceb0c1e055403343819a9635542508071056e01343c688150f1621043459113059616046a884c5097635246a68623081a1b1c26784728597) (q (ReplayFast.packedGroup 6 0x35141c390432002434a0d7d36f035d06c6261869d05d6070424341af802e34e415b81fd1f79059e40395150865052e0d781671aaa052c69f80171a7207d415b805b06420e640d896211f7a33aa0d8c1671aaa019c6a484c3099212f416141af802e34e40a58d3f06fe350c0d7814b1a7e019c6a480171a72008402d81b11a8a0a1c25084a51eb202fc8b68ceb111634f2143cd43036235149b781671aaa005c69c81f500e2019c6a482b701da401428d87a6836306bc9b7814b1a7e005c69c81f500e2012c15b902d00ce352400b8d390042016c25084a5017e3534071916d19d6498c69e41afa6de059c6aa814b1a7e005c69c81f500ce352407680bd065a0c9c6a28d41070e0f0c0d783c5036212ac2be8d4b0dae121a0b3c14b1a7e005c69c81f500ce352415b862309660a541fa8d4326de059c1438ceb070e11cc6a243f5852a02f40338d49029634fc31180171a7207d4076805b06360c7c6a08d45046a58ec1e1838728b214444558d510f7a1e8493d81b0852b019c6a4814b1a7e188c00b8d39052a0dfc0d64295802e34e40a58d3f06fe0a1e0338d490966005c69c81f5056e01c40a58d3f0c4603b47e38f5b2bae350c02e9634835b019c6a480171a7203b4010805b0182033c05f8d4d097612dc6a88f4f1a95052e0338d49002e34e40768021004a016c0a581ad0182033c9b78d4d1a860c74823901d1ff20a6414984b71aaa35441bc82b91a96354c30d8f4e835b06b400b8d39050e0c8c194831d1a8235146a1837d07890a1e1438d5500e2005c69c81f5056e012c0d3814b035a02a47a680671a9203b4012805b05320a4c1bc8367201a401482181071a9a14446a884ef09761752143c071002e34e40fa82b70096069c0a581ad01523d34a5d80671a9203b4012832b05320de41b390431aa21d741cf41ad80ce3524010805b094212cc25884a51aaa35446a6832b29963fe405f80e3251e33aa0a5c1a700ce352401281ad06520a1c1fa8d4302960a441bc9607002e34e40fa8071056e03b47e3876102e648e20a5c1a7002e019c14a82b502950a562058d4d035a0ca40338d490042016c31b84bd052a354a205c0671a9240349198d5487eb3d5403880171a7207d415b81a7035a0ca4143804b00ce35241fa8d4d094a02a47a680ed00b60de4af08fc71a7a05ac072822e87eb069c0d6832900ce005c010805b01d240740a582b921650a1e30c80671a92005c69c80ed0042009402d80c1019e4dbc1cc80bf1a9a350c0a584bb096e0ae480a8d511a960de47a741ad802e069ca5d8025050e354c0d6936f07e906b61438d53002e069ca5d8025035a0fd66a182b9202a0d9c1cf41ad802e34e430c8d45050e354c31b8d5503f2012c0338d49096607d415b80710f1621041e28d41035a0efc205929c835b005c69c807103ea03b415b8fc702d6012c3c287a11f9a06b469e81cd04550f1600b8d3900e207d407682b71f8e05ac02587850f4242841e181cd1f9a08ac69e42879a8a069c0338d49002e008402d865702960cac14384a1094a0a5618880be850f005c03381a70cae052c19583991a7207d40388d4900960adc076802100b602a47a681f92086354426485bf017d052ea5d95910c961c2c083406780ce052c0fc8d448297005c69c804b02960a541fa8d3f0a2634ec0fa82b700e20a1c3c588410c76354c3238d550c32016c36f86ca850f0f1414a83f51a7e0a1c010805b0182033c05f84b91a99144e08181050c9111de00b837f1a710f1603380171a720f140a64473863e0c946a18d4126de0a7c3ad43c5878a33ac0a5829500ce0de400b8d3900960094323863b202a54741488d551aa6350c6a083290dc24dbc1568d4503f646443b5951e878b0f141fa8439856634fa1fac0171a720dfc03343c580ce0de400b8d39003a009403480af052205320a5c067002e34e41e29655029633ac25082950042016c1fa80bf22ca0cb4b1b8d551e2e1e0a1fac0e3031e35342538d50878b052c675844d1a7a005c0b98d388297005c69c83c502ee052a1e2c4a1052a019c1bc802500b60f1405783f51aa60ab41538d43208e34fa1fac63b07bf0a8c69f43c58536016c1488d3f054e0a7c6a98d430c6a4a7c6aa414b8132029425082950c32005c69c82b701da10dc288814b1e9a534469f86470c760f066aa8d5305cf51cc11442cb9a8a45946a042bd802e34e4010805b05790a5614a8f1e857b42740748d45208e0e1c69f429580ce0de400b8d39004a02f414c814d86fe34fa033c14d098a354400b8d39094207f425c8d4d019e03b415b84bf1a9601d47e3816b01620074033902e829b005c69c82b7003a016c21b8f1f0a22186415e8d4d029a33ac226950501c634f4034806703de0a6c143816b212234fa0a6c2951a8610dc27685111e3e005c69c80ed029a149c6a881fd02a23d340bb936f0c32005c69c82b72a7234fc32486470206355469d84b519dd053614a8d4326de3c7c30c843709da3d4400b82b71a9e14fc8b7814d1e9a54e469f863b24390a5615e8d4d1e3e10dc010805b052a03a480e904b2c6d0af621b80171a720af46a885271a9e0b2c2308cea859711340c781751a790af60678f1f0c3210dc2768511002e34e415b80ed03fa129c8028071001e34ec69f81030c91053600b8d3901da1444293916f02990a5600b8d3901da) (ReplayFast.packedGroup 6 0x350c02e84a100b602fc032928f1a7d019604c80a5014e3ef202ec32b065a34fc9318d44802f019c6a4814b1a76040c0828017094212cc25884ab1aaa35446a585911026121a00bc14b1a76005c69c82b701da008402d81ad1aa201740a880651aaa06c426480bf035e35348b6906101c634f46a18ceb02e249da0d7c151035a35440328d55036206bc02e80171a720adc076822f1a7a07bc1e24065835a35440a881af00ba052c69d80671a92005c69c82b701da0074010805b03d6350c8308d4d03f20a6c1398d3d03de112c675962101c213040328d4b02d601d47f0427382a206b46a88021029634ec0f58d4320c23534117c0672bce35220fcc151035a3544010814b1a7607ac6a190611a9a019c6a481f91a7e188c0d7805d002e34e415b816703de579c69e41eb80ce35240fc8d3f0c4606b46a88151035e017400b8d39056e0084aeb816703de09cc69e415180ba07e469f80671a92005c69c82b7045e054415c8d550c46490c6a2831f064a350c6a095d72c7e3fc46a687c5101246343198d4b1e32351a0a8c0bd00ba07e469f81ad1aa2019c6a480171a7203b404a80cf26de35346a182bd06420c6c0a88d551a821e6c31181ea857301740fc8d3f002e34e415b80ed065a0c9c6a28d4103f60e1c28c422f80ba07e469f81ad1aa2052c69d80171a720adc07685911a9601d411782b91aaa0cb46a281fb20810ae6117814b1a7606b46a885911a9615f402e81f91a7e019c6a480171a720adc31192431136351434783251a8108be05e805d035a354400b8d3901da0254067936f1a9a350c15e8321063605446aa8d410f2a204415c405d83f234fc0d68d5100ce352402d851100ba033c9b781af1a9a350c05e82bd06420c6c2ea8d551a82188c909918b057101760338d49002e34e428881ad1aa2052c69d802100ba07bc69e822f04e743641fb422f815e02f479a81b92495017600b8d3903f234fc1bf805d1a8a06b46a882732c0901760338d49002e34e40fc8d3f035a35441c3822f04e635540d884c90862005c69c82b701da3f1c0b581f91a7e3d6c1c48d5300ba3d7c6754273845e07e469f81ad1aa2052c69d80671a92005c69c82b701da008431182731f8e3d6c0b595d71a8641846a6844b1ec233aa139c0671a9207e469f86230d7a06b46a8814b1a7601cc03a88ff1a82352c2608591090e1a7c983422f83f234fc0d68d51029634ec0338d49017a08bc03980751a82352c1938591090e355434f8623260e23fa117c22f1a8602bc0fc8d3f002e34e402582b701da00747fa8fc7201605ac1398d55064e3504827829b053e0194675427380ce352415b86232bae09f2117c1f91a7e019c6a480171a72012c15b8321063635546a0862300e609cc90941f9835a35440fc83231a820cac6aa8073056e0c746a1936f002e34e402583291a8a07ec3c68815057202f4076805b045e34f41e285110ba90ae60a58d3b00ce35242be85911dfa352a117c1f90646350403982b7063a350c9b780171a72012c1948d4503f61e3440a832b1aaa02f40d68d51029634ec0338d49045e144415c8f351a9615f477e422f83f20c746a1936f002e34e41948d4503f60c8c6a08073015e0adc076805b1fc205ac11742878eba35120fcc1f900ce35241438d550576590a143c017035a35440a58d3b020a040c012864505321d7414342bb829634ec08280671a9200740108025216e0a4414994710c62354c90b95c71a850ae6260957683f306b46a881af029634ec0338d49002e34e402582b701da0084012805b1a9a436425d8d3d017e07bc0718ceb02e207e428885d50afa16446a58075081a1e143c38811005e11c41888d47091243220fcc1ad1aa2052c69d80671a92005c69c82b701da3f8403a84451a96351c2c88f18835f008402d80c1019e02fc25d8d4c835b06bc69f81ad06f207e49b7962683f3052c69d81f9035a0de401281af1a7e0ca414c8105020619148a88d4100e6355430c8291002e34e40fe80671a92146c02582b701da00847f0878d201a20246a688a91a9605cca7a8d3c835b06bc69f81f90652005c69c81fd00ce352428d814b1a76041408182b701da0094821879d101206b4802807300ea00446a08d4b08660f4c30c929d05321a7c1ca8710835b019c6a4802526de0e640d68d43057235520fcc1af1a7e019c6a48021004a016c6a281f905760304067936f1a9a350c80e831d1aaa06b415cc61b0c32354c15c8292857735140338d4901da005c69c81f920861e744048fe5035e34fc0fe851b029634ec081804b056e009480296130022350421983230c320a64143c72d073d06be23b81af1a86019c6a482871aaa188c15d80171a7207f428d82b701da06b400790048577019c6a480171a7203b418d831f1a8235141c382bb20850a1e0d78d43002e34e40fe80671a92146c0a58d3b056e03b402d8321073206c47f09005050e05ac1bc83871a7a35140728407036e089a0d8c14b1a76009403980751a8206c46a54287835e350c1908399002e34e40fe80671a92146c15b80ed078906be00b8d3903fa019c6a4851b056e03b49b781af19d6113469e82c31aaa0a1c1e2c1731fc10a1e012807300ea35046a582870d3a5502161d36f002e34e40fe80671a92146c15b82958c46575c0b34287829634ec0338d49002e34e407683bf07a6)))) (q (q (ReplayFast.packedGroup 6 0x1efc1fc8d3b077e072c2be85911a9612bcaef838a801f593414d80151aa6014402d936f001e35340718209097202fc18282871aaa0acc8188d3f02d6013430e82c3031e1fcc6a887d50ed612d480590db0f150a1e2268d3d00a2003c6a680e300b6082425c80bf065a35140f8832b1a7e0c9c6a08235060a0a6c00b903102d60dec81382791fa234ec3e081cd0fee06c60d881c28413003c6a68d49050e00546a9820902d6160cb30428781c600546a9805100b6187c30d8d3f1aaa0cac80842099a92082469c800f1a9a038c14d801500a2016c14b828700e601d447f8d411a9612dc05f94e9064e193a14bc4b105790a1e2268d3d050e351402780e326de00546a996190fa61fcca118d54850f038c00a8d5320ca355430d86e1061a12cc3fe809e84134dbc14382b31a8a0df42268d3d03de050c14d80151aa634fc1cd861f11c64a342178208850f113469e81ef001e3534071936f053600546a9805100b6576c1438d3f209a187c1bf95d92c063d6a143c05b00a2038caed829b089a34f419494eb017e354425e95c11aa9003e21c80151aa6005c02d800f1a7211246a4922f08be353a04fd36f0681003e00a8d53001e11246a4400f889a34f40f78309009a00546a986e526de0a6c007809f1a9e400c25184a7206d027e00a845f1aa5003e03a8d4b00e234ec0398d41013e113469e81ef06124dbc79f8f410a221864007924306f245446a2401585820a1c6aa94ed089a34f415d8d3902e6419c6a6844d1a7a57cc6a582bb1a72005c00a851b1aa20a5c0388d3b03d2452214bcf2b1a8654dc15d8d390096113469e81ef20ce353406784a51fea3f9400a851b1aa214441438d552be6352c261805b0baa16443ae91632126351200ac44d1a7a0aec69c90671a9a033c7958d432a6e12940f7924d056e49dc7f3843f002a0de46a384332b4e1864057829702990ade7958d432a6e0aec69c90671a9a12942268d3d03de033c92682871aaa57cc6a584c300e600446a08433064e1a7430c86dc850f3cac6a190671a9a0bbc6a496411a92419c6a682b71a7e575c14342efa0ce35342548f2b1a8654dc067844d1a7a0aec69c81ef009605cc0c78d510bb608843dc87b10ed621348ab8073001a0a746a090171a7e0de4a8e42bb85765752110d36f04410b0e2268d3d03e60af629a8d5085770af42268d3d057607cc6a885371a9257ccae58d4a857b005c02d816320ce353422682bd1a9234f4af98d4b057634f40f981ed2102354215ec16b089a34f40c78d5103e60aec78b8d4c85770aecafb8d4285770aeca9b844d1a7a033c15e8d49058605ac0c782211aa21ec425382ef1e7e352c47b918685df113469e816b04421ec441d818f21823542161cd3d019e005c02d81630a5a14dc6a78d51030e129c45e88b90ec90af62238d4f03263d7a15dc44d1a7a005c2ed85dd2bf6354215cc039004d0ade7998051002e00ecafe42879a9258f42268d3d061a129402780cf216e455c3b58287032634e40f788c70f150a1e9158f3284e707cc69e422983fa07fcb1841eba2a645620d8c3bf21a501666a08d43050e35141398d43050e35140c19633042a0de49b7804900b2005c02d81eb2c2a0a2414281b1126a251c1e18d3b0386073410e87b50f721f8c3b5822907790a1e0c1963326de005c1c98d392bfe0de402d87710f2605241fe9028845f0a246a18183042a016411782871a8a0e4c0cd8946850f0a246a1822f11fe0a0414282a9030658cc10a804900b20c2c13982e3128e0bb40cd960d1fc508be140828505120aa40c18379045e3514185827305c60bb481987d50fc6463c1de86671aa509ce0c1837926de005c1df90d30fea1dccaff422f8552060cb19837926de005c1c98d391fd61dac3f383bd04523504aff87710eea1e4c3db8fdd200e49f469d42298c324dbca8f8661231e354a0f5cd43055208541bc936f0092016400b805b2c2a246c0d8d60d033506be69c81fb208906b6227834a8297052c6a18d530996508c055916d01c634f467581af1a7e06b40f58d41036208a40f981f1050e3542114c37906120aa40c1936f0d7a32e465d82291a8e00bc94590090eea1ddc3db87e50ed608841dd833b068216ac1f486b5236d08a611c81f9802e457a0d8cd431a7a33ac69f81b11a720c24154804926de005c02d90c702d2354429694ef03e63524aee8619088a07e20f5c14b1a86132c6a9942322da34f40718ceb035e34fc0d88d39035a0c24154804903064dbc00b807303d60de48638d5129de07cc7db95dd005e18640fccd470c2a1a020f5c14b1a860c24154818326de1af42658cb91976413c7a987c120163f6c3db87d50ee20cec02f82f305de00bc8db8d470b1e08742d5822083630dfc44541af815e57a20d6cd4f20ce33ac22794ec82a33f5c675414b897a032e07484d8812b33acb298ceb26de350c18e8d3f054e0c846aa861d063635047f887c1107e1fdc18f8d45019634f404a814b032208a20a5c01700b6058c0b085110a6e0de46a892191dde1efc1df857d00cd025669c936f1a860c7469f82a70642355430e831f1a8a033c6a6809502ee08242888f1681db03b42228d4881db0c7402d8fc91aa6485c67580999132118c6a64067839634ea032c0e9203901766758099014a029c032805b00ba0c847fc406580aa3e0a02ecd3d19d6) (q (ReplayFast.packedGroup 6 0x352425c809900ae005404a8d3f0612003c675829f26de016c0fc875b02a20b2a0fcc0091a9206be30c8f2082a3026400a80951a7e0c240078ceb053e4dbc024801700b63f7c7ad800706f20e1c7db82331a7105366a281ff03e235448348d3c828b00246a48f410c3202540048d49002a05146a284b9013234fc184936f1e7e3d4428892431a7214dc3af41458012352425c809900ae003c6758015012a34fc9b7805b22ca350478b8f410c32082491b8d4708b6353c29695651a7207f46a84099801235240a680991aaa12bcb22409980b600246a48057029a35542578d4b0942005404a8d3f06124dbc0078ceb053e02640a281af1a8a4594b1b8f3e829b05346a88015012a34fc184936f001e33ac14f8099028a06bc6a280091a92015c3be414d802a025469f830926de003c675829f013205140d78d450012352402b805b094e12d42568d4d1aaa352c1968fe8828b12840a28d51094e09020a2c00911ca352204cc0091a92003c675801700b6051404c8162828b00246a4800f19d6005c02d960d02d2026629685371a9e354425384b51a9a3554232814a8013005c02d8009014a05440fc851102c658340b44009801e33ac00b805b089e353c14a800906f2026469c816902c214a40c882731aa1026600480950299002614a82031a9a003c6758015012a34fc184829f08a2052c6aa84451a8e002404c8ff31a9612dc104409982d6005c02d8511028a0262004c0951a7e080c6a6828b001e33ac00a829f061209f47ed87710f8a202414a936f088a351c2278d4f002e016c02f80090b1e10cc69e8511052e34e40fe90691aa10a5e0c88162852b025469f82031a9a0a2c00a8309001e33ac14f936f002e016c0a881f90a2205a40b1837902d655d2145c623051507e614a84ab0962352c0fc8d50852b080c6a68015012a34fc184800f19d60a7c9b78167052a0a2e30f814b1aa907e61018d4d0976003c14b8cea82a3005404a8d3f001e054204cc1631a7102560fc8d4d012a026405e94f303f23534007818f19d508a60f58d5083f307e46a98237001e33ac02a801708ba08168af8d4683f307e41148d4883f30ad410281f9046e011c30a94d30a390816007828719d507e604c80550516003c675844503f2351a04cc05500b602646a68fe91a960aac1028d48855702646a6805500b64152114c63b1e41081604c8d4d00aa016c10287971aa1081604c8d4d002a003c675801700b611442278d530296353c6aa8205045207cc0fe8d3d1a7206440b04205861a1034255807526de003c6758049002e016c7fa878b10061fe410288a9086634e4af7839306f257aa102c619231d02660078ceb0132063e2318d528133489c04ac2031a9100566a180151aa6081404a8d3f0c76468204ac00f19d60a8c0c78d4d1a86081402b8095001e33ac02d82ab1a823fc43de8ffb013202fc190831f1aaa35142548fc2813308d404c8d43040a02f425f84c71a9635543b182cc8557063c6a68d43002a354c0078ceb054345cc22b8d468133350c00a8098831f063c6a1429784120a1e2228d468413124c26b4205840a063e0c784d8840b35246a68203801e590a0f6c00f0701063e00a8099017a0d3a04cc2bf1aa5025600a8d53057e025469f86192c9235543118d491fde578c04c40cfac5a34f204cc0cf2c92355404a8d3f0c46352430c8f411a9612bc03a8317001e33ac6a082351e3e10ec8cc83471aa20bb416684610f9a353c90a8202812b18648d04015802a18640f6801500b6187430f8d551a920c847804015802a003c67580572ca500560078ceb055e063c6aa8657001e016c10480151a7e193c102904b017e350404a831f00e63fc46a2900b001e33ac2328d4f11ca51cc8c28d50802b026400a8d48846705ac0b04099801e33ac18e805b0131084e7d482928413003c67582051e3e594a102c00f19d6016c05e8451013235220c7c00f19d6016c03283211a9a063c05f41eda34234fa0c7c4c71ced03866a3804d846e457a00ad5cd001f07b40078d49002a4a52007c04d001e41dc6aa409fa10a34e2026c0151aa6003c6aa90731a86014400b86190c8e34fc18482a1031e003c6aa90731a8600546a986471a7e0a8418480e101c63534372809e801f003c00a8d53009a186430e861b1a7e456c6a4404d809a07b66a6800f0ecd01360268d49002a354cae3964a809b013405880e1801e3cea026c0151aa60134155804d002a354c02d80e1208e081469f404d80b6013469f81ed1a86038482341ed809a34fc11b844d1a7a07b46a882091a8a07c429a8d4d095200546a986e1001e353446588c91f71082600a8d530dc2003c2268d3d065253ac1488d4d2c664b84254820883db00546a986e10426003c2268d3d00a2016c25a81f303da351419480bf0522038c9708d4d0413232c7dc41ed896a1ff4796404d802a354c109844d1a7a01346a881ed1a8a08cc6a186e104123cb2119c04d1aa2113469e81f3096a084c028805b01c2412c6a0875b019e09020f6c4b5002a354c2268d3d00b6574c6a1831f2c41013600a8d530426113469e805b009a02940f881ed1a8a34ec36f8396809b00546a98213009a350c370809f0413014400b818f8faa402c13d823305710136109805100b6038482596211a820c7c6a2837b1fe21f043fb87bd10220384007801700b6) (ReplayFast.packedGroup 6 0x34f44458d4280b7582c6a4800f19d6129c2548d511aaa191c0f54059ac163524004800f19d6005402d82b10512016469e916d094e08a202cc00f19d608bc02c405b801202bcb058d49244e354c11b800f19d60a4c32382e71aa900a66aa805d1aa1005611b8009015e003c675829b052600546a182ad1aa6489c31b815d1a91005600480af00b603a494f8d4d1aaa12943238d48800f002411b829b0156003c675801722be0aa46a380ed1a85000e00480ab001e33ac00b80071a7e000c14d82a91a8608dc009c04d01da351a001c0111a72003c675817700050036004916d0156003c00a8cea8007019c00980071a7e000c00480c1001e33ac02480291f6d000e0088d3900120304057800f19d6016c03980710136000c0068d411a76017c1e987710f2641ec0a44007801e33ac0088d3902ee07b40098095000e019e00480111a7207bc69e916d03fa35440078ceb2bce11846a488e51a9d001e0338d4303da004469c8009018202c40078ceb00923fd47db92612016001c288827b086218640364095802234e400480c1001e33ac03980710136350469d92751f95019e0088d39001203040078ceb01ca34f40f78fbc8027004469c8009018202c40078ceb009235140fd80131a8603a40728d4d1a7a05c40338d3f070e194c15380951aa5019e0098d4300ce3d52009c067001e33ac009829f019e08dc69f4013801203040078ceb0092004469c8d4503f602647fa900b1fca21343d880b101c234fc1c38f5b01aa027c30c80130896483c6a48511087903860708029805208dc00480ab002e009a070c0111a7235140fd800f19d6012400480c11fda02660338d45002234e400480ab001e33ac00b8073000600346a0823922be351c06780990ee21e4c0bb909281ab0e1c13c40cf801202bc0078ceb05360a7c1488d3e81330024060800f19d6005c02d845700be45b406740679a8a0024055801700ce34fc04c80731a8208fc1028009001e33ac06a8d4301d2115c6a640d5813201c469d800d06f2004469c81fb0012003c675801700b603548b68d3d02e2052480c879b039a1fe40d840d5801e115c675409986f2004469c81fb001203040078ceb009221347fa87b11fca026404fc0111a7207ec00480c1001e33ac024801700b635348b680e91a7a350c1d18fcd1a76587c8034099802234e40fd800f19d60de404c87611a85026600480c1001e33ac02480111a7207ec7fa8fe506f2005c02d80e51a7a05c41d181891a760d8cb0e8fce812b02547fa8fc72016004c13f844b0c32051204ac00901d235340078ceb00e60a846a04067802209d41cd4015802e115c0704011801200440748d4d00ce003c67584611a9e14b473b401180ce00546a4852d1a9e350c0088d3f0612003c675829f001203042308d4d22da025469e81ad0f6e061430c94d0812b019c00a8d490a6e35442968d4f1a86003c675800901ce34f40c281f30bb2088200ac00f19d6350c0088d3f00ce144400a8d510a52582200ac309001e33ac14f8009096200540f983f2802b0024060800f19d602640b340119a860024060800f19d6005c15480951a9200443b895ff03060fca008c0951a92003c6758d43002a4cbc02d801702c20e4c6a2830b0722019c3998511013e186431880110e2214c46a8409f801202bc8c7409580b6005c00a81610722019c00480b10a6607da00ac0670012003c67580951a9214b46a7846100290256033815b001202bc0078ceb046e2002008c4b10ffe0024060800f19d60124219844b002245b4139884c80cf0024055800f19d6005c0338d49012a34fc11b915f050d02560338d49001e33ac04a80998516396204ac0951a860c240078ceb053e019c6a4801700b605a40b1960d02d60de400480c1088a09f4aba84511a8e112c7ed809b1aa645b43b896171a7902560338d490012003c67580e91cb1019e00480b1086d00568b681a48013003c675801700b600246a480671a9a005404a84c51aa207cc0fe8d3d1a72026414b9158813300540048d49012a13146a881fd01aa34e204ac0950012583a04ac0671a9a00246a4800f19d6027c0078ceb012a34fc0338d4d00b600246a48057013235148b28d41029a115c6a380151a7207f46a88527017e011c0bc414d8012051678f8d4881ab019c6a680091a92003c675809f8a5a456204cc015001235240fd81ff013d00560a28d4100ce35340048d4900ae005402d80991e3e459405f84371a8a0c9c06a409980ce353404c80091a92003c6758015012a34fc14f936f098e12fc6aa8d4b0dc601d40a6843b0c320544ae78d44829b144400a80951a7e0c249b7800f19d6012404c80091a9212fc6a580750f1a1fec421829f00ce35342638d550dc60cf417684c51aa202f40a28d410bae1b246a7868b0a4a14ac122414580ce353404c80091a92005404a8d3f0612003c675829f26de01243ad91910c3221047a090771a963554347908e80cf02640048d4900ae005404a8d3f0612003c675829f26de016c25c8067017e0c9c6a08145035e1d6a0a2c0670012352402b84b900b602fc196814c80cf00246a484b9212a05146a58d550012352425c805b00ae07e40a691651a821a3c04a8d3f046a026400a8309001e33ac14f80171fe21ef47fd8811059e0efc26b848908ea15f40d5806683f305146a580750012))) (q (ReplayFast.packedGroup 6 0x178e2d582728bc354ec4238717082613342ae827f0bce07548f345db8b4e263a2ebd3630b5e4df22e0c98b122e0edc4df45bf8d621aa460b458f89d61724956872b219a14fa2c2c58512d21aac4b745858d621aa44b34583aa56549a2bfd50b17c10cae1e28c0e85333bd414c832b290114e62ae8ca4860b13fc41483048a6f20a41b94535a3f214c629490cd228114b660d852ba78e2ba2290c1030391147e38f84e30b6a1cdc290851e81c316d426680e08a3716d426880e08a3319dc922451789a6133c61b4513823e04bc013434b8d6e0d2a263c5a12b2505d60ba95ac898b169c9d144b98892567217bc6af05ed10e6012843889631c2c53a42ff85fe20d2256c0392b9112ae1768d0c894317e4aa9423d847a548a249c5711ed911de38e93dc88eb0144a6744738e2e4732238c73b0d2d11461b39466889f1aac951444d8b56501a21cc01d12ad10be38c9394881716a4881440786ca4f9a1fccf3f1e2e126a1fbc6a10d4e131c47343f59cd6302206cc0d9250105462c8815087e7010c7cd43df8e0e432a076c0ed2b7a113c22384411a4d03b607683df08b6114c69643df9d52118469240ed81da3aaa1e2c949043226ea1e1c5a90832157cab043c18262027a1dec71311123ec442986f523ed0eee2d388d503d90e8e2ef8fad0b090e662d49596872f203c77843958bd60adc32c86f103550e4e38e865b0d723ec21c5d53d082a45721c4cfb10e6e1bec904414b89ba4b3c0a541b18d6606c21c3c5a724790e0638b910486ff1c5c8d5437b8e5a50341b183fd25f50d2e2d6939882cf1c5c0b34347821e46ba1a0c3eb0d6a222219ec7150cba17ac35b8f452a7903b60768ec28677139c9da9082865b1ad49b043298226536a191caef06432d0c1d58c26863f540c0968f9c862f11f418b431b936e1ac44de43178d4e1a9438587510b290c5636790d086231cb4a3d42eb8bf217ec175430f808a5632184c6650c4d0c161ab83e106e5084e1cf83a10652084a179c35b28ed0bbe2e4937885cf17248fd42cf8d7a1b8c2f1875e859b1724165c4eb22210b0e7ce812d20b50af635c88510fb64bcc30342bb8aa63dda005c0f100150ae616490e8856f152403642ad881e5612152ced7054a398a155c52929150aa62cf8551054f16d481c42a189ce11f494b850c853f1aac9cd405b8bea01748f68239007e0bfc02d42978c6e543214ac98307c62692145c3eb15390a1e1f583e5152509fe38b913484fb007c012813c84f704cc090929284f3011421542738e7a53e2122c4b10a3610ca120c1e5007a078a11fc04316a5026e164809a846b222437d8604846703ec013422f89d22dc2114c35b2771075e1f2910f03ad088607b81c4841313bc78942058e5e0a247d3815b0e1e1c340c2947084071784422858483ff4a940ff86710cce32a20ffd2a5196207e630092a5268d07de033867127a907b62af8fb083d70f4c74041db804a0074136406b807201aa0d8c4d10dcd06be07e839e835b1394a5a41ab88324a0a0c7c41f0a1906261ad912304c2057c0134185808600e40d0417b804e0474a69417986b62ab20b8c6b32739059e2d7810f22090576260917c82a30834838414d86c652920a5c7070e1e0e7a0a4c4310c55051638c90f281db56f422b8d2e81d732f465f81da81d31ac432c85eb0dce476c30240e18b461ab423790ed2a95013602a804c81ab33fc0bd40d3881e560a067c3570d560fa4ab682c905f2074c1b940a589ca555204fc571223502761f586bb00f216c4782409b8d5250ea04cc40f0c1902562bc850880db137c20c85ad09f1019e338860c80bf0b64353405d88fa1a9a02dc08d015e03747b782e480b34f4c2d785ab18d500be055915f0aa900a6649892918d5005e24c849d002b037404640138112107c24e40118e761c5c788400f8e1a1c141ce400d81a642ba004c0892945001e23d90d0800b125c8cf4003800e003c675800d000600240088d4301d60c340028d551a9211440a54011802234fc00480ab001e33ac00b82370562004a008c00d0006005c18a830f1a8a35040088d3b03d2460a008c0111a720dfc001830f1a820024055904d1a9a0c246a18007001e33ac0068d3d02e2030481d802f1a8e45cc0c74007801e33ac00383de801b000c00480e51a860c240068d3e800b000c1858d45060e35041868d55061234fc05180111a72002406080b1001e33ac00b8647087a05dc28895ff1dfe1dc2001c0111a720024060800f19d6000c0528015000a016c8b6401580ba350c0078ceb053e005469f40058006003c02e800901d600a46a58d3d2c1635240088d3919d6016469f80050ee21e4c7ed8f3f1e82144430c9625112500a60088d39001e12bc2568028800b34f402c8d3f002234e40078ceb02e2017400480eb1a86000cb058d490182017c0028f211e2e186428895391e9a224a02cc00f19d60164001960b1a9200240578237244e3c241e04015802a000a02ec003014a004469c80090182003c67580e91a9a016e02d8f8280b3000cb058d49014a004469c8009018202c4057800f19d60de402c8d3f00ba12a46aa806701ca34f40b88fcb07120272033c00306f2016469f805d094e3544265960b1a9202940088d3900120304055800f19d6350c075829f22fe3f2c293916e80bb004469c8009001e33ac6a6916d01d2) (q (ReplayFast.packedGroup 6 0x13c25980c91f9e3a8a064c6e3182210fc75b40c79d3e38c46bf8e991d1a3714254806f0f0d029e79582b300d6029c6fa81931d29029e159803900d202bcaf6805100d608dc08b87950c621cc40b58e57014e0bb480f80a106de0d6c7d087b50192062c0c992f91b9e363c73d80c71c4503266ad82f11bd9029e01882b3007201a407180c10f1201ac72b80a71c1638346ef8d5b1c12065c3718da321aa1f643c040a7856601ac0b587891cae550c0c581931b9e363c7508e4703aa52ba018c2b3007201a405795ed00a201ac11b81170f2a18c41bc8f2b0f12395c01887f901420bb4053821f0192550c0c98ea106163a5210fc21f061a364c7678e4b21ae065c6e9421f9d2a38bc6be81970f31029e159803900d202bcaf6805100d608dc08b87950c621cc4a2a80a6819338341868df4814f1c44a6087fe80630acc01c8069015e57b4028806b046e045c3ca8631006212b406480a12902103405340a180a200e411b82b3022e01a405795ed0e62407c1ad87b500d63e840568d1b01421c4477c83d8814f3cac159806b0ffa200c0c980a68193014401c8237056601a405795ed00d6045c3ca86310e6200c480f835b0f6a3e84256861502d6038c0568f2b0f12395c0a187c3243e3be40509481081a087c189830d1c3a35cc7398e271cde07443cf80c8843f029c0cb8f9c814f3a7c1838e8881430acc01c8069046e045c05795ed0e6200dca78403180a200e41598069015e57b40358237022e1e541bc80e30f12395c17680310142029c0c0821f1caa065ca698615087e390a10fc2b31cae01ac3c4803900d2038c11b811706f20bb40c080af2bda18c4398803706f2534c30a821f21ae10fc6c5421f887e372a0c0ced91ca2366c0cb90d71bb1029e22084471d6a18543c940a180a200e41598069015e57b40358237022e1e5405080e31e560c34053844708823a3c30a875a814f0c34018805100720acc03480af2bda01ac11b81170f2a0bb4318873106f23cac3c48e57014e060401b87ca83030acc01c8069046e014405795ed00d6045c3ca86310e620e343da80e301623cac72b819729a6185424f848107fa1ee2053c30d063235e47158e8d21ae065c6de4031856601ac79580a706320c3401881812a86064c7464181856600e403480af2bda01440358237022e1e5431887311e5637dc6f980a3a43e530477b85728063029c0288039056601a405795ed00d608dc08b879505da18c439887890a8e1f14186831901460acc035816b007201a40718f2b0f12395caa1818b1af23a2c7158dbd0bba00c40ea821e814f00e4159806900d6038c79580a71bf23a6c0c984471d3d029e01c82b300d201ac17680a301c63cac3c48e5706160604053877f2a86111c752477f856600e403480af2bda01440358237022e1e5431887310f121f120c0c16b0326065c6f38d5f1b4e00c40ea877e814f3844aa18ea681430bb405380a301420acc01c8069015e57b4035816b046e045c1bc80ad1e561e2472b956b081a201c3fe88032a86062c0c9839102aa0f5c6ed95bf1caa3a7c74481c303023f52403c80706260c347138d731cea435c0cb8db4900f201c1838e891aee38a40cb90d71b75201e74f8d811c66065c86b8dc690073cac3fe8802881b0acc01c8069015e57b43188237022e1cc430c806b02d6038c0588f2b00a210343fe8801100737c41838df890030acc01c8069015e57b43188237022e1cc403580510722056c38887ff9dee152a3fecf2b06320c4c1868deb2a8639b2206c0a701460de428a814f0f3a2024219840d088e51543da84871daa0c4c73f47f98ff23a5c1898e708ff30c1c1868e7c8fef07bc0fd8e388feb01c478e47f38fce111c75d848b1b391f9e757848b1b251f961eb81ca8f731a843dc46cb89520c3437186ca8fc7491ca6047d59d861b8c74a47d38e2a1c5c63647cd9dee14323e5cd7f1c62435c6e247c9966e2ff41d78a288f8b00dc0cf47c38e621f061ad839e8f7f138c5f247bd839a452215dc71f057500461f280108f734a7418147b58e221e9e27780268f4b0f94594905914211e8e59e8c1b075e28ba3d0c97713260ebc4df4799a1ae37023cbc54d0abe292a3cac23724a21e4e18f826e8947129425484a31d811e461d78b428f0f07547e7478581f64aa23c1cadf07d226b23bec94b076e2bba3bbcc57194e32342a48c768eeb17f416b86a28ee70b641814771838213bc08343d184160f44acf4769819a012418684b31f6d1d962fe85128ec73dbc46c9110822f01a40578290806f014401b956281e313ac29f40c78062031c17880f103a6045a3b0c35b1f3a1c44281842a8eb7011c11b826f00aa54747ce915f024a10aa372ca0b141e157c503407380e601bc6ba46df85b25202369c5ad08324d540d546cd81161bba364c6c9188a1aec56446c98d721adc55846c790ea2b243578cae8d331ae435b8a948d2f17bc23946918cba17aca9e468f8aa2138c2da90508d1b1ac48ea4653843215843d4464f8e2a1ac413946478e2a4c3a31cc40f25d5004627081a90e7a004488285d903ad18de336926c8c671344376462f8a26027a316c46b062918aea2a80270bfa480a1dec6710d6e0ef2313d31915c9184636990d08c1f1da4a9441118492095c01340c3818646e2086c60f0222043c0868b008c1f254c48c81131255) (ReplayFast.packedGroup 6 0x4c1a0bac5eb0cb218120b6c2e107b901160228c5a822f0b6488a83db0e1a1d4c87a40f38e2a4baa077c4e71df103262d58fb0818f173494c40a787c60f944c440a380e634d4a6e8ec681431c34384870f0ca20774ac8407f856a3c1a03ec6a10d4e0c9c8614075882a07da039d221097234c2037d1a30f1d01ae20e926a8043008483f8f9c80d301a40e981d11b6501a600181cf1add013e3368bce809732b4657866d196d00de33a867122d219f4531400d80a200e411b82b300d2045c05780b12bda003432094c1086d00ce221959a80633ae4766843f1dad00360288039046e0acc08b8069015e57b4006863f28de00cc2b98051007208dc159811700d600c40344033846e0acc01c8069015e57b40068051022e18fca604031815e57b4398800d0c7e1e243e2839102b61ed48b5400d846e00e4159811700d202bcaf6873100d6038c3c480510f2a18c401880a7006e200400684470066110471e40338c3205ac1bc80c1006614540ba879d1012012c2598f9f1fcd012e2208eb480671104700400d80a200e411b82b3022e01a401b8547015e57b4035879510021f8c3988631014e038c05880ad0f12003472280330bb23b142ea913d0a9500ce159803900d2038c0068ec90f12391402880af2bda01ac11b81170f2a00dc4008e090a8e1f8c0b58379018202c40568033096a12bc7628ebf0baa164480b80f31c4100ce0288039056601a405795ed00d608dc08b8795006e2004071800d1c121e2472281ef1cae3634037804b00620304027400d80a200e41598069015e57b40358237022e1e5401b8e570e6218c4053800d08a6360a006c05100720acc03480af2bda01ac11b81170f2a00dc40087310c62029c00684531bfd003601b8039056608dc08b806b00d202bcaf6873100a21e5431880a70f1200342298e3a801b012c03780370a8e00e41598e57046e045c0358069015e57b439880510f2a18c4053803102d60de406081ef0bba028c03987f31d5e374c01980f92a42494c07987b30f6238943bd884d001a01f425187bd1da101ce159803900d2030401880370bba07bc025806f0952013e42687b124a500de01882b3007201a405795ed00a201ac11b81170f2a18c407180c11e561e2472b804f009600dc03a8073032e363c74a8e471d9e01bc0f787d509523ed417682f1014239ea039c075006e013c01c82b31cae08dc08b806b1e5601a405795ed00a21e54318803102d60de407180c10f1201fc6b68d931afa000c0f795250dc603bc0b68fc70f3601cc3b580a105da0cfa03fc075006e013c01882b3007201a405795ed00a201ac11b81170f2a18c4398816b06f203043c4806f00fe36c472580ef09523f1c0fa81fb03fa385c71b80c91c9101fe03a8037009e012c01c82b31cae08dc08b806b1e5601a405795ed0e6201443ca8631014e00c40b58379018207bc0518dd31b923704254848b006601fc17682f1014236da051c1ef00de03bc3bc8fc709521f9a03ac037009e0acc01c8069015e57b4028806b046e045c3ca863106f2038c79587891cae3a4c6c68ec31c8a065c6e690d705da0bc40508e78806f0acc01c8069015e57b4028806b046e045c3ca8e570f12030407183790e6218c401880a7009e028c01b861902d6031c6c28d6f1b36000c20481ef096603bc0b687f51f8e1e746b280751012365421982450a2205446cc40c7856600e403480af2bda01440358237022e1e543c480c101c60de439886310062029c02780a3006e05ac03780c71b66394407784b31f8e07d40fe87f71c32032472740c780de0acc035816b046e00e408b837900d2038c0608f2b03de031c74d8dc3096656aa063c06f02860acc0358789033e05ac11b8039022e0de403480e30182395c02880c70966060417682f101423a12063cfe70a221f342b940a7846e18543b0826e814710fc05382370566395c01c811700d61e247958069018202bcaf686190062013c051816b06f2361c6c58d6b032e1b8c063891511960ed47ce88da814f08dc1598e570072045c03587891e5601a406080af2bda1864018804f0146129402887950c621cc40b5837900de10fc0538197018e36bc0778fc703ea07ec0fe8e151c6a3904064d21f03d6502c74040c7894a012c0f7878d1f8e1fec07786cb1b95029e252804b1d7638fc0f795c28147028c0cb843f1d21028e0b58379014610fc6bd40a3894a01bc21f8e2d1b7e07bcad5404f80a200e41598069015e57b40358237022e1e5401880a7018e038c064819729a618540278e0f087e381a027c05100720acc03480af2bda01ac11b81170f2a00c405380c9032e031c02786310e6205ac07180c10f12395c259821f1bc235746d2806f03aa3f3c0518dfc843f029c25982b3007201a405795ed00a201ac11b81170f2a00c4064819729a61854063804f02d603043c48e57043e10fc6ac806f1bba35646fd87871b41087e0288039056601a405795ed00d608dc08b87950c621cc405140c9818e0acc01c8069015e57b43188237022e1cc43c487c500d5031e02782b3007201a405795ed0c6208dc08b873100d605ac07180c1016202b479587891cae0144aa1818b03260e440ad94d30f6a18542ea80c7060e0c4c10f8d9701923672189cddb01923752183ce4d0192395210fc06f009e075410f8edf1d4e3b642538fce843f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe8443e839e80d7107403586170bee144a052c571014908b605880bb045928a64a383b715d5282e54f83e31721281e2cf85a718b927762d385a9185d275655083e3172526961f48113070125662b6855312b10a5614a83e507d62a32477c73d11dd06d627581b4931f53943524989a25e54b494c49838dc61c424b7c5a70b5a28f24b4c4e70e21259e485802692c71b8c3f3495b83220e824abca430aa6291a175c32505d505660ac839a87f7255c1fd892a92af0d6c1d2948b256524ae1d0816386b6058c07a837692531c2c28489038272240a48dc91b0dc6144c20f850e9237144c28446cb86c61b2c1ec48c991920c0a48cc5a10b4e2ec248ac79f024e066a486c1fb03d1242eaa685088a671c2c299944a91f7139c47d45db8b5e176a0e4c0f7039123b633888ec91af1cf446b4907920e31f42ad8962920f15b42a9895a92070494013490186ce52fa47fc3fd246123f636d86d98db202fa47dd3b520f123e6091801a91ef1acc9b848f58a661c42479c3e915d123c63d3822891df1ce45df48ed8cee3062473c45128f514de26f81130a6e13ea472c9c90b5e2772470c75d1f39237611993c48acf03dc09e43478ace0d1a46dc22f0a1123661f593b091af0f8c9d848cd826e233229ec57b290a14f2468c08b03c92336403850880830104045882891971b4491184bf21a122fe16488be919300fc13740eb80f203aa462c715236922fe23784e303524c9c2c548bd8af244ca45cc2c913a922d6427886313a922c62b69500915713943fe48a9824a091244dc1311f39226616490e09127041c445c18f004d21d628684e910e7098412780268a6b172429a486f86860d1405f4845886e556a421c7290d9e1d7a41fc5d1017d20a6899850909d2089e11381e6808344cc284850f09d210a44148041044d20ee2da8f90906b11f48dd4829808a10a240ad0ff004d035e2cf80d6902706940d0822302d12046045944e81b7036c1a7480fa916546a404c0472189201e09b947c835b1c2c0d6480383b607123e6c11307d209fa00dc01b0f991ed600d87b48f4f006c3d34801803653023b2c01b0ec918be00d862e8c57006c31543f380360fca117c01b045d044600d81108a27006c28943f780360fda18fc01b063d082600d820882f7006c0bd415d803605720c4c01b031108ce00d82328fff006c94947fd8036499213dc01b04f5081600d82048ff7006ca8447f9803651b2114c01b0451002600d80088fef006c7f44065803601923fac01b2b651fce00d93da8fcf006ca3847e38036323a3ecc01b21f91f5600d90de8f97006caa347c5803623723e1c01b29951ef600d94f48f73006ca8147b38036528a3cfc01b26211e7600d91948f37006ca4947998036518a179c01b05e51e5600d93368f27006ca2d478d803651523c3c01b26691e0600d8c4c8eff006c5664779803647d23b5c01b21b11d8600d907e8ebb006c793475b80363c4a378c01b1e2902fe00d80be8dc7006c77b46cba9160e7a33ac36307fa445a328c31321e914d639585350b1d190e2f5872324d118fe00d808b229a33cc99194f503cd186623e83148bbb19ac3a3841906961bd437b91cb09e5176637a8fb08b23559c9a545658b5a106402886f50dee472c941434b86964afa2a1c085292d12a62f684a88a2b022c99181e708d6504a27fc5f9298d059e2b3816689af209442a924889731ac4a7b44b38ea60e72257c289094112b61f1948c89530d643908872894b1c348a244a3aab6122e791831488873efc451443385b24f3402f440d88464ca2204c40907a64462204c47d0eba1a921e1d111121a1c2c23e805d1bae16621c8c047004d0d36126833f84be009a18cc2e1004f006c01343138036190a187c57122650c1e08e8244858b1b3ca73424580362dc2118c10903b9089ea5481e8843f1cec78741fb803604cca2f41f581ea058a0f7d46502c507ae2228e5e83c317bc97b41839a02060c6f241778ad216aca80417382ee05cc68741dd8de61bf48d740d589be0e0205bc6870c2d02d635691c281671bc427940ab8bd6137c2394097826e143202bc57d090101563548f0a80a71ceca6640518d6e0f0a00dc01b11a24caca6c805300aa0f7c1cd890729c6240c02b88f92482124c89388f10b661d742d38fab26761c7447e401b803623140ee805111c20ebc48340519a161a1a00dc0b5016602ac02a805300a2097412a88fb069a0b1404b88b103d6006c06a8227026e23c482b8565082e380c0bb8d28803707ac12e8097116202ac47d80b700ae0144187801b03c2105c4788137117e07bc0fa81771a1210fc26c8cfc83eb015c029805119f211146ef41ef843223e20f0c05300a256bc67d81731a0d006e12e81eb061e025c458801b04aa02cc7ff81e083d7025c48588b0812f240c12e88fb0d621c5412a88cd016a014c02881eb1f26066c45a88ed1a4608542a3873d07c607bc47c823109a652648a29167012e23bc386859f059223d402e890083df02dc05584d883d7015402880ab016a09541a682c51206097447d86b10cda015c0298109026204a44789057117e105c2d7860d10ae209c7b584ff11e6151c2a181a320d203b200dc8fb120602dc055805700a6014400d88ef09ae10a420a84cf239e4e4a0eec0b50156015402888c5069e34420e9c6a90d7e1b9a0c0c5f90d9e) (ReplayFast.packedGroup 6 0x2552159c3c502ce2b1433b8eed05660e142988b630a7a236c2d382bb16b114c677681310a6244bc2078b7516ee2d04ac28b670b56266236cc70f1aa90e161a3888f27b24bf2159ceed0e5219dc3908737111e0d1c49885730bae4514094870d06c2204c1c282c100c60acca2986db0db21932498c6770e421cdc4478851026214c4897840f16ea139c9dd8d5512d217a43028919936e16ac605453196ea4f2a1a3c8510cee1c4c1a3886d02621bec4778bb5220244ba1e2cac502ce19dc5d18579078a31744988531181e169c5f645318cee317449885310a7a236c2d38b3491b74b44aa78b5c8a7b2d7c2d38b728a6319dc3908737111e21445b0937512790f165d1867718ba27b41e2813711b50f169e584e72266242c09287930f01059e0b388dd158a059c1e08f81068e2dd42eb43858cee2464a278385156601dc39082f927f61cda1a3c3470cee1cf4379873911de1cdc96e8ba4868f19dc7d886f70e422cf45a090891669059e562853102ce0d7457a857b00460d1c4e284eb255a172429e87ee868f08ac33b89750de61bf439c8cc7078a250c4f0834718cd059e2988ac515ea2dd433b87130bae31744448fb110a61c840b38b3526ea2d02298c4e50a620d749f28d3c93af0ea459e453196ea14c231ecb4f0b522dca298cac518ba2e8c272872918be353c4eb92ad0b1e17243f785310416151486e934b1aaa18f26a7c4e5174619dc6a7835f1aa2354c39089c91aab0d7c481818f0f25354e2729583081e240c2864d5199762dda6a7c4e527ca340262fc6771f621c8459e83a916812e8e2b4856f12852ad674390751cd125261d8894892332acc55a93a70592246255acc5f05922e842cf8ba2870b2ad42d38384927b0ec449e4c5f98be319a6a6c40107fe02fa4f6d3d91f6125d67d886f70e4225d23dfc7bf17c524c6389886d111e153c9ec873682cf1c8437b8b5f1262059c4cf497586ee0424a80838116bd25ce4b9897507d627b26a5c9fb07ce27ba5e0d3f315d52a3e9b48ae0934f008c255465b978e196c5e04985930a269c1f58a8e930b0f8c1f2898498cb4c945774a4797220f8457448e98046282a08cc11911d128e639487b492df25bc52385a914711b6e39486da977b1ee40128244946b1ffc4b44307860e3e4a504c72114111e463c88a348db71b6c32649df93be2ef45ae49df8abe154c5ac49cb9396169c2d789de939731942d589ca9a93044caca4b7796e616ac4cf4b6b96ee154c5b549d193a2278c2d28c9093a3154c2d589d09907327c2a98c829a8f1c7c3908b6a9a8b2bac1f489b89a8703bc1ee48f391e626da6a0d2b321d606cc16f80be977b15345b34b7b98c6280a50fc73d0e72287a5b0cc0b0b4e2fa25a8c6f70e421c745b08b51274a2dea5b4c71d16d12c2e3858b0b0fb128765de8a1c9a7f13848df4bbd9a7e196c65d4a1d8cce2cf432d8d3e8cd319a450d865b143919a63398669177933fe67f89b69a7f199c685cd0b167d34f64818f928ee32cfc1d58aea87a30dac3b8420b87a2082c89f83769a770f8c5c74d399a722d342d68b5c96eb096c1258d0e96c72dd42d38b629a7316a42d38b469a5f4d742d394b29a5b06d427593e927f1349620c84729a1f1e4c0fd8376997f2ca41f18a7a895756c42558a70939327242d585b116992df665f8b5d0b56265a543c3b113252a165be8a850d562a1a5bec6af0d722df2686c37703b656e2631c3af142127264ca85a9133923964e488e518c533be67795a1148d2f1639e873917892da638f872116d133f603c8cfc9a170ec44a34107836e1ecc0f383dd03c6041c04192250ef13426274875a96970d6416481a907992d0e0d381d8925356642fd892892972a941f38aee91db2d0c1d8894a8cfb17cca5c467791da19f433b866706450376938921b1a4a1154696408f81ba023a0dec5b10b4a2d2a0a9c1bd02a5341e3c98d0192060dda67fc3eb153d33f608780028cfb19f433b825d146933ee55283e3172d2f2e39e8739179526962d789a499f31bf427c4cef8b5e169c4be4ceb87d627ba45fc359117d051635781448a6f0fa429b4cbf8b5e4e2a65ec3e3059246a437f90fa92e70f941f1897299770ec44a24cb9a62a2ba2656c3ab15d123761ae8f930496096c08e87ff11b9324e2d08c00991f010c7c94c7d95ce16a456f4abd846e0a4a108c2110ba9290e3098a4295674d4c55985a115792efe0898bee8ccf199c5df498d880a5792333c98d11da195c39682890cce299a62dc0f9027930de01f804303d12bf63cf81e894cf17cca0e498d8cee30da2edc5db131a16ac57e466798fa23b462d8a6704ba199a63ec8ed173e316a4fed42f13f9317639e87391729316e4ab8a6711da17cca28875b288131363868212987b17248fc4a4b89da292a533cbbf11da17cca28834d14cd30de33e8a3494cf0ed453346678cee199a58fc4e90699199e3338b1e93bb277461e85ad18c930be580834c977f19dc3338c1e973f17cca28834c96e316cca97413f81f604fa533c677146927fe07b8f6693fb27f433089fe92af19f433b866714cd1e5e3cb895696a74c745704b0b82461432580c5f528a12b368d1930d0d4529d654d83eb136529560af821294a72e7c2a98ba2833b046c0ce4a4b8e66466a521c5010e2128f604783028bef1c3438285f68f1306843c4819e8bef)) (q (ReplayFast.packedGroup 6 0x143225cc82d0e4219dc3898eed075652cc8eb898b0e6e223c5598a710972096465644b98cee1cdc44a84b906452ace39c8ab296931ce4436958726b124f65a488f2925f0f74ad28220925b1054ac1482d8e721c8433b893d275a0ebc1d5882d0e6e223c428892f125a2f2c0f686af18ae097413189ee98af308c5384bcba6ba0974513492f8e4224f41d78739125e2f2c61dc263184709648eb482d8e72025c33b871317ce2fd4a598a2d09be04a41bb816304aa09741a98c0d158a302c2f7882c925b1ce43908c2303da1aac496938e984749245f44bcb8e8a19dc01189a704ba2daa497c93d0e424eb44974ae59a762a72530ca8117b124f677683af127a52cc5ba8a2c927b0eac33b872114c21cdc4478895101a2b943cc91d7127a107458f93ea927b1ce4389893d18fa21b2572c83310a2025c09587390cee2b946118bcb0e2651fc3668e6b158a4c6a611d12f1797103c8fe8cad15e71b641bb4ae58756025c0958af3081e44bca3f8ae50afe47245714af38cee47f45fb8cad0f462f640b18ef1182929ae2738af325312986530879923ae09644d34a618e4224be33b8f0d11d224b6656880984aa1e8a04bc809125a025c2b4892e925b15bc04b48098762025c2b48942877329843588a6a81931e644044097819224b4064809707722812064c09701912e962f9959896d728b451389ef14220f8c0f64b678e721c4c4bb8a2d156627ba5b1c13502461f622f1c9b7158a302c2f18b90950f3ecca8e90ea901304dc404947e81930ebca4e409781922d0404b80c90cee2a1c8e381630e7229ec59d899312622cfc35785ab27f9252659d8b35167e1c740f64097a38e09740648a87004632fc04b91c702c61ce453d8b3b166a2cfc59e85a70725025e06491c702c619dc12e8097081e25247d18b3e9293223c42891fd16790326064894896bb3dec9a04b59952e2fbc5f5809b1711074e26981d2927b1aa43568bde8193032412e91c6876f247c1db8a70819332ec33b87210e6e223c064885126e9034e54a83e3170d032649e91c704aa1ce43908677158a0ec465d80d3122e25d4064894281a7034c04b4b4b97fe2d2c5c74b49a71a1e0a41fc4d31875174e2e9883e968f1abc3568a7c812f08bc04b49b1953226c45fa8ab38d5e55f2548d12f27952a1e12a91c6922f2a1c48b49d1a57a302a4d3c9a726d5054e1b581528acb157c2b2451f8aa6147a15ec3e70579035e2a980d6827f140c09f41758d6205d23e9c7130fa50e8e2cf83a2939b169c87c43bb8abe0eea0bdc17b04dd08d638a823483af1cf40eb42a98e760aa24d7c0491f6d080e2cf820283db169c0f642af855e4b62179c70b05e521a62d188689353155cac246298e3a18a24ccc7192711261e3b88c20889b1aec22641e18e4607824c1cb490b522d9a33ec67f0cf924861f38a7a846308c41f583e3135108c654883e5130d058e0b182311306151c12a8921052a45143878f890ac626224c1c23102c619dc12a8921052a24a412e8fa1141632fc495c7211e192486183823087f71d1c159d54f0dee4222118c16307f60954159854704620a547ca892113120f8c2af8b8e8463151c1188950900f240c88d42b384aa058c3a386770566008c4948807131224ac12e8f9d141604249248f0d10ae1bdc8d8492b82c609541598023197e1c840b182550566008c33b8929100e2624aa7892a900f53f409b8807197e1434390840f2b0624aa159c25507f6058c159898293132a5c1f18b88930724c41d88975922e0fac48f493193260fac53d428b851626d246ecb2907ca264a36dc91707ca24d21fdc1630cee09541fd8295125224c436d88dc92631cc41ad82891f3a0e741d0812128f1237646e892b84ba282a494caa307c62e521fdc95506ba09541fd8f67036e09121fdc25d04aa058c33b881319fe0fec46ed3d91e19236e54b83eb135d0fee1ae873105120fea466c9ad07d62a52409caa307d626ea36dc5470db623342a746db8db60f94953855b122d1b6e49a855b171517ee65d8b3c82c709540b145d98af63cda29ec0bb131114c6394853c82c709740b144a986c209121e2ceed1f610e1620b8b46855b17ec680423186ba24a20b3c5570559058e0b1838502c6059c33b8231078a351c2548c570e6e223c42886771832492461144a99a8e2b1433b84a918321cdc44788510a6226f404cc09928fd14c62d58c10895304c42a391330a1227443879144878b08c40b1816707821762118cac502ce058c1e28d470cee12a462b8fb10e722f2c63982311f2512a66a386770e263e1c0988bcb11123ec42a38b6b190644cc6038c23172e2fec27184a8878b0f140b3816311ba2f2c56286770a6230442af8bee878b059c0b188dd17962b1433b8571026244842078f47078a15a464f416382c6059c47645d99822169c5f7453d8ffe260a04ac137100e0252298d24f1f610f165e58ac50cee176456286770e262f2c9a28c18870b1cc414483c482c70d6c3988289073a0e8410782b302c50cae63385ab1399059e19581670e520a241c283c5920209121c2c35b0e520e74202892a8657059c159c28906b61ca41d0815f0489059e0b38ac505660c1c33b8385004615e419589ed0bae15e41ae83c509ce4ed489981250f010f1633b8385004615e419593cb13d90cae11587390656331a1c2c54b1f0e) (q (ReplayFast.packedGroup 6 0x1abc4518fb10fa21bdc38e8381167e04240b18f93140a1e44594833705ed11c604b828307760fec1458813166910e61458b3487f70a2c21c867713ae2cd459d855f07f62cf221cc3bb05161ce404b86770e260f044d98eeb0e6e317c4478a8510da23cc49843bb85161ce433b84390c7a52cc495935d08e224f41dd86af14f50eee8eb8fb107761c7420787710be619fc30b463d887219dc3898ad526ba0a7c21c935d12562b5433b83fa88730a0c1458739012e19dc21c80a50c7a52cc59b871f0aa63ec43578c2314f518f620e88c1134e04ac9918cf3225e4aea21cd4b30ad22b54355828b0e72025c33b84390c8e3ec4207871f14ea2cda21cc28b012e19dc21c888f0e6e481c38d871f0ee22cdc7c585712236139446e811f025e1dfa21cc85124922cf2141c28b0c7a0a0c4e488e908721d6ca5985a92a150a0e1458b3b050624b4145867716662cd4209873916662cd435683ba9307260c13189309307098c4794471927a269a141c63d0516025c33b892d050604c413187991f0e2d1c4c18547226615a44ce8b4d15062dbc597846f03520b2423849b38e3e1f240b18b68930724b414580970c7a19dc1418263168e1ce47d8879902621c4c59d8b3314f64f644c980790ae24484266840f23cd0a0e39c94b32a161ab42b4871311122244451876d23ae3ec4903871b0ee217cc33f832303621af432693d9050618ba496c63d0516230461d88f2918324c41318ad307d2264a31ec28b012e19dc4608d3913923e2c09589830e3e23a4899912f0a8e103cac1863c91d34ccca0c48d796a23ec2460c28b0cee025c46b88c1125a1ce438988e911462154599938d167924b64968f8711b924b659d8b33167a24a62b28b3491830a2c04b8677118123ce0118cbe91832ccc4608b3c91d31aac3568b4e91af0a2c04b867716662cf456988c113260fa420a864691832cec2b28b351f162cdc9ec855312590cae19585a70b5e2782409c13115650a2e14588131182097496d48138516305c4748ac515461c8433b8c0f11e62fb42d3855f0e6e223c46b8b950046204c8d248f38516303c4748ac511822a8c39080970cee1c4c2b48737111e23cc4dd957d1f0e3172479c28b012e305c46088e9158a26a41458bdd118223a404b87210cee303c2d4805117da3e1c4948c5d0ad23ec2474c28b1182095496d48c185164972404c4d10d6606c41cc88c10dda544c18681f31fa5178e2a6834a878b099400d434789be2732145c809068e178c04b83c505160f0433b895f04ba1ce439083af0f4228b45138ceb03d920262f1809705160d1c12e895f078a3e5c1e087390e4219dc5a44347868e178c5628097078a0a2c1e0867710121c8414a85d70e7249cc7d84809868e025c1e2828b0782178c56287210cee0ebc18387a10f46289c5168ceb25210d1e14580970cee1c841e283c10bc6008c56292730e6e3c345b0888f11d20d1a2f1c28b04c60a2c4048097078a0a2c1e085e30e4256022f1c3af15210a2e14583c5012e19dc2f188f326d6257c39c8721138202942eb892b1f6123ce04b83c51f16178c4af87390e4219dc4d394b303da4d722f1c93d0bc5233611295be8bc70f1404b86770bc61c8446688f3136626d253ac5712175178e1e28721012e3e2c2f149c1a6d6233646689b38e4215c42728507081e26ca4dad5812571233639c8721119926cea598cad0ad2560a466d4b326ba32b435581ec8f4b16c42d189b28517233493987a5285227049dd8097078a23341458569136a2a7439c87130e9252cc3f881311f0e0c3c5a5428b852a4dac145855f1f0e236a4e0c8cd012e0f147c58f808f4b1e9453a89c1078a23349dd92730a8e025c33b813104c60954890840f0c8e1e8a3d2ca751382233404b87a5075e2a442af825514592a4612a8a268f4b09543d08f870f4929d646685692965270646689c104aa29d42af83af145929d604b8255078a3e2c1d78a269383025c1e28f8b119a24aea59855f26b9233639c87210cee24ac4e0942915224eec5b38b6b1f621c8433b88cd11b61cdc4478833052a0d747b381a7162229d45e5c1c10eb52dae5b383c50782025a5b3ca9127762704a1487390e4219dc4d38fb095232704a14892b078a1ce439080970cee008c7c58a9104ba2d261d78b6a94733ec451c8bd10b522f9a548c097078a3e2c4e094290e4219dc4d387390e6e4d6c51c888e938324ac13189c094731c4c43681ed0b5a2f5a4e0c92b127b0964591492b8e721c8433b892b158a24f46058bd90b523ec44748cfe927b1c844e0492b927a19dc4958808938319dc786493d8cee24f439094b3195a4d74028950a927b0f1439080970cee3e2c9dd893d0e721c4c39b8fb1111e2d244e0493d812e0f147c587210cee1cdc4478851127905a61b081690f1126c62f98a3893531b648a2482d89c626623dfd3130f7d178e656958126b912e639c85ed1f890f1641687210cee12e41d785e3078a3bb439b888f04c609745b343c58bae3bb439c86770e6e223c42889a904aa2b141e28cff26ea236a4d4c7a326ea289a2f1c4b9105a1ce439080970cee04c47c385e304c62f2c62b82950789178e25c8eed105a1c8404b8f8702621ce433b87130e6e223c62f8ac50bc626c414a89a910da103c5484c5f84aa3c343d14c57a79644ac9dd4bcb84c650a4559c41d1a12) (ReplayFast.packedGroup 6 0x2e345c789350e7624f20ebc1d70a8e13944e482950e2623b49dd856d0e7a228c42a85fb1a16442c0ba41d793920a544768a1d2776075c39e81d99f621c743908b3e83af2e345c98931170d04664e4809707620a5410581190946195c26a89550af223b49dd89ed0e76145a08cc9c907620a5410587131372151c48381190ab6245c9dd856d126e1d2420787af11e624840eb8109045e142a0ebc1a903ae07640c38079123d26e64e48295143a4eec4f689898e761cf45c6420b812e0ec4273820b059a11f418a8b69046a2dd45859133052a549c2078547004a07fc23187370bd2223c428860917221cf448ccb5112323ec211ac4e7026e4a5a105cb75012e0ec4105823502622566897952b0489082e95685c90a6a082c4214235812e0ec414a8273046a151c4838119227a103c49bd3bb0ada1cf40798959181915b65c7856d126909ce39485f9095225a211ac3b1052a2724273871316d223b448b8a1d0e6e223c4488851102e4eec4c48273046a103c585929708d62e3c5c3844d1519156e39d873d126e156c5d449898e26223c436873d172125d63958c3c928f1ca436790d1128b3cfc27f44c798062fac4a384c71371034e5a68ae5141626242b280d28a2f145c67249318e7611da1d8cb75076122c60178d40876322c449883b1060e25d2458cb61060e23b448b894507622cec4588b3c928b250c0bb894496c33e4c45485d696a32d4435a86b918312d4655286b1153d014e35d805292c315bc4b04aaf955e2a9a123c92f048e08867b282e504412aae4a68aab137d0b9605c82e52b4924966128925154d13f620c84fd03552d3667d866b14152d2e7a090770d41271e4e38ad10d622b224d6ccff196227449748ca08b0726b455c8eb08907120c2c146258c4a2a9a5a4c54721761562211c4230f252c2e117850c8c231bcc1c4443f8bf2184421f497b9616183229cc53912811fde99e849c8a7b19b402c822b15ea25044bd4485a9621fda241c485158214f42414b479e9610f25a0c7a70b2d2a8e1138091015a072a312c3e31731114e2f58625228e181a224c4d31949111e5518ac71961110601a819903d103b607682c1006100ceab79570806300c49e784411d66111c7564031806200cc75884491d55110622984411d8d2cbe3368c8c958f1ac435b8c5095732ae45638c6c961740f402547b98496096c3dc4af38cd61592231c6a708c61a82563c413082e311255cc415082e30c2557c3eb137d2aae10c8c1295471acc3588c44952317ac5414a8589520dda541c715268929fe12d824b1a0d25864b5856912c1298e9d5838094a31cec39e8bb693c31cec39e8bb286570cac56883eb13d50cae65b83a9196108c6195823088ff11fc2e3437f8e760dfa4ebc41918ed0cae4728f0d065527264e486b50d661ac455549c993922b1c35d8c4293931adc35c8aae92e327ac63b8c9d179e25c43298ca6938f1ad435c8cb093832da453f91af09be271c55c429d9cd20a7474e49b389aa11924d5c24f04c2343a4c1cc9f082e31a2143cac90cda2b42101c4e10405029e0538287135508c61188fb08c830d6c62d89790c810ab615684a92b31119621280a288bf3b8c62884cd194d116e34390ac88b3125c181869f2605109e213818388b6060c232845908be349a222cc7923fe497c4c141d18bf226ea001cd6319da11146b08003136607446d449bb914e009a4dacf4120ee444a4d9cdaf088a36c2230c5f92b31116e0c1846108b6114c69a44619a561184759498589323d04051445d8d561aa4531445780460b848754455810a13620c1c18308ba115422b8d3688bb34cc22e8ed6846308c47868984932b3ae463c89951a6d10fe69186a6852f3cfc8bd911283d7547414b948081bb037414e81eb1a3e348421f8d1c8ab325542ac49ad9dc6314463b93e1194d267694d82a28c6b3cfc31a9112870b0e145a74463864e0b8a151c3130d45060e75c8eb108c634a20b9c1730305037606e82a293372da47d8499588ae3c5c76b488786ba1ed2225c5ef0d7e221a151cd171a2610fc68a41eb8546037606e84570896397206ec1eb1cc1028e06e80a2930747fc92a49658a0a2bca2acc5590ad615444ae455992ca156463f497d89aa03b2156c70d0559051e62c814716c90e2e267838a92f701644e7895318d62e9c10c83e5198a4ba2440c8810dd90a7e38a829e92f30ddc0218f308c8319041d049418e2e228c42a84170c0a1bfc8d4493d89a64cc2369c6590bd61b4a49dc7d90f1a480a496c423026a44ba495c41d161524865e9855b127523ce4a0855b17e51e963d28bd50b4a26b2474c97b0b4225e2460cc9317d11dfe4be85a514a11abe38e871f17f111c695683fb8372009a1ddd1dd19e6513411c804707221ecc9f4930285172f5c20c8be685071c7c2a98fb0812f0a2c04b8b40837b24845694167837a26542d1899a812f0a2c04b82830776059c1fd8b7d1a5e10e68a282670f250fee40980a5083a52cc8eb825f049a16ac37193eb1325059e145809702ce10e41fd8c5288730eec1458471087218f62d38b3a88e3059c1dd82830516025c33b83c1136626a47868b7687f70f04775416787760a2c04b8d2f29662b542d5859f132639ac7c5812b166e059c89743bb85060a2c04b83bb07f6204c629847107760fec131828b13061ce433b871314f6)))) (q (q (ReplayFast.packedGroup 6 0x23d612a88f4802300445cc49398d62309a008c059002226fa47ac7b911e9241e5288906926f24d43e989c7052a241e4518855120d24d639e8b989267273c4e98e8313c924c662c8c6129c231aa48ccba7175e3a0c5dd4907984e414c60d453d92e2306c2bd853c91eb23d445f811904ba271c14a81ff0d0215ec57a8ce90b1e306c29e897091eb22fc08c825d138e0a5429a81ff0d0229444ed88f51112214c12588070a8e26b48a58c20917f046412e883f984e241c1158aab0d0215e42ac8e528f5f4efc3d7410f937e25340878bf081272dd404944cf899e20fa364c8bf1299024e0498f9304b60954084937304ba04645de86c8922f31642188c7091e71c54837409384aa024a369c6fb1261024e04981190a6a097414a93bd14a2306c610833d17c10ade5e48baf173a2f0c5e78bbb072a2e9a0e4cc8918e2312c15b8ca28127024c0e4813102320974290464393ae31422ffc3590c85120e2738483225d072612e81c9023214822c1cc27183630845f08bfd18260e545f84577991231c42a48ca28a4310942a5857309aa160a0e4c25d12b2046412a825d0d0207fc9b983770a4223ca0b2c6a701d71a8436b8d22812707240758f9d01260724075c11904aa509c084955701d5024e12a857703920464460822b277a22f42a7825d1836246448b8ff7012600740b245778da615dc39681c906b624cc13e8f390e2209742ff49338aee1b4c1ad812506220a0448146d39f3a15de0e4825502321e920e4c4a90392097408c86810aed072612a811904ba072408495570d931b2407541c984ba25641bb81090392097408c86d292631cec39e86fd13c22e6c27e8ba0839309741bb8139024a0954189824b0dc61c4408c81c92aae3c940ff88f2924b4d2c6964247848e512413e8220924313b45ae491f8cba328a48cc93312720d6448c460b8c1640f42f58cb2923324cc4a7896d12ba254c39285eb09be34922bbc57703fe10942a78ab91d7122fe1158aa7137e2d145f08bfd155601e46ab47a5955e2a9c4df8b4517c22ff45cc87a5181222fc61246d38da6309a48bcaa7137e2f8467e8bf081d708ac9de8aaf01d50f461e88244920f306c32c8c2091eb08ac38a89d1199123ce55389bf17c230245cc81a900f235a2460c73d0e722f323d7cc2718362494610416f959e191c564416582ca153c0b7401198122fc40088c128e7f1c143a586a081d703ac55345d585c63dd405c80bd0dae17543af46d39836153c6108be10da62fc2075c9bf17c22aac075416f8aea05ba39ac4810d49196e35d86b518a1046612a825d023117ee21194488bc31cdc44788510c1a3c348a58d8880db1cdc447882110a23c348a58c87188e01b4637456d8a8e141a08cca7f0231156e39684032025046608c87b912a1046653f81188a2f1cb4371801b0722055482e839f080a071a0f7c22b052a07bc4e88ccb0d5e3ec208ccb750231083e333820f1182145c38e8a0717fe16845f545178e6e3c3444788512296325c2d08c6e83df07bc37a86f30e3a275454141ef8e6e469c447885103dd083e333820f111e481c39b8c1513aa2f14251c6f51505083e428851703df33ec5058f7913a9058e4bc938082331ee408c835b0e5a128c144938102c61b3c1ce820f0bf2195447a81ee894704643dc84c716a2128a263c37b281a0704add44a38f7204642518295138a199c389855b111e481c39b86f31112208c26344a38f7204642b686af094604643338737111e2144472914b1395128e3dc8119094615b62e48f9d2a9256ea251c4a30231156e428886d0df6181c4f045178cce1c4c428886d0df6181c47744a3852a199c38984a3240e1cdc37a86f30e3e22249768c8089470a543338713111e21b439e86f30ab50ec65ac8bec82332dd408c43858946145c46b8d3913ba1c84903828b9472223a08cc119012e0ec414a828b0e521b3c2fc850b0c9a195c2b685d716a249cc389889d1062025c2fc8fb10dee1c841c290d119ea11ac2f08941167917865ad8b2b132e06a42c543859f621c841c28b4f133e2dcc2f08b5e870b3ec439086f50e26222442983bd070a18122b6c28b0e52025c36785f90762142c326865702321bec39e86f329061cdc4478851131233d45c8953d170d142e68d956685170ec408c828b03ae3e040eccb51052a128c2eb81d883af0a5404b873f0e7a1bcc3a0898903ae0b34285855ba34e2e42285ca530a9a157c5d5428b87620a5408c89c926be142c2b685fb0ab61cd4ab7865b1822303414580f28cb71c4c44488530abe18e68a58bea8ab74d7c2ad45fb8e761cf437989e11742075c5cd8051176115b69af858f0a8e145c2adc1ff11ad145e39e86f303ae2e245c3834b1721142e14a820b93922da49af871304161cf4436888f275a1cdc251d5790cd6198460a420b97262e5c5c48b8b170e2e441ca8b8e82332dd404b83b10232082c4a386d908c1082e1d8829504162624117813107822c2c0ff8b691dda103c48c8b5103ed08be4c482950e2623b49e58b5110da223c68592ff169218e44b04119812e0ec414a820b139204641e0822f0946195c4c48eed27b24eec7d8422f876204641e089c9052a082c4c493bb1dda07fc4cd41d79ae2196a08cc0970762082c08c81d70946195c5d189c9052a1c4c4768917277617ec117873d1f620ef43908b32845f) (q (ReplayFast.packedGroup 6 0x1e841be87a28b1f11f488c85990e161d4467a45839652008463141d78906004413181d70b06306a12dc25b13c912a62548b6c8b071f4c4e284b91272241a29ec9df075e1e5a1bec64f0f21082e35b86b117bd075e01081d70a7a160c1be83af1dd6082a1becb69140a28ac3d083e50b5606a43e4855309c616d49f8837d0c1d160e0108b7b0b062cb4105458380420ebc5bd453d804228b41d78b3a890700441e8c261048b093c683422180420eb2105c67311ba2da48a1888f10662ce439d859f13361ac44d081ef966e538459441d78022098c0b3c0210f4502de05b8b6d0e462e0205bc7250e4e3222008c0b70022025c3d7401182ce02dc008835f0e1a118c23e86d903ae09ca0b3c295016e00440b3820b00421c2419d4167816e008452f827313920a545b489891dce07bc7d883af02cd07be0f78244816f0084008870d06c20d7c1c880b683bb137c61a41d9991632942a48c74828f1f4c60d8a3717322fc439e83d0802300440a3829503b100460a3801106ee042401081dd044208d4a0182ad18422a9c613809b984a199404d42358bea03aa110c0210212077402c8295048e304c5fe8b9917e21c5c8de8e8283bb025c2fa81dd01d711f4075805c83bb2da414a935f09064eb44ab8fb10e7a07745c441ef844227e435d8a3e828f0ddc0088131004214e43418a5f075a04c40108235012e11f44e493bb1dce07ba008c3770212008429e814714be1f4c2c181d7138e00422c1c7d3138a0a544e486d300224eb44cd414786ee051c2b3c11d0eb5051e29e829506ee0424a8785750a9e159c5538c2714a2051c35a882e8acf00841bb853d0a9e271414a81091312255c4cd88ed0d6a270229ec377004204c429e822f075914f61bb8539824a1d6a122c2450efe167c2d48a3a861323a42d285af1489026e19b86bf0dd221e443d886510be026c1848b3087a30f4455341d98416075c02c893683af00840eb8ee703b1082e10585828a6329245378a4114ba29a45328395149d12a62a48b7889071e44230c6b50d662a521e8cb4518422ff45cc83590e4a17ac438865e871f1e5c52e8a4f0a92292217bd0cd0b3616642e79530855b025c51b427b812e2d146108c2706123092139ca511812306c5a28c2117fa2e6461384e30e2a17fa12dc54913a5095634390968497076c4ce42478cb62ac43598ad0848b25cc4cd873b0e7a285a110c6b50d6627c20dfc5ab0505024e010803d812e0eb2010c09300420d7401e828927023e7407a8244807b00f45ba81be807b1ee401e92ad0f7200f4010835d09d64d042e48093290a0704139825d0bb106fe3dc803d150a0954010835d01261ee439482470bf203e4122403d81261ca4010835d150a00f413d8133037e092c3da41bf8042024c394835d150a00f413d8711024204dc278403d84aa00f208cc401037d00f654280930e520884156827d00420d7412d803d0ace3d9201ec11901261ca45428221055a09f4a8780210bf21b3c4438cf5007a1b22156c02106ba024c9da81251469088654280930e5200841ae8a7f04fa3ce438885f904aa0882139c3d10041097609c88aa8043024c010827304ba13ac542812d023a1e4c3fe425d84e6008408c8a51055a3e2c12a825d05ee18943e980292806306c44488530622309a156c1190972294412a825d13b6271c15687d31112214c61382f718360c465f892b70cda14e217bc021012617e42548093114e0912156c27307820082139c02104e62dd42c7857b055a024a139c25516ea046418882f702721e4c13942f796ea0bdc08c8255062309744e38a510c4a14f217bc25d04aa008408c82f716ea18944ed8c1b184e19b46128647081e499a17bc021012612a423042738042024c272812502724f9429840958cda2502010cb7504aa046401080952806230402c84b904ba306c5f887d31112208c2a584171ed62cbc4a0410f87521b8417b402196ea00841398131225e44cc12e810f12ca120a139c021115222f2087c02104e6024a010c021023229440498729021e09541ad828927023e84980862504ba24044ed8311071e1f4c36388bf111222740848823106224cc48c854b126122fe7ce810e8623008444d810f96ea095408c810f012a500c12e8bf1097224f2087cb75117e046412a810f0db21e92087cf85004102564a380928043024c04a810f06b60a249c08311004225e2087cb75023202545f88717184e294425c88bf184a1aa4087882e812b025408c88bf04ba29444ed8c25184e1aa425c8c1b0e2a22744188b99137e2ff460994e1181122fe0498255128d1d860c68376871f17e4278838e897326fc1f28b9886ff1c545a28bfd1812309439384e309710c1e28584a0835f134c154409391ea024c1ae872d07fa50340d7824481271d8412a88f5060e046412e89c7155e22fc47a809312c224841668059129a304c5f88c09021e15841bf492186ba24841224961917e1cac12e88f506ba13944b089212326521461e81c504960b924b0c35d09ca4d042fe8d3c92a7496c35592c2917f22fc3b0c7611f2623d2417c0290a9e2294531882f16ca254c62c8c6b187e318245fc8f5060e22fa0a3c7171986051c4a9495d8b4e304a47acb7511e9256638787090e1a0d843c9807d011211f4113493194c624c24a7c72d131924f608c93ab1836294402c854b2709) (ReplayFast.packedGroup 6 0x42139c4d326ed075e04c8a51002209dc094802103ae0c4452f8c27184230245cc8b451836304c2f583590e4a1c54358859f04e62fc427087031f8a1a3441c840f0a2a18920ebc09914a209dc00880210622111c52f8c2118122e645a28be1183617ac39283590e2a09cc5f884e103ad09ce7c5827286c300840644099802209dc094809701320ddc09483611022256204cc0970042026404dc7290bf21b3c079848b0ca9026613b801100420c4452f80990f46026c1d78b3312522cea04dca25145a15945134051942a28640288a128133008452f8f8b16d2026c3d18ee727aa026204dc09b04163062188c011087209da184cc27184a02dc51b42b781a6272446b427780420eb457b8021293d08be04b8bf083d719dc4b881eb045e19bc4c08a4914ba24742b08a5d123a296410c87a8845f279c6508c9518da194c4b541d788323f1200ccc490d6e32a2008c011045e309a008c0190022008411784b903ae09dc460895318361c549df888910a60adc18842778bf21b3c079939683af08bc25c8019002200840eb88c1137e28dc61286a904ee0c245f8867b0e2e16bc60984d32272098c19a4277845e075c1318021146e09dc19ac337154d0c262f98d0306ea566213bc02106924ef4a6488c1097213547718cd50cf644e20ebc0190be6004439580210d9e03cca40865503ae098c3789532845f0064008872b0042025c2fc86cf01e619549cb948103ae0c941318d2283af17e439588430a5e099c3fc40f38d9e5474ab5401981e6309c07984b900320044010822f04c609dc60d8b9918422d1451b87150d621cf42f5872506b23c2c0eb82cd07a230242708bf084ef14d44ed422f8032098c0798be1137e16c46108b990e7a12e419e8c1a81e700843c880970032004401080f30cf208bc166826313120f4413b83af11ba252213bc6b10f4508be0798011045e09da17bcb8717122e3c0288b9084ef4eec29a898904ee0ebc46e4277813619e4389888910a60ebc59e914b167d08be131801881e700640108957140a28c45168a1112ee1c841ac85ab0e7a0f941318a2f0d6203cc346822f1f62103c26e856c81371acc3588bd88033006404b8c270032025ca018021146e308404d8aa6803300646138019052a00440108a37055a09dc16689db1826294455383371842199417b8bf10e2e134c89c42f78022006415bc02107820eb213bc019004228dc1568349052a4ef45cc8c2118262a9c5a28be10e7a199413b833709a244e428e8ccc855b1ad45534019804200643c8427b858e0776235906282cf2a2435d8b548033004429a8167052a00444c4827b279619e401081dd00320ebc4a4427b82ce1ad483e41dd8e26222442983af0f4629ec32f8b3e82cf004429a802103ba059c18441dd80420a544f786b516f61cf438988891122059c0ee8957045f1c847d88a270abe28b20eeca0d0dca4bfa0b3c011078208bc00cc0210bea17ec22d401184f612e413d82ad02ce004400c82b712a62e6446087d300b230945f88c1b168a07745fe42b780b217e43678cf517321cf45f88c1b18262f845fe84df0a924e9200cc26300310ab61e8801882cf09ec25c827b0032098c01082ad02ce309c3378a36855b09ec008801904b6098c0b389db075230920f5ca23179e19bc5e141c98d9e07240f5890e84f7004404b825b8e5200842fc86cf0d465474abd41dd8bda0d647cc40a78e3e282200cc0a7002200840ee8019184e0084156867b00420ab455383370f92500c1d688c100b20d2414a854b0ae6336474e88a522721a2441384cb1dc62fc445d80d5081e127c08482671fee4e440d241dd8e52025c2fc86cf0a160c1c32a81c98c6a1a2205bc5ed0cde2a0a053c0b700221ca401080a7075a06ae098912f067617cc2118968814f006405b940313b606ac0e48c1b184e23040538aa70cde1c544518855066e44e49248448839300841d688130f4906fe3448306816f006404b405594b625fc0df8a4c803300443678729060e006401086888033251488940118032025c46084b909060044010805900aa098c3e981c880ab02dc4608a6d14d2283c5118a4f149229bc2f7835909be1c5c02a41d78e2a07264a9886d10ba09ea0d5c021146d042e010851c803300440eb84830042098c3e98a5f06fa02dc15b80190156042c2548b6482171ddc358873d00b20d6408583170b1e12e416381a721e1042e1ac87770d621cf402c81ab02160f9412d41ab8eee1ac439e805918e20bdc4e740aba69a31b200cc2b70e7a0df405b801103ae120c02c802104c6297c00c8b7f1702268c5c285eb07ca1ac454140198e7a01643e9802106b2006418b858f09720b1c0d383cd0fe21d2449c8c1a80330d6439e805914be1f4c298844707060064055810b07ca27944e989e9072a270a055ccb5191a190c055410b9146222442a8823039217ac34681ab03b90066223873d194224444f38cab190a244c6588c4507ca137c26891a926e2474c06a8f0b2272104420d8217043616ec08585f1066a00621c1c4470e7a016463889cf18da0bde2f583e515050ade00881d709060df402c802104c6297c34187d31792288c5988baf17862e9c5e782b70bd609dc26f86b108fa0c5c2c782f7097254748a88de919a20e0c72d437d8906008429e84830bae160c5b480210022098c52f8737111e))) (q (ReplayFast.packedGroup 6 0x1432055c03d00221cb41ad802101ba03ec0218c5b12f217cc9c0800d0aea153c13c80aa81f7004401e80dd04fa1cb41ad802101f60a4c58480b903ea0e7a07dc03d00420044396835b028e03ec07a8212828f0044396835b28f504962ea82e881bb00f409c824500220d6c01e80dd0e5a04943858903051a239a092c0dd002200f409c8125045103760a380110af200f409c872d02320084281900f01b9051e29c803c8233008484140ad8d9e5202055c0370d122652048c0210121024e056944281231914986403d9f3a0046008835d0052451413b4029807a1cac008835d012213ac01483dd03820fcc7c9409180220d74014809080a33d0483b86a4805302ac00882d50052014400880ab05b2024a055c03d0e5600441ae80ab07ba046427581c107e600a208cc01106ba02ac048410b8ae2448206ec68701ab11147908182815700f4395801106ba00847c98043047208cc94d871107e617d44ff4091925e3e4a01ec01106ba00f40488c05037608ec11f87551681024601e801106ba024412782610f4e02ac3c0934f0eaa1fca055c03d0216025c0a3802100222a1c06e811914be0eb451b857301563e4c4508f2b2136068a048c10b012e03740088021155e1b1c0b480590f461f247c981090122309439c83a9045e19bc3bb80d482d30374008803d06ba00849da833b25361d3c1eb4161804234320a3c0110042042c04b8f870759042e06e803d00220d740a39115038209840854147802200f406e802103b6323c08541298bf255ea085c01106ba0084ab4831307ae1a9c15187590b25037601e801106ba098c06e8bcb1ecd03c623e873e81bb00441338253007a0d7410485f50e22009c3a6934e812329b439c8090807b00f401080dd0216025c07880288217093c008826106ba44540db802681bb0374008803d005204cc011802104da092c3a9845681e304a41d640dd8042004401e826304a62a1c07880230bea037434394b90bea099c01086870eb6185ca4a87b3226e1d4c88940f388f602fa078c021002200f41318a8701e2037401140f1807a00a4010813702520eb42a7843502122da44ab8af70f7e46bc51340dd8bea1ca4367957a81571a142a58573053902465248a4f071e0352028c11d025a009a01ec021002200a40488051058a1d7401e409181220084008835d005224bca8e82c714be1a0c02882d9012e0bf451b8d1101ba0eb40cb829d0aee1ddc0ec86bf01550376098883e80a30244008835d005224bc06e823900a10376010957f0021024606e82630121037606e80290042159c1d640dd8022098c014835d125e08e448189c5058e04240108b6912ae1efc9d68737111e1f3c41084fb11b62a5c5f7832d144d032651992488157076404c80aa816f1d9c0184099916a4922028c35d004201447b2409180420044543872906ba17cc12987110122072425040919eca0b9477c405185ca200a014cf930023004404c8129005202442e493e900a24834275872b1e8611c41c893af011208949e4409b8692344451b4091802226ac0488029016e1ca401080c90676025c1a4809a8193004401480990252514c05b872900a2008455985f3041215cc0b487108137152c2b98689006e03c451b40998136026205bc01100a200a405b808b291e21ca05bc011013202440288021016e26a404b8146816f10e400840a19e8642fa04cc093012301440088029062e00843cc929b05fe011c8f64051802200a4010805101321fbc2e492ad012202dc064934b228a028413186888193559c8a88842816f024404c8029002201442e487ef09d63e2c395802104c61a0c05b934b255e15140c989b2812300a400880990b924fa43f7805109d61cac094802106920324079809726964abc2a28441032213548a281e9186e0d7c1c88091015e28dc14880dc81e7559ca99884281930264014801100a21fbc7c58129004202dc9a592af088213543438465228a1c3412a40b78052004404c85c927d20144275872b0252514c23f8f43004e30dc112879f014e1d7c19284a50d45026604d8099012e0d840108349019228dc2a580b7184d03c604b8e9d01a70cd461340b789aa3b8c19a8e98813300841b080b7019206fc2a580210d06297c1a480990a3a0a72064c3610ae5026652f85310132032205bc01108720142053c6d70daa02fa028c051013726ac00840518052004402880b70b9206d404d8843229e559a04cc9c912de029c39e9487013103265108a15143628645798a12816f08840288947012d026e39587ef0b922492028c021075a0044010810b019200a41a4879914be272434180d301361cac27585c9036a4fa40b0847501e234442a3896f00a21cf415b409b8a9e0e1204cc9f713e227cc2f189f480a319a45018a1b0e420142014c0111356026c008827703ae1ca4188809914a200844e3825b01e600a460d8a37184e189405b8c2484b704a401083c10d12076c113808920b61ffca0e409b83ae0c4404c8021088e4fbc12d8a370136309c6048be11836304c5f88c2509a211bc3378419091a47ac9bd425b86120264008827703ae0c44223812900423e2c12d8875081e0dd46138b99168a306c1ac866f06fd0dd65378a4114ba2964527851b14d90c2604c831127de111c52880210c4a03cc1848c1a81e70c440eb802101e61a24250436186c2) (q (ReplayFast.packedGroup 6 0x7bc4c9431f8bd6266218ec2e10f890c4635886b914ed017e23e805f08661c2c12242ff85fe167c2d289e285ff32442d589d880ab2c3457f841700a90a46008950b0ce20bfc2d8829107d20c42148cb2305360bfc2d886b7119e234c569872129660c8c1488311852a52ca148c56907d616c439b8895112e1db442581b10c660e64a89830d05210c26aac950685ff4b344c542f385022ab2174cbd1050a2f4a15dceed05190ade99c8ae685471cb43678289025100a6014898a853b2b8c1d58b36852b15a4146c6b705190a4610b8fe2851b0ef420a861085171c4c47b83990de6136a142c417045d09f6aac836c84ef4bf47d8888f0e761cf44f091f1174109b67c593ea84cf1c5c65e407f80fe1a22130c6b323a5097639d90b884b717cc2fb4119823241e212ac73b0d1d093e35582ba849716bc29b424588120f0a121d35117c108ce27188688463103c00d422f8ac61dba114c4e70fcd08862d68563082606d2107d3f715d90836145873683f7502c16a810683eb100c142944680a72f7c5528053180d07ae5d68ee1178d076e27c8a8e83b350fc7d8837b24dd075e51883b515d507461fe87f306f5072e39683fd0d95072689e912f0a2615e20e3d2c10e7201bc9378fb0837f50d4577406f8e5a0ff4037940a836b1c4c055888f0e6e1bcc46a40ab904202aa0d5c6bd223d06969718aee83131c140c481550fb1068e1da8a70833f0bd42a6946a83271c2c5b1850c83131c2c6264183803a04d4113417381f24aa20b4c1a52b52066a01dc15b0342150401d922882cf1ccc5549122825b04b47c58569124d058e2d49138827304e40b341078f0e1e5437180270a0a041a0b0c2e10f39051e0db8ed2827b09943ca409b912a1db44478817013504ce0998a770d762be209cc6b50d6629f2099c6b30d6a29ca096c5691605048623e8cf500ba0b5c01387a70b364444081880481872214061411d89da1caca1b93408203083405f40fb8e5e1f5206ed5a701be067a055ccf910d9026e43f81b108d61af488940558ac649fa01eca27075e2cd2008c01106b6015404d803d281a502c0db80ab04c20b543ff89bb0e5a0ff47d086ca815750340db88ff07fa008c22b831510861304a7d80091162243201ec05513560154008809b0e5a0d6c01080ab01ba00f409981fb0f020a343ad83a10d1214ca055c09b002201547d0872d06b602ac01e8121026623c4146947a81570154008809b06b603ec0908137015503ee00880551f421cb41ad8021101e03ec0ed8227020200fc202905b07490376008809b0e5a0d6c00e84ed01b902ae09984f10f01026e008872d06b6008404d83fd2816468c1ce409b80aa00f408e803d00aa04cc09080fb00223e84396835b0042416c08c839d28f6101427581cb013641aca8c81e48137004439680fb00aa00f4099811906b604847d0802120b651ec27580ab158a04dc341809b12a2083a08ec24f03f504060e58f8e81f71e6402a40ab80220154055835b004200f409989ab0e5a416c259824a81a730ac113803f154502ae7d0872d06b6008413382530bea009c5668711024204041d28105080a3e3a048c0d3146d0156008872d0042024402a83fd281a3e4c1bd940b0f1e070411b812d11e2468a02ac0110122238404880ab00aa00440bc815b051a0d6c01080fb001a09b40968047030a066c11692f10d12028c292864881f700441ad80ab00aa0bcc45640558156004404880fb00aa3e741278261023a23c202ac0ab0022024402a828d063d01560108147002202443968901015604f425080fb02720d2402a8d11096211d202acac5052a33bc50f838f146e19dc11884a300a9051e008835b015604f407d84b1115904f60108689002202ac07d835b041222b209cc021035503ee04880fb11c20042098c45d077103ee055809100221cb401e8131025a3ce41ad80dd915a0462055c01101220084a4d801101221cb41ad802101560374341887d046e003455e87c1017a05541c8843d0ec2111206ec0ab00220244396802110fa1f040aa875a81570044048872d06b6008448083a1007a04b40c6818b01561a0c52f80dd049e2d1c1c8844481bb0044396835b0742062c0c68131073a100c0b5837900420dbc1a48d231a220e3c55a40ab80221cb4048803d025a2404129802681230244008940d01560d6c01e80f701ba097426340dda81650341fe872d06b600848d183a525f248042e4911f064e1a6c95885c70db9024607d801106b602ac048828d01ba09840e8803d001a04e43968021028e1f4c62d813d0c8225e42f4863125be530c2d985c90a8e08ac0f589c5176a05cc36d89430b0a2a0c4e891d0828f0a3448141398e5a0d6c2f98ba504ce316a07dc09100220d6c0b183d101bb0084055809101f6076c06e95bb002103ee008835b012202ac06e88ad09da56ea06ec0110e5a0d6c5d284e50272046205cc5f90d9e4e5a048c0ab00221cb41ad802101f6024411b887d017206240b040b986b61d6c0af839e8123008407d91a3015600441ad92030a6a1394121809105262c2486e80af01720c740e3800d01ba098c51e8683100e3cbc29489850a0a224a06ec01101560d6c901824309ca008406e905b027304e40c78a8a81bb240c06e40fb807a02ac008872d06b60e840af897909ca0fca06ec0ab09ca00441ad92030c26) (ReplayFast.packedGroup 6 0xa542b882ea8073006401c82e706f649bc0658601001e46742eb815b0e66199c12b950129fe04c402a817b0856064400684388323066c11692f106c105ee08481970f0a45c40bd8191298a449a0c8c5b322a601cc2ef417b98d2260c5dc830516250156423884900aa224498241318032292c08840cb803201068ce8f80807300648ce86671f02175c10594ff034a1e0a00cc01926ae51ac2a986af0cce1804020803901160afc09585e5049e4b0403782d7102100e633386af00324d5ca3585530e6e223c4108851019600e415a83eb0845032e3338737111e21443008131258217b48e085ab038d01b618d80268073006433386af26ae51ac2a98737111e214401c840f0c1217ac0eb4039803201bc937800f0cce1abc9ab946b0aa6010430082a12796540401c8f2b06020d8424e847b019500e621d872d00723d0c3ba82370ea6511201cc66702f6232401c91a300e6344406b8a568033064400c93ad0d5e199c39b888f10a220cc036808b08361ac420884092262103c7bc86070dfe07ac7868c1c83d7022c8f6811102361454601406d8d5e199c232820b00da0bda0c8c019275a1abc3338737111e214441083eb07c90536095860104ae09242144019868e04ac30080190322022c8a681e7044605340dc8110829b1cb4366814d083e07eca5580a08323199c3578eed0416178200cc3470cce1abc776801905ae0106105807480330d1c300812b08f208c402086670d5e3bb439b8895101a223c3f588510e5a0064045914d1022060c0f3878d0446064401284e90036069c2ad8711073e02fc053840f0bd20fb48f1847b0d4a13cc26582c718ca0f2c0f540198cce1abc7768737111e214400c423186c6439c1fe835880eb1cdc4478851229601d45ed40198492095c1188018868f092477686670d5e1cdc447885104ae0d1c39686670f1a25a42f48609081e07221a3c25706f6044418dc367023e145a175c15b030a1fd43c6887d1559003e00786010d110afe0cf946b26ae0bd438f83470e6d0ad667783b50bb504c609883b516310a5612193570aca0bd2094c15f2701003e0948021001e3e0414a82b716a615ec01084170cce1804340877d0512134c31b91f3070e1af440585b308ce10b429d930680ab18043ed882100aa0dcc5df831a82ef0a24399843880cf22bc4598fba801f18043409365051204a403382b500421df415b84e504ae0afc0bb91dd0fce0bac00741778b8249bc0bb42b594ea124c884919d083e18ec3c692a080cf0084333806707a20a56094815b0c021a04144938104ae1e32033c2b5025200847c582b71bc6008430086810efa16a43338021052a4d9495584150d6e13342d4856903ee019c37a88570716212c8ef42b582521ccc01086672776092415a844f294218bc9378f81041653fa227d3bb0cce0adc6f18295080649ba094c45b12aa115c01082b709462d4c2d380210cce1804340877d0e620a2431b91f30d7a223c0948737041e1bdc22744a38af2122e12b82490f2911fe396847f0d01120e20b841517a111fe144843888f304ac46644658e8e1d0c3a0834a885310a400d445780421c5422d84570efa1ac422ec021056e00842e085ab12aa199c9b282a324de31749748283127d116e21e8456834b4ae42ee81a488af1804340444989ce101c289888a888f199ca7f443d85121cc421cc9010221101610593bb1dda53fa0acc40502b1108ea7f914b1a89106e6088bef068e2fea208c6af275a1cdc44788510812169c8a58c0c8813223c428863886974eb410642f78d5e199c9d68ae106962b7a036c6af0cce4eb439b8715111e0c7430082f70d5e199ca0582d900d90fae2eb86b107d62bba201c3fd0f1d0fae4de8bfb1a922fba1f2d14b1a8a272ca7f43d196a6378c2b282b6879b00941b2828128f5006630086090c1a17ac358801887874f7c0f743c1885609e49d743bd81124b1a18bc1b707b90b5e23e80130b1e0c5c0dc82d7004d0ee6124825711f204421d2c197033245321cecbe50b3e2f9a03ec4e7106a11f487f9119222206e41898cf50eae01f21cac1bb0b1d0e3e9f480268713222497a8a82870b0f9ca7f438389ce0df21bfc0bd08f60ddc4c7437d8b9a11e21bbc47b097a12621bac4b725e10d86340898483c7078ca55850c86bf0c64351435d824e4eba079c6a30d420b7c0794359814e535a18ec73d07c221b2148c897109622543b6888f102e439440441ef863a1eca014c671002252cc2b48011012e07bc3908737111e2144148835d002252cc0f787210e6e223c1d580290b560d82148c011296607bc3908737112e212c1d580290b56223c1ac809705224dac53886b911b20e2439d840f1cd6139c3b141ef85220d64008809706ee0dd41af81ee866b2c6c90341ef80220ddca5991c71646025c19a829d0e3e1cdc447883303de139c88883230b663eaa1bbd4b30b56264a1bac01126d629ec1adc6b929fd0d66008809726ba0d6439083ab0e6e223c428835b06ea0d76162835d130d0dd601480112966169c1b0cadb0c9e0c8a1adc01129660d643908737111e0eac9ae85a714e21ae48f8435980224d7404b835b06b20d7e1628987240e223c428835d9ef20c8a1acc0112966169c9b5835886b70044a59935d0b4e49bc19186b103690d6653d833b8d7206d620b81b4866b092431741ef9672))))) (q (q (q (ReplayFast.packedGroup 6 0x3d1cab38415189d06d639680210c0223ea02ac71500aa55cc59041239182048a0d2c12b061244ba0d1c4151895067e38a8ffc825b15bc096417985124e02091c05515d901d623d898e80c71c541c4400f8022003a02ac6b92785003e02a8063056e15a400783b70d7217042d5936b088d018e0318055056e0ecc007866700ea2d4c4a885650b4e378c09184ab134e502c16d936507fa0b843138a2909c2481c00489cc8247003c02a83b70d72199c0da407580aa0adc2b4805502f2189c39d807500c6139400783b70d72199c38a81a311120e4c7d8819f10a628a437a8de30c0a101c87f840f0036048c01341a389ca12ac4d3940b06c64f441fe940d1bde448c0f7911f0556242a0cfc6670519065e35c838482f301d40078055076e1ae403182b70cce05e42b494fe82f312ac4d383631efa04d4091862a80eb018c00780550e660adc300859f11f6189a031c055056e003c333806300ea4dac2e085ab06b60eda03ac05500c60adc0078667039612ac03a8b530b4e0cec1db4075801e01540e584ab00c60adc33383b70d7201d4313859f29fd01d602a83b30e5a0f3415b84e711fe05e403a8de282f3003c25586670b520aea03ad0ff0af21e5202ac055001e180403a817900420b0a03ac601001e015406e807505ea4d5c2d3855f0cce034c35c94ff032319d425540d3834627ba03ac00f00ea015430080dd0bae003c9b586671f02053c33a898901a625040cb414f8e660b9c956828926ca24040ac81c280eb003c0698055029e180400780dd0cce3e040c88197082e01d20cbca8f29fd0646094815b03ea05ee0bd818596ae0e720bdd20d08e2018448a414f8c02003c02a80dd0cce0a5400786990c02015406e815b0cce04a40a7936b26be09c4a7f85470309053e00786990c02015406e86671f0204c424180758e2a01d437a86f30dee181442b8855104e076c45141318252199c3a38741086a0834275871d13ba07d42e488ff0fde4494171859082530d9417940dd89ca15c40ad8733030a046202ac01100aa003c33380dd28d6067c17a871f02520c4433382f50e3e1cdc4478851082e1832094c737111e21441da8d4b13de1ae46cf82bd09ee53fa03ac0750e6d037602a80dd0cce003c9d686af0e6e223c41081290e861ae454b92d3153104a69d686af0e6e223c428812923e2105c6cf9490825348fc5f540dd801e034c9d6866726ca12ac4a38c5d01ba2f8c5fa85a71281037638f8fb12922037420b8be7049e2fb206ec737111e21446cf40678c0209aa02ac05528d61c7c033800f0cce155c39b888f0fb62144069936b26ae07dca7f8607081e4f2c2d58701225e4e844c54055801e0154069c60116a10156776866700aa1abc39b888f0fb62144007806726d6181c069914b0e0204241b98aea80ab3bb4007806726d6015433386010e620a24480844916a24f2ca7f40d3a29618345e08c0d081e53fc897859f1805019e007866700ce51ac2ab871f0e6e223c42886010d122d443068f0d081e4b04136914b0e0e00e40eb40679dda003c333860100ce034c3578737111e21445a894ff22962f02069c00f00ce199c300873105122d44a7f8403095502e626980d680cf1d0c095866700ce1834924914b081e44bc9fa82a32979019e00786670c02215444a87370e5a1c7c47d8bf50b3e2fca02ac0670022003c33380550e8e4f8c547856505d1015600786670ae618042128699275a13542418ce11d62083402a871f17e9019e44d806680eb223c428860c80cf019c333800f00ea04ac398860104d623ec144890126ca034a03ad36b0809019e00786011392199c3578eed00e9003e008800e8033395c79d80e3093d003e00780190766019c12b82890f1a04a4088406780320adc2b48667145217ac7d1888f10a2037400c8a29056e15a47d1888f10a217ac1d9866700ce02e43044067803228a415b866705da0ecc14d85c10efa16ac2b48fa3112e212c44a876d0e3a1ac42698fab0bce1b9c37684b5042e086c10c86c500cd02e620783b8801f00641d9800f0cce1c5415b80b90e620f343be86b10af21174257820f0bda095c30393d70f2a215c37b8b53104e131205cc01900c6003c3338a290bd6481c4478851017203765a984170c1102e615b8a2900c615e41d9843b1d9a10c4245822b127e394a031c569056d00ae06e81a0803300ac3339357001e0064031856902620bd42d382b325820a5430080b9058a0b340a7828f0195053e33393570ad204c417a85a705664b04300814f0bf202e4aad85250a4e210c1c69340829f04c417a841726ae169c2b4815b0cce180475c82ef06f649bc14f92c10bf202e4a28800d02820682098c4e5080e18ba031c02b26ae51ac00c8731001e199c12792c10073232c422402b887a006601c866700323e2c031829501160bd40e6816b001e0bb430082eb074a562c8b8841700e600ac69583b5055e2bba031c01900721804031815b0e660b9c0fa80cb06c650c2065c08b0262032c00e835d29524b9a098c0b10a86046c57e40cb9f1610ac67984852645018e00c80391f16003c7c084d50c0210940ad851102d6199c1bc81f509063ae47028eb300aa032c75e91530ba6018c05140cb83fa129c2e1814e80ab134c2668bde807300e400c80550c0246740ad87330bca45c4954819108ea00341ef40558cce) (ReplayFast.packedGroup 6 0x170460490ff1e8611c2067c00f0006309c0598c130c02156434081ff0af2134c76b84d50e5a0f34067822b1556394a067c795083e04d428740b3a6ca02cc001800f019b309c0638af5019902ce9b280b3001e309c60980cf0006008400780d5929a2bc42b5866d0d621c545cc873d25d205fc03140cf89ca000c010800f080e13940678c13277e167c2388c08819f304c9df85a921fe378a059d3650006003c61385590166031c066cbf117321cf404a40c792ba2fc2059c021000615e439883cd051202cc3718509018e1e5409d40c786ce03d40bc40b3803a242c387947a81471ae454140a1964e1964590409f813e29e41f18adc813f0f9c1f08a92812b1ac404a406d811611fc1fc8ecc809f01b40e94049a3da0dfc22a8f6e807f2e640308c24802b00fc00a40038092000c007841717e10126001800f009e309c5f88049182501ce1b88e8317f90126010941f05da0a6c3a289090091013e001800f00e602840518c130d62169c04f855d009d028e0078bf0814301cc001800f17e2304c35880030e2a169c04f88a31112215441184f50a8e08142a5409f8df61bf4262866d016501ce0078c2680db216c0f040498cda1d1c269838723e618dc2ae880b108e21e4a8984690bce1bb402480cd03e6500202ac68103fe3aca027c7151146222442a882300aa05d4027405589ea31da027c4f518e1004e39684028007000c009803b823e0442009c0130006180401d8257009610f40e8804d049201b2026c2570f1a1cb427380a08097095c030872d0f1a0924013806d0dc605548888755073d00ee0098021001e4dfc3008715277a2b1c026804b007607fc6128647081e10548978182809701340078ac700264ef4010937f0c021cb438a828926ca056448088c10386228c06388550096042c0c1841512f501360078ac700264ef4010937f00061c54026803b00c2013c897805514a20cf40c1406186c60ff4877404f80061804a958110809b0a8c36790d1061e53ec884404b801e2b1c300840f12f5000e300801300424dac00789c70006042402789db009607fc340804d17060532026c11f025e1cb43b2802706ca0a041d08711031a062c28180d48097180402789db0212271c010936b26ca048c4a38a51009606b432b83a900c62bb2025c12f0e5a0462001c00f0c02271c025801300424dac38a804f13b6000c5c188a310aa01340ff83a9247e32ca026c00f0026012c0018601009e276c04f89c70e5a00849b587150512240403087ff009a52d2030c00f0026012c0018601009e276c04f89c700424dac38a818f035a013632b832b0752303c64581af1935000e300804f06f6027c151843b0c0207fc02789db138e1cb4010936b14a246940268879081e1434385870f09d2253c0e2800300da0a04a22875304721a8a001c68103fe271c00f80610baa118c1b080730d4611ec97884950d7a000c37389ea809f1cb401088fa8097004c007802126d618044e493bd009e012c091828926ca04bc9de872d0c022724010936b0146033c0f18118824704a428940cf8c02272401087150306105415186470c02048c0b740a382b244fc9089299031a1d541cd404b8c022724010804b26d64ef4027c60109aa07fc34080a308be339a025d36505121cb448081590386031c5288601277a2724010936b0e2a228c444889d0fa21f743f481810cae0a1c336804f095e27ac59380cf0095060614493650e5a24040ac81c3018e18044e4802126d61c540c081a30216060a0d1c02126d64d94144872d120205640e180c714a21c549de86011392228c42a84151b3e2a9a0c1cc3518a2310461c8ee30551060601086010611031e1878a6b018e10dc0c0414d8e2a228c42a914b00c62c82051c04d1522068a01dc12909ca15c40858a4b007501560ed8ca2809b1c5402a95731595004e009812b1f1600840078601009a022c8a681e7042a1cb4124825702220ee448d86e30f3a1e340aa81b91202103c2a3871102f20ac42f4845903fe1824a26884f10ae132c41887e9109606d43a385e7182501360a68013801e18044e3812b1f16008400786010026195ca0f872d009a4a2432e88fb038e028c0d6873b159632242da8182809b0084a0f8f8b0c02069402681e38cae1c540d6865d123e076e64c8c4b1912133415441838256195c7c587150b3e228c9d8889d10aa211c418936d043e11ac0c1850f0a8e0e8a0c1c0210c02103c11e9507296a08e4353860a814719b464e404d82560c2428640138042003c38a86010e5a507c0098ac3009a23ec55f404d9f162aec15484d315a1004e396812b014618040e3870f0ab6013401183fd281a07bc1e18c370f7a004a026c6010256028c39681c70e1e156c4a7802111f6076c026850f03060a044ad81e2809b003c300802111f62944274941f081e01343069445109e0fb43f481eb03ee2eec58a908b181d07de010941f0b3e3d1a0f5cbb7161e422c64d41db9a461c2c09581650d4611ec053879f010a07a20e3c18f023106d60aa8923073e069c1f681c7036a406c58394df175d06d65dd81b51629071e5db8b0f036b0d5c1e441839b72060c37140a3801e06d49f78021283e04ac05185090a1e13a420783911e8e08e4a058a5081474fbc0958f8b0042180418484d504da1c3c2ad81c70d0210ec22080a2838f0ea49b28a511a46)) (q (ReplayFast.packedGroup 6 0x7846788523181e16cc0a185f500ba444468d83de819b1cb4001803900ce302c15b804100e602ce09a93ba808300e49ab803900ce0adc05993e30cce000c6058a9d00921ad4606871d0cea2e3c39e80411f6102ce9f18eed0cce2a745fa86b50e3e3ec497e86fb0e7a22545c7886126ca004c6068275086218a2039c41d0199019e01c8c1280930a2412f87fa8073000c02480670b3e16ac2d385a900e60ecc17a8243145e1074515803912ed02969da941680e729940c0817f14b22904496841d09ce24ac3cd93ea80cf01241d98d4b00ce0294a3589ef0cea01cc39e8a1080e71ad42b486670e2605ac269913900e646dc7d892e906660ce44fd88c7118616cc25a86f703e6213488487b105ea269410e40a58ad2199c38984d30e3e3eac39b85b3111e22543b689fb13de1ad418e86e703562842033ca37009301243a1859f0b56169c2d480670ad202cc06e80a516a6175c0ad812903ea05ec09840a58e6602949dd8de3026b093412f815e814b029468185c1026a0934238862681bb000c29580dd17d102ce03386670b52169c059872d029a4eec6f1824d04be057c232871f1851057e09586e3003614243c68a42829b02cc033814d00b2175c2b486670b4e1d0c26986af0e6e223c44a88650eda1b9c35e818511fe042c1d8414d829a10742bc80cd849a097c289801a8167169c2cf800318022fa439688fa80cf169c2d5800300ce306c0a48b9f0b92000c60d873305ce47e42e08bf102be24b449d4067830e01642d385a9030e019c0bc818b016603340278c348317059c0a4417998b231d4638804f8cc6013a0b3c41d049a0722033c59f0b5616a403341498b3e3022033c9bf018e302403e8be080b319fca5b404980ce01640248b51185e01ba024c06f0d6a0a8c3578aa10cce15a439b889510c2203435a8b5109a6118454c80490316004c35e82750291012635a856909a6118454c80d71dc22a6c207804900b5016639685690cce1c4c269816700b21bcc37c871d02f228a45e086af0e9246dc81c867503ea04a43f886bd0b662e4c171875f29020fb4aa883c682f34d94a1284ab2ab901662b4866709a63eac39b85b3112a1db437386bd223e12ac7d8805918b9059e3898003197214ac0b3867503ea056c09480dd05c606341448179288e0d4c1f69567153e305c8cb8b90831b000c29586750ad2199c60a871d05ce09da0b3c0031972199c0b39365054631741418bf682cf32e42b484d30d0230543578fb119ce54fc671843117ed019e396818700ce0ab40b3418b8bea444c67a846b28562a6a0b3caf102ce198c610416798421c642698187283e062c0c6836307fa004c13a81a50d7a1afc88f8c250bea059a0c6c719283e134c0c688c1034646da0c6c719283e134c0c68935236d062ea0f818f2812062c0d1c6bf1849063e26981870e5a507c2fa818f06c60ff4009839f0e2209d40d286bd223e444c2c681a2834b46dc37386fb0de621da0d1d11f22261304108418f8316063635e80588317134c8db86e70df61cf4379887b175e217c96a40598bea1cb4a408d1b00b1061e0018c1a83071074136414d963e5552085c5f519e9032625f83f680e71ad44409039066e1c644fd406f92be5012033c5f305120166228834c807f185c0238800806f0e44856400f88421e32001c011001e000c3008036807304ac897400f801e2bc4033814d001e016401c806f018e01bc1df800326ae003c0648bf10cea00fc26b807281930efc00783a9007d01be0018f8b28d20efc001800f26ae23fca06803f1812069c064403980060164033800f0072031c9908c270d620ea49608b9917e21cf40318a831e9204242f5840f08323084121956705a618fa01cc00326ae019c02c814d0c0204ac01c85a90486022c0f3806f0bca20543968f428073000c00793210e5a3e2c61386b10c020ea49608b990e7a2a0c2f58c210d1200e2037cf03295501660338003001e4d5c9bf89bf0b5601bc02c806107524b0202cc00f184e1ac449a800f26fe0162037c00326ae003c4df85ab184e4dfc033814d021601bc030940d06f64b040e0864708921054121410b801e26fc9bf89350b561ac40a68003001e1c5445188a510aa20e40c192e500c63d1c8a592c10212103c6108315021644bc23594691de630220c1c003001e28da0c0ca5d0b56260202cc0592b6e018a0bfca5d0b4e29220baccf727d905be0898a48829b000c1d9413b8d9e13fa086d1a90dfe2312033c00300cd02663fb84d48007003c010800326fe507c0918b99021a30949b2800f0042048c5cc8c27184207e435f940b058e0262086c363021a4452091c3e115e104360db8110819f04d4022850c819b32942d48c4e8167328c2d48c4a8007003c0598c21019e033409d8bf1018e000c0918c248007003c010800317e230842f5860100c2271c0fc8a910e761bf460488ff059a043427e8de28277000c0e541238cba0a7a066c00f0006033c06640f589c6097206ac415072e1a42067c00f0042000c05980cf01aa03d4399800f000607e461386b118261c54300868109a60ff4091886d236e44e442386bd059e253488f81872219048e6138c1309a61cec39c8ce71812309416684d481eb304c2d5859f0b8223fc60440d5819e003c0108003184e304c06a84e50e66003c0108003182616a42d5859f1bc6) (q (ReplayFast.packedGroup 6 0x1ae0aa814f011601dc035811b03ce06e407e8103020a1b340d08613268215ca0aac14f0116185403b94a70d99053e0088092829b0fec243414b800600444c341498b6a167c45291d11072085489d4143858e07742c541418e320c7209ec00326b904de0018ad4826b000c14e8bfc8143028458e4131986e09a2096c17519ee2642094c67f060d048e0968f7081db1ad47d240e5a04a079a06fc513225d03760018b2281a7098c066c00323ad032e3888f4302060e4205bc1370256024a052c0030051024e00191c48123000c4c3406f8aa64cfa036c6b1088501a616b807c80bf0e5423e9323046900ce01983ac807f017c2fa86df05b209943e28787222a569477c91e480734f043f6403380424712018c0bd207d00ae072834e8033024c797401389924122001c0110005003e2d681708007003c0018039002600cc052815b04b6094401f4013801e00e400180cb0be60944034400f8006003c2f980390032185c132825100661cc4052801314ce00340158031027a135421340318e62057c2b9402b80d615cc015401980664d5c0528003002600e405b801904861354018806f0ae64f82018c25102560f1200cc003007200cc05b826504a20294009808b003233cc04c8479044a15cc0ce8026801f029401c80030066032c12880cd001e00c4048843b08624d5c12184cd00da13543318ec6801f1cb400740cd8c2e09940c440cb80661a1a05bc61500050246a358bfc802700e40018251002501562d982608027015400180130be600e4034c2651001015600180130be61cc4052805500d20242037c2f517e100ae013815501f200aa034c57300ab000c01c80130be609944b1404b8e2601ba018c1d71841004e0528039000600cc00994750e1e099402a4013807200cc00180a500964d5c343854b0ae610ec018829300da134c00981590e5a24040e180cb016e395cad38faf0282037c152806912ed032e4418445001e1352036c1bf184d00c605780bd09b200c4ad3888280d301a40368e188167134c91d406d80d246b46d6400f801e1084036404b80960994013878d02aa1cb410940a580660eca048c00302e600e40198265004e05543c4407784a20994013406d804e05544808b09073d0156399878d14aa009a025c2650dc5000e019800300ee306a019c03904b201b402580a502b60244001866709aa00cc7c5842518322f645f484cf0d66104c11080552706291a036c04b014a00e4036803380960294094862f0122000c0198667007223945f489b7029e05dc6008c1509c21c748d7811315d1029604880030a55024601c8259030d01be38c8af080db19d40fa817705ce032a026c12326422b72025c03904b20134025800309aa152c29085730cce01b438f8737111e20845308be880db109463d8c5527c230ca029c5b5247501360018c19009600e402984d50006302c267843d0099016639d883a809b2fdc34081ff182a10c47639517216243dc76d85b51801012e0018c19000600e4029804b18162fdc2698551009a15cc21e800317ee302c2a881ff00da10c460a404d8006302c01c808b0256095c8a681e70f1a069c2ad848f0f3e0e0c600404b8006302c5fb85511832134c02588e50ae601349b282a3148e23bc2df8c1b0cce4c5a026c5510d0207fc60a8ed7086254fc766404b8006302c5fb805309a61cb402582891202112460d866700dd012e0018c0b09a600e40298bf703fe012c02c804d00df035c600405999423214655804f195d014e01c8259000614b2024c47d28b9010639d85b504c100e60208039182101060208039037e024402085690cce00e43be894b00a6012433a805918ba01bc0598bef014a07b2059c06f0efa056c3338f8b12ea0bfc0ec80a58e3a307a02cc12916020cfa029c05928121cb402c83fd06c60e7c0a180390082199c2b48bfb0e3e1cdc446882b1122024434585f500a61c445f7814b0a4616cc218920b223d0166020803917f61c7c4a5877d01221cb4333805918ba01bc0f6828317de02cc0b3825f049a057c17f40598082199c2b4803917f61c7c39b888f104222443be8091054617d414b80530ae62fbc2d3822f2b2a103c08490ad05820594076837502d1014e4a5877d0e26016403980528123000c01c8c1880ef28bc1da8ae880cf1354761405989ce1cb42fa8969081a1e32020cc27007300e414d93570072010414d80590b3e169c98f872d014a0bd202cc0410ad2134c01c87130cf60a6c02c80d30d6a0cdc376887b11221cdc379871f04e60644a35405985360eca020c03905364d5c02c85a717e200e402c85a90536052427383b300824efc0c18be080b300e414d935700b200e403382ad09a64b2c33d829b06920244a0f8bf100ee44e42ae84d50e72336c96082cd0ae5019e2698059259600e433d829b055a0244a0f91390e76302202cc03900b20a6c9ab4059807219ec14d84d300820d24048941f154e1ad402c86870e6201dc26a8067014b139c05240678d6a1bb443c87cf00cd01de66b941080cf1ad420e832d05f60b1c03b80ad0ddd016666f8cdd2271010614d826a807300e49ab80410072000c0338059056e302c024919d05ce061202cc06700821d043a187470072000c60580cd0bae061447f80590cce1abc1a58c0d1dda1abc97e888d10562254430800318163bb45fa8be70862) (ReplayFast.packedGroup 6 0x6402980f10e52052c3958be7009e3162029c05300df1cb45a2405380a6304a033c113103d014e395852100a61ca40a5806f18ee019c027c04f18e9019e0378c3118ee13440aa87290e5615cc48b829700cd01be00c80d500de096404f406f80a601bc074818d02aa01dc26f81eb06aa1ca40a5872d0e561c6c0d68473087615cc26a845f15ae3b0c14c86211cc506b60aa872b0ae6135422f8ce4831b0554029806f09be07ac1aa87290e561c6c0a580770ae6135422f843b1d86339434b817081d30554029806f09be03543958259048e01dc8d4857319c101be02984df03d60d5400c80d50e52052c03b801125961cac2078259048e027c20991d9189e071c14b81ac80a707ac00c80d502aa01dc00892cb0e56316461a84130e5630d4394814b00a6322c39c86ad191a1afc26880e9190a01bc5d790e30f9a274a037c18d04b22aea029c72b191a1cac61a870700a613e419486fd13a6438c5d783e104c22dc48f040538e5630d4412881b10fe11ac39f401980321cac0f587290296055400892cb0e5a1c6c0378b830b9601dc331805318fe2de4652843106aa112a029cb830b96014c5b68c8b06aa06ba029c4d3009e31d40298c9a80df32dc6538b85191a32742f7835504a90066394814b02aa1cac00c81ed0ae60a5c6468c9d194e10c438285b500de11ac0828eca83db006439581eb0e52052c00892cb0e5a329c5c28c8d196232741aa81f080331cac0f587290296055400892cb0e5a07b45f38c5916ca31841aa801918da07c62f5825480332f9c62c8c610b6a15cc48b829709a63b2c00c8ec283db1cac00881ed0269067e1aa86b10cb2067a0f6c07702aa1ca40a58c13181216d405941eb80222bc20aac72b0a9505360a68154838f0b04856414d829a187430d8e60818f1cec85440a983e20c2c06387b7015106b62b9897c8337004409e407180e21da2054c0710151065e038878a831f01c47dd416f80e23f8a019c19b0065050e2d287e9106206a40a190e8825b071cab341238536035208bc011031d03b633280ec820b1d5c350409f8022027c871812c820305bc50040d580220332052c4bb0201025623d83770d4101c6484800300e2238c46983af0042231a038c90900060eac471406f8b6a3bcc2718723086215449ff4069a22a0b641b583db080205e2014c2d908661d4c35240018022037414d817b000607ac04b8029029e0004037813d1f1604d40ad84d300e2035c2d4818f00d20692038c5690e3e1cdc44b884b112a1db40018029039a053c0b586b11f56134c2de86ed0dce179c186903301a2427c3eb406f8ad2004400181eb012e169c2b2841700de069409a82cd031e49fc412882710aa225c39b86f509e6056a037c6710509000600081e10022000c0a781eb005201bc09e8f8b026a01c42a981a50b52065a038c0030052053c00881e1000207ac037813d1f16025c1d582ed00fa3bac0c7859f032d01be2d3855f032d00060f08011014a000c0ae814f01ba025c014829b03d6056c06a81ad0e521b3c2fc81050c3243440c7846b0e76167c03781351f1604f409191f309a6105c08b8095070e202c582846906660ce41f185b90b6e01c400089ae820b000c014814f0c0206942b284d1027a04ac7c5813501ae063c89789692a56041413e40d5802207ac0018029029e07840f681a50aca04f47c580d5026907b60f580030052078400882ed03ea07b409e41f58006025c0a780111f1604d4218807d0a3e063a0f6c01102b607ac0f0855f066907ae008866b02b5078e24f8089004d0786008817a814b073405241af8bde42640d74193826e064c58e40998116026467941dd9f16053a0e9c14f0ae2446c08f85710e5613947a181d283b7096406641d9805204da0ebc0270f0e557a0e9c4e512cd0746057902a83971cec41641ab804206aa0e4c7ff0025071ea8e84a0838b06dc18987c503871d4c35140a38bd6028a08bc4d30d6247cc8f7410589ce46ec88381bb020a2b0408b8ed2820b44b408241c1800e21120dfc5a31a7d031e0f880c680df1c7c03740d58cba03520dac003053906262d88188830f168c0c341af8cc6074a0d6c0030ee106ae00187c8834b000ca8541a3800639aa0cec0032841064e00192b48323168485a4033800600ca003c6d1000d063e00183f4821f0f8c087418d8e72099a055c7170155062e359863283131aecac741878d5a45d20c2c5a92365060e3598162830311ac8f0416389a2058a05ac5ef016900fe035803e82ff000c04b417b800652ca024c5f500ba08e40bd80492a6a40948f6417b88fa10fc1048bcb0b3505e6053865082ef135466041758b520a420b8c431191505a6273911c82cf000c2bf415f8f4e09143f1415d82d6053a02fd4b9083a064a02dc05f00b5056e001832281432c5c0504159810e0c0a0aace651dba188c763414d9cce187c76440fd8afa121a063c0d1043901de00880fd00ee0eac06340fd800603f2090c15d0ed6513201ec00326ba008401e4105872a008a07ec63d166903de0448421093901de57085a715cd01ae035914d11a203dc03b406b81fa022c0f3820104c601ac2fa826511d604841139161020a1c443a5873f23d211ec3cf809280d7022c03592c9093603f40f3825104b201dc0db81b9029a4c0c05e802b23b903f60a7811b00ed01ae03582590ecd)))) (q (q (ReplayFast.packedGroup 6 0x45a0d8c4eb022d052639d814880b3167c02c406d8e2a01b20d7c5e507e505be1e084248277048c0b7412d8e5204ea050c12d02b602840d88ae680fb05b403b859f00fa045a01cc5ed05720d5c01c41ad8cfe03520d5c34301a90696089836f0279068e1f481a1a6ce03ca0cfd129023e0d320cbc0111e86025a074c35706aa03a20c9c5c9022d00068638000831b0dac18b417f8372045a070c0bd082a038408b81bb14d500ce3dd811680030004019410180020402026c001009905e6000852082eb000422f417380022ae20b8c001048d05b600093be82d30004adb41638002507a0afc00125dd0556000937e82a300044a9414d800233da0a3c001120904e60008c8c826f00045cc4133800230c2096c00115f504960008c34823300045f0410b80023102083c001130103fe00089e481f7000457840f380022d12078c001154d03ae0008ca681d3000459840e580022e9a071c0011709037e00089be81bb000455d40d7800228da069c001141d032e00089d2818f00044e740bd8002309205cd3e9022d02ce27381168153034405440ab808a078a04dc2cb022d00060018000812f2adc1374093a25e045a048c595022d01ce94c811680e31cec2718dab0e463dfa02ed2ad022d016e0088192809f011c0e2403d883e041a01bc50304f100b60d581348003025c027803d029e0004039805a8003013c02d804f0cee0044000872107562b9c2b48737112a1db403784d3007a096409986e70dda093426a8897109620340ae814f04be048c37180371f56179c0f9805d0122103c30a851908d2144c2168071005a3742048c26d26d5017639b88910e263ec4063809080030044000856902f50006000804f007a0174039814e80bb00f4027824d04b201bc008868b0cee135409c8037029e05ec0de80e309a6017439d809199ce045c30a80de80bb0a2c269871310da058c1308477236e211c18680d103e65444a8988df013500de0bd85a901c5009655b81188043045c010802504a602aa012c03700ba05a42fa90ad169652240128f691a0e024c2cb80cb0e961cb426a82990121024e02490ad00ba3da42fa9489004a341c5a587510eaa135435187e31a3602460ad817b0122134c0a6405d8bea5224085805d04721e9c3a891108043045c010804984b2034a010c5f529120124a568229025a17d402494ad29120934059843f00423cfcaad4021804218bc04940b38f0e26c2024c5f5291211f4024843f049a057a056c24d0dc6006c89481470699027e2fe802505c20da4002805d2691026e4208196810f039c3bc405f80be1074343825f049a23e41a640018002021c02dc01101ba17d412f8001002200640b9809f00ee05ec09e809302b602442af866125fe223c44b88211096093404d840f038e016c26985e7004e0854a2b409b911e20842af801102b649fc04d88bb0346059c16681b481570934066405b80ee00440bd813d02b604d42698a811ed6035c0b3840f00b6068a04fc019009e05fc3679113015a17cc0088003019a562412c867f04be3cfc183823901f5021e008800303b101a6042855503c900161b4816c8003027c00280870476000c0008069002208fc13880970bea00f400c87b3069a1e1c3ea84010ea603e438885732a6203cca0a8f8e813f00640018097000a00040348087009e17d401e825f00a60d32044c79f029d011e04481b3036e06ec02383bd186e12742aa87bd014e0b7c1ff80f30e1a1f92043c005036e00f41a6804e80eb06dc18c81c480d3025c00888eb026d003e03a8773068a095c034807504ae1dcc1a2800e80eb020c0438069001f06dc0d98178800b00440008137000a000c04b80190bea003c07580190006001400780970bea00f41a6825f0372014e07c8b24807b004406e400f812e17d4008825904ca09441c787b50ea217241b694812226054407c80e4800b0044002804f04b20372002c001002204dc0028003012e01dc008817b027a068c0ad89890abe00f432b800e807b00440d190ad060e103c68c8090801f13842af801101260334255867f0122003c269871d1f46059c06b91af111e00f40da810910421e7c93f840f038e515c1a640058006025c00c8011015e02f436b81d100a6013c2fa948122260c9416e812508d612043af92c90b66009c07c84ed0e2203fc91a8103042a4b5c0f38005215a408c16081a10a8e05ec09e82030345014e05e877505a647a439a91dd19e6011c70d404f8002027a01ec6d500e9006600c803d00220064000813700221ca40aa801900de014c447804f0e5a01dc0598ae70172038c35984130155038e00881a48173025c07180b915bd038e4fe866104b22f0205cc413013502ce027801900221ca40aa806f00a6223c41080770e5602cc27d93a9022619dc008872900a61cb41d581a511be05d459d40b389be06d204fc011026d013e027806f8022056a029d2ff0121013e0f0872d0032025c07880110e5619dc0da80b9022d00660aa807700224b2c39687290e561c1c06a81eb0032014c1be80f100de309c02780e901661aa43958bfd0e52052c1aa84df23b2027c12c8c1a8167052c03b8ca5191632bc2b9843b02e2134c0598ec30b661364978859701c645541a69549006503a60278c2700de006402980f103d6309439c872902961cac38d8011033e137c09a404f984e) (q (ReplayFast.packedGroup 6 0xda435086a72b461af41ea8035003a1ecc0048045093900d606a8001001e008c018846b00861c34353803d0d4207841ea86d70daa006438795a3053600d407b8786806b015c39d8011259601dc4368847005e073426a817500a6079401a91670bbe16046828e1f02fa0e040cd40578aba066a029c077042a1e7c57a85e680870004011803d006211ac007800700ee010c1ec87530e76052c889805b00da01ba021c73b007a004400792cb00ee229441c80010046010c17090e7006211ac0178019034e1eac2c385b30ebe1b540538053010a01d424d849d01ee4bc40b740538002000c008800f259601dc003802f007a010c00c802305c21eac39d88a51072069c2c385b30ebe1af400e81b711461db40a580f100de03b41a680d6808700c4235800100461a943a983d6807b0004008816280630004008816300620004007802f0e7601dc00892cb0046229441c858b034e0f6c1ee870d038500c6000801102c600c2019c06909b100c6008800f259600040178077043e16cc39d88a51072162c0d3801305be008c018870d0f0e1a8436a8089048100c6008800f259600040178077043e16cc39d88a51072162c0d38013113a001c0a5800300460f643a986a10bd203cc4cc80fa805701b4075402183c23bcc016401d8e76228c3b6889d0296004402d80a1063e03ca009c00f0032001c000802305c20b7c00892b10d3e1d7c20083cf0e22007402b823f0025007623d80bf00d202140f281e70f3e04fa009c0531e95001e000800f004200bc008802302c6004c5a892cb00ee1cec4518855062a11acab380190056001c39d88a51072162c0d382e10d9e17e400e878706be07bc87387111a9a03e47c782251df500be270819a803b0074003873b114a20e410f858b0b66069c4218241010e02aa015cb5100b6015c465865702e61832010c0010046004c18a800f0372071402e8178803707bc01387550171004e00080232ace0b8436783150bf2003c00c80030022562405d8013035a015c0104013804617e405d8f3f0faa0074964834d25e204c2007c0030002008c008800f0026559c39485f9062a1b3c00d958901763cfc0b0805709ca43fa00dc00102c64cb407d800116a211ac011800f033a1cec2cf88a510723bcc0fc4013800203c400180f3001a000c009805b074e000406b814f04be04ac056401382960004011800f0022058c35c81dd0026167c0ce40138bd61c6439d806d113a038c0e58138801f06e40598005019e1e72006c01101f50006001800f0d1600041ff800d0116004c0dc81b707a647740888031216600f2009c013001a022c0f388d100021d5420083ff001e1a2c05f804301ce00f40fe4013801a234404581e72872046c09381d6801b00ac009800d1f1a053a006c02b03ba012402d800f0bda004407d87150372003401640138056077400d8001001e004407d804900b600bc2f680110e2a004c0dd402f87fe0222015c001003610041ff8049001e004401581b90376019200dc00f0022012400d802b037202e411f81d68057016c0b3846f00de07840cd841910fe359c40c401b8092016c00785ed002203ec38a81dd0066004e09a800d8216046423784e301e607841aa87270b6a0972000c00105fa0004168800f0d1600340458013005e00ac00d85d10ed600f607e849a805f004c168800f0d1600ac00d8121040e02c493d401b80360eea015c2d5186e1eca00dc2d505a2039c00d81b30f9602643af803d0031006e1ec87090ebe52c43e1401385aa0b440dc83d911a208fc1b5802f024207f2006c00105a2003c00880fb0092016c0068013003600ac0dc83d90e1e045c0dd81bd00cb02fc041808903c900ae015875f0e5207c40a5402b80b616cc2f68715021603cc08c802d06aa11bc39380f48037077486e85b3032604640cd84190321004e00082c70092016c00785ed0d56004407d869510d620e400d90dd0b66004c0c9401b8092016c00786ab0bda0004163869510ce1ce4345801101f603cc08c802d085e137c0f080e10335004e07981190d2606fc0fd400d8092016c00786ab0bda000416386bd0d2a21ac40e801101f61d4400683d90e1e045c0f0806f01e604642688693030e00b420c81dd03350036024805b001e1aac2f6869510d620e40d381b903c2046480d8b1103f50006024805b001e17b438a818d07b60f5c90281a7036606e41a98709002647740ac8303010603640ef80010ebe1af447e814b001a103c00d8172801b40f44278863016a0462000c10b0b661d44000832f017e174c0e4814b00e203240924001801a0002009cf5506620f5c386870906a61c3c1ed81b90366012402d800f0bda1aac0088715035600ac437834500261d7c47e84c300ca052ca2681f50231004e0d380110b66029426080130ba651340a5810b03ea01c4092402b8022036c01581af03d1003e05e800f01a907f605c81d683f7066c0fcc1dd005907de2ae939e832311bc037819b032220dc0f0881b10fd07d60fa80b510ca21e40378c2d03c107d635f815a819316cc2e980c903e31afc03740c98bde08cc01640bb817602c4064410788de02f2080c101020d07b62f688f283d702cc284410b8b3e168c08541d98166024208bc597022d07462cd8116838f167408b41c588fa045a0dec5cf022d06ee2e68116837306ec08b41b589de) (ReplayFast.packedGroup 6 0x4b2c0078739003205b40aa87490fc203ec0b480df0006068a00cc003000a0034190800d06de04f403b800d000204dc39e836f003a0064078806b00b6003c336841724e6043200cc00f001a04dc0a78077003202f438c836f003a1cf4451885510da202c176801b00b63de40a58307025a07842698657085a157420b84668037003c00680e9026e053c03b8019017a0bb409180d70252052c0b5836f003a1c640e68663028e003c39e889d0fd221b443c81e124e6134c37386ed22ce40e436180a903e63f541e340198e320dbc00e873d11461f4444e8863003203c409181450592035c0d3801b00b60d3408d940f05f1006e08788b8803300041b7801d00d6016c00ac66d0751003e007806e8027071488985f50d4e0c9c01e849d1a46001400a400f801e152c358805b005e0944132802709da003c2a380190d62016c35480bd005e00cc13180fb029e055c29f85b3007e17d4a2880e9023a01ac00d825100261d0c3a2855d136a031c07283152ace06a423582c7264e1622009c5f504ca07140098027036a040c00c87108067003c00d86b30aba04ca007c00f005e1ac402d86a9017a09941288033038a444c01381b50ea20242019c6b100b61aa405e802f007e04dc01a87ed0fba1ac402d802f04c603ec0358745006500d60cd86b100b61aa405e802f04ca006c1288045004e00d4020942b04c603ec035874309c240d42d9804b058e013c0a18066809f032c2768019029e559c0ab89b50a89012e1ab8745078e43a41f681a9019613b400c814f108643740ab869d00a21512022c6b100b61aa405e802f04c603ec03585f50d4e0b1c87481a901bd0106358805b005e098c07d806b0e8a01043ef803384b200ca020c6a9017a1ac402d85f508d61a9c1638035005e098c07d801b0e86212c2ef858121d21fb43ee82590d62016c017826301f601ac3a28032806b134c00d40338006048c0808032805f1ad4078401b8d6a03c4358805b033a098c07d401383a206d40134009806a000600880fb03c21354037811909a216a400481d3002200041df804d0e7a003c38c8141030a21e441c801303061bac32b86630cda1af40a5805b0e5217cc325864d1e7e444c05e929d0036076c2378ef31cfe0b2406e401b83a63cfc059908d0121004e007801100020efc02681e10e7a04642d48719113a1fa445b881b0012074c0378003026a154402088f704c202cc2d985bd0b76051c079809100e611ac0d3840b29be50f417883ef0275002600880fb00020044965800f077e01340f0807700de05d400980bd02ce04f439e889d0fd2222441188a3103600242ae841311ee098413f832923c2124445d91a903e603142d9811508d611b42e284dd107a071c3bd81a7057201ea009c01102ce004496581e100de00041df804d0e7a004c2fa813d03b6104c0c08164802707840ba84d5002200041df804d0e7a4b2c037805b084a05cc3368eb323c218b43404001802205ec0378045002604dc0078011000200149b5816d00962294413881d0f5a046401780f1026a037c03c844d08d6013c059801b16860742027c13d02d23a0a00dc16d114a212c084801a8027004c06f8005026d004e00180110002053409b802f008a003c0f0804b001a01bc02780f10b4a229441c881d1112046401680f30312004c2718059203610bc02d81cf0c06018a027c4d10231012e008804a8027004c083844c808b04dc008817b000a037c00080f1023201e4002800126e601bc2688176803701540224001809e04dc05e801b0006004407d800102be1c64007816d0e721d243f081a08037006c05e81d3002201bc09a8001002203ec0af800f02da1ce438c88a5023220e4029805508de138c7798ad9039e03fa02ac16d114a207408480b303d614342a3840f02ea479c24681d508d603fc02a809080a7000400880fb02be003c0b687390e3222944258119021205ec022c4d107320164022401b8006000400880fb02be003c05e873900a604640f0805708d650b438c801b00dd015e39c800103c2004407d815f0e3205b4452882700ae069406f4057802203eca168e83005a06c40c9809080a7003c08c800103c2004407d815f001204f2027c0d504b2035409b805b00220014021805b058a052c2f5801101f6057c0b68061265a0a6c007815b02ce05ec26890cf1146013c198818b234a21e2027c2d90d160bb451e8773015e0304047928719ae333c3e38cd2801f004400740478e321d243f080030065011605993b6808719b40ad402f800a00bc037403d838a1262017c00301e603c40068355005e037a01ac73b0e72064c04d80bc805f074c0cd86b506de4dac01a873b005e49cc4d2403586de1ad40bd81d30336044c38c816d0362064c02e8091034e11ac01a8167013602f439c930a806b01e41a8844c80670dcc091835501a500c62f588f28047137405985b50b3e087a00ec04d0002058a00dc41323c1004e451881b089a09ec04e400f82b61acc0b34009882607da003c17b0b6a04d2002c0010046001c0dc8005047e006a003c0010046001c5a8817100121d4c3aa948122260b843d580128013008c00483d9008e01d2004c369001210843d9400986d20dac01181e300120f540274009804617d404a8032800f0004007802f000e01dc00892cb0032000c011803108d600f4021870f0e1a))) (q (ReplayFast.packedGroup 5 0x10c4006816d000e03ea006c2ed0912022c0958d9103d220a406181991a61002e00281370022056c002800d0006052c02d8011002a2d440ff804d01e21cf439180010862114c35f80bd033a01f40514003802e1ca4004800103a6003c001808b07f2002c05e81c10bf21b3c03f400b80220014026800900b61c54355800b02f6154405b814880170004004808b03a602cc87f8f43032e04443ca817f032a15e2001c00f039a0044002800900b6074c5a88947001a02f402180f10022013400480010912384c924884f10b221443f488630fc221e4001806f033a03a4269859f06e61bb437380b3026e03cc19983390d8200e4256889907e2002a007c0050012074c0078947017a00340b6805b00de19b470980f0801f016c00786b100dd003e02d8011000a01340b680fb05da001e38a800903a6051c037889f026e0784336873d0282134c091884710f2177c37691b722ce16f42dd80d1003100160a78011000a05540b6805b001e02f400b8007081e191c336806e802f004400ac00903a604d2003c007000a004407d800f017a054402d871502aa05b439c88890bda0054217800301e50056004801109ba143401d80cc801f00040038009000a004416c809f00520074289847b012e1434088849702a621bc181400780220004002815502da002402d871503a62d44003871b0e52052c00a80170a8e003c39d8135113a00ac21884e310564e1a007c705038a0414007401780020024382872902961c1c008800502aa05b428485071216047c207835f00621d5c39d800e800f2d44008800502aa05b402d8009003600842808007017a005c235802324f1005e02d8b51000e00240008005004a007c00b40258e1e0b940778f6480470b1c00e40078e1600040028023000e11ac24e86a10932020436a84d8800f0024059871502da00440aa84dd03a6001c10f402380220004002816d0012074c059873b026a13a438581550e2a0d7c00b86cf08d6052c011802a8043002400d80b30e761c2c5a88011000200140aa816d00b61c540e9802512360b8444e86a7106211ac01040258012006c059873b16a20044002815502da016c05e80250a1e103c0f640258012006c0598001000a04bc01b80250162023400b9343093d009600080fd002d007638795a51a85006e0128008802b0044002815502da016c05e801502b50066186818e801f07140ec400980de00640b6800d02be066c06f836f02d2003c0788719000603cc1aa800926120d02004c009005a07842a4824a801f006c007873b0e7a04dc00081c50051003e006800301e60d541b7801902d2057c38c816d001e4c2a00dc0bd0022) (q (ReplayFast.packedGroup 2 0x16002816d01e201bc35a80fb0e32058c39d800903a600b40f0889f09a60a9a002c16d01e201bc35a80030012000408c841d01f6058c0e980b30026024caaa80bd021215e439c819f008d000624480008007016c00280030d0207fc00580090002074c21d82ed02960044026812302ba053c03781350d62) (ReplayFast.packedGroup 0 0xc0248011000600240008119000a048c06b867d00bd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37221 : (runProg 6 (evenMask 217) (s37221,get4 s37221 0) p37221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h63 h64 h69 h82 h94 h96 h97 h100 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have good : Claims4 f s37221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z733 71),(R Z5086 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u127 Z1595 127),(R (R Z5626 u32 32) u96 96),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2560,Z7267,Z2560,Z2560⟩⟩,⟨⟨Z286,Z3831,Z286,Z286⟩,⟨Z945,Z5214,Z945,Z945⟩,⟨(R (R Z1919 u69 69) u97 97),Z5802,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z7678,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4454 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u82 Z1114 82),(R Z5380 u124 124),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2164,Z6762,Z2164,Z2164⟩,(R u57 Z2946 57)⟩,⟨⟨(R u28 Z560 28),(R Z4919 u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1352,(R Z5501 u124 124),Z1352,Z1352⟩,⟨Z2310,Z6991,Z2310,Z2310⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z783 u32 32),(R Z5112 u120 120),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1757,(R (R (R Z5645 u32 32) u96 96) u124 124),Z1757,Z1757⟩,⟨Z2629,Z7378,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z312 7),Z3875,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z977,(R (R Z5242 u32 32) u96 96),Z977,Z977⟩,⟨Z1977,(R (R Z5841 u112 112) u124 124),Z1977,Z1977⟩,⟨(R (R Z2766 u118 118) u125 125),Z7778,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z472,Z4774,Z472,Z472⟩,⟨(R u71 Z1165 71),(R Z5410 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,Z6834,Z2212,Z2212⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z596 u92 92),(R Z4963 u120 120),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1391 u92 92),Z5543,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 Z2354 62),Z7045,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z851 65),(R Z5146 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1820 36),(R (R Z5736 u112 112) u124 124),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2655,Z7465,Z2655,Z2655⟩⟩,⟨⟨Z334,Z4130,Z334,Z334⟩,⟨(R u82 Z1012 82),(R Z5294 u112 112),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u71 Z2018 71),Z6083,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2828,Z7822,Z2828,Z2828⟩⟩,⟨⟨Z491,(R (R Z4830 u32 32) u96 96),Z491,Z491⟩,⟨(R Z1207 u32 32),(R (R Z5439 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2239,Z6889,Z2239,Z2239⟩,(R u62 Z3182 62)⟩,⟨⟨Z644,Z5006,Z644,Z644⟩,⟨Z1455,(R Z5574 u120 120),Z1455,Z1455⟩,⟨(R Z2425 u63 63),Z7121,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3503⟩⟩,⟨⟨⟨Z181,Z3789,Z181,Z181⟩,⟨(R u82 Z907 82),Z5179,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u36 Z1836 36),(R Z5766 u124 124),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2671,Z7613,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4318 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1067,(R (R Z5342 u32 32) u96 96),Z1067,Z1067⟩,⟨(R u57 Z2089 57),Z6615,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2885⟩,⟨⟨Z540,(R Z4883 u112 112),Z540,Z540⟩,⟨(R u121 Z1271 121),Z5468,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2255,Z6924,Z2255,Z2255⟩,Z3318⟩,⟨⟨Z689,(R Z5038 u112 112),Z689,Z689⟩,⟨(R u62 Z1507 62),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2477 u64 64),Z7197,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z742 71),Z5093,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),(R (R (R Z5630 u32 32) u96 96) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2584 u18 18),Z7273,(R Z2584 u18 18),(R Z2584 u18 18)⟩⟩,⟨⟨Z291,Z3840,Z291,Z291⟩,⟨Z952,(R Z5219 u120 120),Z952,Z952⟩,⟨Z1924,(R Z5809 u124 124),Z1924,Z1924⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),Z7684,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z440,(R (R (R Z4463 u32 32) u96 96) u124 124),Z440,Z440⟩,⟨(R u7 Z1135 7),(R Z5390 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6786,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u28 Z566 28),(R Z4935 u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1359,(R (R Z5511 u32 32) u96 96),Z1359,Z1359⟩,⟨Z2319,Z7014,Z2319,Z2319⟩,Z3386⟩⟩,⟨⟨⟨Z35,Z3715,Z35,Z35⟩,⟨(R Z806 u112 112),(R (R Z5118 u32 32) u96 96),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R (R Z1761 u97 97) u100 100),Z5708,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨Z2637,Z7433,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z317 7),Z3879,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z987 28),(R Z5261 u112 112),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1987 7),(R Z5854 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2774 62),Z7798,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z478,(R Z4796 u120 120),Z478,Z478⟩,⟨(R u71 Z1172 71),(R (R Z5418 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2222,Z6859,Z2222,Z2222⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z609,Z4975,Z609,Z609⟩,⟨(R u28 Z1397 28),Z5551,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u62 Z2362 62),Z7060,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3454⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3760,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z891 82),(R Z5155 u124 124),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R u36 Z1824 36),(R Z5744 u120 120),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2659,Z7471,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z338 7),(R Z4177 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1032,(R Z5301 u124 124),Z1032,Z1032⟩,⟨(R u71 Z2023 71),Z6341,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2849 u63 63),Z7826,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z514,(R (R Z4834 u32 32) u96 96),Z514,Z514⟩,⟨(R (R Z1230 u96 96) u120 120),Z5455,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2243,Z6894,Z2243,Z2243⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R Z650 u69 69),Z5015,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1470,(R Z5579 u124 124),Z1470,Z1470⟩,⟨(R u127 Z2439 127),Z7145,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3519⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3806,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u82 Z911 82),(R Z5185 u124 124),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u36 Z1844 36),(R (R Z5771 u112 112) u120 120),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2675,Z7628,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z370 71),Z4350,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1074 u69 69),(R (R Z5346 u32 32) u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2119 121),Z6695,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z2900 u64 64)⟩,⟨⟨Z545,(R Z4891 u120 120),Z545,Z545⟩,⟨(R u121 Z1279 121),Z5476,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u36 Z2259 36),Z6930,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3324⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5049 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u62 Z1519 62),(R (R Z5611 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2507,Z7225,Z2507,Z2507⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3663,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z749 71),(R (R Z5102 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1717,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u120 120),Z1717,Z1717⟩,⟨(R u82 Z2590 82),Z7289,(R u82 Z2590 82),(R u82 Z2590 82)⟩⟩,⟨⟨(R Z296 u69 69),Z3860,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z964,Z5231,Z964,Z964⟩,⟨Z1950,(R (R Z5820 u112 112) u120 120),Z1950,Z1950⟩,⟨Z2738,Z7708,Z2738,Z2738⟩⟩,⟨⟨Z456,(R Z4685 u124 124),Z456,Z456⟩,⟨(R u7 Z1143 7),(R Z5399 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,Z6807,Z2189,Z2189⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z579,(R Z4950 u124 124),Z579,Z579⟩,⟨Z1381,(R (R Z5515 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2336,Z7020,Z2336,Z2336⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z5122 u32 32) u96 96),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u36 Z1773 36),(R Z5715 u124 124),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2643,Z7440,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3998 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u82 Z997 82),(R Z5266 u124 124),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u7 Z1995 7),(R (R Z5860 u120 120) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2783 62),Z7808,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z482,Z4807,Z482,Z482⟩,⟨Z1182,(R Z5429 u124 124),Z1182,Z1182⟩,⟨Z2228,Z6867,Z2228,Z2228⟩,(R u121 Z3059 121)⟩,⟨⟨Z625,(R (R Z4982 u32 32) u96 96),Z625,Z625⟩,⟨(R u28 Z1404 28),(R Z5559 u112 112),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u62 Z2368 62),Z7075,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u82 Z897 82),(R Z5165 u112 112),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u36 Z1828 36),(R (R Z5750 u120 120) u124 124),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2663,Z7482,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4262 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1051,(R (R Z5310 u120 120) u124 124),Z1051,Z1051⟩,⟨Z2044,Z6443,Z2044,Z2044⟩,⟨Z2863,Z7831,Z2863,Z2863⟩⟩,⟨⟨Z519,(R Z4861 u112 112),Z519,Z519⟩,⟨(R (R Z1234 u96 96) u120 120),Z5459,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u36 Z2247 36),Z6898,(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨Z654,(R Z5026 u120 120),Z654,Z654⟩,⟨Z1485,(R (R Z5598 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u127 Z2444 127),Z7156,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3823,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z915 82),(R (R Z5195 u32 32) u96 96),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1893,(R Z5781 u124 124),Z1893,Z1893⟩,⟨(R u36 Z2680 36),Z7636,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4430 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1079,(R (R (R Z5350 u32 32) u96 96) u124 124),Z1079,Z1079⟩,⟨(R Z2131 u97 97),Z6731,(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u57 Z2936 57)⟩,⟨⟨Z551,(R (R Z4901 u120 120) u124 124),Z551,Z551⟩,⟨(R u28 Z1300 28),(R Z5486 u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2272,Z6942,Z2272,Z2272⟩,Z3351⟩,⟨⟨(R u7 Z713 7),Z5062,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1565,(R (R (R Z5615 u32 32) u96 96) u124 124),Z1565,Z1565⟩,⟨(R u57 Z2522 57),Z7237,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3674,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z771,(R Z5108 u112 112),Z771,Z771⟩,⟨Z1729,(R (R (R Z5640 u32 32) u96 96) u120 120),Z1729,Z1729⟩,⟨Z2613,Z7302,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z306 7),Z3866,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z969,(R (R Z5238 u32 32) u96 96),Z969,Z969⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5830 u124 124),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2757,Z7723,Z2757,Z2757⟩⟩,⟨⟨Z462,(R Z4749 u124 124),Z462,Z462⟩,⟨(R u7 Z1149 7),Z5404,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2206,Z6816,Z2206,Z2206⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z590,Z4957,Z590,Z590⟩,⟨Z1387,(R (R (R Z5519 u32 32) u96 96) u124 124),Z1387,Z1387⟩,⟨(R (R Z2345 u110 110) u125 125),Z7028,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3427⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3739,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 (R u65 Z843 65) 82),Z5138,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z5730 u124 124),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2647,Z7456,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z330 71),(R Z4021 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1003,Z5277,Z1003,Z1003⟩,⟨(R u71 Z2010 71),Z6029,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2790 62),Z7813,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z486,(R Z4824 u124 124),Z486,Z486⟩,⟨Z1198,(R (R Z5435 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2235,Z6884,Z2235,Z2235⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z632,(R (R Z4986 u32 32) u96 96),Z632,Z632⟩,⟨(R u28 Z1414 28),(R (R Z5569 u112 112) u120 120),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2405,Z7113,Z2405,Z2405⟩,Z3473⟩⟩,⟨⟨⟨Z141,Z3783,Z141,Z141⟩,⟨(R u82 Z903 82),(R Z5170 u124 124),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u36 Z1832 36),(R Z5759 u124 124),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2667,Z7586,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z362 71),(R Z4302 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1058,(R Z5324 u120 120),Z1058,Z1058⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6517,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u127 Z2868 127),Z7845,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z525,Z4871,Z525,Z525⟩,⟨(R u57 Z1248 57),Z5464,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2251 36),Z6909,(R u36 Z2251 36),(R u36 Z2251 36)⟩,(R u127 Z3255 127)⟩,⟨⟨Z677,(R Z5033 u120 120),Z677,Z677⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5602 u32 32) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2461,Z7166,Z2461,Z2461⟩,Z3550⟩⟩,⟨⟨⟨Z267,Z3827,Z267,Z267⟩,⟨Z938,(R Z5206 u124 124),Z938,Z938⟩,⟨Z1899,(R Z5794 u124 124),Z1899,Z1899⟩,⟨Z2684,Z7668,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1101 u18 18),(R Z5370 u120 120),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2157,Z6749,Z2157,Z2157⟩,(R u57 Z2941 57)⟩,⟨⟨Z555,Z4911,Z555,Z555⟩,⟨Z1341,(R (R Z5492 u112 112) u124 124),Z1341,Z1341⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),Z6983,(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3372⟩,⟨⟨(R u7 Z720 7),(R Z5070 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1579 u63 63),(R (R Z5620 u32 32) u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2544 121),Z7247,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z736 71),Z5088,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u127 Z1597 127),(R (R Z5627 u32 32) u96 96),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2563,Z7268,Z2563,Z2563⟩⟩,⟨⟨Z287,Z3833,Z287,Z287⟩,⟨Z947,(R Z5215 u112 112),Z947,Z947⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z5804 u120 120),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R (R Z2714 u120 120) u124 124),Z7680,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4458 u32 32) u96 96) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5383 u112 112),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2171,Z6764,Z2171,Z2171⟩,(R u57 Z2948 57)⟩,⟨⟨(R u28 Z563 28),(R (R Z4924 u32 32) u96 96),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1353,(R Z5504 u124 124),Z1353,Z1353⟩,⟨Z2313,Z7009,Z2313,Z2313⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z785,(R Z5113 u124 124),Z785,Z785⟩,⟨Z1758,(R (R (R Z5647 u32 32) u96 96) u120 120),Z1758,Z1758⟩,⟨Z2632,Z7379,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z314 7),Z3876,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z978 28),(R (R Z5243 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1981 7),(R (R Z5845 u112 112) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7787,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z473,(R (R Z4786 u32 32) u96 96),Z473,Z473⟩,⟨(R u71 Z1167 71),(R Z5412 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2213,Z6837,Z2213,Z2213⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z597 u92 92),(R Z4964 u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1392 u92 92),(R Z5544 u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 Z2356 62),Z7046,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3446⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3757,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u65 Z853 65),Z5148,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1821 36),(R Z5740 u120 120),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2656,Z7467,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4137 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1015,(R (R Z5296 u112 112) u124 124),Z1015,Z1015⟩,⟨(R u71 Z2019 71),Z6217,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2831,Z7823,Z2831,Z2831⟩⟩,⟨⟨Z493,(R (R (R Z4831 u32 32) u96 96) u112 112),Z493,Z493⟩,⟨Z1209,(R (R (R Z5440 u32 32) u96 96) u120 120),Z1209,Z1209⟩,⟨Z2240,Z6890,Z2240,Z2240⟩,(R u62 Z3191 62)⟩,⟨⟨(R Z646 u69 69),(R Z5010 u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1461,(R Z5575 u124 124),Z1461,Z1461⟩,⟨(R Z2426 u63 63),Z7123,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3505⟩⟩,⟨⟨⟨Z184,Z3801,Z184,Z184⟩,⟨(R u82 Z908 82),(R Z5180 u120 120),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u36 Z1837 36),(R Z5768 u112 112),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2672 36),Z7623,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4319 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1070 u69 69),(R (R Z5343 u32 32) u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u57 Z2095 57),Z6647,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2888⟩,⟨⟨Z541,(R (R Z4886 u112 112) u120 120),Z541,Z541⟩,⟨(R u121 Z1274 121),Z5469,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u36 Z2256 36),Z6925,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3319⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5039 u112 112) u120 120),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u62 Z1509 62),(R (R Z5608 u32 32) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2478 u64 64),Z7198,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3653,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z745 71),(R Z5095 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2585 u18 18),Z7274,(R Z2585 u18 18),(R Z2585 u18 18)⟩⟩,⟨⟨Z293,Z3854,Z293,Z293⟩,⟨Z956,(R Z5220 u124 124),Z956,Z956⟩,⟨Z1937,(R Z5812 u124 124),Z1937,Z1937⟩,⟨Z2719,Z7700,Z2719,Z2719⟩⟩,⟨⟨Z447,(R Z4562 u112 112),Z447,Z447⟩,⟨(R u7 Z1137 7),Z5393,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2186 u122 122),Z6788,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 Z2961 121)⟩,⟨⟨Z574,(R (R Z4939 u32 32) u96 96),Z574,Z574⟩,⟨Z1360,(R (R Z5512 u32 32) u96 96),Z1360,Z1360⟩,⟨Z2320,Z7015,Z2320,Z2320⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R Z5119 u32 32) u96 96),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R (R Z1762 u97 97) u100 100),Z5709,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨Z2638,Z7435,Z2638,Z2638⟩⟩,⟨⟨(R u71 Z319 71),Z3881,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z988 28),Z5262,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1990 7),(R Z5855 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2777 62),Z7799,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z479,(R Z4797 u124 124),Z479,Z479⟩,⟨(R u71 Z1174 71),Z5421,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2223,Z6861,Z2223,Z2223⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z615,(R Z4977 u124 124),Z615,Z615⟩,⟨(R u28 Z1398 28),(R Z5552 u112 112),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2364 62),Z7061,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3455⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3762,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z892 82),(R Z5158 u112 112),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R u36 Z1825 36),(R Z5745 u124 124),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2660,Z7473,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z339 7),(R Z4179 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1044,(R Z5305 u124 124),Z1044,Z1044⟩,⟨Z2030,Z6343,Z2030,Z2030⟩,⟨(R Z2850 u63 63),Z7827,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z515,(R (R (R Z4835 u32 32) u96 96) u120 120),Z515,Z515⟩,⟨(R Z1231 u120 120),Z5456,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u36 Z2244 36),Z6895,(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R Z651 u69 69),Z5016,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1471,(R Z5581 u120 120),Z1471,Z1471⟩,⟨Z2440,Z7151,Z2440,Z2440⟩,Z3522⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3808,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u82 Z912 82),(R Z5187 u120 120),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1871,(R (R Z5772 u112 112) u124 124),Z1871,Z1871⟩,⟨Z2677,Z7632,Z2677,Z2677⟩⟩,⟨⟨Z386,(R Z4362 u124 124),Z386,Z386⟩,⟨(R Z1075 u69 69),(R (R Z5347 u32 32) u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u121 Z2121 121),Z6713,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z2902 u64 64)⟩,⟨⟨Z546,(R Z4892 u124 124),Z546,Z546⟩,⟨(R u121 Z1280 121),(R Z5478 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u36 Z2260 36),Z6938,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3326⟩,⟨⟨Z705,(R (R Z5054 u120 120) u124 124),Z705,Z705⟩,⟨(R u62 Z1520 62),(R (R Z5612 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2509 57),Z7227,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3666,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z751 71),Z5104,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1723 36),(R (R (R (R Z5636 u32 32) u96 96) u112 112) u124 124),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u82 Z2596 82),Z7292,(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨(R Z298 u69 69),Z3861,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z966,(R Z5233 u124 124),Z966,Z966⟩,⟨Z1951,(R (R Z5821 u112 112) u124 124),Z1951,Z1951⟩,⟨Z2740,Z7713,Z2740,Z2740⟩⟩,⟨⟨Z459,(R Z4687 u124 124),Z459,Z459⟩,⟨(R u7 Z1145 7),(R (R Z5400 u112 112) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,Z6810,Z2194,Z2194⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z581,(R (R Z4953 u32 32) u96 96),Z581,Z581⟩,⟨Z1384,(R (R Z5516 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2339,Z7021,Z2339,Z2339⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z811,(R (R Z5123 u32 32) u96 96),Z811,Z811⟩,⟨Z1791,Z5719,Z1791,Z1791⟩,⟨Z2644,Z7443,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z3999 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u82 Z999 82),Z5268,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u7 Z1996 7),(R Z5864 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2786 62),Z7810,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z483,(R Z4811 u124 124),Z483,Z483⟩,⟨Z1186,(R (R Z5432 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2230,Z6874,Z2230,Z2230⟩,(R u121 Z3060 121)⟩,⟨⟨Z628,(R (R Z4983 u32 32) u96 96),Z628,Z628⟩,⟨(R u28 Z1408 28),Z5560,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2401,Z7077,Z2401,Z2401⟩,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u82 Z899 82),Z5167,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R u36 Z1829 36),(R Z5754 u112 112),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2664,Z7484,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4263 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1053,(R (R Z5314 u32 32) u96 96),Z1053,Z1053⟩,⟨(R u36 Z2047 36),Z6475,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2864,Z7834,Z2864,Z2864⟩⟩,⟨⟨Z520,(R Z4866 u124 124),Z520,Z520⟩,⟨Z1235,Z5460,Z1235,Z1235⟩,⟨Z2248,Z6899,Z2248,Z2248⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨Z657,(R Z5027 u124 124),Z657,Z657⟩,⟨Z1487,(R (R Z5599 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u127 Z2446 127),Z7157,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3824,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u82 Z916 82),Z5197,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1894,(R Z5783 u120 120),Z1894,Z1894⟩,⟨Z2681,Z7638,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4434 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1080,Z5365,Z1080,Z1080⟩,⟨Z2136,Z6732,Z2136,Z2136⟩,(R u57 Z2938 57)⟩,⟨⟨(R u28 Z552 28),Z4904,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1313 u18 18),(R Z5488 u112 112),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z6971,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3353⟩,⟨⟨(R u7 Z714 7),Z5063,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1574 u32 32),(R (R Z5617 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2535 121),Z7239,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z773,Z5109,Z773,Z773⟩,⟨Z1730,(R (R (R Z5641 u32 32) u96 96) u124 124),Z1730,Z1730⟩,⟨Z2619,Z7303,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z308 7),Z3868,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z970,(R (R Z5239 u32 32) u96 96),Z970,Z970⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5833 u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2758,Z7726,Z2758,Z2758⟩⟩,⟨⟨Z467,(R (R Z4755 u32 32) u96 96),Z467,Z467⟩,⟨(R u71 Z1158 71),(R Z5405 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,Z6824,Z2207,Z2207⟩,Z3018⟩,⟨⟨(R Z593 u92 92),Z4958,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1388 u92 92),Z5534,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7030,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3750,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 (R u65 Z845 65) 82),Z5140,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z5732 u112 112),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2649,Z7461,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z331 71),(R Z4022 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1006,(R Z5283 u124 124),Z1006,Z1006⟩,⟨(R u71 Z2012 71),Z6031,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2792 62),Z7814,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z487,(R (R Z4827 u32 32) u96 96),Z487,Z487⟩,⟨(R Z1203 u32 32),(R (R (R Z5436 u32 32) u96 96) u112 112),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2236,Z6885,Z2236,Z2236⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z635,(R (R Z4987 u32 32) u96 96),Z635,Z635⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5570 u112 112) u124 124),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨Z2406,Z7117,Z2406,Z2406⟩,Z3498⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3784,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u82 Z904 82),(R Z5172 u112 112),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R u36 Z1833 36),(R Z5761 u112 112),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2668,Z7603,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z363 71),(R Z4303 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1060,(R (R Z5327 u32 32) u96 96),Z1060,Z1060⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6519,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u127 Z2869 127),Z7846,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z529,(R Z4873 u120 120),Z529,Z529⟩,⟨(R u121 Z1265 121),Z5465,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2252,Z6910,Z2252,Z2252⟩,(R u127 Z3256 127)⟩,⟨⟨Z678,(R Z5034 u124 124),Z678,Z678⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5603 u32 32) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2463,Z7169,Z2463,Z2463⟩,Z3564⟩⟩,⟨⟨⟨Z268,Z3828,Z268,Z268⟩,⟨Z940,(R (R Z5209 u32 32) u96 96),Z940,Z940⟩,⟨Z1900,(R Z5796 u112 112),Z1900,Z1900⟩,⟨(R u36 Z2685 36),Z7669,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4446 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1102 u18 18),(R Z5371 u124 124),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2159,Z6756,Z2159,Z2159⟩,(R u57 Z2942 57)⟩,⟨⟨(R u28 Z556 28),Z4913,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1346 28),Z5494,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),Z6984,(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3373⟩,⟨⟨(R u7 Z722 7),(R (R Z5075 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1591,(R (R (R Z5622 u32 32) u96 96) u120 120),Z1591,Z1591⟩,⟨(R u121 Z2548 121),Z7257,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z739 71),(R (R Z5089 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u127 Z1598 127),(R (R Z5628 u32 32) u96 96),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2581,Z7270,Z2581,Z2581⟩⟩,⟨⟨Z288,Z3837,Z288,Z288⟩,⟨Z948,Z5216,Z948,Z948⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z5805 u124 124),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R (R Z2716 u100 100) u124 124),Z7681,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4461 u32 32) u96 96) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1129,(R Z5387 u120 120),Z1129,Z1129⟩,⟨Z2177,Z6774,Z2177,Z2177⟩,(R u121 Z2955 121)⟩,⟨⟨Z564,Z4931,Z564,Z564⟩,⟨Z1355,(R (R Z5506 u120 120) u124 124),Z1355,Z1355⟩,⟨Z2316,Z7011,Z2316,Z2316⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z795,(R (R Z5116 u32 32) u96 96),Z795,Z795⟩,⟨(R (R Z1759 u97 97) u100 100),(R (R (R Z5648 u32 32) u96 96) u124 124),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨Z2634,Z7382,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z315 7),Z3877,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z979 28),(R (R (R Z5244 u32 32) u96 96) u120 120),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1984 7),(R (R Z5848 u112 112) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7790,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z476,Z4790,Z476,Z476⟩,⟨(R u71 Z1169 71),(R Z5413 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2217,Z6856,Z2217,Z2217⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z598 u92 92),(R (R Z4966 u32 32) u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1393,Z5547,Z1393,Z1393⟩,⟨(R u62 Z2358 62),Z7048,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z854 65),Z5149,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1822 36),(R Z5741 u124 124),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2657,Z7469,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4138 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1021 u92 92),Z5299,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2021 71),Z6333,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2832,Z7824,Z2832,Z2832⟩⟩,⟨⟨Z500,(R (R Z4832 u32 32) u96 96),Z500,Z500⟩,⟨Z1220,(R (R (R Z5441 u32 32) u96 96) u124 124),Z1220,Z1220⟩,⟨Z2241,Z6892,Z2241,Z2241⟩,(R u62 Z3192 62)⟩,⟨⟨(R Z647 u69 69),Z5013,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1464,Z5577,Z1464,Z1464⟩,⟨(R Z2427 u63 63),Z7124,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3506⟩⟩,⟨⟨⟨Z188,Z3803,Z188,Z188⟩,⟨(R u82 Z909 82),(R Z5181 u124 124),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u36 Z1838 36),(R Z5769 u112 112),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2673,Z7625,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z368 71),Z4334,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1072 u69 69),(R (R Z5344 u32 32) u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 Z2112 121),Z6675,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2897⟩,⟨⟨Z543,(R (R Z4887 u112 112) u124 124),Z543,Z543⟩,⟨(R u121 Z1276 121),(R Z5471 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2257 36),Z6927,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3320⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5040 u112 112) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u62 Z1510 62),(R (R Z5609 u32 32) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2479 u64 64),Z7200,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3656,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z746 71),Z5097,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2586 u18 18),Z7277,(R Z2586 u18 18),(R Z2586 u18 18)⟩⟩,⟨⟨(R Z294 u69 69),Z3858,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z958,(R (R Z5222 u32 32) u96 96),Z958,Z958⟩,⟨Z1945,(R (R Z5814 u120 120) u124 124),Z1945,Z1945⟩,⟨Z2729,Z7701,Z2729,Z2729⟩⟩,⟨⟨Z452,(R Z4594 u112 112),Z452,Z452⟩,⟨(R u7 Z1139 7),(R Z5394 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6789,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u121 Z2962 121)⟩,⟨⟨Z576,Z4942,Z576,Z576⟩,⟨Z1378,(R (R Z5513 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2332,Z7017,Z2332,Z2332⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R (R Z5120 u32 32) u96 96) u112 112),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1765,(R Z5710 u112 112),Z1765,Z1765⟩,⟨Z2640,Z7436,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z320 71),Z3990,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z989,Z5264,Z989,Z989⟩,⟨(R u7 Z1992 7),(R Z5857 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2780 62),Z7801,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z480,(R (R Z4800 u32 32) u96 96),Z480,Z480⟩,⟨(R u71 Z1175 71),Z5422,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2224,Z6864,Z2224,Z2224⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z620,(R (R Z4980 u32 32) u96 96),Z620,Z620⟩,⟨(R u28 Z1402 28),(R Z5556 u120 120),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u62 Z2365 62),Z7063,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z894 82),Z5159,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R u36 Z1826 36),(R Z5747 u120 120),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2661,Z7479,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4202 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1046,(R Z5307 u120 120),Z1046,Z1046⟩,⟨(R u36 Z2041 36),Z6405,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2851 u63 63),Z7828,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z517,(R (R (R Z4836 u32 32) u96 96) u124 124),Z517,Z517⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5457 u112 112),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2245,Z6896,Z2245,Z2245⟩,(R u128 (R u127 Z3243 127) 128)⟩,⟨⟨Z652,Z5017,Z652,Z652⟩,⟨Z1472,(R Z5582 u124 124),Z1472,Z1472⟩,⟨(R u127 Z2441 127),Z7153,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3524⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3818,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u82 Z913 82),(R Z5188 u124 124),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1874,(R Z5777 u124 124),Z1874,Z1874⟩,⟨(R u36 Z2678 36),Z7634,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨Z387,(R (R Z4370 u32 32) u96 96),Z387,Z387⟩,⟨Z1076,(R (R Z5348 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u121 Z2125 121),Z6715,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z2904 u64 64)⟩,⟨⟨Z547,(R Z4896 u124 124),Z547,Z547⟩,⟨Z1282,(R Z5479 u124 124),Z1282,Z1282⟩,⟨Z2261,Z6939,Z2261,Z2261⟩,Z3335⟩,⟨⟨(R u7 Z707 7),Z5059,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,(R (R Z5613 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z7231,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z758,Z5105,Z758,Z758⟩,⟨(R u36 Z1724 36),(R (R Z5638 u32 32) u96 96),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u82 Z2602 82),Z7299,(R u82 Z2602 82),(R u82 Z2602 82)⟩⟩,⟨⟨(R u7 Z304 7),Z3862,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z967,(R (R Z5236 u32 32) u96 96),Z967,Z967⟩,⟨Z1954,(R Z5826 u124 124),Z1954,Z1954⟩,⟨Z2741,Z7714,Z2741,Z2741⟩⟩,⟨⟨Z460,(R (R Z4723 u120 120) u124 124),Z460,Z460⟩,⟨(R u7 Z1146 7),(R (R Z5401 u112 112) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,Z6811,Z2198,Z2198⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z585,Z4955,Z585,Z585⟩,⟨Z1385,(R (R Z5517 u32 32) u96 96),Z1385,Z1385⟩,⟨(R (R Z2342 u110 110) u125 125),Z7022,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z823 1),(R (R (R Z5124 u32 32) u96 96) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1808,(R Z5723 u124 124),Z1808,Z1808⟩,⟨Z2645,Z7453,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z328 71),Z4010,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u82 Z1000 82),Z5269,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u7 Z1997 7),(R (R Z5866 u120 120) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2787 62),Z7811,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z484,(R (R Z4813 u32 32) u96 96),Z484,Z484⟩,⟨Z1189,(R (R Z5433 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2232,Z6876,Z2232,Z2232⟩,(R u28 Z3091 28)⟩,⟨⟨Z629,(R (R (R Z4984 u32 32) u96 96) u112 112),Z629,Z629⟩,⟨(R u28 Z1409 28),Z5562,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2402,Z7107,Z2402,Z2402⟩,Z3471⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z901 82),Z5168,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u36 Z1830 36),Z5755,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2665,Z7485,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z344 7),Z4282,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1054,Z5318,Z1054,Z1054⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6513,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u127 Z2865 127),Z7836,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z522,(R Z4869 u112 112),Z522,Z522⟩,⟨(R u57 Z1239 57),(R Z5461 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2249,Z6900,Z2249,Z2249⟩,(R u128 (R u127 Z3247 127) 128)⟩,⟨⟨Z663,(R Z5029 u112 112),Z663,Z663⟩,⟨Z1490,(R (R Z5600 u32 32) u96 96),Z1490,Z1490⟩,⟨(R Z2449 u112 112),Z7163,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3825,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z917,Z5204,Z917,Z917⟩,⟨Z1895,(R Z5784 u124 124),Z1895,Z1895⟩,⟨(R u36 Z2682 36),Z7639,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4438 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1090,(R Z5366 u112 112),Z1090,Z1090⟩,⟨Z2145,Z6733,Z2145,Z2145⟩,(R u57 Z2939 57)⟩,⟨⟨Z553,Z4907,Z553,Z553⟩,⟨(R u82 Z1322 82),(R Z5490 u112 112),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R Z2291 u112 112) u124 124),Z6975,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3355⟩,⟨⟨(R u7 Z716 7),Z5064,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1577 u32 32) u63 63),(R (R (R Z5618 u32 32) u96 96) u112 112),(R (R Z1577 u32 32) u63 63),(R (R Z1577 u32 32) u63 63)⟩,⟨(R u121 Z2538 121),Z7241,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z779 u32 32),Z5110,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1755,(R (R Z5643 u32 32) u96 96),Z1755,Z1755⟩,⟨Z2620,Z7332,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z309 7),Z3873,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u28 Z975 28),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5835 u120 120) u124 124),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2761,Z7728,Z2761,Z2761⟩⟩,⟨⟨Z469,(R Z4766 u124 124),Z469,Z469⟩,⟨(R u71 Z1161 71),(R Z5406 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2209,Z6831,Z2209,Z2209⟩,(R u57 Z3020 57)⟩,⟨⟨Z594,(R Z4959 u112 112),Z594,Z594⟩,⟨(R Z1389 u92 92),(R Z5540 u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2347 u125 125),Z7033,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3752,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z5141 u112 112),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1817 u97 97),(R Z5733 u112 112),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2651,Z7463,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z332 71),(R Z4023 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u82 Z1008 82),(R Z5285 u112 112),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u71 Z2013 71),Z6041,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2825,Z7815,Z2825,Z2825⟩⟩,⟨⟨Z488,(R (R Z4828 u32 32) u96 96),Z488,Z488⟩,⟨Z1205,(R (R Z5437 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2237,Z6886,Z2237,Z2237⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z637,(R (R (R Z4988 u32 32) u96 96) u120 120),Z637,Z637⟩,⟨(R (R u28 Z1419 28) u32 32),Z5572,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2408,Z7119,Z2408,Z2408⟩,Z3500⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3786,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u82 Z905 82),(R (R Z5176 u112 112) u124 124),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨(R u36 Z1834 36),Z5763,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2669 36),Z7605,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4306 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1062,(R Z5338 u124 124),Z1062,Z1062⟩,⟨Z2083,Z6525,Z2083,Z2083⟩,⟨(R Z2874 u120 120),Z7848,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z531,(R Z4874 u124 124),Z531,Z531⟩,⟨(R u121 Z1268 121),(R Z5466 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u36 Z2253 36),Z6912,(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R u127 Z3257 127)⟩,⟨⟨Z680,(R Z5036 u112 112),Z680,Z680⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5604 u32 32) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2472,Z7194,Z2472,Z2472⟩,Z3566⟩⟩,⟨⟨⟨Z269,Z3829,Z269,Z269⟩,⟨Z942,Z5211,Z942,Z942⟩,⟨Z1905,(R (R Z5799 u112 112) u120 120),Z1905,Z1905⟩,⟨(R u36 Z2686 36),Z7672,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4450 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u82 Z1103 82),(R Z5375 u112 112),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2161,Z6759,Z2161,Z2161⟩,(R u57 Z2943 57)⟩,⟨⟨Z557,(R Z4914 u112 112),Z557,Z557⟩,⟨(R u28 Z1347 28),Z5495,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2295,Z6985,Z2295,Z2295⟩,Z3375⟩,⟨⟨(R u7 Z723 7),Z5083,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1592 127),(R (R (R Z5623 u32 32) u96 96) u124 124),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u121 Z2551 121),Z7260,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z740 71),Z5092,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1600 u96 96),(R (R (R Z5629 u32 32) u96 96) u120 120),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2582 u18 18),Z7271,(R Z2582 u18 18),(R Z2582 u18 18)⟩⟩,⟨⟨Z290,Z3839,Z290,Z290⟩,⟨Z950,Z5218,Z950,Z950⟩,⟨(R (R Z1923 u69 69) u97 97),Z5807,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),Z7683,(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z436,(R (R (R Z4462 u32 32) u96 96) u124 124),Z436,Z436⟩,⟨(R u7 Z1132 7),(R Z5388 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6785,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u28 Z565 28),Z4933,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1358,(R (R Z5510 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2318,Z7012,Z2318,Z2318⟩,Z3385⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3713,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z805 u96 96),(R (R Z5117 u32 32) u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R Z1760 u97 97) u100 100),(R (R (R (R Z5650 u32 32) u96 96) u120 120) u124 124),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨Z2635,Z7423,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z316 7),Z3878,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z980,(R (R (R Z5245 u32 32) u96 96) u124 124),Z980,Z980⟩,⟨(R u7 Z1986 7),(R (R (R Z5850 u112 112) u120 120) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7793,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z477,(R Z4792 u112 112),Z477,Z477⟩,⟨(R u71 Z1171 71),(R (R Z5415 u120 120) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2220,Z6858,Z2220,Z2220⟩,(R u57 Z3034 57)⟩,⟨⟨Z599,Z4973,Z599,Z599⟩,⟨(R u28 Z1396 28),(R Z5549 u124 124),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u62 Z2360 62),Z7052,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3449⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3759,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u65 Z856 65),(R Z5150 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1823 36),Z5743,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2658,Z7470,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4139 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1023,(R Z5300 u120 120),Z1023,Z1023⟩,⟨(R u71 Z2022 71),Z6335,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2848,Z7825,Z2848,Z2848⟩⟩,⟨⟨Z503,(R (R Z4833 u32 32) u96 96),Z503,Z503⟩,⟨(R Z1229 u96 96),Z5454,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2242,Z6893,Z2242,Z2242⟩,(R u62 Z3193 62)⟩,⟨⟨(R Z649 u69 69),(R Z5014 u112 112),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1469,(R Z5578 u120 120),Z1469,Z1469⟩,⟨Z2438,Z7127,Z2438,Z2438⟩,Z3517⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3805,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u82 Z910 82),(R Z5184 u120 120),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u36 Z1839 36),(R Z5770 u112 112),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u36 Z2674 36),Z7626,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4342 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1073 u69 69),(R (R (R Z5345 u32 32) u96 96) u112 112),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u121 Z2115 121),Z6683,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z2899 u64 64)⟩,⟨⟨Z544,Z4890,Z544,Z544⟩,⟨(R u121 Z1277 121),(R Z5474 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2258,Z6928,Z2258,Z2258⟩,Z3322⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5045 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u62 Z1518 62),(R (R (R Z5610 u32 32) u96 96) u112 112),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2480 u64 64),Z7201,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3658,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z748 71),(R Z5100 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1712,Z1712⟩,⟨Z2589,Z7286,Z2589,Z2589⟩⟩,⟨⟨(R Z295 u69 69),Z3859,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z961,Z5229,Z961,Z961⟩,⟨Z1948,(R Z5819 u112 112),Z1948,Z1948⟩,⟨Z2735,Z7707,Z2735,Z2735⟩⟩,⟨⟨Z453,(R Z4614 u124 124),Z453,Z453⟩,⟨(R u7 Z1141 7),(R Z5395 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6791,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u121 Z2963 121)⟩,⟨⟨Z577,(R Z4945 u112 112),Z577,Z577⟩,⟨Z1379,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1379,Z1379⟩,⟨Z2334,Z7018,Z2334,Z2334⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z5121 u32 32) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u36 Z1770 36),Z5712,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2642,Z7437,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3997 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z990 28),(R Z5265 u120 120),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1993 7),(R Z5858 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2781 62),Z7802,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z481,(R Z4806 u112 112),Z481,Z481⟩,⟨Z1177,(R Z5424 u112 112),Z1177,Z1177⟩,⟨Z2226,Z6865,Z2226,Z2226⟩,(R u121 Z3058 121)⟩,⟨⟨Z621,(R (R Z4981 u32 32) u96 96),Z621,Z621⟩,⟨(R u28 Z1403 28),(R Z5557 u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 Z2367 62),Z7074,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3775,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u82 Z895 82),(R Z5163 u124 124),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R u36 Z1827 36),(R Z5748 u124 124),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2662,Z7480,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4261 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1049,(R Z5308 u124 124),Z1049,Z1049⟩,⟨(R u36 Z2042 36),Z6431,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u127 Z2862 127),Z7829,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z518,(R Z4857 u124 124),Z518,Z518⟩,⟨(R (R Z1233 u96 96) u120 120),Z5458,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2246,Z6897,Z2246,Z2246⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨Z653,(R Z5019 u124 124),Z653,Z653⟩,⟨Z1484,(R (R Z5584 u120 120) u124 124),Z1484,Z1484⟩,⟨(R u127 Z2443 127),Z7154,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3822,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 Z914 82),(R (R Z5190 u120 120) u124 124),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1879,Z5779,Z1879,Z1879⟩,⟨Z2679,Z7635,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4426 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1078,(R (R (R Z5349 u32 32) u96 96) u120 120),Z1078,Z1078⟩,⟨(R u121 Z2128 121),Z6716,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u28 Z549 28),(R Z4898 u120 120),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1288,(R Z5481 u112 112),Z1288,Z1288⟩,⟨(R u36 Z2262 36),Z6941,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3337⟩,⟨⟨(R u7 Z710 7),(R (R Z5060 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1564,(R (R (R Z5614 u32 32) u96 96) u120 120),Z1564,Z1564⟩,⟨(R u57 Z2518 57),Z7233,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3672,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z762,Z5107,Z762,Z762⟩,⟨(R u36 Z1726 36),(R (R Z5639 u32 32) u96 96),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7300,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z305 7),Z3863,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z968,(R (R Z5237 u32 32) u96 96),Z968,Z968⟩,⟨Z1957,Z5828,Z1957,Z1957⟩,⟨Z2744,Z7717,Z2744,Z2744⟩⟩,⟨⟨Z461,(R (R Z4738 u32 32) u96 96),Z461,Z461⟩,⟨(R u7 Z1148 7),Z5403,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2200,Z6813,Z2200,Z2200⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z587,Z4956,Z587,Z587⟩,⟨Z1386,(R (R (R Z5518 u32 32) u96 96) u120 120),Z1386,Z1386⟩,⟨(R (R Z2344 u110 110) u125 125),Z7027,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3738,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z5125 u32 32) u96 96) u124 124),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z5725 u112 112),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2646,Z7454,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z329 71),Z4014,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1002,(R Z5270 u112 112),Z1002,Z1002⟩,⟨(R u71 Z2007 71),(R (R Z5869 u120 120) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z2789 62),Z7812,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z485,Z4818,Z485,Z485⟩,⟨Z1195,(R (R Z5434 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2233,Z6879,Z2233,Z2233⟩,(R Z3092 u64 64)⟩,⟨⟨Z631,(R (R Z4985 u32 32) u96 96),Z631,Z631⟩,⟨(R u28 Z1410 28),(R Z5564 u124 124),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2403,Z7111,Z2403,Z2403⟩,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3782,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u82 Z902 82),(R Z5169 u120 120),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u36 Z1831 36),(R Z5758 u120 120),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2666,Z7573,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z361 71),(R Z4286 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1056,(R Z5320 u112 112),Z1056,Z1056⟩,⟨(R (R Z2079 u100 100) u120 120),Z6515,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u127 Z2866 127),Z7844,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z523,Z4870,Z523,Z523⟩,⟨(R u57 Z1242 57),(R Z5462 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2250 36),Z6902,(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u127 Z3254 127)⟩,⟨⟨Z675,Z5032,Z675,Z675⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5601 u32 32) u96 96) u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2459,Z7165,Z2459,Z2459⟩,Z3548⟩⟩,⟨⟨⟨Z247,Z3826,Z247,Z247⟩,⟨Z926,(R Z5205 u120 120),Z926,Z926⟩,⟨Z1897,(R (R Z5786 u120 120) u124 124),Z1897,Z1897⟩,⟨(R u36 Z2683 36),Z7662,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1098 u18 18),Z5369,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2154,Z6744,Z2154,Z2154⟩,(R u57 Z2940 57)⟩,⟨⟨(R u28 Z554 28),(R (R Z4908 u32 32) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5491 u112 112) u120 120),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6981,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3357⟩,⟨⟨(R u7 Z719 7),Z5067,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1578 u32 32) u63 63),(R (R Z5619 u32 32) u96 96),(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,⟨(R u121 Z2542 121),Z7244,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,Z5111,Z780,Z780⟩,⟨Z1756,(R (R (R Z5644 u32 32) u96 96) u120 120),Z1756,Z1756⟩,⟨Z2623,Z7365,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z310 7),Z3874,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z976,(R (R Z5241 u32 32) u96 96),Z976,Z976⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5840 u112 112) u120 120),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2764,Z7729,Z2764,Z2764⟩⟩,⟨⟨Z470,(R (R Z4771 u32 32) u96 96),Z470,Z470⟩,⟨(R u71 Z1163 71),(R Z5409 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2210,Z6832,Z2210,Z2210⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z595 u92 92),Z4960,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1390 u92 92),Z5542,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 Z2351 62),Z7038,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3441⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3754,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u65 Z849 65),(R Z5145 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1819 36),(R Z5734 u112 112),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2652,Z7464,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4070 u32 32) u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u82 Z1009 82),(R Z5290 u124 124),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u71 Z2016 71),Z6043,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2826,Z7818,Z2826,Z2826⟩⟩,⟨⟨Z490,(R (R Z4829 u32 32) u96 96),Z490,Z490⟩,⟨(R Z1206 u32 32),(R (R Z5438 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2238,Z6888,Z2238,Z2238⟩,(R u62 Z3181 62)⟩,⟨⟨Z641,(R (R (R Z4989 u32 32) u96 96) u124 124),Z641,Z641⟩,⟨Z1447,Z5573,Z1447,Z1447⟩,⟨Z2423,Z7120,Z2423,Z2423⟩,Z3501⟩⟩,⟨⟨⟨Z162,Z3787,Z162,Z162⟩,⟨(R u82 Z906 82),Z5178,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u36 Z1835 36),Z5764,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2670,Z7607,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4317 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1064,(R (R Z5341 u32 32) u96 96),Z1064,Z1064⟩,⟨(R u57 Z2086 57),Z6527,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2884,Z7850,Z2884,Z2884⟩⟩,⟨⟨Z535,(R Z4881 u124 124),Z535,Z535⟩,⟨(R u121 Z1270 121),Z5467,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,Z6916,Z2254,Z2254⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z683,(R Z5037 u112 112),Z683,Z683⟩,⟨(R Z1499 u125 125),(R (R (R Z5605 u32 32) u96 96) u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2475 u64 64),Z7195,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3569⟩⟩,⟨⟨⟨Z270,Z3830,Z270,Z270⟩,⟨Z943,Z5212,Z943,Z943⟩,⟨Z1911,(R (R Z5800 u112 112) u124 124),Z1911,Z1911⟩,⟨Z2696,Z7673,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4451 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u82 Z1108 82),(R Z5379 u120 120),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2162,Z6760,Z2162,Z2162⟩,(R u57 Z2945 57)⟩,⟨⟨(R u28 Z558 28),Z4915,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1349 28),(R Z5497 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2304,Z6988,Z2304,Z2304⟩,Z3376⟩,⟨⟨(R u7 Z725 7),(R Z5085 u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1594 127),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2556 u97 97),Z7265,(R Z2556 u97 97),(R Z2556 u97 97)⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37221 ok37221)
