import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s19207 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15704948842) (lf 90117) (lf 90117)) (lf 97318121824421) (lf 14564384979) (lf 1053928084040663068)) (node (node (lf 7527046286980775231620) (lf 128656551526476) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 7583703085) (lf 9371950412022486253726) (lf 1144030862913814612)) (node (node (lf 10671562899) (lf 9371981935014948159574) (lf 10671562899) (lf 10671562899)) (lf 9371806279240076607646) (lf 132506789404841) (lf 16107372656)) (node (node (lf 12819095707) (lf 8191327234213792120864) (lf 12819095707) (lf 12819095707)) (lf 42336164282380) (lf 860249) (lf 123157383282784))) (node (node (node (lf 1597603) (lf 1026940573888315482) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 123709622509721) (lf 1008900883859898412)) (node (node (lf 3288473609) (lf 139652339056726) (lf 3288473609) (lf 3288473609)) (lf 12148170915) (lf 6913040483) (lf 1080992562758418538)) (node (node (lf 14563942553) (lf 5903651734897633214476) (lf 14563942553) (lf 14563942553)) (lf 15235375299) (lf 69826572574827) (lf 1008926173499752538)) (node (node (lf 1008894837821505688) (lf 8560081977201117233194) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 14027448519) (lf 3318163) (lf 17047027838))) (node (node (node (lf 13221798021) (lf 15302312036) (lf 13221798021) (lf 13221798021)) (lf 26941055131661) (lf 122060489179290) (lf 1026922978950807610)) (node (node (lf 10403094675) (lf 139653412798566) (lf 10403094675) (lf 10403094675)) (lf 1531963) (lf 55531914428452) (lf 126455112728678)) (node (node (lf 120409073901723) (lf 7969849200743446724620) (lf 120409073901723) (lf 120409073901723)) (lf 954875284410613892) (lf 132506722107568) (lf 1008905283047260188)) (node (node (lf 1351717) (lf 8560181070686570725444) (lf 1351717) (lf 1351717)) (lf 1080978823360118928) (lf 3211553) (lf 12215222316))) (node (node (node (lf 614411) (lf 128655343566906) (lf 614411) (lf 614411)) (lf 792728653582860428) (lf 123710025195679) (lf 15436177510)) (node (node (lf 117108525670547) (lf 8634112170965712289876) (lf 117108525670547) (lf 117108525670547)) (lf 1482909) (lf 128108608643239) (lf 128654941290602)) (node (node (lf 88521223397525) (lf 7969849208440028119066) (lf 88521223397525) (lf 88521223397525)) (lf 120410282221763) (lf 2023543) (lf 8634031075386093895708)) (node (lf 6641602578041397330052) (lf 46734814781461) (lf 3309935) (lf 102266796671034)))) (node (node (node (node (lf 548875) (lf 1026932877306921036) (lf 548875) (lf 548875)) (lf 128104447402121) (lf 14967038163) (lf 12080971915)) (node (node (lf 1433745) (lf 123159530176596) (lf 1433745) (lf 1433745)) (lf 132503030849705) (lf 53332622901280) (lf 1144031962425442390)) (node (node (lf 14429905049) (lf 8855491117547673960538) (lf 14429905049) (lf 14429905049)) (lf 401441) (lf 131957033582760) (lf 1026937273474383956)) (node (node (lf 14966841503) (lf 7969786163542802956324) (lf 14966841503) (lf 14966841503)) (lf 112713566560397) (lf 69826908110942) (lf 125356540756068))) (node (node (node (lf 1409392645) (lf 1035951071677956192) (lf 1409392645) (lf 1409392645)) (lf 90068884478223274941366282) (lf 119311374647448) (lf 12215287947)) (node (node (lf 10805715085) (lf 128657491050586) (lf 10805715085) (lf 10805715085)) (lf 12282388627) (lf 15772459235) (lf 10470227996)) (node (node (lf 119307280490633) (lf 8559982881516640485388) (lf 119307280490633) (lf 119307280490633)) (lf 55531042021443) (lf 69826438324327) (lf 1144037460855996512)) (node (node (lf 1335331) (lf 972870985383084074) (lf 1335331) (lf 1335331)) (lf 14966972615) (lf 3195149) (lf 1026937274548125780))) (node (node (node (lf 581639) (lf 17047142526) (lf 581639) (lf 581639)) (lf 26391299309580) (lf 53332690034775) (lf 1144016569262653498)) (node (node (lf 1466515) (lf 8855473095452583051340) (lf 1466515) (lf 1466515)) (lf 34088820293658) (lf 125909316706469) (lf 954857689203769388)) (node (node (lf 8043618172539944263818) (lf 1044912086746726412) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 12027664488512300269574) (lf 974931) (lf 1144013271868620828)) (node (node (lf 99517145063587) (lf 8191327257303536304202) (lf 99517145063587) (lf 99517145063587)) (lf 6107603027) (lf 3309863) (lf 116559775957036))) (node (node (node (lf 1663115) (lf 8486457139288823463994) (lf 1663115) (lf 1663115)) (lf 4228243499) (lf 140202833862863) (lf 954875280517398604)) (node (node (lf 99516071190661) (lf 9371999948313946046548) (lf 99516071190661) (lf 99516071190661)) (lf 8523341883) (lf 1108013067185963174) (lf 954865385785163834)) (node (node (lf 10805813389) (lf 8560262112390119358490) (lf 10805813389) (lf 10805813389)) (lf 129207314768067) (lf 8523800679) (lf 837764099965665324)) (node (lf 8412526040113556504708) (lf 48384216432660) (lf 3219847) (lf 119858982715482)))) (node (node (node (node (lf 1204357) (lf 1035944474608189524) (lf 1204357) (lf 1204357)) (lf 128104984289417) (lf 9076798002144061571270) (lf 117659019599958)) (node (node (lf 1695883) (lf 131955623329876) (lf 1695883) (lf 1695883)) (lf 132503030800529) (lf 123710025179297) (lf 1144034161448697946)) (node (node (lf 100066162573458) (lf 9371981942711529554020) (lf 100066162573458) (lf 100066162573458)) (lf 13356277955) (lf 60480320978986) (lf 1144030863786229844)) (node (node (lf 88521357631641) (lf 8560262117887677497380) (lf 88521357631641) (lf 88521357631641)) (lf 114362968260748) (lf 17114775742) (lf 14228455508))) (node (node (node (lf 10000343173) (lf 1144039661758300260) (lf 10000343173) (lf 10000343173)) (lf 129205167022243) (lf 51683154083914) (lf 1491083)) (node (node (lf 11879456905) (lf 128657893703776) (lf 11879456905) (lf 11879456905)) (lf 99517749035156) (lf 15504007363) (lf 102265856917562)) (node (node (lf 50031738724379) (lf 8560027917512914272268) (lf 50031738724379) (lf 50031738724379)) (lf 117111747289283) (lf 62129856913489) (lf 1053968766843306086)) (node (node (lf 12013838499) (lf 8191327243009885143088) (lf 12013838499) (lf 12013838499)) (lf 123709085573325) (lf 3162383) (lf 1008923975550238806))) (node (node (node (lf 92919001325701) (lf 1144040761404145766) (lf 92919001325701) (lf 92919001325701)) (lf 11879686315) (lf 69825364451407) (lf 14227767303)) (node (node (lf 1220629) (lf 8855401042256591503444) (lf 1220629) (lf 1220629)) (lf 12550758555) (lf 125909249589412) (lf 102266662223930)) (node (node (lf 18143888236565) (lf 7969849205141493235732) (lf 18143888236565) (lf 18143888236565)) (lf 126458200178887) (lf 64877763379250) (lf 116558702215196)) (node (node (lf 95119098552453) (lf 1044953868188581976) (lf 95119098552453) (lf 95119098552453)) (lf 14295916739) (lf 3309887) (lf 126455380754476))) (node (node (node (lf 80999653353768227677749252) (lf 8855491099955487916090) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 11879702699) (lf 140202699612367) (lf 1035940073810214988)) (node (node (lf 117108525670533) (lf 9371927891819419615318) (lf 117108525670533) (lf 117108525670533)) (lf 140200551866543) (lf 1108012517094375590) (lf 1080966175351767098)) (node (node (lf 4228112411) (lf 7969759139746015428640) (lf 4228112411) (lf 4228112411)) (lf 8634058123378647646346) (lf 17114783927) (lf 1035922483570327596)) (node (lf 127004935774371) (lf 118761551708356) (lf 774704907143184412) (lf 12483723322)))) (node (node (node (node (lf 1335435) (lf 1026938374865059926) (lf 1335435) (lf 1335435)) (lf 1044928033423917192) (lf 6510288983) (lf 837764098019508268)) (node (node (lf 927837191354318986) (lf 125358687682646) (lf 927837191354318986) (lf 927837191354318986)) (lf 1080961229026295952) (lf 123709957996704) (lf 1144037459983581280)) (node (node (lf 10805780629) (lf 7969849198544423469064) (lf 10805780629) (lf 10805780629)) (lf 13624729795) (lf 15772237994) (lf 1035945572240769110)) (node (node (lf 123705863938201) (lf 7453376409769309945894) (lf 123705863938201) (lf 123705863938201)) (lf 6375989323) (lf 3162371) (lf 15302197348))) (node (node (node (lf 11074117765) (lf 14228570196) (lf 11074117765) (lf 11074117765)) (lf 8633913990596238000266) (lf 122610245066955) (lf 12483387450)) (node (node (lf 14027202705) (lf 131956697071716) (lf 14027202705) (lf 14027202705)) (lf 12819292327) (lf 8634112179769926238370) (lf 117659019706454)) (node (node (lf 87421711769747) (lf 7969759128750899150860) (lf 87421711769747) (lf 87421711769747)) (lf 117111747289221) (lf 62129386946608) (lf 810742501396021276)) (node (node (lf 15235080355) (lf 7969903271426765963326) (lf 15235080355) (lf 15235080355)) (lf 123709085556881) (lf 3293455) (lf 1144031964371599446))) (node (node (node (lf 92369178402948) (lf 119859250413626) (lf 92369178402948) (lf 92369178402948)) (lf 11879686309) (lf 105785658228184424395685918) (lf 15033524320)) (node (node (lf 86321931657363) (lf 8855446078252865290324) (lf 86321931657363) (lf 86321931657363)) (lf 1532085) (lf 61029942616103) (lf 119858848268378)) (node (node (lf 17594132414484) (lf 7969714100451206758426) (lf 17594132414484) (lf 17594132414484)) (lf 99740291179273090748661770) (lf 1859795) (lf 125354795368476)) (node (lf 125905424130181) (lf 14430134419) (lf 3293515) (lf 8486466138791496826924))) (node (node (node (lf 6346382602072256233604) (lf 119860458373196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12819226795) (lf 8265145767599913156766) (lf 963886877818667092)) (node (node (lf 7822230220957885309074) (lf 8486529212276024311894) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 860289795624386718) (lf 7584161895) (lf 15033630816)) (node (node (lf 1319071) (lf 7969876233336327274528) (lf 1319071) (lf 1319071)) (lf 44535388921869) (lf 1144050110474928310) (lf 1474728)) (node (lf 127005875364007) (lf 1761367) (lf 954848892238331932) (lf 14631207002))))) (node (node (node (node (node (lf 155653) (lf 16107602032) (lf 155653) (lf 155653)) (lf 92919941079177) (lf 135804653084887) (lf 1080949681804935196)) (node (node (lf 81605370723245044590002182) (lf 131955086458956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 7583703057) (lf 1843297) (lf 981902375839809622)) (node (node (lf 12282175635) (lf 8855491115348650704982) (lf 12282175635) (lf 12282175635)) (lf 516145) (lf 132506789388457) (lf 17046896766)) (node (node (lf 14966579355) (lf 8560262115688654241824) (lf 14966579355) (lf 14966579355)) (lf 43985633050636) (lf 7919698008) (lf 128654941421674))) (node (node (node (lf 873787397950750852) (lf 1035947773143072858) (lf 873787397950750852) (lf 873787397950750852)) (lf 58827831894059) (lf 123709622493337) (lf 1035922481624170540)) (node (node (lf 5435957257) (lf 123159932829786) (lf 5435957257) (lf 5435957257)) (lf 12148170899) (lf 7181475939) (lf 1144042957541720170)) (node (node (lf 14563877001) (lf 6272586616372495335436) (lf 14563877001) (lf 14563877001)) (lf 1613893) (lf 62129856929871) (lf 1144034162321113178)) (node (node (lf 1008894837821505680) (lf 7969849217236121141290) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 14966989007) (lf 3178761) (lf 963882481718313036))) (node (node (node (lf 7231862348606289805445) (lf 15436529766) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 24741897609229) (lf 120410617757850) (lf 1035930178205564986)) (node (node (lf 12013707411) (lf 131957099724906) (lf 12013707411) (lf 12013707411)) (lf 34638576050203) (lf 57181383196708) (lf 128654135984234)) (node (node (lf 120409073868947) (lf 8191327223218675843084) (lf 120409073868947) (lf 120409073868947)) (lf 1026932878448541828) (lf 16174940336) (lf 1026919681556774940)) (node (node (lf 1315075282931302404) (lf 1044942873072304196) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 1080987069898670224) (lf 3178789) (lf 7822257251347178405932))) (node (node (node (lf 1155211) (lf 131953878499386) (lf 1155211) (lf 1155211)) (lf 1433647) (lf 123710025162959) (lf 15704612970)) (node (node (lf 117110136283283) (lf 8855473099850629562452) (lf 117110136283283) (lf 117110136283283)) (lf 1417373) (lf 128108608413863) (lf 139650057568382)) (node (node (lf 10805813403) (lf 8560172040397571784730) (lf 10805813403) (lf 10805813403)) (lf 129206375243971) (lf 1040503) (lf 8634040082585348653084)) (node (lf 8412526040113757855906) (lf 48384216547396) (lf 3342703) (lf 1491124)))) (node (node (node (node (lf 286739) (lf 981901279079645268) (lf 286739) (lf 286739)) (lf 97318121808009) (lf 14430134471) (lf 102265856811066)) (node (node (lf 1695889) (lf 125358553464916) (lf 1695889) (lf 1695889)) (lf 97318390276241) (lf 53332622835744) (lf 1008926172627337306)) (node (node (lf 12282224787) (lf 9372026973210245202010) (lf 12282224787) (lf 12282224787)) (lf 4161142816) (lf 131957033566376) (lf 1035944472729141332)) (node (node (lf 1318945) (lf 8560081973902582349860) (lf 1318945) (lf 1318945)) (lf 114912724033677) (lf 69826908110910) (lf 12483625018))) (node (node (node (lf 2483200005) (lf 1144037462735044704) (lf 2483200005) (lf 2483200005)) (lf 102815948431523) (lf 123159866687640) (lf 1474699)) (node (node (lf 11879456909) (lf 131956025983066) (lf 11879456909) (lf 11879456909)) (lf 12550824099) (lf 15369789635) (lf 954848893110747164)) (node (node (lf 119307817394313) (lf 6272613637970259607564) (lf 119307817394313) (lf 119307817394313)) (lf 55531042086981) (lf 110620845065368920025317422) (lf 1035953268822163556)) (node (node (lf 2885984291) (lf 1044928579421143082) (lf 2885984291) (lf 2885984291)) (lf 1712209) (lf 3244301) (lf 1053958872312397908))) (node (node (node (lf 1188959098322862084) (lf 981902378725490774) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 24741830492172) (lf 69825498701915) (lf 13690830855)) (node (node (lf 1728659) (lf 9372026965513663807564) (lf 1728659) (lf 1728659)) (lf 34088820228122) (lf 128108474179749) (lf 963864888458526764)) (node (node (lf 8043618171440365453450) (lf 7969687075554907602964) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 127008023109831) (lf 974899) (lf 12215091228)) (node (node (lf 125905424130211) (lf 972888577569128522) (lf 125905424130211) (lf 125905424130211)) (lf 6107619411) (lf 3244331) (lf 117659287601196))) (node (node (node (lf 1155085) (lf 8265105217603160948794) (lf 1155085) (lf 1155085)) (lf 7449468971) (lf 140202833862815) (lf 963882479772155980)) (node (node (lf 117108257235077) (lf 9372026969911710318676) (lf 117108257235077) (lf 117108257235077)) (lf 11732696719070832476190) (lf 1044962122311188646) (lf 963872585039921210)) (node (node (lf 720662262378037388) (lf 7969732118148251156512) (lf 720662262378037388) (lf 720662262378037388)) (lf 8043708269824413548682) (lf 8523800663) (lf 11544100908)) (node (lf 8412526040113757855876) (lf 119311307530437) (lf 12080840843) (lf 123157517598816)))) (node (node (node (node (lf 1335429) (lf 1053958873117704276) (lf 1335429) (lf 1335429)) (lf 792726454291169416) (lf 1777753) (lf 125355600994404)) (node (node (lf 1433759) (lf 139652204838996) (lf 1433759) (lf 1433759)) (lf 797232803100295312) (lf 123710025113761) (lf 1026943869671735392)) (node (node (lf 117658348617874) (lf 9372026982006338224234) (lf 117658348617874) (lf 117658348617874)) (lf 13624713411) (lf 58830449360938) (lf 981902376712224854)) (node (node (lf 123705863954589) (lf 972867686848200740) (lf 123705863954589) (lf 123705863954589)) (lf 112713499443340) (lf 140204243140798) (lf 14362673238))) (node (node (node (lf 11074084997) (lf 1144040761269928038) (lf 11074084997) (lf 11074084997)) (lf 6862972516324592599178) (lf 51683154083866) (lf 112162400985164)) (node (node (lf 14026940553) (lf 131956428636256) (lf 14026940553) (lf 14026940553)) (lf 105015642841255) (lf 15504007331) (lf 1376408)) (node (node (lf 50031738740763) (lf 6494019602851450667020) (lf 50031738740763) (lf 50031738740763)) (lf 125907840311491) (lf 62129856716849) (lf 1144040759390879846)) (node (node (lf 15235063971) (lf 8560262124484747264048) (lf 15235063971) (lf 15235063971)) (lf 132505178595533) (lf 3211535) (lf 1026938374059753558))) (node (node (node (lf 92919001391241) (lf 112162668904506) (lf 92919001391241) (lf 92919001391241)) (lf 97318390292621) (lf 69825364418639) (lf 14227767307)) (node (node (lf 46731190509587) (lf 9371909876321398472788) (lf 46731190509587) (lf 46731190509587)) (lf 105015911276699) (lf 127558718357668) (lf 1474712)) (node (node (lf 18143888236557) (lf 8191327227616722354196) (lf 18143888236557) (lf 18143888236557)) (lf 1663051) (lf 2023651) (lf 117658213859356)) (node (lf 125905692598437) (lf 14295916691) (lf 3350935) (lf 131952938975276))) (node (node (node (lf 112709673787525) (lf 9372026955618059157562) (lf 112709673787525) (lf 112709673787525)) (lf 11879702695) (lf 140202699579599) (lf 1053954472319729740)) (node (node (lf 117110136283269) (lf 8486511197877514797142) (lf 117110136283269) (lf 117110136283269)) (lf 140200551866527) (lf 1908841) (lf 14228324436)) (node (node (lf 6375596059) (lf 7969786161343779700768) (lf 6375596059) (lf 6375596059)) (lf 8634058124478159274122) (lf 16577781975) (lf 1080958479844114476)) (node (lf 100617059377319) (lf 118761551708308) (lf 100066028249116) (lf 13691682892)))) (node (node (node (node (lf 1597579) (lf 1035945574119817302) (lf 1597579) (lf 1597579)) (lf 1044931881915957384) (lf 6510288981) (lf 11543863340)) (node (node (lf 1140957193) (lf 126458199326806) (lf 1140957193) (lf 1140957193)) (lf 1080961228892078224) (lf 1013431976446263456) (lf 1053967666459263076)) (node (node (lf 10268876937) (lf 8191327221019652587528) (lf 10268876937) (lf 10268876937)) (lf 14161600707) (lf 129207784521898) (lf 1053959970750283862)) (node (node (lf 123705863938193) (lf 909818391576526886) (lf 123705863938193) (lf 123705863938193)) (lf 7449731147) (lf 3195139) (lf 15436415078))) (node (node (node (lf 13221601413) (lf 14362787926) (lf 13221601413) (lf 13221601413)) (lf 8633913991695749628042) (lf 122610245066907) (lf 918836587893719098)) (node (node (lf 7674638256168252833928) (lf 139653278580836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16577454263) (lf 1876069) (lf 119858042962010)) (node (node (lf 120407194837147) (lf 8560054939110678544396) (lf 120407194837147) (lf 120407194837147)) (lf 125907840311429) (lf 132506789224625) (lf 100067639001116)) (node (node (lf 12013887651) (lf 8191327250706466537534) (lf 12013887651) (lf 12013887651)) (lf 132505178579089) (lf 3227925) (lf 1026943871617892448))) (node (node (node (lf 106507) (lf 123157785346106) (lf 106507) (lf 106507)) (lf 97318390243469) (lf 123710025195735) (lf 15301640199)) (node (node (lf 99516071190675) (lf 9371954912317672259668) (lf 99516071190675) (lf 99516071190675)) (lf 1532077) (lf 57731273252903) (lf 123157383151712)) (node (node (lf 17594132414476) (lf 7969732114849716273178) (lf 17594132414476) (lf 17594132414476)) (lf 113813212455107) (lf 1859763) (lf 126454307012636)) (node (lf 125906229502117) (lf 14698569923) (lf 3277151) (lf 9371909854331165917228))) (node (node (node (lf 7526974222789667537028) (lf 123158993305676) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12819226791) (lf 9371954918371161194654) (lf 981901276328181844)) (node (node (lf 7822230218758660702340) (lf 8855464093750886432854) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1144019321196298414) (lf 7584161893) (lf 15302066276)) (node (node (lf 12819112095) (lf 7969885240535582031904) (lf 12819112095) (lf 12819112095)) (lf 44535388872717) (lf 7986815065) (lf 116560313516116)) (node (lf 819750800968704162) (lf 52232775721031) (lf 963856091493089308) (lf 15033860192))))) (node (node (node (node (node (lf 286725) (lf 17047126142) (lf 286725) (lf 286725)) (lf 128104447402149) (lf 14967054551) (lf 1144000076588236828)) (node (node (lf 1187979) (lf 117661971955796) (lf 1187979) (lf 1187979)) (lf 97318524526761) (lf 53332689952801) (lf 1008923973604081750)) (node (node (lf 14429659283) (lf 9372026971011221946454) (lf 14429659283) (lf 14429659283)) (lf 516129) (lf 131957033582820) (lf 1144026465739718732)) (node (node (lf 1564831) (lf 7969759141945038684196) (lf 1564831) (lf 1564831)) (lf 114912724082885) (lf 2089087) (lf 139650057699454))) (node (node (node (lf 872488965) (lf 1144034164200161370) (lf 872488965) (lf 872488965)) (lf 58827831861283) (lf 123159866687700) (lf 1080958477897957420)) (node (node (lf 5436219409) (lf 125358956118106) (lf 5436219409) (lf 5436219409)) (lf 12550856883) (lf 7181492323) (lf 92369446961180)) (node (node (lf 88520954912905) (lf 7453178237092054122508) (lf 88520954912905) (lf 88520954912905)) (lf 46734412128323) (lf 62129856929839) (lf 1035951069798908000)) (node (node (lf 1008894837821472912) (lf 8191327239711350259754) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 13893198023) (lf 3227913) (lf 963886879764824148))) (node (node (node (lf 73735) (lf 15704965226) (lf 73735) (lf 73735)) (lf 26941055082509) (lf 999919527894007962) (lf 1053944576715079738)) (node (node (lf 14161191059) (lf 139654083887216) (lf 14161191059) (lf 14161191059)) (lf 32439015923739) (lf 128108474425541) (lf 139649252262014)) (node (node (lf 6862900449933387776138) (lf 8560262104693537964044) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1026937276495052932) (lf 132506722107568) (lf 1035926880811532316)) (node (node (lf 1315106069256880132) (lf 909835983762571334) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 1728595) (lf 3227941) (lf 8412553061706957799468))) (node (node (node (lf 1269899) (lf 7896161328929044070458) (lf 1269899) (lf 1269899)) (lf 3288719403) (lf 140202833862871) (lf 16107266160)) (node (node (lf 99516339658901) (lf 9371981933915436531796) (lf 99516339658901) (lf 99516339658901)) (lf 102266662387868) (lf 127008828350631) (lf 1491096)) (node (node (lf 10537361557) (lf 8560199061995336056858) (lf 10537361557) (lf 10537361557)) (lf 129207314784459) (lf 974951) (lf 8855464061865049227292)) (node (lf 8412490009117514285188) (lf 48384216547348) (lf 3252619) (lf 112162401321036)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008922876843917396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 128104984289445) (lf 14967038151) (lf 1376395)) (node (node (lf 1302667) (lf 126458065109076) (lf 1302667) (lf 1302667)) (lf 132503030833321) (lf 53332220182560) (lf 1026940571136852058)) (node (node (lf 14429905043) (lf 8486529217773582450784) (lf 14429905043) (lf 14429905043)) (lf 5033730115) (lf 61030076604459) (lf 1053958871238656084)) (node (node (lf 6509830173) (lf 7969849213937586257956) (lf 6509830173) (lf 6509830173)) (lf 114362968260804) (lf 69826907979838) (lf 963872586113663034))) (node (node (node (lf 4630814725) (lf 1035953270701211748) (lf 4630814725) (lf 4630814725)) (lf 129204227498147) (lf 123159866671256) (lf 139650057461886)) (node (node (lf 14026940557) (lf 125359358771296) (lf 14026940557) (lf 14026940557)) (lf 6863008549520194945170) (lf 15369789603) (lf 1008892088639291420)) (node (node (lf 972865490711117960) (lf 7969714092754625363980) (lf 972865490711117960) (lf 972865490711117960)) (lf 55530505150469) (lf 110621361578709332299202606) (lf 1080989265095950436)) (node (node (lf 11208532131) (lf 7969849220534656024624) (lf 11208532131) (lf 11208532131)) (lf 62128917192781) (lf 3260685) (lf 1144030864859971668))) (node (node (node (lf 1188959098322862084) (lf 1035945574254035030) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 26391299260428) (lf 69825498701911) (lf 13690830859)) (node (node (lf 12013756563) (lf 8043744303011894837332) (lf 12013756563) (lf 12013756563)) (lf 32438948806682) (lf 127558718603460) (lf 1008900884732313644)) (node (node (lf 8043618172539877081226) (lf 7969714097152671875092) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 117661570228418) (lf 811091) (lf 102265050841116)) (node (node (lf 125905692565667) (lf 8560289168072744091736) (lf 125905692565667) (lf 125905692565667)) (lf 14430150867) (lf 3309867) (lf 119858310889516))) (node (node (node (lf 42333143932933) (lf 8855401027962940342330) (lf 42333143932933) (lf 42333143932933)) (lf 4228243495) (lf 122610245099727) (lf 981896878281670732)) (node (node (lf 117110136316053) (lf 8412697199984778100822) (lf 117110136316053) (lf 117110136316053)) (lf 105015911309487) (lf 9076843046387410583718) (lf 1008908581313708090)) (node (node (lf 2214846491) (lf 7969741125347505913888) (lf 2214846491) (lf 2214846491)) (lf 8634004080183119200394) (lf 17114783975) (lf 954857690277511212)) (node (lf 1324083581831888902) (lf 117112149942421) (lf 1245323) (lf 125356540854372)))) (node (node (node (node (lf 1597573) (lf 1144030865665278036) (lf 1597573) (lf 1597573)) (lf 1044931881915957412) (lf 53332287348821) (lf 128654135877738)) (node (node (lf 1695903) (lf 119861129461846) (lf 1695903) (lf 1695903)) (lf 1080961229026328744) (lf 123709958062288) (lf 1035951068926492768)) (node (node (lf 117659959279768) (lf 7969714090555602108424) (lf 117659959279768) (lf 117659959279768)) (lf 14161584323) (lf 15772434634) (lf 1008923974476496982)) (node (node (lf 123705863954585) (lf 1044925280886259748) (lf 123705863954585) (lf 123705863954585)) (lf 114362968211596) (lf 17114579134) (lf 14631108698))) (node (node (node (lf 13221568645) (lf 12483739706) (lf 13221568645) (lf 13221568645)) (lf 8633859947400709554314) (lf 51683154018330) (lf 119858982379610)) (node (node (lf 11879587985) (lf 126459138850916) (lf 11879587985) (lf 11879587985)) (lf 12819292339) (lf 15772442819) (lf 112161461567564)) (node (node (lf 50031738707987) (lf 7010528436916257636364) (lf 50031738707987) (lf 50031738707987)) (lf 125908377182403) (lf 62129789796432) (lf 11275567132)) (node (node (lf 11476983971) (lf 7969876249829001691198) (lf 11476983971) (lf 11476983971)) (lf 132506252353743) (lf 3244303) (lf 1035945573314510934))) (node (node (node (lf 83572548509828) (lf 116560715481146) (lf 83572548509828) (lf 83572548509828)) (lf 11611234469) (lf 69825364418591) (lf 14228217940)) (node (node (lf 46731190509573) (lf 8486484175180238897236) (lf 46731190509573) (lf 46731190509573)) (lf 105015911211163) (lf 57731273482311) (lf 112162266873932)) (node (node (lf 15944730714125) (lf 8560262109091584475156) (lf 15944730714125) (lf 15944730714125)) (lf 58829979623499) (lf 2023635) (lf 119857237147676)) (node (lf 99517145063557) (lf 14698602707) (lf 3162439) (lf 8486457131592242069548))) (node (node (node (lf 112711552868493) (lf 116561923440716) (lf 112711552868493) (lf 112711552868493)) (lf 12819243183) (lf 140202699579551) (lf 1080976070084001868)) (node (node (lf 6641530511650192507012) (lf 8855446079352376918102) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 140200551833775) (lf 62129454243941) (lf 14362542166)) (node (node (lf 6375858207) (lf 7231979448788838760480) (lf 6375858207) (lf 6375858207)) (lf 1679437) (lf 16577781943) (lf 1144008874627416108)) (node (lf 127005875314855) (lf 117112082825364) (lf 837755301926486044) (lf 14228553812)))) (node (node (node (node (lf 1335443) (lf 1144031965176905814) (lf 1335443) (lf 1335443)) (lf 1044931881915941000) (lf 123709622509781) (lf 954857688331354156)) (node (node (lf 2214731789) (lf 128657222615126) (lf 2214731789) (lf 2214731789)) (lf 3959840803) (lf 123709555343520) (lf 1080989264223535204)) (node (node (lf 14563877013) (lf 972852293685411848) (lf 14563877013) (lf 14563877013)) (lf 15235342531) (lf 129207784521898) (lf 1080981568514555990)) (node (node (lf 123705863905425) (lf 8191327237512327004198) (lf 123705863905425) (lf 123705863905425)) (lf 6375989319) (lf 3227907) (lf 15704850538))) (node (node (node (lf 11074183301) (lf 14631223386) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 122060489244874) (lf 981886982677020730)) (node (node (lf 1812111379) (lf 128658296356966) (lf 1812111379) (lf 1812111379)) (lf 16577388711) (lf 57181383442500) (lf 123156577845344)) (node (node (lf 120407060603027) (lf 7969786150348663422988) (lf 120407060603027) (lf 120407060603027)) (lf 125908377182341) (lf 16175136976) (lf 12080873500)) (node (node (lf 15235113123) (lf 8560262132181328658494) (lf 15235113123) (lf 15235113123)) (lf 132506252353681) (lf 3277083) (lf 1008905284121002028))) (node (node (node (lf 221195) (lf 125356808634426) (lf 221195) (lf 221195)) (lf 11879686285) (lf 123710025195727) (lf 15301640203)) (node (node (lf 117108257235091) (lf 8855464092651374805076) (lf 117108257235091) (lf 117108257235091)) (lf 1532061) (lf 61029808136231) (lf 125356406407268)) (node (node (lf 15944663597068) (lf 7969786158045244817434) (lf 15944663597068) (lf 15944663597068)) (lf 120410416455883) (lf 1728691) (lf 131951865233436)) (node (lf 125905692565637) (lf 14698569875) (lf 3318163) (lf 8486484153190006341676))) (node (node (node (lf 7527046280383705464964) (lf 125358016593996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1450033) (lf 9371954918371161129118) (lf 1008922874092453972)) (node (node (lf 7822230220957683957892) (lf 9371972927815693402198) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1144019321196298398) (lf 132506789404901) (lf 15436284006)) (node (node (lf 14966595743) (lf 7969903254934091546656) (lf 14966595743) (lf 14966595743)) (lf 43985633099844) (lf 974953) (lf 117659825143894)) (node (lf 1035923583082487970) (lf 531476438982516818) (lf 981870490002604060) (lf 15302295652))))) (node (node (node (node (node (lf 548869) (lf 1008918478797406284) (lf 548869) (lf 548869)) (lf 128104984289447) (lf 16577667287) (lf 94569275416620)) (node (node (lf 1302673) (lf 119860995244116) (lf 1302673) (lf 1302673)) (lf 132503030849709) (lf 53332622901328) (lf 1035945571368353878)) (node (node (lf 12282224793) (lf 8486511200076538052698) (lf 12282224793) (lf 12282224793)) (lf 4228259873) (lf 128108541542568) (lf 1008922874964869204)) (node (node (lf 1826975) (lf 8560054952304818077732) (lf 1826975) (lf 1826975)) (lf 114912724082829) (lf 69826438225983) (lf 1491112))) (node (node (node (lf 2483101701) (lf 1026943872423198816) (lf 2483101701) (lf 2483101701)) (lf 90067113590792198824411146) (lf 1008925627905638552) (lf 1144008872681259052)) (node (node (lf 9731940489) (lf 126458467762266) (lf 9731940489) (lf 9731940489)) (lf 12282388643) (lf 15504023779) (lf 98966516727836)) (node (node (lf 119307817394325) (lf 7969687071156861091852) (lf 119307817394325) (lf 119307817394325)) (lf 55530505150531) (lf 69826572574823) (lf 1080987066072694880)) (node (node (lf 1008894837687255184) (lf 8560262121186212380714) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 14966972619) (lf 3293449) (lf 1008922876038611028))) (node (node (node (lf 319495) (lf 16107618416) (lf 319495) (lf 319495)) (lf 26391299309604) (lf 1826911) (lf 1080966174479351866)) (node (node (lf 1269907) (lf 8634112166567665778764) (lf 1269907) (lf 1269907)) (lf 34088820293674) (lf 128108474425509) (lf 11543969836)) (node (node (lf 8043492070650799079562) (lf 972854492708667404) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1026937276964839556) (lf 974947) (lf 1053941279321047068)) (node (node (lf 95119098552483) (lf 8191327255104513048646) (lf 95119098552483) (lf 95119098552483)) (lf 5839167571) (lf 3309861) (lf 112161729380396))) (node (node (node (lf 1400971) (lf 8265096210403906191418) (lf 1400971) (lf 1400971)) (lf 4228259887) (lf 123710025162911) (lf 17046790270)) (node (node (lf 117108525703317) (lf 8855491114249139077204) (lf 117108525703317) (lf 117108525703317)) (lf 1564735) (lf 1108013067185963206) (lf 12483493946)) (node (node (lf 88521223348365) (lf 8560226083593100328986) (lf 88521223348365) (lf 88521223348365)) (lf 129207314800843) (lf 974935) (lf 9372026939125384740892)) (node (lf 8412526037914533249156) (lf 46734747664404) (lf 3187075) (lf 116560447832148)))) (node (node (node (node (lf 1138821) (lf 1026937275353432148) (lf 1138821) (lf 1138821)) (lf 128104447385737) (lf 16577716439) (lf 112161461461068)) (node (node (lf 1433739) (lf 128657088397396) (lf 1433739) (lf 1433739)) (lf 132503030833297) (lf 123710025179345) (lf 1053962168901124186)) (node (node (lf 14429905055) (lf 9371981940512506298464) (lf 14429905055) (lf 14429905055)) (lf 5033746499) (lf 60480320979018) (lf 1080980469002928212)) (node (node (lf 10625756950164884652048) (lf 8191327236412815376420) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 936861435992506508) (lf 17114775774) (lf 13691584588))) (node (node (node (lf 9463472261) (lf 1080989266974998628) (lf 9463472261) (lf 9463472261)) (lf 129204361715875) (lf 52232909840411) (lf 102266796335162)) (node (node (lf 10805715081) (lf 126458870415456) (lf 10805715081) (lf 10805715081)) (lf 12148056213) (lf 15772475619) (lf 94569275523116)) (node (node (lf 1269787) (lf 7969732107153134878732) (lf 1269787) (lf 1269787)) (lf 55531042021381) (lf 1974385) (lf 1144039659879252068)) (node (node (lf 11476967587) (lf 7969903263730184568880) (lf 11476967587) (lf 11476967587)) (lf 62127843418129) (lf 3293453) (lf 981902377785966678))) (node (node (node (lf 145136138895364) (lf 1144034164334379098) (lf 145136138895364) (lf 145136138895364)) (lf 97318390292645) (lf 69825364451415) (lf 13691347020)) (node (node (lf 14161240211) (lf 8486466160781729382484) (lf 14161240211) (lf 14161240211)) (lf 12819325083) (lf 127558718603428) (lf 12215287960)) (node (node (lf 1286173) (lf 7969732111551181389844) (lf 1286173) (lf 1286173)) (lf 126457663250626) (lf 679987) (lf 112160655638556)) (node (node (lf 125906229436579) (lf 999917871914795096) (lf 125906229436579) (lf 125906229436579)) (lf 14698586323) (lf 3326251) (lf 125355869110316))) (node (node (node (lf 42334217805837) (lf 8486529196882861523002) (lf 42334217805837) (lf 42334217805837)) (lf 7449600047) (lf 140202699612375) (lf 1008918476045942860)) (node (node (lf 99516339626117) (lf 8486484176279750525014) (lf 99516339626117) (lf 99516339626117)) (lf 140200551866551) (lf 1108013067185733798) (lf 1035930179077980218)) (node (node (lf 6375612447) (lf 7453250305681208459296) (lf 6375612447) (lf 6375612447)) (lf 8634058124478226456714) (lf 17114783959) (lf 963864889532268588)) (node (lf 100616656707747) (lf 119311307415701) (lf 125354527252580) (lf 139650192015486)))) (node (node (node (node (lf 1204363) (lf 981902378591273046) (lf 1204363) (lf 1204363)) (lf 8560081976655523119240) (lf 5973401685) (lf 131952670761072)) (node (node (lf 1695919) (lf 123159664394326) (lf 1695919) (lf 1695919)) (lf 1080961229026328720) (lf 123709958062240) (lf 1053965467436007520)) (node (node (lf 117659959279762) (lf 7969786148149640167432) (lf 117659959279762) (lf 117659959279762)) (lf 15235326147) (lf 15772434602) (lf 1026938372986011734)) (node (node (lf 88521223381137) (lf 8560172046994641551398) (lf 88521223381137) (lf 88521223381137)) (lf 1695823) (lf 140204243140798) (lf 15033761888))) (node (node (node (lf 10000375941) (lf 13691699276) (lf 10000375941) (lf 10000375941)) (lf 8633913991695816810634) (lf 50033282596890) (lf 128655075401834)) (node (node (lf 14027071633) (lf 128658162139236) (lf 14027071633) (lf 14027071633)) (lf 12282388647) (lf 15772442787) (lf 116559508078676)) (node (node (lf 85231410240267290920763402) (lf 7453250294686092181516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 125908377247941) (lf 62129789796400) (lf 963862689703706652)) (node (node (lf 12013854883) (lf 7969885257028256448574) (lf 12013854883) (lf 12013854883)) (lf 132506252353741) (lf 3260687) (lf 1053959971824025686))) (node (node (node (lf 92368641532036) (lf 117660227125306) (lf 92368641532036) (lf 92368641532036)) (lf 11611234445) (lf 105784551419033653416149022) (lf 14630871130)) (node (node (lf 1243008891726479364) (lf 8486511196778003169364) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 855786745484361882) (lf 61029942616135) (lf 116560313385044)) (node (node (lf 18143888187405) (lf 7453205266386399789082) (lf 18143888187405) (lf 18143888187405)) (lf 58829979639883) (lf 2023603) (lf 123155772080156)) (node (lf 125906229469349) (lf 14430134467) (lf 3227975) (lf 9371900847131911159852))) (node (node (node (lf 112711552835717) (lf 117661435084876) (lf 112711552835717) (lf 112711552835717)) (lf 11745452199) (lf 9371954918371161194702) (lf 1144026464867303500)) (node (node (lf 7822122132367603810436) (lf 9371954913417183887446) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 140200551833759) (lf 7047274597) (lf 14630977626)) (node (node (lf 10805829787) (lf 7969849211738563002400) (lf 10805829787) (lf 10805829787)) (lf 44535388921925) (lf 16577650871) (lf 12215287976)) (node (lf 127005875298467) (lf 118761551593620) (lf 10470121500) (lf 14362771542)))) (node (node (node (node (lf 1597587) (lf 1008926175378800730) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 119311441764505) (lf 981879286095626284)) (node (node (lf 3288473613) (lf 131955757547606) (lf 3288473613) (lf 3288473613)) (lf 12282405043) (lf 1859683) (lf 1053968765970890854)) (node (node (lf 10805780617) (lf 7969660049559096819724) (lf 10805780617) (lf 10805780617)) (lf 14161633475) (lf 62129856929895) (lf 1144031963297857622)) (node (node (lf 725166411895472272) (lf 7969786166841337839658) (lf 725166411895472272) (lf 725166411895472272)) (lf 14027448523) (lf 3260675) (lf 16107503728))) (node (node (node (lf 13221666949) (lf 15033876576) (lf 13221666949) (lf 13221666949)) (lf 26941055131685) (lf 122060489244826) (lf 1008908580441292858)) (node (node (lf 1220755) (lf 131956831289446) (lf 1220755) (lf 1220755)) (lf 1107989974220161190) (lf 57181383442468) (lf 125355601100900)) (node (node (lf 120409073885339) (lf 8560081960708442816524) (lf 120409073885339) (lf 120409073885339)) (lf 1026937276964839618) (lf 16175136944) (lf 918833290499686428)) (node (node (lf 8338730055520019054755) (lf 972881980499361854) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1008921229322190992) (lf 3293467) (lf 1026919682630516780))) (node (node (node (lf 352267) (lf 126456320278586) (lf 352267) (lf 352267)) (lf 11611185293) (lf 140202833862875) (lf 15301959780)) (node (node (lf 99516339626131) (lf 9371972926716181774420) (lf 99516339626131) (lf 99516339626131)) (lf 1482925) (lf 4353927054535982596166) (lf 126455918035046)) (node (node (lf 17594132365324) (lf 7231979445490303877146) (lf 17594132365324) (lf 17594132365324)) (lf 129206509478091) (lf 135255098540210) (lf 8486457122796149047324)) (node (lf 125906229436549) (lf 8043744303020015894674) (lf 3285391) (lf 8634112148975479734316))) (node (node (node (lf 7527046286980976582794) (lf 126457528238156) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 3288702993) (lf 9371954918370892693662) (lf 1035944471856726100)) (node (node (lf 7822230220957885309060) (lf 8855473100950141190230) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1144019321196232862) (lf 128108608659625) (lf 15704719466)) (node (node (lf 1302683) (lf 7969930276531855818784) (lf 1302683) (lf 1302683)) (lf 43985633099788) (lf 974937) (lf 119858848399450)) (node (lf 1035927981531652258) (lf 531473140380483654) (lf 1026906486276390940) (lf 15436513382))))))
set_option maxRecDepth 524288 in
private def p19207 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b2603480670a3125464a8815512812b1e1e18390958b01a40328a368cf719ec20d868a9587018c032811d024205aa560c465092d2afe0aa892c957b09cc0d6820103f92aee11082c6837706ec0de855e95432a84171807a8923124423f4ab98ad2162a55bc17d0131093e138824f156b06bc119417b82f62ad2513c4fb117d174e27c84f711710d2625184c0809b01341a445af848216ba2e7c5d30b9d16be03885af144d24961aa8924956b09d417c4ab38082008a558c1ab0486289a557c4b1155b15d42af4aab812e022c0fe801300ad0d1e0bf80c7022d0b561d283468537060416a827905f10a5614d808905292aa625084be954f0f5421f40ff8182051207cc0ff002203e2552c5210b152a8e1e783f0868f0c641a7433f867e00541a34aa1815a01f254fc03b07122a76189834095370f3c1f94a99879e0fd254bc1d705612a562ac84cf099a010418a834095270f341f94a91853e0ac2547c33709a12a361db849c951712a428a4a8986ca10f2543c4ad00452a1613c82fe81e303c41fa4a83895a12ac0114a81879e10f2147c55508790a1e143828e8337066c0c98098863b108c18e4a7f8316126253ec50314f712a42674a79831a056a53bc3a3077a026253ac4a30a2529ce1e4843694e300440f04a6f807601ea175c2c305d529561b7837306260e522d4c0b714a9168e2578514809b168c026446d88da0f5421e41b182fe031c0a2418f80e216a40c740e5836200f407282ad0abe06c401184ab03d129b61ea845b087909b6060817702c205120f6c1450292033c21e404780ba011c136817103d928f625b8a3c94d709d414b4a698ae2163a533c46509290c7605a819e86370c7418d855e94cb172c1a04a63879a0fc2530c1850131297e24981a494bb15bc232859294b712a42664a598526295e04b83be94ab124c0d14a5383120be2528c2c302e204da527c275031216d2526c4af0a35292e0588054845300a41144a49817e045a2e0c041068116a62d485c0948f00cc02b4229848608a2521c5cb068916ee1d48a42856b0aec15a855e8b5712a428d40d780e2035c2dd85aa94870c445214a4587520d32521c40d069929061888340947f00841a149ff83620792162c2c50aa1179e0d881e88bcb0bec2f1c56f0b1d05a60b48078814f029c02b45e186220d122e5c317062a157a2e2c56f08ca163a114c1ab0452070e0e185c50b95177e01980548bbb044c2bb82be8b4b00c402a422780be089a1acc05b0b49013e022804e809b0114026413780ba04da114c05f045101c602d807080c301841ac434980920d221d6c3ad06f916762f2859c8b8b17942e245bb8bca16ea2ccc5e70b31174e2e985e28bb717742f045c78bba171a2cfc5df0bb500362cf800c8b3b167400645998b3200324fec06713f927d603389fe93cb02cc4f2436b80d20daa040c063010101f6031807c86db01a41b6437180d20dc211dc067047508ce0338232846b019c11a423780ce08da47ac06711e908e6033823880f7018c03d407980c601e203fc06300fd051e0328146828b01940a2414b80ca052a0bcc31913e904460bc8119022128f625a8022947702a40cf40af823e02ba51cc47d08fe28de1ea8442946b01940c185b49467030401149eb806627aa2ebc179013116de0d681e4815f02bc02a40838b6e020a2dcc0b9074202622dac0b9074602622d1c5b90b4516c6033827101310dbe034836e851f0a3c04c4007810616c42da85e70bca168c2eb804d000e0d22180c2b906010dce03483728b670e8c24041ed83da020a2cdc00d010616cc2cd45cd8bba1732518c185057d28be0c38405022517462e885dd0b7d1696022809b0b4928b604382928b4b01c402685a50b55089e161822694570f2c2248432945309d417f4a2780be089a50fc273052516be2e685dd0b5d096e03180ab04b6287a50dc273143528960f982be944707d415f4a218ad611342c641678152059a50ec11f00b117a60538a1c8b4b17942d245a98bd216a250fc03900f12876031802f00f127ce2da8082824b00c409245d580d20e7c04c416780c6059c50e404b8096020c50f85a28b7b177c2de45b98bce17522d9c5e90b6507b60f685b8829301940a44111817e04420f5c06703d517260a985f08b4301a44f9402b8056070a0f6c1ed0b4217220f5c279046d078e0f1801303d5053603280c70299287e2f385b0943b00dc03c4a1b835a07ea50cc27b142f06b40fe4a15802a00840f04a1387560e32508c06502990bf61d4849485f70bf404982fa836f06dc0dc855e941f04c40ac4a0d8ac61632505c365072128260d88022940f0f3420f8a0581ce0fca501c0b50525280600e801f097127fe13c823293fb09dc11a49fb8022007c1a049e78632279a4fcc069074a0c641b949f7817e03d2092c0af024a01520d9c091004506c60d881b30abd27d61d2834c93e70e9c1b949f1815e05e408f819e93df03141ef41a78896122a0d0c1a7010e06824f6c093034527ae058820b00ad27a605a829693cf01a41d2836a88f7075c269447788f6025423b49e587420f0a4f1c3a1069927860ef81cf0045277e1aa843091eb06d411948d986aa10da468c8d111b2105c47a48d18832106c46849dd87a20f4c01149db850214e24ecc1b504ee07fa4ebc449079610c24eac83b083220fa4e9c281048d) (ReplayFast.packedGroup 6 0x1d060ad8741103f0b6c1bf45698a5215a42c4477f87920f8a026c1f500991d06036815b13f20d4c5d7877f168a0b743a0477f9042207c20d854d09e613dc411877f16c61fa25d7c2dd0e912eb620d88a297570edc1b7406d80da200239fc0a900f11b7600a816880db1b7439f82c106a601b43f946dd82b60d4c5d582db06fe208441883c9168a10c4413844f076e206424a84210db90dfe287837f06e52eae1b882db0a1e1ff20adc15b059f16542c78555059e10fa543c4d3099e0cec543415b82b61fd25cac48d0a9a12241d584f30b0e2e542a04ba9885a2e9e084842482b7056c16e873c82b71cfc0ad4ba5876e12625cec3b709292e4e1db853c90530a4414480988e7f1cfc3fd83b7092a14f420984f30a9a201239fc73f10091f96415852910511cfe20d81c3831a15345c9848c82b70b6c0ad8a7f03860c665af87e683870c6416e81c28633056c4008b5f05820d4c3f2806d0fd9056e3fa82dd05b6056c18c83530e921d1c0e1850f06da0e7c50d82770e89070e3a3873f06a6070c3a14abf8e7e1d0c1958a750702090c55f415b82b62002586c31f1619286e27e8b8b09d615045988a1a83870cac0e1415b85b6056c53fc50f06fe0db2287c021002a2e721bfc09701160e7c5c4853d0a060a4a13bc4a50a52143a0e1c4a306fa2e4c25e406d80da29d20adc2db06a609dc160815b0fe601b61958af504d60e0455f806f00da06ac0e18ab082b70d4c41888090f7e01bc1bf83ab02b604bc5538819082e2e820adca7902b629fc413427794ea20243df806f04920dfc13e827697470eac2a2404d8aea01325d0c53d09e615325cfc06f07012e76190831309a2133428181e097370d042684b9987560dfa5cbc4f716012e5613e830a97270eac5c8c4f30a792e3e1d58494971b2be4084842c9717129c27e84ce97130e7c2a14b8787ba050c21f4b858382130a5c1c41711392e0619585bc874b0a94557431986320e941b64b7f825e10d25bec4a3097d2dee1c2839f07e20f441e7837296f315bc2af4b778ae613c25bac543051a141a5b9c39f09292dc6282821496df13ec401456b8ad6113c2c64b6d86e60e7c1ca4b3580d2008c07a8b34946701a41f883f3062628ca5b5c147012a0dca078c33901e12da6136849696cf060417f4b65832202625b1c1f509d52d86190837296bf0bbc2b8859696bb15b425384f096b715b42784b5989f22c025abc41b11652d562ac855308210f0e05b83c296a713ec29b4b51882610425a7cb0f06e52d3625084f509792d2e252851291cf15a4293858891c32384473429981720a62470c52711c12d26290852911c52d1e20c8884968b0f245784b4387b2157a5a0c411020a10b2479c44f11e52cfe41289d710392cf620d83e89677147c472486d85d221b255cc54d0b06159c40e439b869a13c213bc3ab0a85099e2938ab8847713ec3ae4159831a05620c7c1b504ee08ea002c39b0009000e1338002813b02740c742eb84d20baa59cc0b30b490ffe2b383fe944f13dc513449182fa1242129c0ab04a5089e0c28226954313d455445a9815a2a820dbc17d0b5101860c18060814f13840db402f805e029a47ac27711e92cde1b7836d079e2cd618983f494930d0c1f8413f827e2caa026c2a5057d00262b38582800f0b9c0384001800e0004004804c82d302a40b44a1b8402286a08ac115149204b203fc0ad00fd2cce2378aa6957f0cac1a443ff882e0f1c1ff495192a225820a8c151157e2562598c575094e139a597c4f90f350d66195878e819f174c45a4025804a0d62030c0cf00c12cb601880bf023603da595c3cf087d2ca60c180fe964f157c2e58b258966008a591c41b0b052c860cc819b08c6044a4fec1b513f92c7e17f8a6905f12c7625a83630a292c6e27584e7057a15cc08b41b78aa6156410381b704e607f2129c253124f00ec03c415787be157a0a8c15702a2249a58cc423033d2c5e2668b158ab20fd2589c18d0919293625384ce8bb7142c28484a709a113be25084bc89d713bc2a984ea8097009402545d98ac616222e6c3650a2916fe1748a0c8b7b0f1c1f145af894e13b22d6c1e705be0792295c1b3069d10ee03480670a1a2b943228a4d0c850c0604a808b02420692113c27b060104de189836a80e315c42c8406188762842005c1b703f50016030852b0bb61762001c2c30482001409b8003001616ba002c5bf0b7a17342d68227000a01c2588c2dd00f116be13285ae961f0f5c586c3210abd2c2e01f834282cb059407f4b0988be163a583c21f06a61472582c1fd00320262581c56d0b1d2c062b2858295ff0f3457ec5770abd2bee25184bc8a9b158c2c143e18a9a0f842604a9d899e13340208a9c870701bc1c14af98aee104257bc52115eb128c2874af3804627741f980e101ba067a578c44b08612bbe28f84a50a1d2bb62118a9a95d700ec0404ae980d2019c5264ae7838212fa572c06900ce14a428c86448d3315b42c8469180d20194220468b8d321a2c22686908d331124227869895bf01a403385ab00c6006c0078ade95c7111c5064ae185ce164256fc34507252b760e9826095b710745494ad980d2018c1db839095af01a4032845f08812b5627984ce95a301a40328ad095a7128c11083550a252b461e78442959f0f3420f83f2959b111c2c94acb875614d2560c4211581)) (q (ReplayFast.packedGroup 6 0x250448c89a317b3090c0124bd790b6106c42a4bd5862613425e9c01300422e6a5e8c4a90a2d143e287836a979f0c7c1b54b6d857e06140894a33979a2d0c5194a51810e2db2405c2e10ef11746405844285d702f452885d105d526a64d4858713492d062a985591682008a5e6c29f15f92f2e4288442979320e420d883e978f15d4203855e978b0ba441a40058a1a00123a2c7450df12f0e065855e9783022404382fe968715dc5a14bbf85420a8c0114407854e2efa200c4070802157a4e8c9d1137a161c4e64bbf8552008a5dec3a3077d204640886f297731d1c3fd4191857e09e45dc4139827203640c8816a87b315dc1ec82a90abd03864ee802301c20fca57ccaf90aee2b1e2ae82be8f7f1efc2c1497386060c144b94715958e1c842278714818b1c8c224871e8187030c062855e96cb022c04a81a4832f065c5b24bbb857e2ee60c282fe976f28440b54b2f965e1e7a5dac2e904cd2ece1ee843e920315944804bb187b60db238dc5210b111c3638684170e350d6e1c88a5506b61682365c6c9082e1b2a5d7c7c9082e1f2a5c1cb83111d2eae4438417112915ce2b984e8972b0ed424045df8436177c10a4b8789f61e7a5bfc2ef0d312dee2328b0296db022c2404b6b865621e2178c2f10b210ec61dc83b101312c962588b2491ef105c47b4b6385e6008a5a8c33107e92d1e020834300420792593c573164d2d1627b8aa8967f111c2c74b37888e122259ac1c903aa008a1ebc3d7155d2c66581853f149e14f2239c4730b1d2c2e5be8537047e1442578c32b11052bbe195887a89830c8c24f84c0958f112c22687128a23128c2884abf88e20d742204ab186562bea556c4cd0082078253cc095077d28ce1eb89e094270d4c5094a2387ae157a50dc56309120c142c649f986aa2bba4ebc2810a6d225e20d848890a30e9c1b64833860a1222418c4471605209e1e48432904b0f2446c4821802600841a0481d8a920f8a40cc4a71559204e28181d909a5204620d86f8901f12b40e584d0901b1fec20d87f490170e9c23f480980c601a40428091158d1fb63f6841b168d201e3a287ed9112105c44b47e5869a13aa3dfc5630aca21423dec4190fed0dbe1f8836f07e91d1e3a38825089220723a3c44d0896205a3a2c4190de91d0e5b683928e830c4c1b645cf8aea14b60fa84a709fe13a2208c57514450e5e25684a70a550e0646184fb116d0dce0c6848880db01b4400437184e614fa1b7c0e708550bce2ba84b30abd04fe01b80ab00f101b609f806d05e60dcc2c7856106e20c4c18f836f073e1d021b9c13f05e60dbc036838105b604fc179837106260c7c00a801f00420dbc03682dd073e022c04b83530a7a2e2459a83f10526107c28085cf04ee1ffa179c13f00da0e5c1b98b5f05e6163c1d985610ade14f427989d50b050dce16d82dd06e50dfe2ac85550e8d0dce09f841100420dcc1d9808b002601b41cb89f906a60dfc03c83950e860c8c251852c88230b6c16e84110fc5173e59f882a88230d4c036813f072e27e41bf874314ea087c57a84a300d21d1420883d1079a173c4ee837305da0ce4045853d072a2e24279803705260fdc28084130fca153459f441186a6104420983f1064614b65c884bc88232e5c208873d0a5a1fea208c82b10662cfc2ba86e3083e10423a2c3ab073e2dec1b98413063e0e945cb87e516261d123a1c82110621d0c413844b15e2275c3f6818d078a20642bb8b5109110e0616e8380872f0b741cb477b81ce2c5a3a3c1f709e11d0629e83f109e61b762098582872f0b6c1cb45cf8aba0f441e98b6b05ad14b60c68b94872f208c24c86dd070302543bd42c1879e0b0218ec50309a5050625681cb099d04fe0a0831d00da0cdc1e783f501a204fc21f812f05b60e043fd81590e790e061db849902ce0e521a4c4a709fa133218ec74702810b3e2b9855e85830fc454d831316150506036813f0e7a0b6c036813f079e10fc0a08b8705820d241e7843f028204fc16787fb076e150c24c831d09290b3e1e7843f025e0d4c0c6815901a20fcc20987fd15ea2e541678804869304bc29783530f7a0e040c68a7902b21d040688af514ea0fcc1fa8b3704d6104c1918397172e2e541a4852d0b9e2ac23dec77b06da008400a8b35084628ca3bdc08b073e126458c849487031ef4403806f0702057419180d107e91d06404806f0f7d056e1e78041007a0fd2036c06d02b6204a18cc2a505ad056e0ad806d0631056e036881502b61d04411835304ee2044036853d0a021dea3a0c06d0632056c03689f906a620543a0880d05b6143c1b983b3101520364fc835306de0e7c405ca1b04ee20423a0c06d101a056c40588150896158c1a9880f0b1a29d43f382e7043e0a945bf82d680db056c3a0882300da0b6c24c86dd0b2a0b9c5c4827d093229fe0c5830a8e8f0b6c53f474182b601b43a082db05e6163c2b7874685e70dcc18980690b2a0bc417980990776150c05583948e8f2d7c04b808b012a0ecc5c4853d05260b7410881a3084a04523a0c15b00da0dbc1b8801f16be02542c7856f022d1ce6195888080db01b439c874102b6208c3a3849903321b8240fc32b07c51ce60ad881f0e71208e1cf8baa8e731d040368739076e126424a84131742208a36ec3730dba2952411c74903321b8a39cc2db00da0d4c16e8abf0e71) (ReplayFast.packedGroup 6 0x2241448055043903660ff8c0305220852002c40716850006369807d1016140c00083370ef50006405807d01c2140c0a08001099a156425580050202008c0d9806500d2023451c8690800b202c2818001099a12ac16e814101b201f4070874300c6008c09c8103020a1fbc23b842505f61fac3a3858713750006405807d01c2140c0a08333000a1564000810116822e6a080cbb3027a110c082810106ba11fa000c005099201f419982dd1016140c0a080d9047203840cb8017011a023c048839705fe11f44c484250fda18b4046809108fa01a40318065029e272c0cd8119023609bc48c89bb134626dc4a08977137e011404d868b02de0e6413580008337264c0a7816b023e08a20cbc005099201f4199880b0a06066c5434139820a1fb2002c07d06660b7440585030282036411c8375099e04e4032806300d202341c88bef101a0244046847d011e0bfc034852f032e2b0c084834d0a7e08045dc8005134a09a44dd41399016140c03e8333028203840118139033704143f68103032f1fbc3f587e90896286a002c9a5138e273c4e6899d1392136c187800482730f7409e8443070a14f206cc07d1016140c25480d9066e1332070c33b10250366405807d0a06050425484cd06762a2c54f838506be03640348b41027202640cb829117e50366144854080fb0b8c405850302820364604816300fa066c568802301c22ecc247853c8337202c03e850302820364604816305ba082c36786e30336093e253819283370b74281819b0dc21b7c36c8bd50da9082e5fb842300c603820cdc4a9049e133a0c9c57501f707d4274407d9016140c06c80fb02820b7411c807d0a7e0a441448bb7180e2ff20b1c4ab066a133203ec0d91016140c3678a0701ce296460481410a7e0a4403e8bfd068e024404a830115e503ee40580d91812140c0a084a9099a0cd407d8ad102c62a2c5a0836717e22ecc085847e82c7036440580fb15a2140c25484cd066a30240a086cf01c2008c0738a0715162ecc09e8367092211fc0b5808700f903ee28184a9099e0b7412740d99016140c0a08a9501b20d245c584ed03b203ec29f86cf05220a24105807d1286047457c40fb86820c4400d89fb05ba0ab459380fb0a8229e408b40fb840213aa06cc80b02c6247406c80fb0826140c29f82dd0a060a44144807d176e27ec5ff819a827725cc4d6830912ed03ee40585030a7e058c4058503123a0b7406c8289176e0d044fd829100fa251c09d80fb0852064a09dc80b0a06247416e80d902c60a441448bb706460d0400d89fb00fa04ec0688628928f006c087809902120ed45d086e28c530fa43fa40d981b2202c072c5030a7d03664058503123a1b3c16e816312362a541488289041601f457c80d9128610842bc862901c9250e3188a76923b202c281891d0a7d000e04f8002923b201440585030fc60a2416e8a9505222edc4fd814102c62d041a08311123a250c21e844705d5250e5dc82ea923b2fe45c6491b89a6133c255834085d7161c50641639016140c0a0800f00220764409803b006a00fc10c821d04e607fc148816305ba28440c984290a7a0ed4113c10f0131058e4058503028207644098035043a086413981ff0522133c25489fd007e00ec008800f152a053c16e8ba916ca042409687ed032e089c29e8bbd073e058c175458785d21fc2137c9931352246c2c3826e9237250c5ec891a85d70bac402822993962f6c4d4822904df24745ec8946845309bc2c3850d128608a44a942eb92b6253c4c68993130a263c0b982ea98130cf44094347868e05aa5dbc4d3099a08045db4c07867a0cd44058091080e301c19a833d012206cc0708103021a10aa603c4ad039630160f781be9807015410c4c01857e2c8608382fe95f306640b5812d08420d1a51ac447092d066e07d819397fe0a242818a3503260bfc57c84cf0ab6154c532800f17f6066a57cc19313f60764100834100360c440898b2115f12ffe144829113f628441a0801b14ed04ee0cc813a94230664007803f027705ac083813b14212fee1da853c946b127424b8a3502d529de0cc849d092e061c53b413b827602641da845d093129062548a9d151513b62818b8b094e07d427681d9148106260c482fe96cb2ff45fd8b6497fb0efc29e4bfb97f214f421e839f077d13b62ba84ec97e7014c05d4993931a2fcc4c94bbb879e0f4c50841cd895a07342674bb78ab6154c5dd4b65812a2d945db40fb807e03ea5fccbbd0a792f4e2568bd2944715dc51149018ace24025fbc0e70332108c24b816b00c20fca5fac29f155d2f865f38542848f08841234bdf88b62a9a5eac35504ed2e265f08b8894b30cd41e883f48a1f14f452c853e849f2f44127850e9737110c03280228ae723d42b9499f89a200fc4cf4b4180d22f7a4cfcbd5173526262ac84ad171a18c45a0492f925e267c49e8243131124be497823f048a24e2497c92f048226124e5c9cb13912fce2c3898e97e3101c57e4bef946e11041d1847e9397272c2c389b897db0214047829297d71554274457389d615cc0bc4bb3827a2eca5f4c271046d2bf61ea8afc97c3025c5f04be784e2145a5f2c271046529e60438a7897c705fc0894a2d812628b252cc0b914b12f8604582928a1f2a2c2878b89151529c600e8a7097bf0c4c0114bdd86262e241b54bdb931a))) (q (q (ReplayFast.packedGroup 6 0x180e2718aab069d02c605880988c03172c55945fd830e044a2fdc1ad040607f22fcc1ad0b5917d61c286d48be70a442a280b3043917c6355841b0d59176600a834e8a5711a42c744d7806e03f2246c03f01f9122e1898344888b065424b443b8d7a06343524307819a0512149cbe70a7d066e0cd860c834f0634507419b8336069c18389230526024404284f30c3610ec32c84450caa272c1df8138888b0f2420d83e3064611ec315443b8526066c183899b0cc6023c034801b002e003c00c84f315b2193c1aa843b0a5619845a582210c72135c4df81fe8877129c2b6892109cd0de62538b030ada271c27341a7860e066c00082930bda003c279862b03ae11ec26783230cce156c29e82b107560344076891b15b219640d38b3d031a17e2167c3cd059d0c1e30685ed0122006c27989c90c6207d408487e48337066c34b42478b021dfa0cdc99b0cc619940cd861b09f213cc140862b0c0e091c0e08a4d0cc1066e279866509f218340cd86608527271431582df0c560b643f5808d010a0b84183827d052618743e386190be2122c0d1862108360634589830b0d1e0de43514293810a023c31587eb05c20c1c149827d08762b2424685d900de11122ecc2d900d201942fc85f50c02091c2f981c11522034451b86290bf5123616c806900ca19a4339863b048e07043198a9101a228dc314866a888b0b64564808f011a01a403284f30492123456b82ff0c92110422184470aaa15742228a0d0bb20afc17481f515ca182c4e4448d849a070412482d900d201942228a9101a228dc221815f0d0a0f140c683e50cf9111631b82210c5d10ee31587eb05b20b84183827d0cda17f40378ac90c7a0922183c62b05b201a4032844509160c1c2fe85f515ae10ec302448b80d2019430f861915ae189c21dc44105d22b8a183c603088a1fac31582d9011e0234034806509e62b242458ad705fe1104223860f00de0c1c3248a0d0bb20ba421d8b990a810c1e0318067126a24cc183848c8c1f18ec2df8676891b018c033892b036e1512245c62b05b21fac336806f0916057c068863d049618d40e08a90891718ac16c806300ce2b2431e8309126511162fb87eb0c560b6404680850346018c033861b088a19bc349863f00de088449983091255111630184f3031a2e8c0348065091612342238685088a19ea301c7eb0c56180c34b460785b218e2301c085011e0b7c14b899b05b217b4031806709e60b8430386750c06191c312806f1266160418489390c2e24ac0eb812b0439181e170806300ce13cc27c86150c0e0a0430582210c1e24cc03785f68c1f183c31686708c170b64321862d0c15181e16f86230c5a181a30ac99b0c2a18b434f47eb926e195c404806500d2110422387ea926f24dc32b49cd83ae0e5a3f5c06500d2110c2ac8555146e024400d84f315ae0d3427387ea9393272432f49c595a2195a4b7c08d010a068a342c96f082e106c342496f8cf2106433e493780ca01a422183d5078a2b4456c87ed12de1952491c28d1389202e350855901c11a5e32f84fb0cc91a5611085128c8b0884034806300ce0194037893712460d54098864482a30544405469380ce1a5c4cd891d0d2613dc34a49cb866e04024e4c4f70cc1271e2dd834892df040419183e292af09645c549218122006c2e2834c8d4701a4033806512de0b0c4ab468f80c6019c0328921058624aa324c64904421a8a31ec63d04421a3a4e2c06300ce2b724dfc06700ca0bbc18c46a180d2019c28d46478c4a1a841108646936f15b425784e6888b0f5422249a9866e2c5454749a5803e0f6c367c4430d9e10f24cec39106a62bda4cdc06700d216aa4ccc46f0bc5264e27881790a29263e0e0821c93130e2c537498583fe084a393c19508ce125a159c3bd05651c9620d87248e2b106c393421b851207cc10d42b3833a1272062c715018a1ca2005c4f100160acc2af400b84f6002a4b9c2bf030a2f0c57f811292b70bbc0264953879e0fcc4a7c443165210f24a5c013147d251e19b83f0800b001401144758ade11d42c940a18ada13a2041c045014209940414943865612f248fcadb083a00fc1f8491d895e145a482c3b7071921b62aa8ac690a3080c0d682b904f607ea411c495016e125a26dc4fb15f51366436890489af13644cc84d71335136626d84d91389202e48f894b02a625323f5c6650cc2239c333477b80360d0a3a3c1bb04651d060dd89f48dc3159c41d46df810e02541e046d5873e1d02366c0110d991b3e0c181448d9b007c1a142ad8042007c15685ca8d93031c5f14691806227da053c0a7157a13421cbc4a7072d1a2e22f843e88bb11745b9843c83d301040f4462d83ae2932314c3c7082e0f922c3c4fb0a5f160c276c547097d12460eb814108f6133c1588317007e036c01143218ab210fc221832110a111fe1d3836a88fb1b3420d86c8872f13fc267438780822d021a3c79b0f3a147c3cf430f80ce018c1308606837b08dc11981bd0a2901ee056839f070e01ec00a836a86030b9c566426f826228aa135cb1509a109a64118a548453119424c420b807e27ec07b41d389d613a4258834c8337074c5264197807e0d020b7c503099d04f621183f280fb145c47a84f080030b84171880b0a0601f45c980008273140c29e410180c601a41c940e180ca01a422140d981b2) (ReplayFast.packedGroup 6 0x1b4a056c00f0ef5027616f82db0fe1020e2258a0c80f70a3429f402585be00943f1405d85fe09d42a1402b87420bf2012c109004a104c17182df0056225c024402b80560b8c01284130b7e111c024c10f105500b600f801501f900ae16f82db02121b42012c749021203e417182df05b61fa401287e102621cea012c749084203e416f80250fd21254223849d104e1f9c08c8ada804b0b6c07c82e30e9200ac0a482df004a00b42108049036e04242f28a5d12c21fbc17487e08093108456089591452248a016c74902121d24210802b004a0b6c07c82e302922574181830912c225640db85e48057108439340258e92108407c82e305be00ac4118497088a009402e8a5d0212047c0248083136226b44d7891702ea01ec2ea87e90fde24f4131802c81071d24210802b021211144118251013a175404140498e9210840158109004a03e416f8353009209440414049809226c2041c749084200ac24b811f02120b6c318810500ba2974222882304c20b7c12e82590a32020c5aa809d0bae0ed414c80ad031e2c6c26780cf13a21fba056c0f905be2ddc10c850509a20c8c3f4877f0fcd027616f892a81070b7c49585b880bb1d2416d805c804b1d2416d802500bb04242e282fa804b1d24210802b092e120c07c83f905c6009403d8257060626ec4dc89a302e610bc1cc84570b3e020c4f88918804b1d24210802b092e04bc11e830312820424088811f12a2009448c4049885e1fa2022c1c703a2008a016c4510089000e0aa8002805709843a4842108ce1194249809d005600b402483091279012616d8a29124100b63a484210926119416d825d02120bec09d402b81f20b8c16f823d125a01ec12b825f015a25f44b8896b12f206ac016830d02da05dc02e894d081a02f4015897b0b8601242cc416d825a041426b409d8926118c232846704c21d2421084830139054e4fd848c813b0b7c07c82db047a042417d86310fce1ddc3f483c9013a054c0aa83e482a708f4012891501660264142813a813b0f240a9816d013a00a41f242618e92108417182df05b60f3456d82f914c6037423380ad0212103c31882ad09fa213c0dd82610b6a24ae142877692470c144b04921860a250244bc4650dc520ae411819f092d20560c58a348e930b7c36940f985c60b6c47880f885d710743b28ada81f30b6c17183d505be248421f844705d603e4483882b0e9220540c6889681f30bac16d82e3120e0b7c37182db05be0b8c1758907083e03e43f742eb87aa248421f844705b60b7c175492185c60b6c0d846a782a21a9a190c4d1091e0c82478c45b11e1247e22d8b9c920f06c4599418f840e063c13040f99536042405f80f8920327645e84405880a23c60d88aa68ecb2f7c22d8b68847708ec3b240cd819a052a27ec0dd01d6008a1bcc4fd06f10d861b089a48107017c04148ef82fa297a348c55917d505c658c8698800705c4001439f85720e7a0bbc11b0d21028625780a082c305840bb44738ade11ca476c3cd123d05360bf814c815b02b44c442a985522f0a466c56312010bce15382f2909f00f450440f981ea03e401f8aa29097105c2de466b883619aa40bc0ed159d1fae27b88bc8cd70f243bf866b08611f962a782c88ecf20745914487890e284c218472589ee160a391c1f7037d1c4e2118a048dab04c421942f988460be2356c19909310be608486ad15b501b65d283b7032a163c2ca85430ae209d417c8ba5076e0b6c0368905072200ec0548b108a3b0f3c0ad89fe8137208c1e0849480b70cfc1a2803b0721012e48581310ecd011602d80450136012a238c09908e2110421e81ed0aaa15645af859705361472126c06f049913d629384f48d7b1bcc20b86f48d5b044424b46ab846206fa13dc27b03fd1a8e14f8a328d3f0b9c2cb4697893e145a349c48509d1105620a8b808d1f05ac16e8bba8d0728f428d467d95e2224233dc56d0a55060e0a2814b030610f233bc31b069919d6009801d01ed19ce13d8a528ce300740108821150e0d121acc7fd0fe60cac3fa40ef86b21e6206fc0ef01be2c92337c03f14850d661ac87908cdb00ec521439f830a09ec17c436b873e0daa335c377090d19a607683f30ccf15741e883d3166a0ac2330c29f17ea2d8a0a3c0c1028d05de0608177028d19261ee83db13c1191e22584328c87008458e82388c7f15b4283463d86ca146231dc01d0022079202cc03300b118de19c83f48c6b0a7c07482b08c5b18b42e28567109615842c8858f08d61a0c23482f50132159447785470f5e173c47688170e260674029857f0afa18d446686338c6603445738a908c6b108c076812c8c6715241f2462f85b20bfa316c5630ace23c442781090e45189e392870a848b01a41d38ab6847f091449f8931047e24ea312c8ef089a241a311c4af0952141227ac4f50a690ace29582b3013118862818490849701bc125461f882e2e0230cc42b07e5185e01189dd16a118561c6860f8726171e0568078890b156c2a982be848b09144d08243131509161228241130d033e51380ce88b3121422c45a78b8e169a2ecc05715561762247c4a909a10b5e2478478818f0aa406382b905b627f416b460d8b1e154c28a437f854e0dfc179460b830a045a05ac0b50bad181e15b855f0b96032c4ee83de8c070824301460580662872064c0c91785)) (q (ReplayFast.packedGroup 6 0x2c32b88a5110e2dac30f8895014a22a457d84f309ee08960b888a6814b2dac2e288a308362e5c3b388a709e60ab2005c0a5001a089400582c50caa0b0e161888d02e214043c842c5858a0cac26e8b03088e19ac3bf88b116f62e0a162c2c509ba1faa162c32b156213bc45e400b844a02940068ac900160b0c4468b030b461a6448e844706a60b9c10f84310a9e0b1a161c4a109ee2c0425f8839082607042b8807105ee0bd43fa86f315220b840688751056604c40ac888880170034161856d095e168c34c82ad13ce05d4280800a85870894195800d058613cc29e83ab058a0d4c1be42c58a7a14fc564860d0a2a293c2a9859085870cac3bf894309de151c5918417115e171444d4225814a003444583c9044a22dc1aa88d913be111c58188b50aca12941628b4a844b0f2411288b505072c0c2d1844706a610c2112c565044504ce20d81328447197c09a84f30a7e14f442081558ae201c4527858e826b160c5918133882e119a052c85d10b22154195847080ff0b843f9400d80fe055443c88531106220443a887d09f6003405281330a1a09442a582cc826713ec585848d0f8d0296006835709b60cbc19484fb0c9a192c0998135085e09442a5856710ee029428685c5058e2bbc20d8832814b13ec288853516a6089411180a50b3500361e484db065e0ca427d864d0c96161457a8a7514e610c42918525044a04cc09a82c304a2120c00685670506167c29c84590615055603f8155110e2154329888f11221944445835508ea22342b684fb06aa136c53a8af5064e0cb411282230a460ebc24188d9086a153c22382c98d3e0b22241c133026a166a1d7c3af050614e223ac4751121055603f81550906124c24d88ab11861376251835507920cac1f18afb11b229d42bd82c4893701fc0aa84930656126c03f815509260f2419583e309ba0e041aa8af50a620df226ec32b15f62e0c37f81091089124e45288b7079220c44ef448390c2217443184fb15610556241832b0926230c0aa88be8937136c454449386562d3426d88bc8907229445b88b913f222d223ac51f15e90536418882680ff053403f44718efe0eb642a8bd7082e171442b42ad936e279c2d141758aaa0ab42c7407f80fe279c0ba888310ea21f427d82510aca21fc41b84af16b626dc0fa850a84a32c8c2c1887b082e171443b417580fe279c0ba84af16b626dc28581f50ada2c0c339859082eb01fc4f3848300d211c40ba88911116223455081c10fea20e43798a910c6a145c06d8a3c82eb033c23a83c906a6094419583ad169a22bc3bf8431082605d2238c505019e087c2388891111622345a68aa103820ddc47a87c90f22085413e853906f60922238c0cf08e211d645f88b90cfa13ba238c505019e0cfc128832b12c627044e1847111ea265c26e885f02621382238c471026211d2238c32b093501fe03f851884a3033c44588b9116a15941288b2308cf22642e288ac86ef0b7c3fa407f88e2168c067807f10ea21f443f85650e4a2c8c20b887b14ba21da03fc47108ce168c24185a30a0a033c19f84e30926053c2cc88550f9204c4037896312ca24a41bb807f12cd166619589630262126a271c0cf0926138c3a884e585c21fd2271c32b09c213bc45f44e1969a1d6c26bc2e10ffd126e277885e8927033c44588b9116a15941288b2311322974456448d85be1fca241c8a5110e22ac4538b6b169911d601282e30ea61d443ae82510eb511c623382790379119e01282df08c71fd41ac884b0fed02ae055829688af154c584445185b21b4a207c41f15350fe616c87e287bb0d9c23843a1896a11fa1cccb0310bd0c3622f8496860f0cc41f842fd817e044a064c0c902250be628f89d682d716a40b542d3866e2c5a101c2f708e906b64f1853c831f2e1c3cc40d78206008a02cc033035a080c02b80d7010a022404585fb00b2063c27282d30622101c002834c85a700cc0f3c4cd0b5902ce1e586d480b306b4019820301ae015c04485fb03ce02cc101805913d618144288123027502ce20982030066015c04485fb09c206b406b85750166022c04380850c0a016442882b70212098c2af825d13ba126c3f642ad88720e9c5e7429980ca05fc131814684f70234317426593ba0fd2002ca230009098e2af826187ba0f6c011425f863e2fd212ec5910901095e20b841b0f61079e0d68b310b6e0b7c0f3417d893a05f424a4251882e2d6205dc053033a02ea120c3bd0a8508f63ae818d116508260f7821283f7276428b41eb91ea07ac15f41b7882e1c3a0d5c53d0a7e02e450f418f8412180c27180210bb202240fe418183020b4c183415589ee2bea06bc057011207ea05ec5430b1e02cc5de409f857209ea014c029013e090405e815501ad017e02f826513e505de1c88927071905d62238b8f06f905ce11681be82bb19dc2784105928e156454740e5851a039207cc06b02b902762238372804b041401280f905be027416d81750da21b640d386da829304243f1410585be0b8c39e409d804a0b8c16f8105101a1cf401282df013a06343fd409d81f20b7c04e814902621fe20a4c0f905be1fe40b98577020a0b7c01280f905c60b6c0ba81a10db61b5c1e486470dc6209c223859305ee0524216895882eb04240b9c2df0fc505b60b887fe823f101c01184b715fd041606882df159e) (q (ReplayFast.packedGroup 6 0x1ff44cc87ed172e1fec3fb856702da05d60cd8b2282db159c591813589e605b2099c3650c7a17340de855304f21642036c2e108be07b409a8b9d00da10a203ec00b00fa222c272875104a222240c6817500b501f6050813300160b1c147822300fa241c11e429b972e0c9a11ec7ed056a2e5c1648b030d32111c173829b047a0f8c2de82df0a9e2aec3e5429b86562bbc1b9874e80fb002c05082c7051e088c56489990fda0b0c14d899905be01f2161c097011602541ee407d972e0b0c2b8825f00fa0b2643f88af082a226a161c837107e105441d42238446241c44c428f858e04cc005845f03da2c0c48382c905be0b0c14742c9858e002c4838462858701ac161428f88be22dc45a87cf094a08842898353051e2c22163c00b058e0b844cc87ed05350b1e005845f047604d453482c3906e187c41d42b59102187c44e429b86b208f61f183c70fed088e2b3822283db117c58484570b2a15542b8851705361a2a06fc1ed0881028615a889100160284223845f11662d5c244880305c208f2050c133056a002c42385710142152c2b3889f166604bc16440a1856a04cc06f800b108e0b0c279818f019e07d40508691118610f41a98a751006088416f87d285870ad4448800b05862d5c2c142c380d6211a15ac2b501be13ec0058175058611bc163800911090b1e23784fb0b0e160c0e085490ace0f9441d80d115221fda161c2b501be0b0c2f187ec85870b0c2b0858e858713ec2c142b58016094400582b5082e2c242b8856f10750ad600580df09f6160c2b08b08855b117c584809b0aaa1172128c06b107105d63f68175102104d62b78b0881bf1ff44458133055a22b412888b910820a7c2b8865f16b222d409a84f3031e0b7c0fa87cf057e1a44050828105ce0ad445b830b058e063406f8758855b002c035884082672174005883500d604ca12fc29f0ced09261958b23044b151c25e406b8ae22c22005c06b0016221c42a86550586222a0a6c13116061a6422382e70fca10ca02dc489088e2e5c581888c8017002c02d814d049208945d683c90fda15bc20d82cd0ead089612f88a511461d540c682250911097e12f83c90efe0c8c5cb82ad064e111c24343279606163c2b88842855b1d5c45788310da9097e45687590262209c22384490bc62262124c2e10ff2002c170814d101a0922128c41b1159092611d83c90efe0c8c5cb82e10ff61ffc418848684770b843fe4225888e2e5c58188a682eb04245e4414d80b601ac005814d02ea0b943fc83b7044a104c24e8a6703321af2112c3c9076e0f8c191838d06a610c42238b9d0d5a1714214417582f62b6417081750152104c11d862d0b061c94279822481530edc5ce849d06b602a40b48177002a168211dc2e1049204c411d417b95b20edc58e85c50a7a150c0bd846b08d20d3441485070c7e01f6257807c82f712642ca858f0ae205ea124c3c907c60c8c5cb8905055a1d6a0bac3b7114a1d64098823b0826105c0ba423b87920f8c191843706a624120a6c00b00d6016c16f814d05c6092411d87f884932b641db8413173a05f423482870a8508ee1e4873d0daa111c5cb8b030ffd053616f87fc80b7217402d813397ae216c3f882e10e9a0634099405b90ba002c035885907920edc02d823b029a1fc211dc413082e299c42b414d90b20f241f18b97106a0c8c42f838d1606097c2d0405b90b2002c02d8834826712242238b97073103e642e84fb10c501ae0058133110e224442a888b09f603e44478afb06460ddc03587c881f3222c27d88390ae20ddc3e489db075605340e087f5053e0b84548875101a219bc09880f9072905364e984bf043e1a5a099c00b029a094409988a5115622a427d8afb0ff20c8c16f87cd00d70a0411089db049229d41d5806b06a60e3a099c251029a04cc1938381019e15b40c784fb108e07d45b7829f05be0afc3e982e704420b2c09882e104750c9e12883c9064e211c401857105c21d74166c2cd0b1d0c9e128814d02660c9c2b8832f07420f2420b832910190cbe2b883c9053e0d5c20b832e864f0c9c42187e307920b84581874b059b111c36a4133879222e445b884102660f9406887fd058f0b7c54887cf038208844e94135908204d42b38899058b042437d4251829a217442c886310c20f2427d8b7d038220d41d683e501a20b120a6c251059a0534455883d06fa229c2578517043e15c427d83550a962b84163437d89f615941aacb230b06228c2e28baa829b09440a684f3031e033c05081f5050713ec423414d80160944166828306aa0f2402d837d117e0534098880305c21d721bec37d101a0e862c185670da604243fb437d853e0d5c20d88af05c20534098875686af0f241f2858701a20704158405b963a15c456f80710b1e0bd417b8447076210c41a9805b07190d561668283172e0f2420b8571065f0ca4408832d82121fb2194c5c50b1e1fdc22382e10daa1d4a141c3c9064e0a0c42142ad86a60ab2193c5651646160c41f84170b8a20ea166c85910c60f241d6883507ca161c06881c1058b2a443f84251914a094445a85a306a60f24156cb03088e10c2128c5d30aca04d20baca671131029613c81bd02ea1d0203fc2e10eb1003628c83a10a2d002e005887510f20f24429800d1606111c36a807f0e9d003643e887f0aca13dc128400b801a) (ReplayFast.packedGroup 6 0xaa45b6415983de072410c412b83aa18d2059c3f9010702cc00388490dca21043f18159014a0bec41a874b107e020c3c3883d025603b420789d51076113450d412b907e020c41e818d0ac620e45e48a210b1a20ec2238195067e20dc095832b136906561ea8a89087a0d4c16f884509461a543e0412b90720cfc41b82490656207c279830b07d225d413e83e10256263a059c6e50fc618c43c380b3019b108c33440b382b21d2c41a800710921b9442087e3014a0bec059883903da104c2c08417032a20f40988a0d088e2e7419f88370656130c4af81c10296033406d82b083db20e40f6833f106e0cac30f89b5084220ea0f6c3b7174106ee20e8a6282e3104c51a415985c21f8a059c0b30fc5053e0768aec8167053c0038841050602940ac84130166057607686e48167212454d883d141a112c0598adb107d053e3f1814f107205c4170815d082e06565e488f1107505c60a782e1000e05742bf80a5109220e44238835107a1d2c1e4813104ce2a944218845086e0b2c2578b0682bb001c0acc54d1091053e1418840829b001c45d84fb118902ce424883d0ad620ea052cbc5109101fe0dd8238801b01bc0af400b80fe0292003c00d000e002c36987e316be04243fd844705ba088c1b982c280170b640064007801a001c00580b3084601fc16c87e30ae204d64df80a48167114400640a585e20aca03fc46b08890036052807f001a002c09a80b30fc61de417280e7140e1fdc11185670e4a160c3ff84f3160607d405884eb0b760fd2059c07f001a002c2e2803b016504d6052800d000e05343158025044608f45cb8134829b002c171807f001a1714059c42305921cf41ac87f0814b00343fe407f8da60036059807f001a053c005881705be03b40ac8571152207040ae8171014a06540a6826f168a226a052cad1014a14720cac657014a1e520b8c639014a1e2a0aec659014a1e5a0acc83f13aa06345cb84891062210a0a7c00b016603b432f88410ae20a7c548879903aa0724097c26502061802059c07f001a002c37d86e50d6615c437c818d0dce17b40a780a501a2283c0ac86f7025e241c5958745166d029614f8a91038207540e489dd04ca13042af407f80160294076807f000e0b842fb874b0e6a2a440e081d5039209940b8837c801b05740a7800700160b7c05980ed08462bb409e83f70aaa15741e9800d0152252c056817b8c020ac2059c5c50dce1bd437285711612163c37b84470165057600580a50076108c19740a585c21aa2006c1ed02f616442c780a50019001e0ae800702921f8a0aec2d9000f001c0ca800b06ee002c0ae8195000e0cbc194835509f60d5c3f18109001605740ca8329000e0d5411182c686af0d5c0768a9b071620fc41e826f152620ea1c5c0ed152207041c0c3f706fb0c8c261435781da18e43c58835064f0c9c548435585920d541ab83778cca200c334879e86af0cbc2e284fb06ae0d663f187f90fee15c409883cb167e10ca1abc0ed07e60fdc2ae8323170a0ac21aac6390fe219a43c5432f8bee1cd4334873c800f002c0ca815d0e021b4c37286a905be1b1c19786f9031a001a197c6e505be1b1c37385c505921bd437b83cb0daa205400343298cbe1bec3fe884101da2a443cc832783aa0724180c9dd07e50b261e78a9b0d16117c5b442c385b21cf20cac00b032a107c1618413058f002c16382c9060213cc0cd818f019e2dbc05880ed17ea2a440818b3486030c04004889e8603161c2c181c10ace1fdc166c0ed15210b2637082830b050b1e0ae88b90eb222b442087fd031a15c416f87cf05021224180830a832b0b0c209842b058e1b4c2b787010df613ec37c818d16260b7c24486c7088e06544eb42c782ba1aa2161c4130016108c37d870109f6171416140078502001c18542c380121bd215ac63700450a16142828b01310a6e04489ec851f11ac2c9415d85ba0572128c2f50d3103c6078861682bb0b843fe880309f60b8400586d3140e05743fb8223001108f600487f684471ef43fd416d85822a020b5c219149608520aec00b00760b8436940b18ab2064a050c21501620862030c5590aba057201dcbf70e26039c211819907ee127424b803b071601840b5407d89ee1e6a005c00b01421fd2005c07d01422034050807d00161ff416e8b9702da111c11183730e962dfc3ad4223907e2dfc457417189e613dc0b8875a82db2c0c5af8842829315c4177859080fb088c0b6800b00fa02840a483b704a21fdc11e877884a31084533423d882e2e5c3f1895b0ffd05263f9861f02921fda106c20d0a85088e05086d282db002c0b682d90fe90656299859705ce0c2a0b6c16d00160b643f1817582121b4a0b6c00b00fa0b643fb82d90ace105c5b7858281430b64005407d801601b616c87fc80b7117c3458bb10881002e036888b0016028403e84e50ea205b4444818d00b6027648387ec80db002c03689070016028403e806d02da1fb40ca8b97044602742b38175047902763a9809d053508f65cb856716460c9c279844702e212240c6875a8447196445781710a021e5a0cac00b014201f4036816d0fda22b43ac88990ffa0f1c2b38b1307c60f9459183ab064603442798841072a151412d8a9082db117c1db8b03173a2e944838429032a165429e8543163e0a24283406d801601f405082e100da))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc00884e903ee2ab2019c05f094e13cc266401180be129c56a400180be0004072805f006602d4000801109e6058c0cd81cd13ba1acc060c4fd0279000627980010a790046008833d0272056a000c05f09e602d40b180330002066c1db83bd076a05fc0a08c090592008c0e980c709920304149810b0131030602f8033000202d41de83b502fe0edc16484f302c630240cd814113ba008c060813d00aa042c0cd84f302a5030627983b503860ef40cd80c1035a0c6417241c3846a09c429f40c789e605040b1819b1812008c4ee8a7b05ca02fc09e8055018e042c0e141d389e605040b1819b1812008c05f8264835b06b4172417f80660edc02f8001075613cc05a8163033605fc19184cd09a604e42ac84ad14e206ac1fa417f8e6a1e3c1c1876a827313cc0b1819b099a15642a982a8816b13cc0ed807b00be076c09c805f000200cc0ed81d302fe076404084f3016a14fa0a9c21b013102d61da805f03b20b240cd84f3051220a40878227099a054c05a422782162a0a0bfc4f30a7e2e44279805f03b60a2414884d3006600040e982c902a62bac0cd83b50132043c05ac19b016a041c0bf86bd08521a9a0f0c4f3049d03ee25380fa83b713cc29e84f30a7e078412c8033076a066c0f0828700be00042798b9303b6073419284cf030a12120edc05f09e62a540e6819b0aea0d245c584a713f601041478a9d06220e942d782270a8a076c3678606844f255c02f41e180be13cc1768a4100be13cc13a84ab00420054176891b03c22a740198001044e2a543d082d90362110c123427589e614fc02f8033044e0bb4279828f095a0c940cd848504ea14f41de83b514c10bb60e98032844f066c1a48b8b0082089c00f83150cc22852113c4a709e62e4c14741db89e6129c0ed857705da066c1de822682a31b240a840d589e6133c31a80d4864b0dc40fe42d3895a07f424240d5833603520fcc8650832219a0edc57503f213a206bc8db0832234a019c05f0066076c06b82c989e605040cd829f03ae11ec26782b1095606ac0cb40d78da613cc02f81db0282066c16481631812035a164c05f03b60b1408487ed100a076c02f82c50ac61fd43fd810905921fda162c19b09e60a7614f8490851f13342e084ce84ff0fac2af424d820627820edc6b300be066c08181db15061de40ef863483b7017c01984f3099e1de40ed850e848f1e3c3cd879d17aa1e520adc19b09e6134c267833d150500ce02f82470066056c0eb86d282b7017c0ad86d2848f00cc359423b833613cc54186010999056e0ad80bf152107b64f084ab0d45056e0cd84f301f3134c1998a868067017c0cd84f300660ccc19d80f90282035a07cc19b00be00cc19980f9020627843bc40f9833613cc0818a868067017c0cd84f3099a00cc40980d48067017c27984cd033600cc06ac103150500ce084805f09e6134c06a842500020774019803d033613cc09681070536280c03e854081ab066c2798163066e0b4c26684ad09f901f61dd83b3013101b62b882f7051d017e003805f01aa1bea02fc0d500be01b403e819b019a1ff201dc2dd0075035627b80f90dfa03e403e806d00be13dc0cd80cd0ffd034e0f68716819f1c2c20b871880bf091c11d8247071e222c1628899082e0f1c32d865d117603e4466806d019e13cc3ac87fd053e0b7c3e78b9310fa0f941f180d101aa034c19282d90562056c42e81c10aa216fc14e824b049a1154229859d04fe017a162c24705890e3e07c88b5048f033c03680f909e613dc123889b111a105c1e3881f172621fa123c0f909ee135c07c84f7111a033c036875b0ffe0b7c3e881d310fe0cac5cf835314da091c453406d800e01b210bca0107b1070e414821680db070c45681c311760e640368109071e15940e18899089a2174174858c8733070c37d406d838601b21c7c1c301f20e3c43782d910590e3e0e180f91222243439582e91442042447c41c381f213dc46080f909ee22bc27b80f9019e16043ff82e103861d6a1c5c021002a07921bbcb2b074e0d2a03ec0f900f90dce25b851680fb01f43cc41bd837a14621a5c3cf129d0bb61a584e685970f3c2af42c9889a0f1c1fe426f8f4a10643d341ad85da29820d5c0f304dd03e616582c9019e03e42ba84f3035a13cc0d5435986ae0fcc1f8833109f90d5e1e889dd09fa0ce41fb43558966156425884fd07e50cbe1c6866d07210ca644c841711150bc63c984170f2106b627584e9096206b20d5c2df03550b2e07c8778859303e408486b2858723b416141d389e62e4a07cc0f902121b4c08481f509e6074c581840d09d50b0e1a18a628553213c1fa41d383ea15d427982a881f3033c16180f909e62fec0fa857503a50b1e38f84170e210b0e0fa857509e62c0c124c4e909d612c452240f983ea15d427980f905521b4a07cc24901f20b9c40287f714421fea078c0e701e105361e7814c85530a7c16c82bf1782061451485de849307d42ba84f30d2503e6081819b09e60922067c0cf031e0aa407c84fb0e010aa607c8103033613cc5b78249825609220a5c0c102950a0e22785be84df038c01141ed882e1c220adc4d507fd05360ad85e681f301b4137857d03da22dc07c814d05d22a920a8c0bf02a109be0cd84f3031e033c417872d0256040c124cb25032507b6279818f019e15d425780fa832b) (ReplayFast.packedGroup 6 0xada092c125007e17d4189849d09320d04094835b08b610a2013c2df05b207ec254802705620a84151840c804f07ec545803f03f612a417583f9004e0b7c17082d906260d041c2835f06ca06d4092849d093204a42148403073106d625483370cea145c0da822f04260f242d889e9093a12642108a50866f12a448083ff077107ee17583f905be0b64282833f03f60ac41f1838e85d70fe401382df05b20dcc31185050d420cdc19e8335177e0ac41f683970356157c1fe857905d60eba1b9c3f9004e07ec15880f301da0e5c0b581ff13b20dca0fdc2df05b2156c15083b917ce07ec10a43f985b22734041439781da0fbc09283f8814b0d142a98362804f029401342fb869e0fd20aec3430d9a2d041f040a583ae017a013c0b305be009c15882d90ab60a84151840e809f17a459c8394804f02cc20f815d10120b6417d82df05c2017c25d8a7b091e0cec19980a5085a036c01181a9072e2f244c6802712320494108813a804f009c0274397872e017c53d84f308261efa216c4a905f6068421688110cea0ee45f3813a883f0e5c0ae80ed019603cc071850502d627641d080b2883b04fc14b80b90729106651e841580ce0e820aec0b302ba0ac415182a10ab60b6416f840f8106103653d84ff091e24041e383b9006a0ffe5f3821282bb02cc16c815d010612a4247803f06820c4c28a43fd812e022c28b8297036a084a1cbc2d9072e020a1fccb3909390f761ee8b4911c10fae0eb848e87c712d41b1c64306c50f8625a851487bb23ac59d88e8849721fc3e8824b0eb50f665be84c30e72223a0ffc21d03fe08621ebcaa911810f1e2478b410a290836106853c810f024c04383c6869f156435089dc837b0d3c16a809703790f2e280891d095e15cc2d1401f803e0ed21e4c093010e0a5a062c477018a26ea1e3c29713090f062618aa9065623221dec681082e1a221dcc2330a2d0ed61b486ce800b1a84002436386c6146a11ac51f04690ece2e8843e85870d9c23641bb883a06ec2e582c287470e8c1e04003936625a44d389bd12aa000c4a243af826e14520b0c509099d051e0b081470dbe12721d6c7030ad21bf21d4c48f168216aa1d0c5170a3201a451e4399807e07321c7c03f06890e0e331864f0c72186c2fb86450cad07160f08582802b007c00a80f6809f013c2d381c486ef0ea41a6836108f10dbe54683b706de05f451d4375894a14a42b483fb09bd0dc6036857115b206b4159436f876e0d6c5ce42cf879e0b3c189844286972abc5928bc683bb15942b181dc8553001c40242498ae207d45818501049102ce42287e305be02cc06a82a901921e1a059c6e501661f8c3c3863105a5059e0b3807907721272192c5670832160a0edc9cb01da076a188c7d7082e1f6a17cc8df082e23f212bc4a704ad0bb63fb84170fe90b4e31081d70ab605ba0edc33701960a3c0ed83f4859f0f3c5e58b2a8593129c16742c58bb6134a15bc335177d0aa642187c105f2211a139c007112507fe13981fe853b075c18e40cb951e272c06589a8850f006414341818aae060205bc0b711dd0a4e00388ba851f0f445a8428986ea03ba143c0130ce109fe3b086290ec509ee37484170dd509d603b803f0e8503fe1a5836d012a03fc1bb41818aba060434540c9939a0322138c55f0b960fb40cb426f86860fda064c0070166032414f857503ea0afc0c2826f05b22a44514811b042509be095857503ea040c14f82bf04ca2c9459a831b09e10996047827a84b3228420b8892819302cc0038271053e15d40fa82bf030a035412c80c90226156405f826f0a99096616c829f0aea07d415f818514522f0417f8259011e0992138c0d505b20a7c2ba81f5057e06145148bc105fe023c12c81c104ca032424f84bf0e5d09be20983f30d79099614f810d07ae2cd212cca910b4a084a115c3d1035507c60f8822a84af15b4131424f8796113c36a422b845606fa0dbc1b70e39091e46e841711f508d6290891081af035c20d88f6844f01bc098892483c315940f0421b8c4a112c47941dd91ca106c48740d581aa086c000819b09e607740eb84cf0ab61244372421b81aa000402f41e18ace21320eec0010f0d076e1e989e08303117c0c0404b809621ca0c0c1810b2505564ee8618821712742d9849681ab00043f1405f85b2020a000c05f02aa0354085800083a706b42b8806d08460aca0adc4c904fd055606a805f09e6000414f81d7058a0ac4170847b007e03ee05f80f68003000407d815502b503ee00080d500be13cc2b880fa839b030c07b41c3894e13a206ac77901aa066c000805f0ae2073c0ef829f0476007c12686b281ab1de402f80d50d6505560cd84f30a7a055429f41ad85ea01c2085c1d71522042c16483ef0209042e0eb810a82ff27741f8415387a6054a008c71306dd000602f801102fe000427c86fd058a1ffa000c05f000200440cd84f310060a74380417f8022078402f41638e2a1c3a0adc80309f21ffa0a9c1d90396008a09cc9dd0181049e0938494802300040088b2e821713cc26940cb895612b40d540c7817e044c049818505a500ce12b826e8023017c27984a7099a15d400883110b960adc2d7401189e6017c00884a7099e07740e6819b0046032c5e3401180220a7c02f8575033613cc52681cf103200cc05ac0cb0c01004602f84a70aea)) (q (ReplayFast.packedGroup 6 0x28f410d81ef037e08bc052810700f902962a1813f014a0e5210ec01b068a040210dca3d06c6008a0c4c00705b200c402f829f15220b8409580ed01b60624466821d004212dc10d836b0a29086e000851508fe086a10ec2d900be2a44170812b01da036c0ee83a08437049c10ac7ed0b05049e093849883bb23d45f283ca8313202c51e81310aaa253c1b48367004607bc59681071052084a0bfcb67031210fa050c5431672084a018c0c900be00c41498413014205fc1e683f3055e07720fcc01b09722bfa0eec3cd07e6038c079829f15fe0fc420c831707fe12e20bfc0a10bda00c40bf81c903aa27741498413055e0fca0d9c08d022505fe050805f00622a4407983ff0bda017c149841300620b840508a9105b203cc07181b3000e05fc282874507f20e5c0f9821d07920a5c528882a83670f3c55186cf07fe2d020b1c0e301e6008c2e5817e8143017c01882e10526104c000829f02560b6407682b1153607040e4881707ee0fcc19183150aaa15641e9866703662d04033808d0a3602841328481057e0164096896f092a0eac261869b0d3a08d429a40a188260fcc54d8555078a163c22380530c8217fc36a868c80a7104c1c04031819200c2025c29f057e2a4416c8a29079500c616c82e10062001c02f80010096014c0e0816301421cba0b1cb7d097e128439840d786c212e457e40a1883e1caa029c05f00020a4c003804b00a615dc0188413053e2a4433a80150972157c0b1809d88120122029c2d90141012e16c805f0212017c00082930062001c10a804b038207e2025c05f00020a4c018800705c2027410a80d70256104c14f8a9103ba034411c8b8304b2012c0b380530103224420b889e80a71484565899c809709645c18505042a0204025833f00a614844ca89c313562524121837b0f8d085612382f9071e0b0420b88f880a7085425184a113b61f7a025c8cd00a6012c10d852906ea13642c5421b921209fc481824f10e1012e489890b11d6012c41288ca842b085429a83dd0a42149c4a188c6842b276c188409d8062027402f810905260704000832903f32df45c1409d80be001c084803102560b84149829f1522036c0ee809d010a023c14b8b2d0a0a08720eec1ef16e206de1e48be9145212140df409d84c2008c367836106a60ca40008b8304b22bec57a85210cf9014e46488ff0c3e238a027c57105ea2892018c2d900be0a4c04e805301420a7c01881c903aa001408684188063017c0008293013a014c050841315220b840b1810d01ee043c4158447036e00fc0188505009e07cc10c41b7836e1ccc2df86ee836f06dc2df88e70de106de39787050e22064619584ee831b1024415416382c611f431381dd13ae149c3888b230e510286163827b036e2ed4067405380a607240e080a100be04ac04e82930826000408481030832035c35083b9166a024c04b8363090212541d58191048e0be41c7818c83232aa40c683c111c5063629c89db06060c443ee856b0fb1014e02f812b1522036c20c818d077207bc2828219042a014c0da40d7919a035c0fc88d105d2099c10d858c831b07cc5f38b708143017c050812b05c2040c20c86a1039209841da8b348143017c04e810905c204ac1498413053e2a4406d84190d4204c42aa86cf06ca0d9c1b4802303de06fc11787ed0a0a026c23080a08263098c0f78191037d027604e82930826017c17084210d7a04c40368465105504c62b8816308fa0a042f880710b1e0b9c223830b031a1c1c39086ed0262209a210c5711612241c403409d8526017c095809d084207242b8829f020610541b9442182560a7c54880db021215c420a8a3d06e6157c01089ee883719fc20b868687972cb41094373947a008c5868514813b0b84035809c8527032402f8001083607041b9805f0526106c0e083ca883f0e3c396441b80be0a4c0038001152203b4206404f809e107410e440f87c612e4011855f07da0402206c5830a9a15943994403919a160a1ffc1ef07f314140b543e386622c3430a43cb8002205c1e5412f8ae204ba1e5c52f0b06159c2b288f886bf0d7c2c1429385c20a4a1c7cbb50a4e275c3e243738a5e160c2b2872a86bf15942b3871885270324149805f00022c042c1872b0a8e152425f81c1152203441f2870a85270b64064829300be04241a8c8cd066f00042c1429381920a4a16ac4af13250a4e2c282d50526017c0008b010b06151c2a48567066e070425f85c511f10cde54880d107ca1714467429380be000414f8b010b06151c2a481a701a20ac40e084bf0525069e1f2875f11aa21a40d388d685ab017c48380011602160c2a3856711f218cc46742c187ba275c3e187d5176a1f5a0c0c181061a2c24158855504da1a2a0fcc1f9082e106c43542a1882620440ffc2c112a5036634883f281070edc1ca848b02ed009e01382d90106036408d82af004e0a8402f8503028207fa15bc503123506f616a83e10379020e15b808281b3009c06c805f056f075c0b7855b0561036601382a1055e0adc01f805f0a06050406c42eb802a0e3a15bc02705b20abc18e80828547104c531874485430b6416f8027079602ca0fdc17d033e12720dacbe7052d05fe079817e804f06d416c808303ae009c05941b585b2020c0eb848f016500ae0158350814b290c052833e822b061c08a4129867a) (q (ReplayFast.packedGroup 6 0x5454882e105b215c401884d10b220bdc0b28321008e04ac06d8026808f007c00281d7002a0b640188a910ae20a7c027829d0b220bdc0b28321101e134406882e10002017c03982b907960a5c4f480b904522044023407380021af41af405f895601561c181aa8063005414f80050ae2172c0eb8a91007e007c16c82e10682172c01f80e307da03fc2af802787062a0a00fc00503ae0054548829f05c20b644cd83eb095229f401f801f01960ccc01385610ae215dc01880db043607bc0df811b045e07bc0008213036a27a405c85cd14a2126410a40318cea0ee404982fc804f00fc2af81cd0186086c0f78109079606fc1ef81b504a602e4505401f83ae2a441f5803f05c20b6400f80ed01b620840ee83a8803f0a7c0eb8a9107d612a41388571007e29f44cd82e10416007c19a81ab075e022c02a83fc802b0b8400280b313360fac00a833306762efc254802700622de42b784090b1d00c6059800507d6005419d899b00620ccc5df8a9701b6009c02f860b0222046c08a859480bf02cc00281d714f613cc20981c480630014059899b07d60054199833b177e075c0658a7b09e612a401382b1073215bc35e856f0389005616c80148043172c0ab4015800a02cc25483eb004e0b8400a89070a2a11cc09b4015800a075c0598a7d09520fac4cd8027002a04a419a82b101da0fbc01082ad006200d604d8095105500c623f8514804302cc0f08a7b09e61d142c14015816600140eb83eb104227ec53e84a9078e00d40438116800b032416c800500be0a7c018809d01060054010801903f1008640b82e10aee0a7c03e80f301c601cc59c802100462cd40f780d302b101ce03e80e301e601cc1708577053e0294010c021015102962bb829f004607bc14982be80fb0a3c066407385c215dc14f81ad08e6080c4838217169e0264414807d07220e342f480730662008c59a8208802b0b84041809d000a017c05280b70aee0a7c00a8a91019a033c0ea8b0f0b96183a00ac0150cea0bac06b810d0e8600dc07b40cf8aee0a7c0668b0f065d03365488217166902de007821c814b017c08480838062027402f808305c2029420980b7076e2b64546817d019a033c0cf40b788260b8414f874501da2a441f983270aaa25bc0968059057e001c13240a981e6038c207408380620274002805f014a104c3f68a8d015202dc0cc819d025601e404140a985c201ac05440d38a76084a067c2910481027602f829f013a001c0678577079a205c06f80d308260fcc2f6841302c6252c15140df8aee06ea069c0010a9a160c2b288c0819f029402f809d0826034c00285ed0df6000406781c903aa277406f40cf814a017c04e841301a6001437d8001019e155406fc3f1064613bc57d88bc819f017c04e8a9101c6029420980d3053e033c5b640d3825603b41f983d104dd033e209805f03de0a7c54885ed02c5028e000835e813b017c0518005013a0704084800107b21bea05bc6cb019e09ec38682c701a614a41108510814b017c0038350813b001c02f8a9105c2001400080a30aee012c0f78109002a12e45e6840d0826027440840a3800a001c02f8001119a02940518188814b2334201832904b22eac5c180b706ea2f5443b40a380be00141708007119a028400080a3014a0ca412c8b83016e15a413b844706a6111406f40b790fe2ac444640a5866e017a051c0a500bd02860008214808f160c2a48565034d001616c8047000e00c402f80a301420012051c0b70146011c0ea81c9023e052c071813e829706cc10d413f808e028c0e481d5023e0d3c01880b707e610ac1db820c816f011c0e481d5016e017c0038047027e047c002c1d503920a7c2bb8005057e12d40868265166902de15782fb06861b3405b413f808e0814100853f0061047e13080a3808e07540e480070062017c05182d90142040c10d86a1018b099424240a380be042402381d50392028c076815d05f502de1c383e0814b000436e40a380be011c0ea80a302060e82051c05f008e0b8400388cd0382000410f8583065212fc250824a81430804102853e808f001c018805f053e2a4417080a5016e011c2bb80a101e6038c1f18415023d02862bb82e105b22a4433a804b03ba07cc28c82070776043c2ea4047816e029402f829f05c20b645488007006209fc07980e3036606f400f821b147a052c0d481ef032a05ac0508291027e14ec108839507de07ec0d084770e8a0aec02383050189011e4bd895912da24544bf897713020e740518046816f029402f8a91053e001c0008281016e03cc1e68aff096a10342098a48816f017c1408577014a0b8416c8a91000e00c433a801503ba012c05b81868527043c02e41878a320dac10340b7858602da025c29f05c228c402540b7958a0f540f9820702fe06c4202810f087e2f7c41480b7054204ea00fca9101c603cc51e829f05c20b641e7801f035607bc0df822f030d0a0602f8a9104fe038c0798007014a06cc51e829f00020a4c01081ef12e615541408a48830f05fc2ee818703622caa149c05f152209fc07180f3000e02940d98a3d00020d3c011851506260fc4140c413080509fe052826180be001c0008234848f15640d885fd087d08d646686bd0b05081e2a182070a79062635e8336814b017c548829f05c20b64018812b01da036c0848189043a) (ReplayFast.packedGroup 6 0x12414f801b002a073c0ef8571012a06b408180b9020e0084159806b06e20e0a010c049012a0a7c2b8801b0a56041c00a8103028a077c0e780b90242008422f8ba500b5008604a80490ae20a7c002801b002a104c018852b039e077c081823b020e051405c8021006a096c1348393001201543b740358ae214ac083858f05ae150a018c049012a0a7c2b8801503be006c08181cf0172074c0a780ca802b006c04a8031006a012454880db01da18d42b8829f000a047400a804703d6015c54181bf04c500560248571053e00140138a83095a005402bc06317da1a140544031809202540838a91003606b42b8811d0566017c1b88ac90705006e024809502120b7c003808900ae0164024803103ee15c404a801b00e201ac14f881903be095c1e2819b12de01e4212812c80af00140448057009202542b88031003601c403581c1006603542c184ed00e5015e024829f0062015c348881880af001428584f3009215c404a80310112006c038806b053e001440c81df078a1924212808512de015c096807981a20322038c00501da147403c8a9880370b7c00d803580920e7c038401b80360abc044401b8062006c024809501120a7c2b88103006a001c2538021099900d600d8049011200c42b88005006a006400781c30b5900d60248095053e0224018801b0ae2040c2748559096618041fa401b811200c4024829f000a00d40698019001e006c40c85ac81a70014285803100920a7c04a8571020602244f0831b16b900d604a8005011200c401a8019001e2ba42d680cb83b60e0a01ac005009202540448035049a142a064c68507ca160c2b38678811302540188049152203b414f863501b60b7c00385711032129c01384d10112299403581eb10121c8c12b40318062012408480948063001c0188049053e02540838571000a032450c8a1703be023c04b81030b2e2784541825d07b6157a064c049012a00c40028a910c6a036c0b080b383722a0c04781fc8063001c04a80b302320474076800505be0a54064805f006200cc06a89b30612260a064c0050092025416f8571053e02cc0768103019200840188a5b165e1dac3cf834713ad03260028049012a0b7c14a8571053e02cc07480ed057e0bd408180270ab22a0c3a38509013502ce00380b30092025414f800505be0a545488571057e0bd455a8107020605140e781df019601ac06484250052033e54182628053018c0cd86850051032602480cb053e15c454881cf03be01ac059800509e6131c13186850191032e024829f0ae202540818a91039e077c05c80b3000a008428480ca819b00cc06440cb9522077c0e782df000a079c5418101070503262c185670aca1ed2010c4c9004102e64cd83728167012416f8a910ae20a7c00280b3059614742648a988167001c0028049012a2a4416f8035049a076c4cd8382815324bc187409b8336018c04d40a5821a07b204fc4a70732134204ec4a90732123a04dc23f061d006e00b801b07bd00a64d98955134e25a40148944812b00143594089960610e42d1408781b603a401140838ede18a43b6407d8d5e1b0c35a8ad30d7501e656884a702520b2a039c7bb064a1eca025c3130095011e099804680bf2b5c186818104da192434540558f5e1cdc3db87a3044e1e32017c02f02d204b2024c0050f0d011e2548bd11516011c1b3804880972e241b6404981120efc5f04047956a2f4c1194037839e077c0aa403594b20e2a018c0050a11009e01084d0803f15542a984d1129e20845a04015846627d4049809704ba165a002c2df019200140eb801515220b64170801f004e032c01a8031053a11ec26881010ab2154c2558047129e012c1ae81f3014e05fc0d880bf087e2a0c31a8037048e28bc1ca8bdf078600fe408813a806300d400281d7004e032c00f8015053e0b8416c8a91000200fc01880db0212015428185f305a62e4c03c806712de012202ac333007e000402780550ab203845414055807e000402783510fda096404080550aaa04c403280690836110422388e680ab00fc070894f00460e2409281ef036e084a027c8cd0b062e0c5d58259010214844eb8589089e1f2a018c005004e075c0188014806b00140eb80270196005414f82e1152215c40278035053a203c20e8591013e0f2a023c743006e171c03c838d01162d8201ac015003e00140eb82d9053e15c40f5802701962a441708001007e00d402385030be60b4c03c8ad912de0424024c0650d0a10944b48991134e25144c182430b91011e00281d7002a2a44000801f004e0b6414f857103d600d406d8333007e0c8c02780cb01a2042402384c51506018c0428297047e18745d783e8808f15c42af83df00d620246028022806b075c018ca91007e032c17080fa804f007c002801503ae0b8416c8a91004e13444078559095600c409580db004603841c14031800a075c00a82d9003e009c40784d100622a441708035000208d4206841310221bfc0248447075900d625580ff00a9009e00f800503ae00540188a91053e009c076803f0002299415b85610aee08542c18b8304b202042908acb082612542238588804f00140eb801515220b84105800503ae0054548803f003e0b64018829f05c20cd407183ef01fe009c000816f15fe00d43a2840c806b00d452883a303f500c600f800503ae)))) (q (q (ReplayFast.packedGroup 6 0xd6000803384460034015c1c10a5d001e25d8006804f0edc5ba8b928047252c0f4401f96fa2002006c023003e0014015800d004e2a4435f87b301a20b34018c6290f51008e011801e8057007c0118005001a009c08486be80470014013800d0f11007e01387fd001b007c00680050f1d007e3f9800d803e022c000800d0046001400a82cd021200cc044854d0f59008e00f808b0002009c01182230041008e0068109011500862a682a8801b007c04586d3000a2a4435282df01a210ec00686ae803f022c010801f0046009c00382cd1009007e010808b0002008c0158779002a04243d6801f011100ae0108027000a0aa2011c02100521b4a010c035011600841668a9101a20b7c16c800500021abc35286b100de0ba40af818b010500860458035152203440028001004e1534209802300420424033828915f500860458a9101a20b7c16c80050d6200843b2807c804700d404582d915220a7c2c2804d0c6a036c01584af15d20d2c0238023063e168a015c08b006a0134084800105b20014013854d08260cfc283802b00620a244e085bf09de0fec3da404d811600d454880d1053e00140268575095e157c1e286b706560f9a026c08b00021b040c886b6806b1de404580010a9a104c04e809f004e017c3698035009a04241738a0d088e05b43fb856b0ff100d600080350a9a158c40087ff06ea1fda02fc08b00021534209809d013e017c05986d2813b022c000809f013a1b5c5588800813f1de4045809f01721b4c05e80010a9a104c15287ff0c5613bc19183f107ee15641e880a909f902f62ba81f502120b5205cc09f0da6022c01380010a9a104c0ff80b382121fc43fc873d049e1fda04fc08b0da60276000810905da153204dc57103ea0b52045c787000a1f8a044c32b013501862a68061013609ca041ca0d02e21532030c4bb00c101b6259806c8023281c008405589660152040c3d1060d01b615581f080cf1edc31487aa80c30cac139403190aa105c42b4027804e00c400d85cf0ef101660458060804f009c041404b8076019a013c01b0102009c503807301aa00ec025402780361b4c01880270036035408480648097088c2c140278096020400d842300da016402f88011006009c3f9405980620524025806d003600c4040803501aa01cc4008803100a01641818aa480db02044cd848f066a0cf409c8031080e29ec0258509003612a405980a905c9019e3be83250f01019611180788097006c01881090096088c044404b80620204084801b01aa108c025806500ce02742b881ad00da1824159409d817a01e2033c0e505c9019604f82e4809702042118031009615c408381348097006c01880810212012c05c833d066a0274211807301aa160c05e8503028204e4083806500ce024429f8481063209f424b82e714fd02f603987830efa1e141ba879a81730cf419a809d15a20cf419a80bd02722a0c05c404b863a13442ac83f10846012a05ec143059d02e615282cf05960b4415e81be806b042401a40b383de05ca054c1ef0d55027e2478335067a266c09c822d17a102764cd813904622f4204dc81d0b05022603980d50b050206040808380361b4a040c01b00620354084807f80e601c203cc58300e7159c2b2881a80e30bb42c1406b90da0fc202fc95315362a8c18980fe80b70cd41f840598a4214da02bcba7025901561538722809f15d44fe8239046e01fc04b837f08160182025c4d1018e09aa01acadb11da043407a403180361f8a013c7f913f21ffa00dc2df05c200540028049053e00c400d8575094e2e2c14a8035152218d406d82d909a220642e58047010e0a645a0899b04ca0424013811d02321104223813b077a02045c185630e35011e0fb872310da041c5424035809200c400d8575013e2a4200fc015000a1eb420b87b88037012400a801b09a2025425684ab000a2a4431a80db010e02cc062401b85b2006c024803101aa011c0278a910a9a104c00f81090fda0464546401f81aa0124018803500360014023804f1522153406880db0c6a0a7c575819714ca012c0848315003e060c5d580830f160a0c02a404f81aa00c402480350036013c02b84130d7a204448f836e80af1534023404f84162a4200dc2d9006200142848287006a012400a80d50472015c0b083330ab2006c5488109010e0384027401b8062011c002850900920a5406a854d0d7a043400d80f880af0a54575823f0eea1da43b98bb50ee100d60028a7b0a12011c25480310092035401a833b00ae01645488be10a9a104c1968127151a059c0ce8245072101660248563006203542c186bd0aee02745484057870a2a2a023c015000a1e8201ac049095200c428a899f152100c602482cd012900a600a80050d89008635b86290d71006e033809a802b0b8416c80950092042400d801506f2001a00ac2df000e012404a8015020600840188047055e012404a829f0ae2077c0e780cf12de00145f6801b006a041c0a281ad156a00a408080bd025900a60e780490ae20a7c00284cb00521802023c0490ae20a7c08e842502b62a62018c02100920a7c00a81cf03be15c404a8103047600c401a8005019900a65f68028806b073c0ef800501da0fcc4ee808512de291c0964031809215c414f809503be040c0e780b9023a109414f81cf03be076c1c1812e8043) (ReplayFast.packedGroup 6 0x42ba8003057e041c17f80970aea0014285825f09d5000e006800b00220a7c00282df05620b642fc88f500720ae400282df053e0ac431d82e105b2041c0a28007052a142c0c780028023003400282df053e0ac416c8001002601041fb8413031e009a005c007001a001435f4001801a0b84000800d055e003400d801e8003003400f829f0562002c00881cf03be00a40028001003b0bc40134011801a0a7c00f82b103be073c00e83010d7a004200ec4130145002e015800d003e002c01287ed003a1584050401d801a0a7c1588005020627840ef8a83020e0b7c0178015039e0b640bd8b0d099a0e4c284802d057e00745e08a5700b900b650c8a17014e0a6c09d402b801a007c00580250849009e0138582804b0a7c1588a590499002e006801f004a201c213829f05620b7c002800b084e201c0d082bb027628b412d811302a21a92005c005053e0ac400584c7034210ec00089828017001414f800b0561009614f80370561002e5e1800a8007009c36e83290005008e06880310f65007e0068005000e1e62006c6d302121de401185cf004a1b4c006803b00f9003601186d3004a007c00681d9039600a4176802a8053108c09c89dd00b5007e01186d3000200942e7807300e2108c00f40258ef205d40128571004614b4026402582ea01aa011c0070ff9008601e82c4803f02040828153128d007614f8c008033156414f810f08020632009c5750bf20afc2ba863b071616dc592818500ee0bfa007c5750025002e5b68a170126044a003c00b0bda002c0078019000e12ec00e81e50c120b8416680b70019007600580050c55004601680288017002c04a8010802702fc5b640118da6002e084800b000a0044178800b004e0cda008c00b01da0b340e08027000200d2005c00b05da000425d802080171de400980110016001c00e842303a60edc5468b9d02fa06740bb83a709020464576401d809a004c00580010a02092400f84131571004e3bc80070022002c019842306b207bc00984231006027425d83f110da0b9c3ff82670551004e211835903de007400980810aea00940378355004601dc08383b1008606bc1078045025a1cfc28b835b0929011621181190939010e17981ef0aea004c02c8a6b042602bc24e4033844600ae000823c80470f3c02f8023074a0bcc27e4023879e017c31b82a506950046000804b00160044000802300760192011c5010162064c08184b301e100463bc803b0446000403c80070016000401580e7051e004419c81030c2e2c9420380550822041c01182dd009d008e02a82790152026c17f400b8002002c01182e1000a00340e084bb01de130a011c00b000212ec17680610fe5002e00384bb0066108c0058005059a03b45a383f68017001c019803b05ca003421184bb00460fc41fb8aa30aaa0f4427e8107035e046424e84970086002c5ca40438076108c25d8007001a008c55183f703820b940008043028e0c6417382ef01060f5a021c00700760b9425d800d03c6070421180010aea256c0a6810709860c8c1fb8119021500ce0008033004e0b3407681c1006b014c2c14033809a00043bc8223006600ac00680e70a0207d410c812301b100ce3bc8007000200cc044806500220c8c1128042802307d42ba80e700220fdc2ac83d10242041c09180770d1e02ac1094027802a001403a400785be001a00fc575003d001e00386d2804b15d4211801f86aa13a40fb8358800f1de408482e300a2009400084bb004e01b401381f5003e001c0228193011a023c16d82ff0909009e0138056804b00943bc801f00f60b8c3bc84bb011600d4031806907220eac40182a909ea1ffa01ac08b000200d41768007157100d603381d10069019e00f80670846020409c81ef038e086404c809d8646200c5a687fe8133046c1fb408b801a07044018aa10ffd019e01280518002001c033403580a200d2044c223013901fe00b81b2803f0b7c00f40758ac6159c3dc401f8ef200941718005003e1b4a016c0010a99007e00280010976007c03f802d00ae01b605b806d05da2ae2036c1070cf609441d88099050a01d405d4057800a01b2016c07f03ea040c2808005003e000401988090112022c04f828b0422041c0d18057005a03f416d8a29028a21b41d98274813f007c00282ed00fe000428080330976202404e81f50aea040c1098051164a13c44f281790bc20e3204ec0010055022e03f81f50aea0b52044c07f03ea041c081895b028a0004002801f0066026c176802b0112084c145828503462afc02b802d04ea03f2044c051164a2d6c1bb8b0280ff00140398001003e01c203ec00100fd01b6000800d03820bb4297401f800a007c2ba81f5004e001c035842301020114046808f01220b6c17f834d090a13c2022c423010207d42ba810306aa0114037807716420a9403683570abd01de04b839a80df07d4208886d054e0302035c00100cf088c55c405f879e0d8417984fd0569009e0fa8005000212ec01380330846017c046808f05b602b417f806a80bf00340e881c7038200044ee837d07e1009e00681c1000a00045be809b1001007e25d8505003e009c002804d80e6010e1118336806b01dc07583390085007e25d8505051a0014000800d0382071c0e8803508460b6c0ff801f08460d3c12a813d07e203745ee80ad0d05)) (q (ReplayFast.packedGroup 3 0x1fc16484a71032100400c81a5007d003614f800500020244047808d010a005c58285dd002a0992005c5eb0001000e00080070bdd0006006801f0002029400d4001800215d400f800d053e000c5c58349039e02d440c4003801a0054000800d053e003c00188190016129c14f81cf05b2011a005c00d000215d4001800b001e0a7c04385cb055e0014162400f801a0a7c000800b001e000c0fb84a70aea2064061822b00220b84002802101ed00461708398801700042ba8003001a0a7c15884a70abe077c0e789dd000a2f0c0bd84cd09e60072001c007001a0014005800301da008a001c00d002a003414f800b05b2) (q (ReplayFast.packedGroup 1 0x22003c00b000a000400380030c260b7c4cd82e105b22b44065400b8c560002001c00b05c20004042808d0006002c16f800517da003400a8265053e) (ReplayFast.packedGroup 0 0x180010fc5000e024800180060424000800b000a18440cd800705e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19207 : (runProg 6 (evenMask 217) (s19207,get4 s19207 0) p19207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h54 h60 h61 h64 h75 h94 h96 h100 h119 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s19207 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5359 u26 26) u36 36) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,Z997,(R u75 Z2219 75),Z4108⟩,⟨⟨Z298,(R (R Z5659 u36 36) u100 100),Z298,Z298⟩,(R u32 Z1197 32),Z2453,Z4588⟩,⟨⟨(R u75 Z520 75),Z5810,(R u75 Z520 75),(R u75 Z520 75)⟩,Z1605,Z2699,(R (R (R Z4846 u12 12) u36 36) u100 100)⟩,⟨⟨(R u71 Z745 71),Z7483,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R u60 (R u28 Z3091 28) 60),(R (R Z5081 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5391 u26 26),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,Z2275,Z4228⟩,⟨⟨(R u7 Z340 7),(R (R Z5679 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1270 121),(R u57 Z2509 57),Z4712⟩,⟨⟨(R u75 Z579 75),Z6917,(R u75 Z579 75),(R u75 Z579 75)⟩,(R u65 Z1704 65),Z2827,(R Z4876 u12 12)⟩,⟨⟨(R Z807 u96 96),Z7641,(R Z807 u96 96),(R Z807 u96 96)⟩,(R u71 Z2010 71),Z3326,(R (R (R Z5137 u20 20) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5448 u27 27) u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1079,(R (R Z2345 u110 110) u125 125),Z4400⟩,⟨⟨(R u65 Z418 65),(R (R Z5701 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1447,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4763 u12 12) u20 20)⟩,⟨⟨Z641,Z7005,Z641,Z641⟩,(R Z1760 u100 100),(R (R Z2927 u118 118) u119 119),(R Z4945 u26 26)⟩,⟨⟨Z864,Z7801,Z864,Z864⟩,(R Z2079 u100 100),Z3470,(R (R (R Z5210 u27 27) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5528 u36 36) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1125 u118 118),Z2431,(R (R Z4496 u36 36) u100 100)⟩,⟨⟨Z473,Z5779,Z473,Z473⟩,(R u126 (R u94 Z1545 94) 126),Z2643,(R (R Z4795 u12 12) u26 26)⟩,⟨⟨Z679,Z7366,Z679,Z679⟩,Z1902,Z3018,Z5017⟩,⟨Z911,Z2145,Z3824,(R (R Z5313 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5367 u26 26),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1006,(R u75 Z2228 75),(R (R Z4128 u20 20) u26 26)⟩,⟨⟨(R u71 Z321 71),(R (R Z5665 u36 36) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1215,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4620⟩,⟨⟨(R u75 Z529 75),Z5832,(R u75 Z529 75),(R u75 Z529 75)⟩,(R u32 (R u28 Z1623 28) 32),(R (R Z2717 u100 100) u124 124),(R Z4862 u12 12)⟩,⟨⟨(R u71 Z751 71),Z7518,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1957,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z5096 u20 20) u27 27)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5398 u26 26),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1046,(R (R Z2292 u100 100) u124 124),(R (R Z4256 u26 26) u27 27)⟩,⟨⟨(R u71 Z362 71),(R (R Z5683 u36 36) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1277 121),(R u121 Z2538 121),(R (R (R Z4739 u12 12) u36 36) u100 100)⟩,⟨⟨Z587,Z6930,Z587,Z587⟩,Z1720,Z2836,(R Z4888 u12 12)⟩,⟨⟨Z811,(R Z7684 u119 119),Z811,Z811⟩,(R u71 Z2021 71),Z3373,(R Z5151 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5453 u27 27) u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1100 u30 30) u54 54) u150 150),Z2402,Z4420⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z5744,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),Z2596,(R Z4774 u12 12)⟩,⟨⟨Z649,(R Z7036 u119 119),Z649,Z649⟩,(R Z1787 u36 36),(R u57 Z2940 57),(R Z4951 u26 26)⟩,⟨⟨Z892,Z7837,Z892,Z892⟩,(R u57 Z2089 57),Z3505,(R (R Z5248 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5546,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u7 Z1143 7),Z2435,Z4516⟩,⟨⟨Z480,Z5785,Z480,Z480⟩,(R u32 Z1557 32),(R Z2661 u119 119),(R Z4816 u12 12)⟩,⟨⟨(R u94 Z692 94),Z7393,(R u94 Z692 94),(R u94 Z692 94)⟩,Z1914,(R u57 Z3029 57),(R Z5059 u20 20)⟩,⟨Z915,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3868,(R (R Z5319 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5377 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1015,Z2236,(R Z4156 u20 20)⟩,⟨⟨(R u71 Z326 71),(R (R Z5669 u36 36) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1227,Z2487,Z4648⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z5856,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,(R u65 Z1689 65),(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4867 u12 12)⟩,⟨⟨Z785,Z7562,Z785,Z785⟩,(R (R Z1974 u110 110) u118 118),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z5128 u20 20) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5407 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1067,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z4324 u27 27) u36 36) u100 100)⟩,⟨⟨(R u71 Z366 71),(R (R Z5689 u36 36) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1338 u92 92) u122 122),(R u121 Z2547 121),(R (R Z4754 u12 12) u20 20)⟩,⟨⟨Z609,Z6957,Z609,Z609⟩,Z1743,Z2884,(R Z4894 u12 12)⟩,⟨⟨(R u65 Z845 65),Z7727,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2058,Z3382,(R Z5158 u20 20)⟩⟩,⟨⟨⟨Z181,(R Z5502 u27 27),Z181,Z181⟩,(R u94 Z1104 94),Z2415,(R (R Z4473 u36 36) u100 100)⟩,⟨⟨Z440,Z5758,Z440,Z440⟩,(R u94 Z1481 94),(R (R Z2611 u118 118) u122 122),(R (R Z4785 u12 12) u26 26)⟩,⟨⟨Z653,Z7141,Z653,Z653⟩,(R (R Z1816 u67 67) u100 100),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z4992 u36 36) u100 100)⟩,⟨⟨Z902,(R Z7851 u119 119),Z902,Z902⟩,(R u121 Z2117 121),Z3611,(R (R Z5253 u36 36) u100 100)⟩⟩,⟨⟨⟨Z268,Z5581,Z268,Z268⟩,(R u71 Z1158 71),Z2441,Z4536⟩,⟨⟨Z484,Z5795,Z484,Z484⟩,Z1594,(R Z2665 u119 119),(R Z4823 u12 12)⟩,⟨⟨(R u7 Z719 7),Z7430,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1922,(R u121 Z3057 121),(R Z5068 u20 20)⟩,⟨Z947,(R (R Z2183 u110 110) u122 122),Z4056,(R (R (R Z5328 u26 26) u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5384 u26 26),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1020 u92 92),(R u60 Z2248 60),Z4200⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5674 u36 36) u100 100),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,(R Z1233 u96 96),(R (R Z2504 u110 110) u128 128),Z4672⟩,⟨⟨(R u75 Z573 75),Z6852,(R u75 Z573 75),(R u75 Z573 75)⟩,(R u65 Z1698 65),(R (R (R Z2769 u118 118) u119 119) u125 125),(R Z4871 u12 12)⟩,⟨⟨Z797,Z7612,Z797,Z797⟩,(R u7 Z1992 7),Z3317,(R (R (R Z5132 u20 20) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5444 u27 27) u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1074,Z2332,(R (R Z4376 u36 36) u100 100)⟩,⟨⟨(R u71 Z370 71),(R (R Z5695 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u75 Z1384 75),Z2556,(R (R Z4759 u12 12) u20 20)⟩,⟨⟨Z626,Z6978,Z626,Z626⟩,Z1756,(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z4921 u26 26)⟩,⟨⟨(R u65 Z853 65),Z7783,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2071,Z3388,(R Z5164 u20 20)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R (R Z5524 u36 36) u100 100),(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,(R u94 Z1113 94),Z2426,(R (R Z4488 u36 36) u100 100)⟩,⟨⟨Z467,Z5771,Z467,Z467⟩,(R u126 (R u94 Z1533 94) 126),Z2620,(R (R Z4791 u12 12) u26 26)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z7303,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,Z1894,(R u121 Z2961 121),(R (R Z4996 u36 36) u100 100)⟩,⟨Z906,(R u121 Z2125 121),Z3668,Z5280⟩⟩,⟨⟨⟨Z294,(R (R Z5655 u36 36) u100 100),Z294,Z294⟩,(R u71 Z1169 71),Z2449,Z4556⟩,⟨⟨Z489,Z5802,Z489,Z489⟩,(R Z1600 u96 96),(R u60 Z2671 60),(R (R (R Z4842 u12 12) u36 36) u100 100)⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z7464,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,Z1928,(R Z3069 u124 124),(R (R (R (R Z5076 u20 20) u26 26) u36 36) u100 100)⟩,⟨Z961,Z2189,Z4084,(R (R (R Z5355 u26 26) u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5360 u26 26) u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,Z999,Z2221,Z4112⟩,⟨⟨(R u7 Z317 7),(R (R Z5660 u36 36) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u32 Z1202 32),Z2454,Z4592⟩,⟨⟨(R u75 Z522 75),Z5811,(R u75 Z522 75),(R u75 Z522 75)⟩,(R u32 (R u28 Z1611 28) 32),Z2705,(R (R (R Z4848 u12 12) u36 36) u100 100)⟩,⟨⟨(R u71 Z746 71),Z7484,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R u60 (R Z3092 u58 58) 60) u64 64) u188 188),(R (R Z5084 u20 20) u26 26)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z5392 u26 26),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,Z1038,Z2281,Z4236⟩,⟨⟨(R u7 Z341 7),(R (R Z5680 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1271 121),(R u57 Z2512 57),Z4720⟩,⟨⟨(R u75 Z581 75),Z6920,(R u75 Z581 75),(R u75 Z581 75)⟩,Z1712,Z2828,(R Z4882 u12 12)⟩,⟨⟨(R Z808 u96 96),Z7656,(R Z808 u96 96),(R Z808 u96 96)⟩,(R u71 Z2012 71),Z3351,(R Z5139 u20 20)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5449 u27 27) u36 36) u100 100),Z87,Z87⟩,Z1082,(R (R Z2346 u110 110) u125 125),Z4404⟩,⟨⟨(R u65 Z421 65),(R (R Z5702 u36 36) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1461,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z4764 u12 12) u20 20)⟩,⟨⟨Z644,Z7031,Z644,Z644⟩,(R Z1761 u100 100),(R (R (R Z2928 u118 118) u119 119) u128 128),(R Z4946 u26 26)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z7817 u119 119),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,(R Z2081 u100 100),Z3488,Z5225⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5529 u36 36) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1129,Z2432,(R (R Z4500 u36 36) u100 100)⟩,⟨⟨Z476,Z5780,Z476,Z476⟩,(R u126 (R u94 Z1546 94) 126),Z2649,(R (R Z4798 u12 12) u26 26)⟩,⟨⟨(R u94 Z681 94),Z7375,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1903,(R u60 (R u57 Z3019 57) 60),Z5025⟩,⟨Z912,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3825,(R (R (R (R Z5315 u26 26) u27 27) u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5374 u26 26),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1008,(R u75 Z2230 75),(R Z4136 u20 20)⟩,⟨⟨(R u71 Z322 71),(R (R Z5666 u36 36) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1220,(R (R (R Z2478 u46 46) u64 64) u176 176),Z4624⟩,⟨⟨(R u75 Z531 75),Z5836,(R u75 Z531 75),(R u75 Z531 75)⟩,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R Z2718 u100 100) u124 124),(R Z4863 u12 12)⟩,⟨⟨Z758,Z7520,Z758,Z758⟩,Z1963,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z5103 u20 20) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5402 u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1054,(R (R Z2293 u100 100) u124 124),(R (R (R Z4268 u26 26) u36 36) u100 100)⟩,⟨⟨(R u71 Z363 71),(R (R Z5684 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u121 Z1279 121),(R u121 Z2541 121),(R Z4741 u12 12)⟩,⟨⟨Z590,Z6934,Z590,Z590⟩,Z1729,Z2848,(R Z4889 u12 12)⟩,⟨⟨(R u1 Z817 1),(R Z7687 u119 119),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2030,Z3375,(R Z5153 u20 20)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5473 u27 27),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R (R (R Z1101 u30 30) u54 54) u150 150),Z2404,(R (R Z4469 u36 36) u100 100)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z5751,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,(R (R (R Z1471 u30 30) u61 61) u157 157),Z2602,(R Z4775 u12 12)⟩,⟨⟨Z650,Z7064,Z650,Z650⟩,Z1808,(R u57 Z2941 57),(R (R (R Z4954 u27 27) u36 36) u100 100)⟩,⟨⟨Z894,(R Z7839 u119 119),Z894,Z894⟩,(R u57 Z2095 57),Z3521,(R (R Z5249 u36 36) u100 100)⟩⟩,⟨⟨⟨Z247,Z5552,Z247,Z247⟩,(R u7 Z1145 7),Z2437,Z4520⟩,⟨⟨Z481,Z5787,Z481,Z481⟩,(R Z1579 u27 27),(R Z2662 u119 119),(R Z4817 u12 12)⟩,⟨⟨(R Z700 u110 110),Z7407,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1919,(R u57 Z3030 57),(R (R (R Z5061 u20 20) u36 36) u100 100)⟩,⟨Z916,Z2164,(R (R Z3988 u12 12) u26 26),(R (R Z5320 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5378 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1017 u92 92),Z2242,(R Z4168 u20 20)⟩,⟨⟨(R u71 Z330 71),(R (R Z5671 u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1229 u96 96),Z2489,Z4652⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z5870,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,(R u65 Z1692 65),(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4868 u12 12)⟩,⟨⟨Z788,(R Z7563 u119 119),Z788,Z788⟩,(R (R Z1975 u110 110) u118 118),(R (R Z3260 u125 125) u128 128),(R (R (R Z5129 u20 20) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5411 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1070,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4328 u27 27)⟩,⟨⟨(R u71 Z367 71),(R (R Z5690 u36 36) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1378,(R u121 Z2548 121),(R (R (R (R Z4756 u12 12) u20 20) u36 36) u100 100)⟩,⟨⟨Z615,Z6971,Z615,Z615⟩,Z1744,Z2888,(R Z4897 u12 12)⟩,⟨⟨(R u65 Z847 65),Z7728,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2059,Z3384,(R Z5159 u20 20)⟩⟩,⟨⟨⟨Z184,(R (R Z5521 u36 36) u100 100),Z184,Z184⟩,Z1105,Z2418,(R (R Z4475 u36 36) u100 100)⟩,⟨⟨Z447,Z5760,Z447,Z447⟩,Z1485,(R (R Z2612 u118 118) u122 122),(R (R (R (R Z4787 u12 12) u26 26) u36 36) u100 100)⟩,⟨⟨Z654,Z7167,Z654,Z654⟩,Z1871,(R u121 Z2955 121),(R (R Z4993 u36 36) u100 100)⟩,⟨Z903,(R u121 Z2119 121),Z3613,(R (R Z5255 u36 36) u100 100)⟩⟩,⟨⟨⟨Z286,Z5585,Z286,Z286⟩,(R u71 Z1161 71),Z2444,Z4540⟩,⟨⟨Z486,Z5797,Z486,Z486⟩,Z1595,Z2666,(R (R (R Z4839 u12 12) u36 36) u100 100)⟩,⟨⟨(R u7 Z720 7),Z7440,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1923,(R u121 Z3058 121),(R Z5070 u20 20)⟩,⟨Z948,(R (R Z2185 u110 110) u122 122),(R Z4064 u27 27),(R (R (R Z5352 u26 26) u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5385 u26 26),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1021 u92 92),(R u60 Z2254 60),(R (R Z4208 u36 36) u100 100)⟩,⟨⟨(R u7 Z335 7),(R (R Z5675 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1234 u96 96),(R Z2505 u128 128),Z4680⟩,⟨⟨(R u75 Z574 75),Z6878,(R u75 Z574 75),(R u75 Z574 75)⟩,(R u65 Z1700 65),(R (R Z2770 u118 118) u125 125),(R Z4872 u12 12)⟩,⟨⟨Z799,(R Z7622 u119 119),Z799,Z799⟩,(R u7 Z1993 7),Z3319,(R (R (R Z5133 u20 20) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5445 u27 27) u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1075,Z2334,Z4380⟩,⟨⟨Z386,(R (R Z5697 u36 36) u100 100),Z386,Z386⟩,(R u75 Z1386 75),Z2560,(R (R Z4760 u12 12) u20 20)⟩,⟨⟨Z629,Z6980,Z629,Z629⟩,Z1757,Z2923,(R (R Z4937 u26 26) u27 27)⟩,⟨⟨(R u65 Z854 65),Z7791,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2072,Z3415,(R Z5172 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5525 u36 36) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1114,Z2428,(R (R Z4489 u36 36) u100 100)⟩,⟨⟨Z469,Z5773,Z469,Z469⟩,(R u126 (R u94 Z1535 94) 126),Z2623,(R (R Z4792 u12 12) u26 26)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z7316,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,Z1898,(R u121 Z2962 121),(R (R Z4997 u36 36) u100 100)⟩,⟨Z908,(R u121 Z2126 121),Z3754,Z5284⟩⟩,⟨⟨⟨Z295,(R (R Z5656 u36 36) u100 100),Z295,Z295⟩,(R u71 Z1172 71),Z2450,Z4560⟩,⟨⟨Z490,Z5804,Z490,Z490⟩,(R Z1601 u96 96),(R u60 Z2677 60),(R (R (R Z4843 u12 12) u36 36) u100 100)⟩,⟨⟨(R u71 Z739 71),Z7470,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1937,(R u60 Z3079 60),(R (R Z5078 u20 20) u26 26)⟩,⟨(R Z964 u67 67),Z2194,Z4088,(R (R (R Z5356 u26 26) u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5362 u26 26) u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1000,(R u75 Z2222 75),Z4120⟩,⟨⟨(R u71 Z318 71),(R (R Z5663 u36 36) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1209,Z2463,Z4596⟩,⟨⟨(R u75 Z523 75),Z5815,(R u75 Z523 75),(R u75 Z523 75)⟩,(R u32 (R u28 Z1612 28) 32),(R (R Z2713 u100 100) u124 124),(R Z4858 u12 12)⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z7508,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,Z1951,Z3211,(R (R Z5087 u20 20) u26 26)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5396 u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1041,(R (R Z2289 u100 100) u124 124),Z4244⟩,⟨⟨(R u7 Z344 7),(R (R Z5681 u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1274 121),(R u57 Z2518 57),(R (R Z4733 u12 12) u20 20)⟩,⟨⟨Z583,Z6926,Z583,Z583⟩,Z1717,Z2829,(R Z4884 u12 12)⟩,⟨⟨(R Z809 u96 96),Z7682,(R Z809 u96 96),(R Z809 u96 96)⟩,(R u71 Z2016 71),Z3353,(R Z5148 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5450 u27 27) u36 36) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1088,(R Z2347 u125 125),Z4408⟩,⟨⟨(R u65 Z422 65),(R (R Z5706 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1464,Z2589,(R (R Z4767 u12 12) u20 20)⟩,⟨⟨Z646,Z7032,Z646,Z646⟩,(R Z1762 u100 100),(R (R Z2930 u118 118) u128 128),(R Z4947 u26 26)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z7822 u119 119),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,Z2083,Z3491,Z5229⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5542,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u7 Z1132 7),Z2433,(R (R Z4504 u36 36) u100 100)⟩,⟨⟨Z478,Z5782,Z478,Z478⟩,(R (R u94 Z1547 94) u96 96),Z2655,(R (R (R (R Z4801 u12 12) u27 27) u36 36) u100 100)⟩,⟨⟨(R u94 Z684 94),Z7386,(R u94 Z684 94),(R u94 Z684 94)⟩,Z1905,(R u60 (R u57 Z3020 57) 60),Z5044⟩,⟨Z913,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3854,(R (R Z5316 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5375 u26 26),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1009,(R u75 Z2233 75),(R (R (R Z4144 u20 20) u36 36) u100 100)⟩,⟨⟨(R u71 Z324 71),(R (R Z5667 u36 36) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1221,(R (R (R Z2480 u46 46) u64 64) u176 176),Z4628⟩,⟨⟨(R u75 Z535 75),Z5838,(R u75 Z535 75),(R u75 Z535 75)⟩,(R u1 Z1666 1),Z2735,(R Z4864 u12 12)⟩,⟨⟨(R u32 Z774 32),Z7535,(R u32 Z774 32),(R u32 Z774 32)⟩,(R (R Z1971 u110 110) u118 118),(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z5106 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5403 u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1056,(R (R Z2294 u100 100) u124 124),(R Z4312 u26 26)⟩,⟨⟨(R u71 Z364 71),(R (R Z5687 u36 36) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1282,(R u121 Z2542 121),(R Z4744 u12 12)⟩,⟨⟨(R Z598 u92 92),Z6942,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1731,Z2850,(R Z4891 u12 12)⟩,⟨⟨(R u65 Z840 65),Z7701,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2044,Z3376,(R Z5156 u20 20)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5476 u27 27),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R (R (R Z1102 u30 30) u54 54) u150 150),Z2407,(R (R Z4471 u36 36) u100 100)⟩,⟨⟨(R u65 Z430 65),Z5753,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z2607 u118 118) u122 122),(R Z4777 u12 12)⟩,⟨⟨Z651,Z7078,Z651,Z651⟩,(R (R Z1813 u67 67) u100 100),(R u57 Z2945 57),(R (R Z4967 u36 36) u100 100)⟩,⟨⟨Z897,Z7849,Z897,Z897⟩,(R u121 Z2112 121),Z3524,(R (R Z5250 u36 36) u100 100)⟩⟩,⟨⟨⟨Z265,Z5556,Z265,Z265⟩,(R u7 Z1146 7),Z2438,Z4524⟩,⟨⟨Z482,Z5790,Z482,Z482⟩,Z1590,Z2663,(R Z4819 u12 12)⟩,⟨⟨(R u7 Z707 7),Z7419,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1920,(R u121 Z3055 121),(R Z5063 u20 20)⟩,⟨(R (R Z938 u20 20) u27 27),Z2171,(R (R (R Z4004 u12 12) u36 36) u100 100),(R (R Z5321 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5381 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1018 u92 92),Z2243,(R Z4176 u20 20)⟩,⟨⟨(R u71 Z331 71),(R (R Z5672 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1230 u96 96),(R (R Z2501 u110 110) u128 128),Z4656⟩,⟨⟨(R u75 (R Z544 u67 67) 75),Z6789,(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,(R u65 Z1694 65),(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z4869 u12 12)⟩,⟨⟨Z791,(R Z7566 u119 119),Z791,Z791⟩,(R (R Z1976 u110 110) u118 118),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z5130 u20 20) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5419 u27 27) u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1072,(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z4340 u27 27)⟩,⟨⟨(R u71 Z368 71),(R (R Z5693 u36 36) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u75 Z1379 75),(R u121 Z2550 121),(R (R Z4757 u12 12) u20 20)⟩,⟨⟨Z618,Z6973,Z618,Z618⟩,Z1746,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z4909 u20 20) u36 36) u100 100)⟩,⟨⟨(R u65 Z849 65),Z7772,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2064,Z3385,(R Z5160 u20 20)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z5522 u36 36) u100 100),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R u94 Z1107 94),Z2420,(R (R Z4476 u36 36) u100 100)⟩,⟨⟨Z458,Z5763,Z458,Z458⟩,Z1487,Z2616,(R (R Z4788 u12 12) u26 26)⟩,⟨⟨Z657,Z7168,Z657,Z657⟩,Z1879,(R u121 Z2956 121),(R (R Z4994 u36 36) u100 100)⟩,⟨Z904,(R u121 Z2121 121),Z3642,Z5272⟩⟩,⟨⟨⟨Z289,(R (R Z5653 u36 36) u100 100),Z289,Z289⟩,(R u71 Z1163 71),Z2446,Z4544⟩,⟨⟨Z487,Z5799,Z487,Z487⟩,Z1597,Z2667,(R (R (R Z4840 u12 12) u36 36) u100 100)⟩,⟨⟨(R u7 Z725 7),Z7453,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1924,(R u121 Z3059 121),(R Z5072 u20 20)⟩,⟨Z952,(R (R Z2187 u110 110) u122 122),Z4068,(R (R (R Z5353 u26 26) u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5389 u26 26),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1022 u92 92),Z2269,Z4216⟩,⟨⟨(R u7 Z336 7),(R (R Z5676 u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u57 Z1253 57),(R (R Z2506 u110 110) u128 128),Z4684⟩,⟨⟨(R u75 Z576 75),(R Z6880 u119 119),(R u75 Z576 75),(R u75 Z576 75)⟩,(R u65 Z1701 65),(R (R Z2771 u119 119) u125 125),(R Z4873 u12 12)⟩,⟨⟨Z802,Z7627,Z802,Z802⟩,(R u7 Z1995 7),Z3321,(R (R (R Z5134 u20 20) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5446 u27 27) u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R (R Z2342 u110 110) u125 125),Z4392⟩,⟨⟨(R u1 Z392 1),(R (R Z5698 u36 36) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u75 Z1387 75),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z4761 u12 12) u20 20)⟩,⟨⟨Z632,Z6988,Z632,Z632⟩,Z1758,(R (R (R Z2925 u118 118) u119 119) u128 128),(R (R (R Z4940 u26 26) u36 36) u100 100)⟩,⟨⟨(R u65 Z856 65),Z7792,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2076,Z3446,(R Z5201 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5526 u36 36) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u94 Z1116 94),Z2429,(R (R Z4491 u36 36) u100 100)⟩,⟨⟨Z470,Z5776,Z470,Z470⟩,(R u126 (R u94 Z1536 94) 126),Z2632,(R (R Z4793 u12 12) u26 26)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z7349,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,Z1899,(R u121 Z2963 121),(R (R Z4999 u36 36) u100 100)⟩,⟨Z909,(R u121 Z2128 121),Z3756,Z5287⟩⟩,⟨⟨⟨Z296,(R (R Z5657 u36 36) u100 100),Z296,Z296⟩,Z1182,Z2451,Z4564⟩,⟨⟨Z491,Z5806,Z491,Z491⟩,(R Z1602 u96 96),Z2693,(R (R (R Z4844 u12 12) u36 36) u100 100)⟩,⟨⟨(R u71 Z740 71),Z7475,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R u60 (R u28 Z3080 28) 60),(R (R Z5079 u20 20) u26 26)⟩,⟨(R Z966 u67 67),(R (R Z2212 u11 11) u171 171),Z4092,(R (R (R Z5357 u26 26) u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5366 u26 26),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1003,(R u75 Z2225 75),(R Z4124 u20 20)⟩,⟨⟨(R u71 Z320 71),(R (R Z5664 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1212,(R (R (R Z2475 u46 46) u64 64) u176 176),Z4604⟩,⟨⟨(R u75 Z525 75),Z5818,(R u75 Z525 75),(R u75 Z525 75)⟩,(R u32 Z1614 32),(R (R Z2716 u100 100) u124 124),(R Z4861 u12 12)⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z7510,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,Z1954,Z3231,(R (R (R (R Z5090 u20 20) u27 27) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5397 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1044,(R Z2291 u124 124),Z4252⟩,⟨⟨(R u71 Z361 71),(R (R Z5682 u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 Z1276 121),(R u121 Z2535 121),(R (R Z4735 u12 12) u26 26)⟩,⟨⟨Z585,Z6928,Z585,Z585⟩,Z1718,Z2830,(R Z4886 u12 12)⟩,⟨⟨(R Z810 u96 96),Z7683,(R Z810 u96 96),(R Z810 u96 96)⟩,(R u71 Z2018 71),Z3357,(R Z5150 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5451 u27 27) u36 36) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1098 u30 30) u54 54) u150 150),Z2401,Z4412⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z5743,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),Z2590,(R (R (R Z4772 u12 12) u36 36) u100 100)⟩,⟨⟨Z647,(R Z7033 u119 119),Z647,Z647⟩,(R Z1764 u100 100),(R u57 Z2939 57),(R Z4948 u26 26)⟩,⟨⟨Z891,Z7827,Z891,Z891⟩,(R u57 Z2086 57),Z3495,(R (R Z5247 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5544,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u7 Z1137 7),Z2434,(R (R Z4512 u36 36) u100 100)⟩,⟨⟨Z479,Z5783,Z479,Z479⟩,Z1553,(R Z2660 u119 119),(R (R (R Z4814 u12 12) u36 36) u100 100)⟩,⟨⟨Z689,Z7390,Z689,Z689⟩,Z1911,(R u60 (R u57 Z3021 57) 60),Z5055⟩,⟨Z914,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3866,(R (R Z5317 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5376 u26 26),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1012,(R u75 Z2234 75),(R Z4148 u20 20)⟩,⟨⟨(R u71 Z325 71),(R (R Z5668 u36 36) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1224,Z2485,Z4636⟩,⟨⟨(R u75 Z538 75),Z5846,(R u75 Z538 75),(R u75 Z538 75)⟩,(R u1 Z1672 1),(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4865 u12 12)⟩,⟨⟨(R Z780 u12 12),Z7561,(R Z780 u12 12),(R Z780 u12 12)⟩,(R Z1973 u118 118),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z5127 u20 20) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5405 u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1062,Z2310,(R Z4316 u27 27)⟩,⟨⟨(R u71 Z365 71),(R (R Z5688 u36 36) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u94 Z1331 94),(R u121 Z2544 121),(R (R Z4751 u12 12) u20 20)⟩,⟨⟨Z599,Z6955,Z599,Z599⟩,Z1732,Z2878,(R Z4893 u12 12)⟩,⟨⟨(R u65 Z843 65),Z7719,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2046,Z3378,(R Z5157 u20 20)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z5487 u27 27),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,Z1103,Z2413,(R (R Z4472 u36 36) u100 100)⟩,⟨⟨(R u65 Z431 65),Z5756,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u94 Z1476 94),(R (R Z2608 u118 118) u122 122),(R (R (R Z4784 u12 12) u26 26) u27 27)⟩,⟨⟨Z652,Z7091,Z652,Z652⟩,(R (R Z1814 u67 67) u100 100),(R u57 Z2947 57),(R (R Z4991 u36 36) u100 100)⟩,⟨⟨Z899,(R Z7850 u119 119),Z899,Z899⟩,(R u121 Z2115 121),Z3525,(R (R Z5252 u36 36) u100 100)⟩⟩,⟨⟨⟨Z267,Z5572,Z267,Z267⟩,(R u7 Z1149 7),Z2439,Z4528⟩,⟨⟨Z483,Z5791,Z483,Z483⟩,Z1592,(R Z2664 u119 119),(R Z4821 u12 12)⟩,⟨⟨(R u7 Z714 7),Z7428,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1921,(R u121 Z3056 121),(R Z5064 u20 20)⟩,⟨Z945,Z2177,(R Z4028 u12 12),(R (R Z5326 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5382 u26 26),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1019,(R u60 Z2245 60),(R Z4180 u20 20)⟩,⟨⟨(R u71 Z332 71),(R (R Z5673 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1232 u96 96),(R (R Z2503 u110 110) u128 128),Z4660⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z6835,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,(R u65 Z1695 65),(R (R (R Z2767 u118 118) u119 119) u125 125),(R Z4870 u12 12)⟩,⟨⟨Z795,Z7610,Z795,Z795⟩,Z1977,(R (R Z3263 u119 119) u125 125),(R (R (R Z5131 u20 20) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5443 u27 27) u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1073,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4356 u27 27)⟩,⟨⟨(R u71 Z369 71),(R (R Z5694 u36 36) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u75 Z1381 75),(R u121 Z2551 121),(R (R Z4758 u12 12) u20 20)⟩,⟨⟨Z620,Z6976,Z620,Z620⟩,Z1755,(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z4912 u20 20)⟩,⟨⟨(R u65 Z851 65),Z7778,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2070,Z3386,(R Z5161 u20 20)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R (R Z5523 u36 36) u100 100),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,(R u94 Z1110 94),Z2423,(R (R Z4484 u36 36) u100 100)⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5769,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,(R Z1499 u125 125),Z2619,(R (R Z4789 u12 12) u26 26)⟩,⟨⟨Z663,Z7301,Z663,Z663⟩,Z1885,(R u121 Z2957 121),(R (R Z4995 u36 36) u100 100)⟩,⟨Z905,(R u121 Z2123 121),Z3645,Z5276⟩⟩,⟨⟨⟨Z292,(R (R Z5654 u36 36) u100 100),Z292,Z292⟩,(R u71 Z1167 71),Z2448,Z4552⟩,⟨⟨Z488,Z5801,Z488,Z488⟩,Z1598,(R u60 Z2668 60),(R (R (R Z4841 u12 12) u36 36) u100 100)⟩,⟨⟨(R u71 Z733 71),Z7457,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1925,(R u121 Z3060 121),(R (R (R Z5073 u20 20) u26 26) u27 27)⟩,⟨Z958,(R (R Z2188 u110 110) u122 122),(R (R Z4076 u36 36) u100 100),(R (R (R Z5354 u26 26) u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5390 u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,Z2272,Z4224⟩,⟨⟨(R u7 Z337 7),(R (R Z5677 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u121 Z1265 121),Z2507,Z4696⟩,⟨⟨(R u75 Z577 75),Z6897,(R u75 Z577 75),(R u75 Z577 75)⟩,(R u65 Z1703 65),Z2826,(R Z4875 u12 12)⟩,⟨⟨(R Z805 u96 96),Z7639,(R Z805 u96 96),(R Z805 u96 96)⟩,(R u71 Z2007 71),Z3323,(R (R (R Z5135 u20 20) u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5447 u27 27) u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1077,(R (R Z2344 u110 110) u125 125),Z4396⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R Z5699 u36 36) u100 100),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,(R Z1389 u92 92),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4762 u12 12) u20 20)⟩,⟨⟨Z635,Z6990,Z635,Z635⟩,(R Z1759 u100 100),(R (R (R Z2926 u118 118) u119 119) u128 128),(R Z4941 u26 26)⟩,⟨⟨Z859,(R Z7793 u119 119),Z859,Z859⟩,(R Z2078 u100 100),Z3447,(R Z5202 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5527 u36 36) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u94 Z1119 94),Z2430,(R (R Z4492 u36 36) u100 100)⟩,⟨⟨Z472,Z5778,Z472,Z472⟩,(R u126 (R u94 Z1544 94) 126),(R Z2634 u179 179),(R (R Z4794 u12 12) u26 26)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z7362,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,Z1900,(R (R (R u121 Z2964 121) u122 122) u125 125),Z5016⟩,⟨Z910,Z2131,Z3823,Z5303⟩⟩,⟨⟨⟨Z297,(R (R Z5658 u36 36) u100 100),Z297,Z297⟩,(R u32 Z1196 32),Z2452,Z4572⟩,⟨⟨Z492,Z5808,Z492,Z492⟩,(R Z1603 u96 96),Z2696,(R (R (R Z4845 u12 12) u36 36) u100 100)⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z7479,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),(R u60 (R u28 Z3081 28) 60),(R (R Z5080 u20 20) u26 26)⟩,⟨(R Z969 u67 67),(R (R Z2213 u11 11) u171 171),Z4100,(R (R (R Z5358 u26 26) u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19207 ok19207)
