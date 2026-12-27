import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s31603 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440993) (lf 90117) (lf 90117)) (node (lf 11611185285) (lf 963869284760207412) (lf 11611185285) (lf 11611185285)) (node (lf 13893214411) (lf 134703462809670) (lf 13893214411) (lf 13893214411)) (lf 1974509)) (node (node (lf 918820095555379332) (lf 12482723851) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 6936768500368374268044) (lf 102263037837370) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510330671253) (lf 7305766414088694906892) (lf 121510330671253) (lf 121510330671253)) (lf 2023635)) (node (node (lf 12147990677) (lf 116558702215196) (lf 12147990677) (lf 12147990677)) (node (lf 103915996881045) (lf 8265105227498765598796) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510321755) (lf 999903577860980798) (lf 6510321755) (lf 6510321755)) (lf 1153055660864929980)) (node (node (lf 6936696433977169445004) (lf 126455380754476) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105015844192430) (lf 1026943867054456922) (lf 105015844192430) (lf 105015844192430)) (lf 1859747) (lf 3457325))) (node (node (node (lf 1335431) (lf 3309935) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 116560447045686) (lf 11745419427) (lf 11745419427)) (node (lf 1062962225558880396) (lf 972862187813158920) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 13503584177088541540430)) (node (node (lf 1302673) (lf 15436144742) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 125358016593996) (lf 7449600047) (lf 7449600047)) (node (lf 122610110881991) (lf 675621313334919188) (lf 122610110881991) (lf 122610110881991)) (lf 8523817079)) (node (node (lf 10671546515) (lf 8412670146501176623132) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322647) (lf 9150621000632472748108) (lf 135802505322647) (lf 135802505322647)) (lf 1008927826794610844) (lf 3178761)) (node (node (lf 6375858207) (lf 8412679162496524402732) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 1026943868799320160) (lf 14161633475) (lf 14161633475)) (lf 1099008066820014244) (lf 3359035))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 10994466657705893576714) (lf 8486457137089800208438) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714443) (lf 6272559594774731063308) (lf 16040714443) (lf 16040714443)) (lf 62129856913457)) (node (node (lf 5435957257) (lf 117653784674315) (lf 5435957257) (lf 5435957257)) (node (lf 132503030849709) (lf 126458199326806) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 8191327228716233981974) (lf 1777753) (lf 1777753)) (lf 1117028512710705334)) (node (node (lf 118757994446996) (lf 9150611967044938924060) (lf 118757994446996) (lf 118757994446996)) (node (lf 105016045559963) (lf 8486511196778003169364) (lf 105016045559963) (lf 105016045559963)) (lf 123160269340830) (lf 3195157)) (node (node (lf 1297089471455674384) (lf 1080958477025542188) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15369674949) (lf 1117024657439916144) (lf 15369674949) (lf 15369674949)) (lf 131407143297191) (lf 3342663))) (node (node (node (lf 106507) (lf 10469212171) (lf 106507) (lf 106507)) (node (lf 33538393350181) (lf 116560715481146) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916691) (lf 6272586616372495335436) (lf 14295916691) (lf 14295916691)) (lf 1007735)) (node (node (lf 10403111059) (lf 8412490002516081475612) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 131956697071716) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930389) (lf 972867686445547556) (lf 136904298930389) (lf 136904298930389)) (lf 1007677)) (node (node (lf 1286173) (lf 7527091331768779194412) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 1117010363385856086) (lf 4094009373) (lf 4094009373)) (lf 123709890961569) (lf 3178785)) (node (node (lf 11476983971) (lf 12080627764) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 134700107366420) (lf 15503777987) (lf 15503777987)) (lf 16040878283) (lf 3490133)))) (node (node (node (node (lf 155659) (lf 3391845) (lf 155659) (lf 155659)) (node (lf 15369281669) (lf 8486511179185817124916) (lf 15369281669) (lf 15369281669)) (node (lf 1679437) (lf 134705073340496) (lf 1679437) (lf 1679437)) (lf 16175177957)) (node (node (lf 139275) (lf 14227767303) (lf 139275) (lf 139275)) (node (lf 8707709974640019669132) (lf 9150611983537613340730) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002017000365523092) (lf 855760901994168332) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1728691)) (node (node (lf 14295670933) (lf 125354795368476) (lf 14295670933) (lf 14295670933)) (node (lf 9002857884217955877012) (lf 1008918473160212556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321749) (lf 122052770775120) (lf 6510321749) (lf 6510321749)) (lf 14093884496544902398014)) (node (node (lf 8117414155484147122316) (lf 7822338316140471222316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 860289795624386718) (lf 123153758814298) (lf 860289795624386718) (lf 860289795624386718)) (lf 55531981545509) (lf 3211569))) (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 125356540198966) (lf 15503581351) (lf 15503581351)) (node (lf 5436465227) (lf 999903577189629960) (lf 5436465227) (lf 5436465227)) (lf 16175194343)) (node (node (lf 1433735) (lf 16107044875) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 13691240524) (lf 16040468655) (lf 16040468655)) (node (lf 122609976631447) (lf 909808493958610964) (lf 122609976631447) (lf 122609976631447)) (lf 8523800679)) (node (node (lf 14429708439) (lf 8265105201110486532124) (lf 14429708439) (lf 14429708439)) (node (lf 1107989974220161174) (lf 963886874530332756) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 69825498701915) (lf 3293449)) (node (node (lf 14966595743) (lf 963864886713696300) (lf 14966595743) (lf 14966595743)) (node (lf 55530505150531) (lf 9150666047623862812768) (lf 55530505150531) (lf 55530505150531)) (lf 61029942616135) (lf 3522875))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 11611234467) (lf 8486466144289054965814) (lf 11611234467) (lf 11611234467)) (node (lf 53331750412365) (lf 7305577262904345001996) (lf 53331750412365) (lf 53331750412365)) (lf 13577312605488510992464)) (node (node (lf 11879456909) (lf 123151745499147) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 15033172058) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769429) (lf 7010510430214329516058) (lf 66526963769429) (lf 66526963769429)) (lf 8121032793)) (node (node (lf 1269787) (lf 1035913684658733084) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 8855464092651374805076) (lf 102816351084699) (lf 102816351084699)) (lf 1843297) (lf 3277079)) (node (node (lf 15100813469) (lf 102266661453876) (lf 15100813469) (lf 15100813469)) (node (lf 117111747289221) (lf 134705073340424) (lf 117111747289221) (lf 117111747289221)) (lf 1071983720075411622) (lf 3375437))) (node (node (node (lf 1155085) (lf 94564040146955) (lf 1155085) (lf 1155085)) (node (lf 90673421238057828838834188) (lf 125356808634426) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1744981) (lf 8191048000041778364428) (lf 1744981) (lf 1744981)) (lf 1007715)) (node (node (lf 14161240211) (lf 6715425576528734748700) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 136354877866086) (lf 1482805) (lf 1482805)) (node (lf 16711885013) (lf 8191327237512327004198) (lf 16711885013) (lf 16711885013)) (lf 761917)) (node (node (lf 18143888187405) (lf 8855256905078282829868) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685058221) (lf 8855446079352376918102) (lf 12685058221) (lf 12685058221)) (lf 1153045214564909216) (lf 3162407)) (node (node (lf 15235113123) (lf 8855355988668131672116) (lf 15235113123) (lf 15235113123)) (node (lf 127008023044291) (lf 134701181108260) (lf 127008023044291) (lf 127008023044291)) (lf 130857723248842) (lf 3424599)))) (node (node (node (node (lf 548883) (lf 3539301) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 9150620987438333214772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388872717) (lf 134705073422430) (lf 44535388872717) (lf 44535388872717)) (lf 15906676909)) (node (node (lf 253963) (lf 14362001419) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 1035930177333149754) (lf 3288719399) (lf 3288719399)) (node (lf 48934106587207) (lf 8781541968785162420236) (lf 48934106587207) (lf 48934106587207)) (lf 958565)) (node (node (lf 117110136283269) (lf 10470015004) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309031) (lf 8412724216084984234060) (lf 4228309031) (lf 4228309031)) (lf 6241820701) (lf 17248952545)) (node (node (lf 2214846487) (lf 8855355984270085161004) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 1080990361923141722) (lf 5033746499) (lf 5033746499)) (lf 107598678076773038304280644) (lf 3391797))) (node (node (node (lf 1409359877) (lf 3506547) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 12214845494) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 118753162035208) (lf 5302214727) (lf 5302214727)) (lf 132507192058031)) (node (node (lf 1695919) (lf 1106046) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 125358553464916) (lf 12819226791) (lf 12819226791)) (node (lf 135804653068439) (lf 8191102048734865047574) (lf 135804653068439) (lf 135804653068439)) (lf 7986798647)) (node (node (lf 118209782210711) (lf 1026906483659063324) (lf 118209782210711) (lf 118209782210711)) (node (lf 20938407988) (lf 9150548947436481200212) (lf 20938407988) (lf 20938407988)) (lf 69825364451415) (lf 3244301)) (node (node (lf 12819095703) (lf 1008900882987483180) (lf 12819095703) (lf 12819095703)) (node (lf 13758931139) (lf 9150621013826612281444) (lf 13758931139) (lf 13758931139)) (lf 108203214782563847118798918) (lf 3350935))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 12550758563) (lf 9150611981338590085174) (lf 12550758563) (lf 12550758563)) (node (lf 12396716473473078771728) (lf 8191020978444014092300) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 141303419363505)) (node (node (lf 1543675923) (lf 1117015861950873696) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 16643981402) (lf 3691421747) (lf 3691421747)) (node (lf 14564384981) (lf 8191210137324945391642) (lf 14564384981) (lf 14564384981)) (lf 1153058410315284696)) (node (node (lf 87421711769747) (lf 6715425585324827770924) (lf 87421711769747) (lf 87421711769747)) (node (lf 846779546229620890) (lf 9150621005030519259220) (lf 846779546229620890) (lf 846779546229620890)) (lf 53332555800657) (lf 3244315)) (node (node (lf 1335331) (lf 116560312827956) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 666609718919331852) (lf 56630687883331) (lf 56630687883331)) (lf 62129454243941) (lf 3539277))) (node (node (node (lf 95118293082253) (lf 12080021511) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292621) (lf 12483280954) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726248130400632900) (lf 7453232280287582666764) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 811059)) (node (node (lf 10182836931262867980292) (lf 8412526031313100505116) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4094074917) (lf 16644030584) (lf 4094074917) (lf 4094074917)) (node (lf 2040025) (lf 7969849217236121141290) (lf 2040025) (lf 2040025)) (lf 2105565)) (node (node (lf 85837127663780156267462668) (lf 9150422824656682041388) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823216705591) (lf 9150611998930776129622) (lf 69823216705591) (lf 69823216705591)) (lf 15504023779) (lf 3309863)) (node (node (lf 55528894341157) (lf 954862083089530932) (lf 55528894341157) (lf 55528894341157)) (node (lf 14497136836) (lf 134701986218032) (lf 14497136836) (lf 14497136836)) (lf 130857051963562) (lf 3440987)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 102266795671606) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 100344827939109294114897932) (lf 972854491231649800) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 69826572574799)) (node (node (lf 647199) (lf 15301640199) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 116561923440716) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 972854491232206860) (lf 52232641372183) (lf 52232641372183)) (lf 2007269)) (node (node (lf 10256777031044682629126) (lf 8412634117704157593628) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642841255) (lf 8855464088253328293964) (lf 105015642841255) (lf 105015642841255)) (lf 15101304989) (lf 3252619)) (node (node (lf 4228112411) (lf 8855392013067104190508) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 131949851967578) (lf 15235326147) (lf 15235326147)) (lf 125909316706469) (lf 3522869))) (node (node (node (lf 2483200005) (lf 3424633) (lf 2483200005) (lf 2483200005)) (node (lf 1360036) (lf 9150503894947532996662) (lf 1360036) (lf 1360036)) (node (lf 7449731143) (lf 5682263784414951669772) (lf 7449731143) (lf 7449731143)) (lf 1974385)) (node (node (lf 3288473613) (lf 963886877550231636) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227842879504) (lf 14228111444) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9076798002144061571222) (lf 891795194960723990) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712130743)) (node (node (lf 14563942551) (lf 8486511165991677591580) (lf 14563942551) (lf 14563942551)) (node (lf 94905178124558541550665770) (lf 1080980466318393428) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 123710025162959) (lf 3244303)) (node (node (lf 1318945) (lf 1026915281496997932) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 1117018060370149476) (lf 125908377182403) (lf 125908377182403)) (lf 131407143526567) (lf 3211591))) (node (node (node (lf 1188959098322862084) (lf 3441023) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 33538393350187) (lf 1035927978309894198) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107619411) (lf 7010438364923710062604) (lf 6107619411) (lf 6107619411)) (lf 1153054011731837104)) (node (node (lf 10134659219) (lf 125352782102539) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 131956428636256) (lf 12550840499) (lf 12550840499)) (node (lf 16711885015) (lf 999883785980477466) (lf 16711885015) (lf 16711885015)) (lf 1007707)) (node (node (lf 86871888846994) (lf 8412526040109193527340) (lf 86871888846994) (lf 86871888846994)) (node (lf 4094124077) (lf 1117009264277127252) (lf 4094124077) (lf 4094124077)) (lf 12986944728738600452128) (lf 3391773)) (node (node (lf 11208532131) (lf 125356405981236) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504854511622) (lf 134699570298892) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1621357445551800420) (lf 3342673))) (node (node (node (lf 112710479093893) (lf 12214919222) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 8265096210403906191418) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400518164) (lf 7453250294686092181516) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2007267)) (node (node (lf 99516339626131) (lf 102265050841116) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025196665124454420) (lf 8412670172889455689804) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 104576584825608357357895706) (lf 999895881279586352) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2007229)) (node (node (lf 121506572230797) (lf 117659287601196) (lf 121506572230797) (lf 121506572230797)) (node (lf 11732696719070832541726) (lf 1035945570495938646) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 1892579) (lf 3244331)) (node (node (lf 15369281699) (lf 954862085505450036) (lf 15369281699) (lf 15369281699)) (node (lf 1769668) (lf 1103503967247908926) (lf 1769668) (lf 1769668)) (lf 7584194605) (lf 3277151))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (node (lf 15369347237) (lf 1008905279020679220) (lf 15369347237) (lf 15369347237)) (node (lf 13758980291) (lf 134703731048522) (lf 13758980291) (lf 13758980291)) (lf 1941733)) (node (node (lf 918828891648401540) (lf 13690830855) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488486564) (lf 9150593969139103825978) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002018649834406084) (lf 7453340366678639755276) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023603)) (node (node (lf 14295474325) (lf 117658213859356) (lf 14295474325) (lf 14295474325)) (node (lf 1098981675319574692) (lf 8855401037858544992332) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6241869909) (lf 972886378143219782) (lf 6241869909) (lf 6241869909)) (lf 69826438225983)) (node (node (lf 8117288054694580748428) (lf 131952938975276) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 105015844192414) (lf 1035951066443415642) (lf 105015844192414) (lf 105015844192414)) (lf 1876069) (lf 3506477))) (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (node (lf 12282290339) (lf 117659958689846) (lf 12282290339) (lf 12282290339)) (node (lf 1062970472097464460) (lf 972867685371379720) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 13503521126143398363182)) (node (node (lf 1433745) (lf 15435874315) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 126457528238156) (lf 11879702699) (lf 11879702699)) (node (lf 122610110881943) (lf 7010456383720266088468) (lf 122610110881943) (lf 122610110881943)) (lf 8121147495)) (node (node (lf 12282159251) (lf 8486457122796149047324) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 1035940072937799756) (lf 135801968320663) (lf 135801968320663)) (lf 1826911) (lf 3211529)) (node (node (lf 10805829787) (lf 8486466138791496826924) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 8855473106447699329120) (lf 15235375299) (lf 15235375299)) (lf 1892455) (lf 3391803))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 10994520702000933650442) (lf 8855392018564662329398) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966972615) (lf 6493920523659648335884) (lf 14966972615) (lf 14966972615)) (lf 62129856716849)) (node (node (lf 5436088337) (lf 1008923973335646294) (lf 5436088337) (lf 5436088337)) (node (lf 16174686383) (lf 131955757547606) (lf 16174686383) (lf 16174686383)) (node (lf 53332287348821) (lf 8781650060673777647638) (lf 53332287348821) (lf 53332287348821)) (lf 2039929)) (node (node (lf 14496743572) (lf 1026906485403975708) (lf 14496743572) (lf 14496743572)) (node (lf 103916399648923) (lf 8855446078252865290324) (lf 103916399648923) (lf 103916399648923)) (lf 123160269275294) (lf 3162391)) (node (node (lf 10805829789) (lf 1116987274044571692) (lf 10805829789) (lf 10805829789)) (node (lf 14295801989) (lf 16442679400) (lf 14295801989) (lf 14295801989)) (lf 135805189808295) (lf 3162443))) (node (node (node (lf 221195) (lf 11543830572) (lf 221195) (lf 221195)) (node (lf 59926672416805) (lf 117660227125306) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430134467) (lf 7010456379322219577356) (lf 14430134467) (lf 14430134467)) (lf 974947)) (node (node (lf 12013723795) (lf 8855211860285916020764) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 136354743648356) (lf 12282388627) (lf 12282388627)) (node (lf 15101272277) (lf 8191210143922015158310) (lf 15101272277) (lf 15101272277)) (lf 958573)) (node (node (lf 18143888236565) (lf 7822239236948668891180) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685107381) (lf 117656200626262) (lf 12685107381) (lf 12685107381)) (lf 1153045214564942040) (lf 3244321)) (node (node (lf 12013854883) (lf 7822338320538517733428) (lf 12013854883) (lf 12013854883)) (node (lf 14430101703) (lf 1103503964563554326) (lf 14430101703) (lf 14430101703)) (lf 16040878251) (lf 3539285)))) (node (node (node (node (lf 286731) (lf 3424613) (lf 286731) (lf 286731)) (node (lf 99517413499013) (lf 9150593965840568942644) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921925) (lf 16442523728) (lf 44535388921925) (lf 44535388921925)) (lf 16175177933)) (node (node (lf 253969) (lf 14228185172) (lf 253969) (lf 253969)) (node (lf 8707709976289488437388) (lf 1026922978078392378) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002018649834291348) (lf 882782499758440460) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1108019663920054450)) (node (node (lf 99516339626117) (lf 126454307012636) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098981675319459988) (lf 1026932871938129996) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510321741) (lf 1071975465952804952) (lf 6510321741) (lf 6510321741)) (lf 14093884496544365527102)) (node (node (lf 8117414157133615890572) (lf 8265060173910305767468) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1597507) (lf 1080989262411497562) (lf 1597507) (lf 1597507)) (lf 59930430971973) (lf 3244337))) (node (node (node (lf 873787397950718084) (lf 3359091) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503646887) (lf 126456051843126) (lf 15503646887) (lf 15503646887)) (node (lf 5436465223) (lf 104460584468488) (lf 5436465223) (lf 5436465223)) (lf 16175194319)) (node (node (lf 1695879) (lf 16643981319) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 117661971955796) (lf 11745452199) (lf 11745452199)) (node (lf 118211661586583) (lf 7010456384819777716246) (lf 118211661586583) (lf 118211661586583)) (lf 8523800663)) (node (node (lf 14429905047) (lf 8412679153700431380508) (lf 14429905047) (lf 14429905047)) (node (lf 1107986125593821334) (lf 8265105231896812109908) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 53332690034719) (lf 3326217)) (node (node (lf 10671579287) (lf 94566456442924) (lf 10671579287) (lf 10671579287)) (node (lf 55531042021443) (lf 1080987064327864416) (lf 55531042021443) (lf 55531042021443)) (lf 61029942616103) (lf 3162431))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 9150548930943806783542) (lf 12550774955) (lf 12550774955)) (node (lf 62128917192781) (lf 7453151215494289850380) (lf 62128917192781) (lf 62128917192781)) (lf 13577312605488510992432)) (node (node (lf 11879587985) (lf 131948912263179) (lf 11879587985) (lf 11879587985)) (node (lf 16174686353) (lf 15301640282) (lf 16174686353) (lf 16174686353)) (node (lf 123709622509781) (lf 7969759136447480545306) (lf 123709622509781) (lf 123709622509781)) (lf 13872496543863466164312)) (node (node (lf 50031738724379) (lf 9150666010240467468316) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844221098) (lf 9150611997831264501844) (lf 855787295844221098) (lf 855787295844221098)) (lf 53332690018385) (lf 3293463)) (node (node (lf 123705863938193) (lf 837768492777685044) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377182341) (lf 16442523656) (lf 125908377182341) (lf 125908377182341)) (lf 1108012517094375590) (lf 3391821))) (node (node (node (lf 42334217805837) (lf 1008900880973791243) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307602444) (lf 126456320278586) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933972369477) (lf 8781343810401557757964) (lf 48933972369477) (lf 48933972369477)) (lf 1007699)) (node (node (lf 7748434236364146507923) (lf 98966515908636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074931) (lf 15436071014) (lf 4094074931) (lf 4094074931)) (node (lf 16711950553) (lf 972868785957175334) (lf 16711950553) (lf 16711950553)) (lf 14020074998952721350716)) (node (node (lf 33537319477269) (lf 9150404810258172526636) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685058205) (lf 9150593984532266614870) (lf 12685058205) (lf 12685058205)) (lf 1153045214430691488) (lf 3211559)) (node (node (lf 8338730055520019054755) (lf 9150503893848021368884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 134701583761450) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 130857723248810) (lf 3490135)))) (node (node (node (node (lf 548899) (lf 3359079) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 9150666023434607001652) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 122054045925470) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906480301)) (node (node (lf 385035) (lf 737291) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 9150666026733141884986) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 7969903243938975268876) (lf 52232775721031) (lf 52232775721031)) (lf 958549)) (node (node (lf 7822230220957683957892) (lf 7822338307344378200092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309015) (lf 8855446073854818779212) (lf 4228309015) (lf 4228309015)) (lf 6241755165) (lf 141303889133792)) (node (node (lf 4228128799) (lf 9150503889449974857772) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 1117019159478976602) (lf 13356277955) (lf 13356277955)) (lf 107598678076773038304280612) (lf 3424565))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 11879637157) (lf 918834385582129206) (lf 11879637157) (lf 11879637157)) (node (lf 6375989323) (lf 122052099571720) (lf 6375989323) (lf 6375989323)) (lf 16040911055)) (node (node (lf 927837191354318982) (lf 1032203) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452263) (lf 126458065109076) (lf 16040452263) (lf 16040452263)) (node (lf 135804116066455) (lf 747680008495218710) (lf 135804116066455) (lf 135804116066455)) (lf 7986667575)) (node (node (lf 7896026205551422750854) (lf 1116978477548650524) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 20938948662) (lf 1008922871206723668) (lf 20938948662) (lf 20938948662)) (lf 69825364418639) (lf 3326221)) (node (node (lf 14966579351) (lf 8486529189186280128556) (lf 14966579351) (lf 14966579351)) (node (lf 14295802051) (lf 1035953267077333092) (lf 14295802051) (lf 14295802051)) (lf 108203214782563847118798886) (lf 3547567))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 837765199746654370) (lf 1026920779055136822) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1728595) (lf 666609717644263436) (lf 1728595) (lf 1728595)) (lf 140753663541484)) (node (node (lf 1812111379) (lf 123153758814219) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 1032282) (lf 3959857203) (lf 3959857203)) (node (lf 15101272279) (lf 891797393983979546) (lf 15101272279) (lf 15101272279)) (lf 136905708437720)) (node (node (lf 102815008792731) (lf 98967589650476) (lf 102815008792731) (lf 102815008792731)) (node (lf 855786745484361882) (lf 1035944470984310868) (lf 855786745484361882) (lf 855786745484361882)) (lf 53332287299617) (lf 3277083)) (node (node (lf 2617548835) (lf 117659824472116) (lf 2617548835) (lf 2617548835)) (node (lf 12027664488512300269574) (lf 1103478675124649996) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 66527500755045) (lf 3178833))) (node (node (node (lf 112710479126669) (lf 12080701492) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915460059301) (lf 918836584605384762) (lf 103915460059301) (lf 103915460059301)) (node (lf 102762974726248130400632852) (lf 8191102043237306908684) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 679987)) (node (node (lf 10537312403) (lf 9150395794262824747036) (lf 10537312403) (lf 10537312403)) (node (lf 4094074901) (lf 7896161338824648720460) (lf 4094074901) (lf 4094074901)) (node (lf 52232909840411) (lf 855777394668585002) (lf 52232909840411) (lf 52232909840411)) (lf 2105533)) (node (node (lf 85837127663781805736230924) (lf 837764097147093036) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 69823216705583) (lf 1026938371241181270) (lf 69823216705583) (lf 69823216705583)) (lf 1876195) (lf 3326247)) (node (node (lf 10773348923200854310916) (lf 8265096207105371308084) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1622212) (lf 134701986414640) (lf 1622212) (lf 1622212)) (lf 1941613) (lf 3473755)))) (node (node (node (node (lf 1335429) (lf 3162479) (lf 1335429) (lf 1335429)) (node (lf 10847144912192639614982) (lf 8855274924974350483510) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 112713566560397) (lf 76972793364488) (lf 112713566560397) (lf 112713566560397)) (lf 69826572574767)) (node (node (lf 647215) (lf 15301927012) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 117661435084876) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 8191327223218675843084) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2007253)) (node (node (lf 10256777044238822162438) (lf 8855355975473992138780) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 100617327796375) (lf 9150611993433217990732) (lf 100617327796375) (lf 100617327796375)) (lf 14832804045) (lf 3318163)) (node (node (lf 6375596059) (lf 9150539918246993887276) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 136347898544218) (lf 13624729795) (lf 13624729795)) (lf 1099008066820260036) (lf 3211577))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 1441958) (lf 954863182601158710) (lf 1441958) (lf 1441958)) (node (lf 7449862223) (lf 5903624713299868942348) (lf 7449862223) (lf 7449862223)) (lf 62129856946281)) (node (node (lf 5435957261) (lf 1008922873824018516) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795126800) (lf 14362034262) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9076770979996205891734) (lf 891795196571336726) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16577781975)) (node (node (lf 14563942549) (lf 9150593952646429409308) (lf 14563942549) (lf 14563942549)) (node (lf 94905178124558541550665754) (lf 1117009263874228308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 123710025162911) (lf 3260687)) (node (node (lf 53328528793629) (lf 8855473077860397006892) (lf 53328528793629) (lf 53328528793629)) (node (lf 14295867589) (lf 9150666050922397696102) (lf 14295867589) (lf 14295867589)) (lf 127008828350631) (lf 3227975))) (node (node (node (lf 1188959098322862084) (lf 3473791) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131661) (lf 9150666024534118629430) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151123) (lf 7453160222693544607756) (lf 5839151123) (lf 5839151123)) (lf 140753663541424)) (node (node (lf 10403094675) (lf 1117019160485757030) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 136354475212896) (lf 12148170915) (lf 12148170915)) (node (lf 1777879) (lf 8191327230915257237530) (lf 1777879) (lf 1777879)) (lf 1007675)) (node (node (lf 102265185861787) (lf 8855247897879028072492) (lf 102265185861787) (lf 102265185861787)) (node (lf 4094124061) (lf 1026938369496268886) (lf 4094124061) (lf 4094124061)) (lf 12986944727638820388896) (lf 3440925)) (node (node (lf 11476967587) (lf 126455917625396) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 134699570495500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1621361844068098150) (lf 3375445))) (node (node (node (lf 112711552835717) (lf 12214255627) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915728511117) (lf 9150539925943575281722) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307530389) (lf 7969759128750899150860) (lf 119311307530389) (lf 119311307530389)) (lf 2007251)) (node (node (lf 117108525670547) (lf 8855274910680699322396) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915996995749) (lf 8855392030659290234956) (lf 103915996995749) (lf 103915996995749)) (node (lf 104576584816600607743361050) (lf 7969885257028256448574) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1941725)) (node (node (lf 88521223348365) (lf 11543461932) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309487) (lf 9150666042126304673878) (lf 105015911309487) (lf 105015911309487)) (lf 15504007363) (lf 3309867)) (node (node (lf 125905692565667) (lf 963869282344288308) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 107760394567748) (lf 1663051) (lf 1663051)) (lf 7315693645) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (node (lf 12148056197) (lf 1116991671688183860) (lf 12148056197) (lf 12148056197)) (node (lf 13893198019) (lf 134703731245130) (lf 13893198019) (lf 13893198019)) (lf 1941709)) (node (node (lf 918828892453732493) (lf 13691314252) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8707655931444491223180) (lf 1008908579568877626) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002018649834406036) (lf 7969849200743446724620) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1859795)) (node (node (lf 12147925125) (lf 10469720092) (lf 12147925125) (lf 12147925125)) (node (lf 1098981675319574676) (lf 9150548943038434689100) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6241869901) (lf 999907975907491910) (lf 6241869901) (lf 6241869901)) (lf 14093884496544902529118)) (node (node (lf 8117414157133615939732) (lf 136350985551916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015844126878) (lf 1080987063388209242) (lf 105015844126878) (lf 105015844126878)) (lf 59930430972003) (lf 3522861))) (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 12214550582) (lf 15503515811) (lf 15503515811)) (node (lf 1062970472097415308) (lf 972870983906312200) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 110621361578709332299202606)) (node (node (lf 1695889) (lf 16107044871) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 131955086458956) (lf 11879702695) (lf 11879702695)) (node (lf 119311441649815) (lf 7010483405318030360596) (lf 119311441649815) (lf 119311441649815)) (lf 8121147479)) (node (node (lf 14429642899) (lf 9150539909450900865052) (lf 14429642899) (lf 14429642899)) (node (lf 855784546461073558) (lf 9150666036628746534988) (lf 855784546461073558) (lf 855784546461073558)) (lf 53332690034775) (lf 3227913)) (node (node (lf 10805829783) (lf 8855401020266358947884) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 9150621011627589025888) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029942616163) (lf 3440955))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 9150539923744552026166) (lf 11745468587) (lf 11745468587)) (node (lf 16040714439) (lf 7010429357724455305228) (lf 16040714439) (lf 16040714439)) (lf 62129722695761)) (node (node (lf 5436219409) (lf 1008923970718318603) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 136353804124246) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882133) (lf 7010483408616565243930) (lf 66526426882133) (lf 66526426882133)) (lf 8121147497)) (node (node (lf 14496825494) (lf 8855473069064303984668) (lf 14496825494) (lf 14496825494)) (node (lf 105015911276699) (lf 9150593983432754987092) (lf 105015911276699) (lf 105015911276699)) (lf 1008928926440472734) (lf 3211543)) (node (node (lf 15100813471) (lf 100067638165556) (lf 15100813471) (lf 15100813471)) (node (lf 15369543813) (lf 134701985955848) (lf 15369543813) (lf 15369543813)) (lf 1108016365720846534) (lf 3195211))) (node (node (node (lf 352267) (lf 11543085067) (lf 352267) (lf 352267)) (node (lf 90673421238059478307651620) (lf 12482986042) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134419) (lf 7453178237092054122508) (lf 14430134419) (lf 14430134419)) (lf 974931)) (node (node (lf 14161207443) (lf 9150359765465805717532) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 15301853284) (lf 12550824099) (lf 12550824099)) (node (lf 16711885013) (lf 855775195645329446) (lf 16711885013) (lf 16711885013)) (lf 893021)) (node (node (lf 18143888236557) (lf 819749696221659180) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107373) (lf 8412724221582542372950) (lf 12685107373) (lf 12685107373)) (lf 1013431976714764448) (lf 3277089)) (node (node (lf 15235080355) (lf 918833286070501428) (lf 15235080355) (lf 15235080355)) (node (lf 15503843527) (lf 84670247731226) (lf 15503843527) (lf 15503843527)) (lf 16040681643) (lf 3359063)))) (node (node (node (node (lf 548875) (lf 3457381) (lf 548875) (lf 548875)) (node (lf 125906229502117) (lf 1008905281033994292) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921869) (lf 130849736343632) (lf 44535388921869) (lf 44535388921869)) (lf 16175177901)) (node (node (lf 385041) (lf 14227767307) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 8855473085556978401338) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 7453376395475658784780) (lf 1761367) (lf 1761367)) (lf 2007157)) (node (node (lf 117108525670533) (lf 131951865233436) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 1035940071327088716) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 1071978764487688286) (lf 6510321693) (lf 6510321693)) (lf 17249018097)) (node (node (lf 1302559) (lf 8412634126500250615852) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 1117018059967332442) (lf 4765294659) (lf 4765294659)) (lf 57731139018789) (lf 3309873))) (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 131953610063926) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 108857020432392) (lf 6376005711) (lf 6376005711)) (lf 16175194287)) (node (node (lf 1433759) (lf 16644104312) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 14227816532) (lf 12819226795) (lf 12819226795)) (node (lf 135804653068487) (lf 693636811356061718) (lf 135804653068487) (lf 135804653068487)) (lf 8523800631)) (node (node (lf 100615985488019) (lf 9150548916650155622428) (lf 100615985488019) (lf 100615985488019)) (node (lf 1107989974220062870) (lf 8412679184486756958292) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 69825498701911) (lf 3178765)) (node (node (lf 12819095707) (lf 8855446056262632734764) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 1117015861346893920) (lf 55531042086981) (lf 55531042086981)) (lf 57731273252903) (lf 3277119))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (node (lf 11745452195) (lf 1116992771199811638) (lf 11745452195) (lf 11745452195)) (node (lf 12396644407632502292496) (lf 666609716033650700) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 13577312604388730732592)) (node (node (lf 96767761850508) (lf 8456454155) (lf 96767761850508) (lf 96767761850508)) (node (lf 1080961229026328720) (lf 15435874394) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564384981) (lf 7969786158045244817434) (lf 14564384981) (lf 14564384981)) (lf 1153058410315284696)) (node (node (lf 50031738740763) (lf 1080949680932519964) (lf 50031738740763) (lf 50031738740763)) (node (lf 855787295844221082) (lf 1026937271729553492) (lf 855787295844221082) (lf 855787295844221082)) (lf 53332690018337) (lf 3326231)) (node (node (lf 15100813457) (lf 9150422829054728552500) (lf 15100813457) (lf 15100813457)) (node (lf 8412670172895966150788) (lf 666609718516678668) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1108016365720617126) (lf 3457357))) (node (node (node (lf 81000833945388945089052676) (lf 1080958476085461003) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 131953878499386) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972369429) (lf 7010483400919983849484) (lf 48933972369429) (lf 48933972369429)) (lf 1007667)) (node (node (lf 1220629) (lf 810733700873879580) (lf 1220629) (lf 1220629)) (node (lf 3557187621) (lf 136355548954736) (lf 3557187621) (lf 3557187621)) (node (lf 1843417) (lf 999890383721447462) (lf 1843417) (lf 1843417)) (lf 2105589)) (node (node (lf 85837127663781805736280084) (lf 102266124582956) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12684992669) (lf 8486529212276024311894) (lf 12684992669) (lf 12684992669)) (lf 1859683) (lf 3227943)) (node (node (lf 1351717) (lf 918833288486420532) (lf 1351717) (lf 1351717)) (node (lf 14564253893) (lf 1103490772168654896) (lf 14564253893) (lf 14564253893)) (lf 130857723052202) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408231) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 1080962875072053300) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947084) (lf 134706147213416) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1957999)) (node (node (lf 647179) (lf 15033491552) (lf 647179) (lf 647179)) (node (lf 7449485359) (lf 1080966173606936634) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 8191264172823892541452) (lf 52232775720983) (lf 52232775720983)) (lf 958517)) (node (node (lf 1237015) (lf 918820091930968092) (lf 1237015) (lf 1237015)) (node (lf 3691307031) (lf 9150593979034708475980) (lf 3691307031) (lf 3691307031)) (lf 15101305045) (lf 3187075)) (node (node (lf 6375612447) (lf 918828890439909420) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 126452293746778) (lf 13624713411) (lf 13624713411)) (lf 107598678076771388835266596) (lf 3473717))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 11812520100) (lf 8412634131997808754742) (lf 11812520100) (lf 11812520100)) (node (lf 7449731147) (lf 999917870841004040) (lf 7449731147) (lf 7449731147)) (lf 16040911023)) (node (node (lf 1187857) (lf 1080976068271767563) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 131955623329876) (lf 16040583343) (lf 16040583343)) (node (lf 9076798002144061571270) (lf 8191210135125922136086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16712130791)) (node (node (lf 10805764245) (lf 85770363420700) (lf 10805764245) (lf 10805764245)) (node (lf 1531963) (lf 1026937269984641108) (lf 1531963) (lf 1531963)) (lf 69825364418591) (lf 3162383)) (node (node (lf 14966841503) (lf 8855464070661142249516) (lf 14966841503) (lf 14966841503)) (node (lf 15369543875) (lf 9150666049822886068324) (lf 15369543875) (lf 15369543875)) (lf 108203214755541699262988326) (lf 3195205))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 8855473083357955145782) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 8781316788803793485836) (lf 5839167571) (lf 5839167571)) (lf 1153054011731837104)) (node (node (lf 1812127763) (lf 1080989262411497479) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 125359358771296) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930391) (lf 909811792493494298) (lf 136904298930391) (lf 136904298930391)) (lf 140754200461528)) (node (node (lf 102814874558611) (lf 7527082324569524437036) (lf 102814874558611) (lf 102814874558611)) (node (lf 1548349) (lf 9150666041026793046100) (lf 1548349) (lf 1548349)) (lf 12986944728738600517712) (lf 3326235)) (node (node (lf 2885984291) (lf 12080332852) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 855760903269236748) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 66528037642343) (lf 3244369))) (node (node (node (lf 112711552868493) (lf 12080021515) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 8412634134196832010298) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974708232082422267924) (lf 7010528436916257636364) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 111830139851395718072385586)) (node (node (lf 12147925139) (lf 100066027552796) (lf 12147925139) (lf 12147925139)) (node (lf 3557072917) (lf 954875277229064268) (lf 3557072917) (lf 3557072917)) (node (lf 104576584825608357357961290) (lf 999895880608383024) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2007277)) (node (node (lf 88521223397525) (lf 112161729380396) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823216705567) (lf 8855473100950141190230) (lf 69823216705567) (lf 69823216705567)) (lf 15369789635) (lf 3162411)) (node (node (lf 11611185315) (lf 8486457135990288580660) (lf 11611185315) (lf 11611185315)) (node (lf 14497136836) (lf 1103512762401538096) (lf 14497136836) (lf 14497136836)) (lf 7584194661) (lf 3490139)))) (node (node (node (node (lf 1597573) (lf 3260783) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109417990) (lf 9150422830154240180278) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1062970472097464516) (lf 972859988789870600) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 69826438291535)) (node (node (lf 81605370723245044590002182) (lf 15301640203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 13690945612) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 972854492306014220) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2007221)) (node (node (lf 10256777044239291965446) (lf 9150503880653881835548) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015642742935) (lf 1026932873683042380) (lf 105015642742935) (lf 105015642742935)) (lf 14832803997) (lf 3482023)) (node (node (lf 4228112407) (lf 954857687458938924) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 8855464099248444571744) (lf 14161600707) (lf 14161600707)) (lf 1099008066820260004) (lf 3227961))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (node (lf 1441956) (lf 8265096208204882935862) (lf 1441956) (lf 1441956)) (node (lf 13893198023) (lf 6051198665889813790732) (lf 13893198023) (lf 13893198023)) (lf 62129856946257)) (node (node (lf 2214731785) (lf 1008922871206674443) (lf 2214731785) (lf 2214731785)) (node (lf 1369155862660497424) (lf 123159664394326) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9076798002144061472918) (lf 909809593470238742) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577781943)) (node (node (lf 10738647188) (lf 1008892086894460956) (lf 10738647188) (lf 10738647188)) (node (lf 94905178115550791936065562) (lf 116556688998484) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 123160269340878) (lf 3293455)) (node (node (lf 53328528777233) (lf 9150620983040286703660) (lf 53328528777233) (lf 53328528777233)) (node (lf 15369609413) (lf 1080990362862747750) (lf 15369609413) (lf 15369609413)) (lf 135805726941383) (lf 3260743))) (node (node (node (lf 145136138895364) (lf 3506559) (lf 145136138895364) (lf 145136138895364)) (node (lf 24741897609229) (lf 1080963974583681078) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 675616915288408076) (lf 14430150867) (lf 14430150867)) (lf 140753663525040)) (node (node (lf 12013707411) (lf 6715389547731715719196) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 15033417824) (lf 12148170899) (lf 12148170899)) (node (lf 16711885015) (lf 8191210140623480274976) (lf 16711885015) (lf 16711885015)) (lf 1007725)) (node (node (lf 102265051635858) (lf 9150395803058917769260) (lf 102265051635858) (lf 102265051635858)) (node (lf 4094074925) (lf 1035945568885227606) (lf 4094074925) (lf 4094074925)) (lf 123710025212065) (lf 3490077)) (node (node (lf 12013838499) (lf 131953475846196) (lf 12013838499) (lf 12013838499)) (node (lf 13893165251) (lf 76974069186572) (lf 13893165251) (lf 13893165251)) (lf 1621361844068098148) (lf 3391829))) (node (node (node (lf 112711552966797) (lf 1035927978913873974) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460010125) (lf 9150548933142830039098) (lf 103915460010125) (lf 103915460010125)) (node (lf 117112149942421) (lf 8191120057635816423436) (lf 117112149942421) (lf 117112149942421)) (lf 2007219)) (node (node (lf 117110136283283) (lf 837755301054070812) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915996995733) (lf 9150539935839179931724) (lf 103915996995733) (lf 103915996995733)) (node (lf 104576584825607806998102042) (lf 8191246185913173721150) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1941693)) (node (node (lf 121506840682645) (lf 123156845821996) (lf 121506840682645) (lf 121506840682645)) (node (lf 105015911309471) (lf 1080981566769725526) (lf 105015911309471) (lf 105015911309471)) (lf 15504007331) (lf 3375405)) (node (node (lf 125906229436579) (lf 8265105214304626065460) (lf 125906229436579) (lf 125906229436579)) (node (lf 12175202411205714526218) (lf 134703328591940) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 7315693613) (lf 3375457))))) (node (node (node (node (node (lf 548869) (lf 3375461) (lf 548869) (lf 548869)) (node (lf 15369412773) (lf 98964502954036) (lf 15369412773) (lf 15369412773)) (node (lf 113263389532354) (lf 122053643190352) (lf 113263389532354) (lf 113263389532354)) (lf 1941677)) (node (node (lf 918828892453707908) (lf 13690830859) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8707709976289488486540) (lf 8486529196882861523002) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9002984002601856041108) (lf 8191210129628363997196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1859763)) (node (node (lf 14295408773) (lf 123155772080156) (lf 14295408773) (lf 14295408773)) (node (lf 1098977826827436180) (lf 963882478899740748) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241869853) (lf 8781650087062056714310) (lf 6241869853) (lf 6241869853)) (lf 14093884496544902529086)) (node (node (lf 8117414157133615939724) (lf 11543756844) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105015575691422) (lf 1117015860944044122) (lf 105015575691422) (lf 105015575691422)) (lf 57731139264581) (lf 3178801))) (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 12282355879) (lf 123157516910646) (lf 12282355879) (lf 12282355879)) (node (lf 1695823) (lf 972881979022753800) (lf 1695823) (lf 1695823)) (lf 13503584176538181550126)) (node (node (lf 1302663) (lf 16107233392) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 136353133035596) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631495) (lf 8191210134026410508308) (lf 122609976631495) (lf 122609976631495)) (lf 8121147447)) (node (node (lf 12282224791) (lf 954848891365916700) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220161190) (lf 1117004866230616140) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 53332690034767) (lf 3260681)) (node (node (lf 12819112095) (lf 9150548925446248644652) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 1035951068054077536) (lf 1613893) (lf 1613893)) (lf 57731273482311) (lf 3506491))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 102815948431523) (lf 954863185017077814) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 7231790286609372577804) (lf 16040845519) (lf 16040845519)) (lf 62129454063665)) (node (node (lf 10805715085) (lf 117656200593419) (lf 10805715085) (lf 10805715085)) (node (lf 16174686381) (lf 14362329174) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769431) (lf 7969732114849716273178) (lf 66526963769431) (lf 66526963769431)) (lf 8121147481)) (node (node (lf 14496825492) (lf 9150620974244193681436) (lf 14496825492) (lf 14496825492)) (node (lf 105015911211163) (lf 1008922873220038740) (lf 105015911211163) (lf 105015911211163)) (lf 122609909481630) (lf 3227927)) (node (node (lf 10805813393) (lf 9150404814656219037748) (lf 10805813393) (lf 10805813393)) (node (lf 125908377247941) (lf 16442327048) (lf 125908377247941) (lf 125908377247941)) (lf 1108016365720846502) (lf 3342667))) (node (node (node (lf 614411) (lf 918828887084204043) (lf 614411) (lf 614411)) (node (lf 90673421238059478307651596) (lf 123157785346106) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 963886882651390098) (lf 7969687071156861091852) (lf 963886882651390098) (lf 963886882651390098)) (lf 974899)) (node (node (lf 12013756563) (lf 774704906270769180) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 131956831289446) (lf 12550824083) (lf 12550824083)) (node (lf 1777877) (lf 8191246172719034187814) (lf 1777877) (lf 1777877)) (lf 892989)) (node (node (lf 15944730714125) (lf 8264961094718503436332) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 8486511197877514797142) (lf 12685107357) (lf 12685107357)) (lf 9445746397716005191840) (lf 3227941)) (node (node (lf 12013887651) (lf 8265060178308352278580) (lf 12013887651) (lf 12013887651)) (node (lf 15503909063) (lf 90168208523300) (lf 15503909063) (lf 15503909063)) (lf 15235375275) (lf 3408215)))) (node (node (node (node (lf 286739) (lf 3506533) (lf 286739) (lf 286739)) (node (lf 125906229436549) (lf 9150611980239078457396) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336231399437) (lf 134706147213392) (lf 42336231399437) (lf 42336231399437)) (lf 15906676941)) (node (node (lf 647185) (lf 14362402902) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 9150620990736868098106) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721043) (lf 8191246158425383026700) (lf 52232775721043) (lf 52232775721043)) (lf 991349)) (node (node (lf 117110136348821) (lf 136349911810076) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228309043) (lf 1117004865827717196) (lf 4228309043) (lf 4228309043)) (lf 6241820749) (lf 17249018081)) (node (node (lf 2214846491) (lf 8486421102795223040044) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 125352782102618) (lf 5033730115) (lf 5033730115)) (lf 59930162274341) (lf 3375413))) (node (node (node (lf 872488965) (lf 3424627) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 136351656640566) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449747535) (lf 999907975236206600) (lf 7449747535) (lf 7449747535)) (lf 132507192058063)) (node (node (lf 1695903) (lf 16643981323) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 123159530176596) (lf 16040452267) (lf 16040452267)) (node (lf 122609976533143) (lf 7969687076654419230742) (lf 122609976533143) (lf 122609976533143)) (lf 7986798679)) (node (node (lf 118209782145171) (lf 1008892084881145884) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120623157) (lf 8855401042256591503444) (lf 8120623157) (lf 8120623157)) (lf 69825498701855) (lf 3195149)) (node (node (lf 14966579355) (lf 9150593961442522431532) (lf 14966579355) (lf 14966579355)) (node (lf 11953940561512599404548) (lf 8855473108646722584676) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 61029808136231) (lf 3309887))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 8486529194683838267446) (lf 12550791339) (lf 12550791339)) (node (lf 12396716465226540220432) (lf 7969660049559096819724) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 132507192107185)) (node (node (lf 1204243) (lf 1026943867054456843) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 16107044954) (lf 1466419) (lf 1466419)) (node (lf 136903762043093) (lf 7969849208440028119066) (lf 136903762043093) (lf 136903762043093)) (lf 140754200477940)) (node (node (lf 85232590957989897410068490) (lf 1116978477951549468) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844155546) (lf 8855473099850629562452) (lf 855787295844155546) (lf 855787295844155546)) (lf 53332689952801) (lf 3195163)) (node (node (lf 1008894837821505680) (lf 112162266251316) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1630279) (lf 1103463281961631756) (lf 1630279) (lf 1630279)) (lf 9076870067985174806694) (lf 3490125))) (node (node (node (lf 81000834017446539126980612) (lf 94566456066059) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511147) (lf 136351925076026) (lf 103915728511147) (lf 103915728511147)) (node (lf 46734814781461) (lf 738667311682322444) (lf 46734814781461) (lf 46734814781461)) (lf 811091)) (node (node (lf 46732801187861) (lf 8264952078723155656732) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187605) (lf 16107159664) (lf 3557187605) (lf 3557187605)) (node (lf 16711950553) (lf 8781650069469870669862) (lf 16711950553) (lf 16711950553)) (lf 2105581)) (node (node (lf 85837127663781805736280076) (lf 8855274919476792344620) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 8855464093750886432854) (lf 1564735) (lf 1564735)) (lf 6913040483) (lf 3260711)) (node (node (lf 55528357404707) (lf 7896161325630509187124) (lf 55528357404707) (lf 55528357404707)) (node (lf 14497136836) (lf 1103492971191943216) (lf 14497136836) (lf 14497136836)) (lf 129757540335786) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 1106053) (lf 1106053)) (node (lf 10846928735012479320070) (lf 1116991672091082804) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 100344827939107644646129676) (lf 666609712007053320) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 69826572574823)) (node (node (lf 385055) (lf 15033171979) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 1116994970625966138) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 8781559983183671934988) (lf 48934106488855) (lf 48934106488855)) (lf 2040053)) (node (node (lf 10256632915856606773254) (lf 8265060165114212745244) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 8486529206778466173004) (lf 34638307581975) (lf 34638307581975)) (lf 15101305037) (lf 3195139)) (node (node (lf 2080595991) (lf 8412670155297269645356) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 1117024657037197402) (lf 14161584323) (lf 14161584323)) (lf 107598678076773038304034852) (lf 3506485))) (node (node (node (lf 2483134469) (lf 3408249) (lf 2483134469) (lf 2483134469)) (node (lf 11812520100) (lf 8486421108292781178934) (lf 11812520100) (lf 11812520100)) (node (lf 6375989319) (lf 5534689831825006821388) (lf 6375989319) (lf 6375989319)) (lf 1080995317645164718)) (node (node (lf 1140957193) (lf 1117004865827602443) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 136353669906516) (lf 1450033) (lf 1450033)) (node (lf 8191327264458147414166) (lf 855766399552307222) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16712130775)) (node (node (lf 14563860629) (lf 8412724189696705167388) (lf 14563860629) (lf 14563860629)) (node (lf 34638576050203) (lf 1035944469373599828) (lf 34638576050203) (lf 34638576050203)) (lf 105785658228184424395685918) (lf 3211535)) (node (node (lf 8191210140627843104918) (lf 9150611975841031946284) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289283) (lf 1080989263351119972) (lf 117111747289283) (lf 117111747289283)) (lf 131407143526599) (lf 3162439))) (node (node (node (lf 1188959098322862084) (lf 3408255) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 9150620988537844842550) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 6272568601973985820684) (lf 6107603027) (lf 6107603027)) (lf 132507124990128)) (node (node (lf 3422740499) (lf 1080989262411497483) (lf 3422740499) (lf 3422740499)) (node (lf 12282405043) (lf 126458870415456) (lf 12282405043) (lf 12282405043)) (node (lf 15101272279) (lf 972862187813601306) (lf 15101272279) (lf 15101272279)) (lf 1040507)) (node (node (lf 837756402579759250) (lf 8264952087519248678956) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4094124085) (lf 1080980467258097748) (lf 4094124085) (lf 4094124085)) (lf 12986944728738600517664) (lf 3375389)) (node (node (lf 2886000675) (lf 123157382692916) (lf 2886000675) (lf 2886000675)) (node (lf 12027736550504384708614) (lf 76973666336780) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 66528037642341) (lf 3293521))) (node (node (node (lf 95118293049477) (lf 12214255623) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511141) (lf 918836587021303866) (lf 103915728511141) (lf 103915728511141)) (node (lf 102762974726246480931749908) (lf 7305676342096147333132) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2023669)) (node (node (lf 14295408787) (lf 9150404801462079504412) (lf 14295408787) (lf 14295408787)) (node (lf 33538661720085) (lf 8265096220299510841420) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357961242) (lf 8191327243009885143088) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2007261)) (node (node (lf 86322065875085) (lf 116559775957036) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732412989545260630046) (lf 9150621006130030886998) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 15369789603) (lf 3195179)) (node (node (lf 12148056227) (lf 9150539922645040398388) (lf 12148056227) (lf 12148056227)) (node (lf 1769670) (lf 999903578733396030) (lf 1769670) (lf 1769670)) (lf 7584194637) (lf 3539291)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 112162400469046) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990904631520952460) (lf 999881586956746760) (lf 990904631520952460) (lf 990904631520952460)) (lf 69826438291503)) (node (node (lf 1187975) (lf 15435874311) (lf 1187975) (lf 1187975)) (node (lf 7449468967) (lf 123158993305676) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215052822) (lf 8781650055176219508748) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2023543)) (node (node (lf 84023517546408279781031942) (lf 8265096193911231774748) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 8855473095452583051340) (lf 135802505322663) (lf 135802505322663)) (lf 14832738461) (lf 3514795)) (node (node (lf 6375596055) (lf 963864884297777196) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 9150612004428334268512) (lf 15235342531) (lf 15235342531)) (lf 1099004218327990436) (lf 3277113))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 8412670160794827784246) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 6124985642184786214924) (lf 14966972619) (lf 14966972619)) (lf 62129856913489)) (node (node (lf 3288473609) (lf 1117009264881107028) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 125358687682646) (lf 11879702701) (lf 11879702701)) (node (lf 9076798001593970114710) (lf 999881586957221910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577650871)) (node (node (lf 118757994446996) (lf 8486529180390187106332) (lf 118757994446996) (lf 118757994446996)) (node (lf 105016045559979) (lf 8412724220483030745172) (lf 105016045559979) (lf 105016045559979)) (lf 1008928926440472734) (lf 3326223)) (node (node (lf 1297054836638056464) (lf 9150666019036560490540) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 13758931077) (lf 1117019159881777254) (lf 13758931077) (lf 13758931077)) (lf 135805726941351) (lf 3293511))) (node (node (node (lf 145136608681990) (lf 3539327) (lf 145136608681990) (lf 145136608681990)) (node (lf 59926403964941) (lf 1116992771602710582) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916739) (lf 8781325796003048243212) (lf 14295916739) (lf 14295916739)) (lf 974965)) (node (node (lf 14161191059) (lf 94568469331996) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 126459138850916) (lf 12550856883) (lf 12550856883)) (node (lf 15101272277) (lf 7969849213937586257956) (lf 15101272277) (lf 15101272277)) (lf 1007709)) (node (node (lf 102265185853586) (lf 100067101294636) (lf 102265185853586) (lf 102265185853586)) (node (lf 4094074909) (lf 1080981565830021206) (lf 4094074909) (lf 4094074909)) (lf 123710025179297) (lf 3522845)) (node (node (lf 15235063971) (lf 136351522422836) (lf 15235063971) (lf 15235063971)) (node (lf 14430036163) (lf 81371712847892) (lf 14430036163) (lf 14430036163)) (lf 15906660523) (lf 3424597))) (node (node (node (lf 774704907479523460) (lf 12483354682) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130303739076749) (lf 1026922976333479994) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307415701) (lf 8781415867995595816972) (lf 119311307415701) (lf 119311307415701)) (lf 2023651)) (node (node (lf 10537312389) (lf 112160655638556) (lf 10537312389) (lf 10537312389)) (node (lf 99517816152213) (lf 954875279644983372) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810525) (lf 8191327250706466537534) (lf 1810525) (lf 1810525)) (lf 1810621)) (node (node (lf 103914654638221) (lf 125355869110316) (lf 103914654638221) (lf 103914654638221)) (node (lf 860289795624386718) (lf 1117010363788755030) (lf 860289795624386718) (lf 860289795624386718)) (lf 1859779) (lf 3440941)) (node (node (lf 12148121765) (lf 9150548929844295155764) (lf 12148121765) (lf 12148121765)) (node (lf 12175256455500754599946) (lf 134703462613062) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7315497005) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p31603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x120a244c69b09110c1634e830486171a7418543038d3a0c0a367c6970d9d1b4e34b86d29a231a746af41bf80a6344202bc1bf00ad37ee2a98dfa8f0315fc015418390521e020c0c1830dfe0602366c4d90d6e1b3272fc6130839017e05f805e87d701541f547af8ff61eba72ec0bf0ee1396e18a8770933f14b44cf4e5987620e923e3c7b10f8d395e06881169cab009c1e64e53804a057a728c1a50165393e01483cc9c9b048c0754db587ce12ea39bc73704851cd602687348e7703146da409d8e760272725c4ed0ad51cb6396806e9c9311140594e4780923752722c7b70e41390e27685629c8312342a347bb8f7602726dcc2971b711f1642187c49c7f0a8c05947358622087a02dc049013a1cd4420872100b600146dd4e3d859202ca02cc04900b1377e04e8ddf0231016602c800707a538ee02982a5016537ee02f8dfb038138c60cc80631c6138e62a4844c9c6f00fc0434e358a921142719c3170ee138c606a83171bf138be18683889c5b00bc0374e2b817e10c438c4de9885201246f44e2980920f52713c09d0e6a21043e9844e8e7f1cfc04e4e258a920702711c04100fd388602481189c3f0e541f9471980921c6270ec7350139386e024805e9b7736ec10c4d699ad20af2416c849105a19d270cc7250f15385e6d8805e9bcb012402c4dc9809200d402c47c18a9e11423b8c0490f821fec3b88217001e00146e447c180921ca43a58de48f771eec10e47ad903e1eb23bdc7fb0ef51d063d887c08e5b1cb404e40f18552194a018c031009202f40b180590e8203c20dfcdfb037d1cc639287309c2b140422c852509ed384e2928ba09c2306b46e54e0f90ae1e8e42487a28e671f643d887329bbb032413c8ddc9c1b1bac41b8849108d1c7e38f87e09c17215c3f7c8490fdd20e641d88388e7b1cf404e4e098fd6201442e47dd90921f72384c6ab0a5a1c22703c1ad0711381606d815e9c070ad41c24e0185aa0dc419d485390aa214c6ce47418e82210c3914dff888e150a6d7c0a11b5d1dde1208737813a1cdc3bb477590821dd26fec1d70b5e087a3b6c8330ed937ee3b1872590661c926fcc04b013a377c08f47a190aa1e823c4c7770f120aea397c8430e5d34b633a86eb1a5a20aa6fbcdf30e1137d63478d9d1be71bac69688529bd734644034dc38cea370c4034ddd807e01fa6ecc8430eed1eee6ee876c8ed301346f5472d8e6a2104396471b8082020a38ac7690ee21c5438d87210f7e376239cc73901391c6604e87350e721c5438c87210f7637666ec805a9be302741ea87391bdf20cc3dd4ded8ee21fec3df4deb83ae08626f4c39107a9379e06a8dda8e8f012c05f809d0e6a1ce438a87190e421d1c6f2c0570006045a3c4c8430f11378e0d383849bb7376c04e4de190661d1a6efc7471bbb20cc39c4ddb8e76358408b478d8e361e326ecc00707a91d0e42087429baf012c01980bd1bab015c6d8c09d1b621c823a9c81f0ea5374e0d683849ba30ab41c24dc59b8a1da26e7c197022d373642087689b5b02846d647b790821eda3a7c09d0e9e1cde42187369b970a9c1c2476f837e02746d887608e931d2440f876e9b93045c02b8dc78e86371642087209b8721544154dc18e361dc26dfc2b1065536f606181be9b771dc404e871b0e7936e60eb82169b6f03840af4db5857236ce04e87871b63210439a4daf807a01fa413c64b0e3b1c744134dad81460e126d5c6a10e0e0e0e68d86ca87030e0c05683809b531a6c1dd851b09051b4634d84cf0da1369e0f181e50d15369634b84e50d991c7e38f883e9b4704ac1954da180e610926cfc14b02d936763508d868f2321243c84d9b86d604046ccc69d05ae0c126c6c6eb0ab236344234d978d7235f26cacd550055364e35687089b230d9c0808d8f8d2e0b641824d8d90921ffa6c5c1c7020606126c4c69b08ba134428e81030909361e36b87089b0b1a6c16c8109060920be41786748eb71d6c3efc83b0fbd360e34b86b50d9d36063fa88050f4d1fb642a87ec9aff1fb442a88349afb1a5c3664d7b89361f6c3f2c8550fc91e4e41d87929af30ab41294d778d9635d62aa8d73907220ec4004d718d32166c37d84829adf07740ed83509adb12bc25380ea897b0e6c25e4b17962e35ae6b585d10bae2c826b5cb250ba62c7a58bcb1b1632175458b46d58e1e1b526b4c76910821e1a6b3c36506a1359622181b3095e14fa3d5c8410f55358e3de8d61903e1d226afc36305b20c0a6aec1a90a85356e2fa8d598d22165c6abc6eb101620ec4254d5583ba077c3454d538d6e14f26a8c6530cba0aa46a7c4470165353606f84669a97145c2114d498cfe1a1425c4d47835214fa6a2c6b50da5350e28b84249a83027c05381ce9a7f26141b28a6e9a7b1a5c36a4d3b815a073a69cc0cb059934de1548636897b10f420344b7897a1a0425b45418d3a081c2d0453d8a8202bc29e4d35841e07f40154d338a3e0db43804d318a3e1c02697c4f50dd61fb4696c855108934ae0f08252901321244044d2984ca349e375878110522132692c5170e01348e344868104560caa690c6890d0206ac0d683289a3f17046884d1d8a0213da68dc8351a3321544294d1781d20562597cb2f168613145b44b2f898e13245974d1586c2260a689c45f08c200aa688c1e1055608c2687c5f70a16104a365c68f0d95) (ReplayFast.packedGroup 6 0x17041184f519006212a7a7c2ad01653d3630285ea9e97034406a8c389e93039c0af4ddf8096377a7a3c04700553d162bd86bd0d153d0e14781d504ae09027a0c4390b520f5279fc64305793cf60d580e102653cee16b836b06093ce6156837e9e6f0d1c6bc4f358192020a68dcd1b1b0d3cce28f807d03151b5668c870489df13bc36a4f318ade164a797c455098611ca796c5b31026201a793c4551e4d3cae2ab8f2990062172793c4c30e1211cc3ef88589e4b04041824f238a2a1c02790c51509053c7e35c870d0d9d3c262fd8f089e3b120c342859a9e370ab41c34f198c021c0278bc70d0e013c56418871d0c993c4e3f0884a9e231adc6be4f0f8f9a105a786c5290a02155a785c7dd1012164433784709e130eb420b44fd8a6213f2783c2d906093c1616b8ef29e071afc1944f0187823bfe22e84869aa3032c2b181a91aa13bf638887009df71c442b54ef988ba121277bc2d7060d3bd626f84829de71afc09583289de3092c6b34eef8ae617a2776c36f06993bae3ae884a9dd3136c1fc4ee78d7e04ac772c4db09713b8e3ff85549dc31afc0958edf89a212e26b8c3c11ae13b7637e86f30ca53b6e29484f89db31fc476bc7df08e53b5622585f708293b4e2bb857500553b462648471074e109271ec2c11c793b3e1b287009d77140c75d4ecd82061212765c0ef02e13b2626f85629d8f1e843ab4ec5849617aa761c84505a61e8419e4e0d9c1a1b2a760c24b06953afe169833c9d7b019c030844b08293aee22b84fa9c0f0ab41a38e069a2f0e4475941cb8886068c2538d17039614fa75cc5790bd11ebe39e87af06ed3ade28c818a9d6b00d4759c3d51d6339146f24eaf992e16bc6464ead835603840ab4eab8c7e16a43114ea98626045a2b4c4ed0acb15a437885649d4f064c02b4ea5833a0c5c08b4ea38266128c0a34e758c0639d23c4c25703aa1e223c0c4d30ac516f62c087808b6f16dc2de868a9d4314743804e9f854e0b3274ec39f073a1a2a74dc36b06051cde0328299066e1cda6e2cdc504313a66019805c9d2f207c3f884f49cff063c73f4e9585ae0c0a749c44307d53a4602881b101653a3e39587d908a13a3630285ee9d1715cc2cd4e89862236e2728c0511ca13a1e2b785949a9f146c3804767836a353a0f9c1d504821d9c0f94da9899a11746d44e85871a0f4a741c62b01653a0606c81329cff00bc0b280569cfb143c3754e7b80260f5273cc4471cd939de14885ab0c82188a6a7c2b51a9d39d62b985ee9ce718042f74e71862a373a13fc2d3067109f613f827d0e0139be24c811e9cdb0ad431b4e6b8bde15cc2c082109cd30e4c1f54e679aaa0842732cdc10e52386a142c2b51c910a0614286fd05011e2614787890481398e2fa881a82ff00fc063827d02fe01fa730cd570b29395e01280e3060a0842718c7eb0ce938b63928e1a9c57181c1434e29861a0e1a710cdc71bc938761cc83970d1538060cd88049bfb37946e38dce9bf70ad41c34df7851e0ae26fac0bf051e1de6019825703aa09046d587789baf1c3469e47678ece1de2196c84b10061552192c3250d060cb26ddc6c9066536ae3928de480bf012402f4d93809237ea396c0610e5934760268dba8f7701343dd4d158dae37da687c0671c551c56027871490ab06446eb47c1885a1f02428c29d1c61213e0278dfc8063034c018484d8dae37d2424c1911cad211e0c88e20908710ac714484180c238b241dc6db1c0120ce36b8daa905f1b5c6c9405d8092017227ec6d909f913e636c84f889eb1b6427a45958d22165210bc04d042d01be030806e84830194120414f80c6053a1ebc04f07ad0f5602783d487fb019c1fe43d3809e0f4a1edc04f07b50f6602783d88437013410d421f809a087a10cc04d04310876026821c823f012c08f41198096046208dc04b02350476025811c822f012c08b406d80c201b2414c44b1a1d0be634a82f888eb1a4c23a44798d2611e223bc69308ed11ce34984728487019412143ff80ce0ffa382c6d70e090ce636d833889f71b6427d44f78db213da411c6d91a390cf636d833c86771b6c19d44718d2611c2383c6d70e0d1c2e36b870a9043345448645978d22165a2c8c6910b21164e34885928d9b1a5c366481f907620ba3f4c83b0fd1202e41d880a9037212442347cb90921f2a3acc8490eb11e76419879c8ecf20cc3b34805908238723e1c84110351ece42087c28f531ecc3d447998f661e623c2c7b30f091d7e3d9875e9007201440147f5900a1fd23f5c8050fd51f8640287e08f9f20143e7475d900a1d7240bc829102d1f3641487cc901b20a4406471790aa1c5a409c85510251ec63d888228fb31ec43ec47fb8ff6208240cc7fb10311fe640f87f88f3f207c3cf4765903e1d9200ac84300291ed642187b48dd72144375484b909e1baa423c8470dd5211642286ea90632134375482b90961baa33ac8310ce91c5e4158674802b1c5c00a4057817a012402b4e15866e066414c83769b7301346dc4dcf81aa012c6e74d8b8a3a362a6c7c6d91c291c2636b87088da31adc3684d8586c6363a6afc3631b091b5634b86d49a8b1a5c6a2459d8d321672183c69d060d0c2634e83089a3f014c68f423180a608c2242c69b090904ce02881328b371a642cd45a18d3216822cfc6990b3d122e34d848a890f1a6c24344838d36)) (q (ReplayFast.packedGroup 6 0x154a796c5d11e593fce3548ff280b3030402c503785260af279fc0c51e7d3dce0268f728a6f10b429b4f5581823d52755c4391d5539761488e5c9b3f0d6c6cf4fff8c0e3ffa0a7c19b029d3efe34d8fbe9ecf0a9c7b34f7783523dda754c19d1d5113f622c84fc9db7140476d4ebd8bee3af2818c7110cb940ae305865c8f83030c3e04fe7886a0ffa427c29b109d3bd628a8ef49ea706bc0ac48c38192230a797c51f1fcd3c961b58f249a0717446814eef85663d4a721c1b51bf534ae2848f2e9093012c424486b86ae21aa46cc2d92055233e3018eee917b06bc80444d58e1e1352436c2ab1a5513ee30084fb0c06235c43a860710da07c445e48cb807e084245ec0610be60194436835d04d21e1434a88cb0db21baa45ac5af0e2921be1cd83f290d7018c0328ebe90d3111c3bec2af016513ee43a877d09f51f4622585548efb21a429185f300c6019c30386030fa21df43f688b490d3181c43444fb89f621d23e8c06100ca21ac43244fb8fa213ea434c35d10c9219e36b86d9119913ee27d86fb0dde390a3e8c8670be63af43e487d10f9a1fb43c2860710d121ae13481f1113921a62f9886906ba180c435486980c6019c4378edb10d121ae34a88310dae0184032886f11b21e0e0f8826889f7219c37d85f300ce018403286070c0621ac467835d03e209a43be87830fda1f3c20b83a7075a22f427d84e7090513ee031806708a613ec46448b589f2224a433c8670c1e221a433c89d10ce181430088b490cf40c44338613110d40c634a85f300c201940f8835d04d21e1481885f300ca01840f8835d04d21dfc40586ef0b2617442eb88a31b06181445b48678c0a219a81ac2df064d40ce2788d3ca06319a4375502f899a120a816c4db096d40ae1b1834a9d6717d42c8421b9d66086a814c6870b95409e2b986030b393d6e7ad85ea90fb0c5443e5025817e1c52811c6890655408616c83630699407e74081468e2b3acc38a501d888e06d42a1465b83ae196a80dc043022540662819018950f175c2ea8a86a03314442878914a02f0d7c1b0895ca02b145424250138d5e1a943558bbea023032c2b2500f819209e4166500d81de3c9a590cb51075a2c822a9c55308a1402e0e9829d042d367e2838d9e8afb15f401543838d420e0c382500981d2057a803c43f0a854016302857f080617a2801c1b1070d40060ec82309fff092c1414f2d8ade340c30b8f2c918709c471148bb8bf6164245cc8c31176131c45c48c3899213144614ffd8a3e062a7fdc50308ae11c27a8cf510ab53fe61868e069fef067c7fac49902313fce30b85b09fe31a2434184be908310244204769852e1da27c2c5031f093fbe2b8859c9fdb1a1433f84ba9fd715bc2c845cd853a38ca2e4c5cd0cfe17227f4c6a10e093f9e309807d08493dd60cb8f749fcb07c42fe85969fc714242ab4eb3802600147594fe181da06e409e4fdf8c12166a7eec36f1e4d3f6e2808d149d6b11542384d07871a3ad2682ce19057530be02a805108ba12ea60fc05500a230d460f8497185d339e27886d309e233bc35a8d3d0e1a339c4504cef8156029c2a14749843e1d2408f4ce7815602a402a80530b4618dc6828ced19ce16a46774d059fb634142d58d069fb716b42d78d0c9fb302a4053805300a20c9435c832b05be0e12799c36d1e651ef62b885ca80b31c9c3de80589faf17942f385c49fab371c08e4fd38522347238ac71504313f46342868903d536ae6d587d48047007401180291a26121a7e7c6330af217127e6c41b1f970e54203476f83261dba698c3671a61053e279814e87470e8c3454fc9813e0e54022802a8cb70a5c10f447f808a0f3423f83f68caf195c377865a9f8f039425581329f8b1ec43114fc3906e20242c84fc18d461b2a7dfc45d1f7b1afc3454fbb834e3d3a7dcc6a10d9511be337846f0b293c9e2848f269f670d847d94fb78dfa1bec0c38185007a020a7dac5710b353ece2ff806b10621f3420c4fb18d7e12d27d7c6f10dde10042114fad8a0214a427a4fab86da184c03e82869f530ed41e2802a8eb705cc3ad84769cab006472a4fa78082021a6e2cdc51bc93e963f2849c9f4715bc3488d2c996b32d418a8ce29f43112c1964f9f9ea2155a7cec4eb1af9135626a8f109f3707c417c4f998cea3e5e3f084709f2b147c2114f938c2a17c27c8c4e709093e3e30a87069f1b136c1f383f49f17052c19d4795901a1e527c4c6bb1b693e1e28a84cb1df13e1622b84729f071e643f14f7b805e379268bc8310e3a1922413c82710613316418880d0b2132962188d1698db37cc383416982d23dec652816718d905a60b48cc49f0314a427b4731805e379439888408e3f1c7c2394ed79dae20aa7bfcf1308e13df634786cb106e328e404881b0cd2164a0b4cca302d2318a7bdc16302ca31120f4c6630cde126a0f3c1e703d21a2a7bcc7ef0ffe155a7bbc55f0a893dd606a8dde9ee70a740d087389ee304141854f6f89560e741f545378a9614da7b6c0c904e2020a7b5c1ad068e055a7b4c6a90e0d3d9e06581a701653d9606581a901653d8e151826d1a17076c1294d038bea3cc2429c853106933ae6858ceb0b5e340a7b0c3df00553d660288f589ebf10342058c469d633ac41e94f5d9c1613da7adc5f10c0a101a7acc055096d3d5e0638c4c9eab10ac75883d89ea7) (ReplayFast.packedGroup 6 0x1fc43ef8ffaa27f1aac296913ea39b14b483e51cba35e47260208188a38f0d3478d80a1034e3eda78dc3511e360d328e2c50f1625470e26c86d2a3831c3436651bf877a10724f1c50b0a12278a8dec81b10ae1c128ddc0ed235d46ce35d91b2a3730f9c1fb45718ae2167a86ac3e721a946de35e91b2a36b18247f751b387ce172a584cb09235946c622b8822a35f06140c480c7010546b68d6850b0a022bd28d6caf70a0a2cca8d5c6651efd3e0622b8f80a35308242d051a7a2c6277a8d2c6a70d4629028d1c5090a062e1a8d0d19b0695467e2808b3a940f14045034ee38d421a9c3518a589b1714740818d8b0e360622503cd8f0a4a3b8a4fdc9fb140e149450049fb8a5a14a44fd519d869a466e17282e70055466635386a514453e862858fa0a05f1174817519786ba261a6f3c04b1bcd46561e091929e5314b42638f291fd1464e28e810309ce122a8c8c52d1575463e35c84e90da546362988fe8a317185c2ea8648a3132b6c1978a26a123183c84851878a5a131c1c1518589ba35128c1c4f11a89460635b86d2a26b1b6489a517f889601ac20a517d83e235628bdc56f1a06201c4068d19102620f483e8ff3092642528bcc17502b145de33682f8a2eb183476751738c1216828b8c45909e945be1ae8980a2db0d744be515386ba07c48a94b5b8a522d6a8b5c70d09ca34f28b4d1690a0a140458a5169970e142c58751678f26459633882f891cb0d74472516386ba26128b0c03d019201fa868c5310a522daa85fc2df21a2036c1a848ef816242fa476c8ed11de141c50148ed8a02143447648e186be0d74470515f920a14044834e0d8d1e38328aac51522a92d962988b64a2bb1a1c1a5515b8a0e1434564515390561e4c40582f922a616528a8d15115b545662bb81f90b392c8e35086a31645455e35d868aa2ab1c447645153874e03b424451518a1a243a8a7d14f123a142c49d514f8a26143458a4b119622142c2868918a29b453454f8513120d4536285850d11fd2c465888513126d452e6ce8eed82923bb26bacd751f714526163828aa28f17f440d4f979f2e203a8a2c45708aa2d828a1c3ad154d450687a88eaa2230d7c888510f8a22443a6d0c51f1b4144fe87d8704a27b161c696513b8bf60eb47bf51398a0614245645137909634b43f082ef08e544d622b8f7ea2670eb47855035845640d2898c2ef1a5944be061876e9613140c287850916112e262818509171144b6063807ea25713041fb50d185be0d448688158a25319dc33c85c4a24f145c2b151258c2a195a891c49918a144864058f30a23f14b4382511d8a1e20c288dc32f12bd446616886b10e2d445e165865c81e303c432e51158d7a0caa889c7db0fca0c4c24e4f7f8d263dfa888c35d11bd443e2848906a21b1afc09584b8a21705241b78352a2130b2c16180b2a20f1aec1f384b4a20b0adc32b43a387420e8a881cfef220317241198656a1ff1ae436750fd898a13245b250fb8c2a194a87cc70d0ca543de7c78652a1eb0d844a950f386ba25da878c2d105f140d635e903484d3349c13450ef80d6212c3e78416922f2abc28689009227245c87789130a16247a877c50d0a262bda48bc50f0a12144448b50eb807e020280cd01921d543b6492851315f943ae54c8513120142ce55b90b313a11e563ca82f8a1d3203c40887990fc2438e87182f8a1cf243c82fd05f11d543962e98fc0a1c719cc23b50e18d4a2b1a86fc32f14614376163823ca1b73ea42cd50d98f2e1e643f086eb0cd611da86bc2c70cb93c4e7898478a1ab1aec2e250d38a5a3e7a868c2df06fa0d2a867c34b219b06b40ac50cb9aae164a864c2b50cad431e03d8286a18b21ac44050c38e0622ca860c6ab0a623452794cf290aa942fe0578386a17b155c6b9cd730d952d6e2968b5aa1771a3c3488a0ea17322b41978878a16f0ab46e94ee38fde3b8a85ac35714dd42ce1978a20a1630cbc51250af877a3cba856c6970e1e1c02855c463005542a623c847105ea11ba853c12b205942960e180b29da3147c41b87dd1da1428e3fa885d0e09413e1d38f2ea083410482750a19392052c475509f88ee42763f0880ea1370e542cd50998d7a0c9a84bd08713bd42562ea8fc0a1271a1433f84b4a1230ef47da508f874e166a846c6170baa20ca845c1ab01c20562844c3a71f69421e1af890ea10b1f7c1798472a0ef15c483b50838fc211da840c56f0ba217d4662507f8406168283ec6a90c2e1c1283dc37d065141e611d826d047141de35a85c4a0eb0d7c482507386be2432838c35f12211cb605d872c965314a42968b28a0df115c7d64d7f88ae3eb42648d7f1f7135366a6868aa0db00ac173906b88ca1a2a834c7110ca5419e2988b668ffb1fb43fe4f178d2e3c5a80fd01f02893afe1ab8ebea0cb14b42ab50638fc220fc7dc5061808e109282fc32f11e941761de83f2a0b7252c0778b54a0b31a3c34989f6a0af185c7b45055834602ca81fc4c7207d414e36b881b106e3ee2828c8370d95413e4e4835b11d541364e8835f1201412e5719049865e28a2823c7e11a55411606d8112a0870efc2124ec386ae1b6c761504186ae0d7c47c503f8c2e14b41c1503d8992130c4ff503b8346073a81cc4c319fd1d6e288875a9f67144c7d94ea383663a8a39bc1990e6d364e0608d929caf036472b45538182))) (q (q (ReplayFast.packedGroup 6 0x2ac02884d1028a35747ac531b9aae22ea98cc52924494c5e2888478a62b014c02886870cfe0caa969c6db05a61c5a38fc71f0d954a2e3ee8eb49d830d9476051f984962362762c8d104964572468c6071d8922fe1e08fb49173123445c88bf09862342838d07113c13cb63548f2c9e7f0a5479f4e5d862a39728a0c60125a544461b5928aa21f14748fc50f586be43d248bd10f122d42ee8889140a0ff184483f4fff86ca3ffa75ec50b1d7907ee30881fa9e0f0d8c78350378dae2a026edc695217510860258dda883f108437d841ea0170c448054eb185261cf43c6903680b301646b088470022000c7584f7580c63dd28a3c691228d4c4e1f384db07ed4c4616381ff0479328e3488ca2a61f0da40ff8302a61b166c8ac8fa8a6170da4380530989c64052983c1ff1a2149ce2ea9272a60b0aa47b253038256136c0a1485390a63ee2980c529105d4bfe94d92a8a5fb048c19552fb825644343448f02a5f31a0434180eaa5ef0b0c3168656a5bf466c01580f302aa119496f43b98aea0ee42cd52d5a5aa2a742878aaca59702840e392caa5eb46244eb51358a0644d2979c32504661674978c6870cfe0ca2977c22303d549863509260a5db16fc34552eb88ae11da974c1b507094b9e1c9929a8b971af42e54d35a33634d2972c12902891cb601b872c9a6b14746898d35005507ee2bb81fb0b392e1e22a9242965743445958b86a5c715dc96652e1805605548ce52df824a03aa96ec2df242d475635f91d4a5b703cc7265271a02649c296cc52d065903e610780f8a39f473c83752d78bfe2a6a96ac5030a0a2a6277ec3671df92a0636c86db15014b4e31485eaa0d71aec83552d18de6062a967d2cf168a142c57e52cf8a12143c58a52cd8c121672729ce5304a54b2e0af8186a59306d41a652c78de61952962c9770a1225f2961c2a3055217aa960c2a304a54afe1ca802a84ff0d5c13f43a18742101a95ec68906094a166c3882f250948fe050923ea0b31a5482c5261a026498207cc36b01f133be6778f58a577045492152b989323dd295bc5730c12233c2f781db25493ef616b8fbca56b0d6441d4d35a52a03ec1b3815501d604e40c240f99a6a4a8407c52b39d220caa958c6bd25361a2a957c3932541480e30492a5119d2e269018b88a55b0cac955c0e50d1503e607c8304a5531afc83552a78b3a1a1c18152a58bde18b412952a381f200aa950c2db05ba00aa68dc6a11f720dbc68d529b85c24a6a94fc053015249d294ec1b3028904fe091813e935726a44cf916c935326c44d5852513514a6e171802aa53329bc1b88a2e965714b45b04b2996522caa94bc6bf08ca0b8c34552958a3a344c01580fb09093bf628c8efca527062c0c481c302bd4a463858f69172614a45d2528f80fa3e52946c12b06494a2e080830aa5131a241934ec38d2a3b0a943c1c90ac94a163548a5696572cac2988b32a5071b04345528194c20dc4510527f95a214a456d527d81ba037c34552418d424902852c1c7214949ee0c3813b031149e60eb8736a4ef1414860527580a2029c1c28324a4e717dc70652718d462de284dc5730c0e092c2f585ef088249c484d8406a4e3181c125836d00fa080c144517d86ba45f2937c44307ed49b622b850323a513ae28c81c909d549ae1ef83f6a4d31f6422750e19f724384365526786ba260a932c6a10d4a2df2931c6a10d4e2972930c6a916ed497e05180a1070d49764de81f11421496e0e4856aa4b30cbc4aa514b8a46452a87bc6a110ae43da92bc711246d49561538386a4a7487c18151e588ae4792928c4ed1df5493e377841ca49b4904578524b89a63bea924c9bf03e2284a923c3a707dd474e8e98844a48b13b41fc52438d5648ac38252418d561ab45254f9d8d6a3e727aec6ab0a6211647ae870489d71c3c275856aa47f02942a3523d8d723e763878f9ca47748ec281850515f948ee59d850f161d370e6e18d02a473340c57452378a320724725523588ae116459852338a3a1212918d0fd165b131c5965049a09227627c8c1031f21454e3489152a45f020c0c3457d8d761a2c2bdc57b0af948b6298914aa457382424e52298ce613da913c1b91f3d489622b914b906e20d43f78d19229613da911c0c31c4d488608a83248e770a4c39d4fa59f4a20d277cc4cd1df1487e0fb82050055487635e822b0af60f842e550dfa1be278290dc2d10d5a207a90cc60b0ca5485e35f8da2a42b182c212521388c615ec8ab50b1a1622752908c1f1134d483e1658656a41b149441146b38d660b4433a4b8997122d1a905c6ab08b214c47ae8d86a2db45b44eb520980f23ff2903c80b1a05481616886b3103d480e28485011679133e2678ef89e573cac6c352018cca208a7a8c44b1ea1470e35b91c2a3ff0e9c2ca51fd89e21b4a8cbd19713c147ee294852d16bd267e294899ea3f3040c2748484a32314a48c851f786ba25fa8fac6810da547ce35c86d2a3e303fc03c8188967314242808b38966b14242808b34a3df0eec8c94e4980aa39228f6c02908cd47ae2608556a3d3473c8d851e79d3a0faa8f2c4551575478e2918d48a3c303b42608472a3bf12e425d84430a8547761d38fde9e1f3c3c3f951db814a15128ecc2071a21475e16c8f24a27f215c89f51d588c61a2a8e8c7df23a211ca8e9c7ed09ed47460768304a39f) (ReplayFast.packedGroup 6 0x306681b8c1910ae1d648a38acb1212367c5344c19a5223b8c383472da8761cb239bc9c3136213244ce472d8e6e30c46118c27184a30d460e8c19053210b4025872c99370e6c95094269933014c2ce8fdf078a50dc8004c7b8b824d946d484bc8e6f01243988c9b1932321463d8c6701821cdaa0ac36528295106800823ca87f13244eb84c901de241aa1ecab7121e03bc4ef543b92ee25f42648984a87312cc3455433a8520e6c2e082b326ca12f426d805307f20efca198231286f04c4a1ad29b1e0550ce0129431022604a40e18144a86304a40a1542f826250b635f84b8a8531704222942907d650ae1cf8e7299530d741ab896c881f147c20e440b881632a42078c4c881710442058c4aa8531804a144dab818236ac9ab4737885a1cdaa14c5c1056617bc34381e50462509e0988f02a84b00a40f292cd0799508e1c68f40a84318a43294bb196422ec2068c0d10841507e2f28652a83b011c1e64731816e1cc29e8c03d0225010602086990d364f42a0dc04502254f461ca93d0a6af102c9ab5419853e016aa0bcd610e4e0172399c733089d32d63149346996332c465a54159ace06b41a55413838a1592a08c1af02b53b6622b8ed909e9503e1a08daca807500c11d5389877a4e22a06c0ef08ed3d462858f508ab7112c2ad417386ba01ac0778172a81711542628472a81334649c74efb89be3beaa03c3c1205d50161d3902ea80707fc1664d338c2634caa00c6830d0e17129ffc22b047547ce27891f2a7fb116427b50298d0640a22c6cc3d0b1a311a9fdc6f30dfa435a8ffc4530cde47fc9c353f98c1e166a888c1ff22214fde07b812509a2050a9fac36504e20a9c1a881ad0165457e49285091275456e8ad915ea7e715cc013824b11a239d49f8c441080d4fbe12583651ffe0a240648080a7db1a3c2ea8826a7d70d84286881aa7d3158c37d8652a7cf136c0a353e58a9e06540e053e383da08f29f0c6ed0dea19726e3cdc702354f7e1978a22a7bb0f8c25d53db818202fc5f853d9887e111c2f4512185e60bd4890882aa7af0b1c81553c38dee1bb49e180b2a7ab01d414553d39c8a01729e8c41b07994f3e07789eaa79b08c411a53cb8bea33162b78cc4a7931bdc3768562a78f071429d8566a78b19dc33d81a9034a12e29e1c5390f014f065aa93bf8ba22d429dec2b304752d3e5a485d3169d4eee1f183f6a773251c2e8894aa76f0b0c113823aa76b1bdc37686f51aa14ece98286529aa340c46a88efaa76303240c553af8dee1bb49d6c1cd0ad536ce0628db2a7571ab436b837106b631b29d4c607274f15e42f553a587f63ae29d1c69b06da3a829d0cf0b20a14e7e308820d1fdd4e7610186110b394e6e28d83c709054bfe97f802aa60b111c98253998c12194a9cbc447087e3ae2964c1af25914da605f864726d14e56014802100360d9c8d042b9857237da9c9c45d27231afc09584baa71f14a47f44d778d4a14946bb522b8d5648ac6c3538d88aa1aac384852d098648aa9a2c51d26893b8622e8ee0a7173e1c28a84cb008a120a6bdceb508aa35ea19cc37105aa0ce28a0c57922814e2630785a0a70f147424453858c523ae29c1c29d04394a263409288a70316b4574537f95d629ac1b88a2aa6fb10e445a537b816e37929bcc19301861cfa900c5291a321fb49008704a6ef146c24553758d26144440d4df7806637920f3c1e704a5096e12d8df69c33379415cce1905714dce1c8843107a94dc60728132a6df0b5419d536d80ca018c630536b8b324d526d9c2951b663cfa9b4c28f05794d9e6ee827103d54d9621e839b07d54d8e21d842f0aa9307e3018c1ea6c310ec313535f8ba616d29aeca1f065e273a9adc12b02894d66084830a9a0b02fc6828de49c9f011c7278210a6af10a42275355808e08429a9d2a1005603d4182430986c60c229a8c455098a418c239534f8bae17d49a6c6911efa198c33090caa697182410391590a8216741838399008a03d40154f3b821e3cea9a4cf2d06224ce29a3c5790b8d45ee2ea917aa68b344c2415343847e09fa9a0c61510654cfe31585e8a67b10b40d0873aa6771bfc242485b902e216a99cd0571bd6340a99bc4ed250d4cd61ad881aa667011c95f53318ffe215c2aa863f0e094cbe6c084f6a65b01448ce80e1005540961489024a6570c546dc52758856125c74250b9855602ca7a9c43107220f4a737c0e11ea533a60cb811899cf067c7374cdb810200742034cc18c0e15cc101859c983f15cc2f548b9817e37920bdc7271bc902ae0558f5910e602a40298051065e21e40bd9274912b15e446840ab815622b20bdc2df065502ae2788051028622c405580a70a8a225400f80172172044c447852d183e339c45c80511982014c6748145062a05d40bd8cdb193602dc0178dfca173029c04f80510206073c0a24f59a172225499484c70992223c7ac888aa17342e4994c895115a339c35b932aa17321cc99488950d8642e4995c88f0a5a22c285cc6bf21714ca644a868f00aa014c0288873065e21e435e8325114222c41b786d71b3a214c84688570ba6229c11d889b058e4174431888506ba17fc285881a88b7034422d849ca64f0d9c1a64ecd8a3a3b323e8c50b0fa14c960a58d8e9f2314747c8532385a60d5c19d5321856e08d298fc45509354c761e08fde99630c4c1888cb09eb3)) (q (ReplayFast.packedGroup 6 0x39466298c37061a305c060813d0196386c39087431b9e30e47289463846630f2728cc17054a014c09e862120a91f0e0658e508c4310ac019942b0e561f6439087c30f6e0304a318c550c7e16a42288f551bd2312c21f8c510a5a1882a31c03328561c843db8441088e312c6288f53092612646278c37006650ac3938765027230ec9f2c0c127c9518631f8c5286f305c43ab8d190f423afc1bb837905423fa279fc313186d397679f8c4c8a6f14dc626411d894a30dca318c51033e015408e8c3f1cba310c7b38c450b9a0304626411d894a30dca318c51033e123408e8d610e4e5184a32c05f18853a661198e991879518e2508f76a8c3032c1198c3d006631340608e3b1bfa068c61c42858b5a16ac624828518a9517e0628c4ca8bb0aac6208065054a310c1598c5500960a3405880ad018a10bc321873f0f621894381945b8a8e31423a4c19d00960c5c00587391bf21db4007821e8017002400587489bef06440c98553986e0c746224011982e314c05a80331bca1c8439480110f1a310c14782570576191c6264011989a0044215842f1892170462a4011819630ec62680b501421d0c3db80330b4601945e7855318923d54421848d002237dc04b82990536311462a85b90b7e4aac61b8499022e31441868e42a5570c7409980e3255537de0248855100a30dc0c781931872311418e8f3c8aa7032c61d8c4d006650ac2d181ed0e421ca43958dcd10321f646fb8c3f0b823154629863f0bb2154c2c68e7987da313a6fbc1d5052e086212ecc170066032c61d8c4d016a028c0c8945b187e37dc214842b04ba312c624823126ca0c342468fd51bc937de05a8c17019630eca2d8c3f032200cc03280a501462f3c6fb8c4928ba08c41868de510aa1c8414c8743188a047418c831f091a479a6fbc0cb1876305c0c880650092313405a80a50142016424c8df7091a3144390872b0e4a20143ec944b0536311462a8e790c7238d671a8544a8bb02d460b80cb187600a40c88049014a0fac2468df70e421c943a1944b023a3114186925e84bb2f3c214842b085a312c6248c5104ba4d92a2dc191052e396aa2cc5a918a550ee0ca8c3b2876305aa2bc2b1179e009407394570d164aa435d8230a8af033c012848d0562014c2dc8231061a046c3a68d610e821c9ca2a8c490bc23d4c6255455835a11140599453816a3d02a28c7b70e865144186831d023a30daa28cd1f037e3124a27c5a307b151362578c50a89310bc6264f39836a151a75bc347036a3ce2737ce5b187d1d8ea21821a8a9f39bc75b83671b6d024e62894490926313c09c8c3b032a02d4626854f038238b43b1405780c6024c0008c3906ee015c19a816102ad5126628812b20021edca248c3b016a0f4c0038de50e4e1d949f28c4ca8933d5c0e68139189e152c2498abc9ebf02d470d4e45819604f4800812b028e02d422683ed18920e441ea444d989a032c61d80b5014a02846238f5f1b921cac3ec844d0a92153c29f8c5087ab0f5470ace451c351dbe18e8c4505660c6c19190010246049c028830d088202cc05a9449189e04e461d876f0bca31023b7c19300ca0a6404e876f0f5a058470a837718720cd40ab544b80ca0a6439c5449816a511c393879f1b76314a800c12b2892051c626842b085210b42178c491896314462a900126c9512660b808f013604ac1868c4d085610a42178c49189631541f69365188e168c2e08dc9187e1c846e6821c9e8f38747a3544780a62f3c6fb8de5187a00b40ec803500563874623544587aa510e2d68c52a877310c06280331bca1c843db8edf18aa111c2208c5118963d4c24c8493186e04e4627543780663292891c767224550ce2f28c4aa85703046f25429818a191c2284d1d809a1cfc68e87c700260ffa73bc0c5053e4df26b4c42b18990ab604585ab0ed21dcc3d886410b560a4473b843b18a206d4a1481d718820ab46b48e29043950a632085ab052235a410c54278c8216ac1489419001608647e28772a8330a44026873d0ff6188aa04c5ab1b8a50623ebc099189a1e1c6248641097a10242278e770ff61f5a6e2c00100163712800c1a90886015431a900101654d7e033842900b54a463908e1aa0030f9c91f4f419c36305a719ce33186d3aae62987879e7e0a543c387c31d553b7e62182950c8603146298edf0f7e1ca47a080071bc93b7e3c682bc9af318fc626433f867e0db46bc4cf1885e03043218e8f1c3504c62e0844502620fac9b2942a99530efc1fc4c9b8e0e1a849484c998bfa17ec4ca475999521d644a94c7b88ba3b7a098c1310362069c618c4db028928c656a84c915611d66654835913911cb6514837114d1129e4af896d06e2261a12ec4a7095a369a098d42918f60acc2e0942926ca50cc12e801b046204c416b8f0284bb0acc2e0942907364d9430085e1193250cc46c91c1031a028430a83cf00a6084c9508c9b1dde40040e88e9b261e0c0c183807f06aa03b426d8129028a06e40d481a3038a0fe425e83a708121cb4518875919be33c412e8c848eb31d6460cd29915e11d6648b90370eb21a3c9408f1308f217f43ed8ad528122b2a518cc191462309694c8c23a5021324513837114cd28c648b87598eb220545188ae526fe2bc4353856f26bd306648b8c19183b2ae456e84c915e11d6681b8759228e2e3c5458d9f1285) (q (ReplayFast.packedGroup 6 0x47660b801f002202cc05a8bcf01ca038c01282310b72315421c85a301c230e4031808d0e32007c00880b30336063c6288c3b1eae3d9476f408d804a2f3c1468297053631540468231023a30dc07180e50b710476146829b18aa009414b808d046218cc08e8c49012e033c3d880111fee0464628848d092e1514627855f0bb11ec61468011053631540128297011a08c431985a3023a312404d874d0e820ab41ec8e4118a10236186829b18aa0a5c04b808d019e1ec46218293188a0c7461b8d93182d1ec61198c3d182e128c626429b823a312404d808d0536312c1c88c1718a616a41ea4751989208c411985a3187a50dc60b429b854231141468011070e0a6c62085e7052a310c1508c45052e02345e7830d05c60c7418f868b186e03a461c8233187a305c0198dfc823b0a5c5e7811d18961d5462a82a10ea231123aac027004a3bbc2e085e105c61d523a8c28d003e004408e8c4b087a02cc14b8027003200945e7829b052a310462185e71ece1d4411885c3058a094c83692ab02791d46626811d18960a5c04d8097011a033c186831d186e045c25e874d28c21024934411d852e025c04680cf0ea20c3417187b1188a0c7408e8c3719d2315414d82951882310c7b18c3d182e00cc710ce21022d33a661b80270b82519c232945701d51ec61718297004e2f3c150829918aa31042e085e30eab4aa4a33411d982e313404b8751052e0c7461b830d019e045c6b087271e0e0c7c17183fb051a009c00f80110eaa315422285c10166519c74c94551ada119425c811d01991d5600c80250c2a0a6c4678c41049633a410891228ea30fec14b828d004e006400f8025179e08c477785791d72170c62a88cf0be218143038c53052a094c621919b1af208cc3458c4d187a305c68980331b560f34623411f823e358c7a945b98b724bb214bcc3f052e310414e8c451ce20d1c013801f0032466c3d8829f18aa00945e785e30ea2314479c846520da12c40754751987e0a5c620829f18aa1794625829d188a39c41a38c39066a0a4462187b1182e007c7b38c3b0136033c279814f0ea21d5439287c707fe001c06a4e71987e004414e8c45052e374462047b1987e0a74622828d00220e1414f8c550882312c2228c490722111c628829718820a74622809b019e0cd41a38c39029e1d446f794448a5f16ac14f82190ee61f643d8852e9b27505c08b44a3806621440088c531ce2379471d872701961d947548c3b10a200447538c4503264f946c981c118a2313c2a484a30a893a9e18e925e9ce311143108c4886f31c9c3cf87650e421eac0ce8ea727ca0ccc19881c10a1a0bc41bc4ce990a23792423c42f05421ce20c6d42918a5035605e8de480b7314c3108c3c802331344288011085a31444238c168023305c6268851002230fc02d80630002002461c81ab035a30dc6228e211d49016e626885101aa004461f818d00b60a7462281b1035a30dc61c8e1b0e421d0c73848518182305a06ac0d5182d085620484bc81ab03540088c3f053a0854622941728dd03564288c4f19d2000406a485190a231240088c3f031a0fb46298c471eea00d462a8e471fa701940339433188121466268011187e10ac4288c37036206946228c3b053a030c60b8f4ba8861c52428cc4d0856004461f818d10a230ec0618fd3093231440da81af188a30e47a5829d062e018c2104fd3989a214461d842b0186016460b4851989a10ac0088c3f034606a40d38c171872314462280c109322142674c011187e211c6288e1b0e421c943a18f73188a06c40d68c37187212547a58ce881ab004461f804d031a37540318c39035606b406a4f75853e5022423c011187e06340d981b5186e173462240d59c663112008d4730e86305c0088f7528e2311462887270eca035461d93e5189903560d28f3f108d0046a3987431fa606340d881ad1fea30dc7a58c4901aa046462a80111ddd51d615b823c9feb06340d881ad036a30dc7a58ff518a151ce3908c1728e3017c74c8c429fa7305ca388233188602fc7e99290a8e3305c61e803300ba1c847e9c30d0e86211c61d86251fa5211e0d281a3108d51be0d881ad108f211c61b546d817e0a4c15c837704aa095c620833510d951ae2168c4ca82f35843938e1aa57310b47235123806630f27e9c127186d3dd60d981a91d5330dc3128c3a855b12641ec40d581aa069c1568c3a8b1b1c843a18ea881ab305c62282a10c4a30ec0d181a91872314421d858d006630f411980d5017e310a2c6c1a31e96505c75442ad836a314421d81ad1872018c0c68c17017a163495c82ad189116362c68c52908f373c61c46258372176608a813c81ab0354031818d062610822c6c0af014202b40538c17011a0a6c15082951882311462181e11f7606c40d681b5187630dc61c8f4b18a208cc61e80331bca37f43908729061a1d0c40c8231108e3fdc2d184951892313c1f6858d1af21762156c0631eea391c24a8035189e0fb4623428580aa02cc7a782b1054e310461f8c4300ca075c14280bf055a3f4a297c29f084e110c21e862518a2313462580c126be14bc22840218b524f4c1ec401183c231040ec8c3d004251ac2e0801122463122a35c1e11882076461e848d00520084a338c490932125c6288c4f088e1d9c12e8f77019951a62e09467888a0faa10dc5ad0435) (ReplayFast.packedGroup 6 0x33c08c814f1bbd090e1a38c4081c7022c186804d186e00940588231011f0c5461f408b809a30dc025808d019e022c2138443087a11146288c4b189a31540cf806710a21cfc6fc87d9092a313c1f68c4718a618fc9ab408b811635843938c17011e30fc071946482f7517c70d411b979e10bc3aa8c5481c72f3c0bd944901c63132047cc1701163584393874b1b8202340a6811b1886023c0bd411b811a046c6f2414d9172046e00282168117013461b802700222f3c1218c45050a022c04c819f0322065c6288c3b1872039c0748c17029a30fc08d83eb064216dc7ab811d823a315208dc04d186e033c246811a864305ec621808d004e00445e783eb0b4616dc10e8c550ee6190c3ec8e34829b022c158814c850b013461b80cf022d090e0268c37019e067408b41999b8a1eea0bdc04d186e033c0bd82a9054a0a9c1518c55187e31146208c530b56196c6e0874b1d4905ee0268c37011a033c00f8011016602d40658c171876064408b8421029f3584000817a829b007c00880b3009a30dc0678027179e067c0c8819718a230ec61c81cb01ce305c14b83eb091a371c70d40e3885231543aa8c4a81c33cfc026c04d01c631541598c3f056a31141578c411d1201340718c55056630fc0708c39056a31141578c41066e075c046871881c701340a68c43054e0a8c1528c45188230fc0a7876b01c6168c188865a81c7053c3b5804d029a310c1528c3f054e31141518c4101c63124188884e81c701340a68c43054a30fc0708c39054e31141518c41066e038c1a980b1004e0fac6b68c5118a61c0c2d58a90829f038461c804d029a310c1538c450546310419b82a5187e075c0468626829b0534624814f187e01340588027045204941f5414d982e01240708c3928be0534031808d08721cf43c68e5c829f51240a6945f284e314a0a6c04d0162028c0708c39011a007c0458099033606646288c450ece0ac462a8c17187e05349be8c48829b004408ec28518a5013600f8011023a30fc27980b3016a053462a814f1896013461d87c31886090c3eb8c528487007c00884f30166013461d8f57029a31543e18c430c8610bc05a811d187e038461c806304865062026c14d18aa51240264243829a315408e8751187d01360708c39031e047461f814d18aa1d4408e8c3f009a038461c8063011a007c00884f3016602d439e87fb029a31543118d7918a507069be8c16829f053462a8435003e004427980b3016a0704622811d187e01340708c3900c6038c04680cf04863124190812f1ada0e24628833503361d3c0a74321848631240a68c55086a007c00884f3016602d40e08c45023a30fc0708c39011a033c01383eb0b4614dca2d4243829a315408e8c3f0b5e10c20a6c01f002213cc05980b50382311408e8c3f009a038461c806301ca038c0468027179e170c6258735064210cc34585e3070e3104186812f03ae36e43b5876d1bb21f1439c8243029a0ffa190c01103820c846224735979e004407180e5038231142e18c4b0b4616dc2188c488b871784190868a8863007c00884f3016602d408e8c3f011a10c438a8c168a6f0134031819b0f760274186875307120cd40a743ff8af20ffca33839118910c86190838689e70a6c213811d187e038461c808d09e6066c62884470886315462488b5182d13ce0708c39023a30fc2138063011a013439c87251e81070608e8c3f009a038461c8063011a06640e0829b0a6e109c222844708821cfc6248c5118961f1c279839107fd14de0e0829b01c230e40cc811d187e018c07280e3011a00445e785370b4616dc62487351882170c2f28c51189610dc2798d1c8e6b02340eb83370ed21c663b586279bb2090a2e1c5e30c4e1a2a29bc027038214dc14d80e11872047461f80e301ca10cc0268011179e189c34585e30b85189e25885468a6f070414d80e11872018c0468199023a30fc026802701c60394219873f0f8e14dc3a980cf179e31443138c4b09e6053c19b8c410bc61a2c1ff8391189212cca334627987201342f285c3a4f23102219cbcf0b86314421b84331892312ca3385e12871170e2e18d691891170e25794668a6f070414d80e11872066408e8c3f009a018c07280e3011a2f3c04e946b18a2313421584291892312c25785b726c9070614d8c5501c230e40cc811d187e0134031808d0382170c39e809d0e7237043fc8def0c4e123429b8c490b5e0f6c00987348a6f12340708c39033212bc2528c51189e1c0c29b462781c230e4031808d0332047461f804d0b861cf43fd862718a21c643a8c5ab18a51c66381808d26c1189e08e8c3f009a038461c8063011a06642e187391bde1cf46e080271d2631242d78311043f39ec10f45c381c6038421d8439086a31446248c4b1ada4d920e0cc55023a30fc02680e10b8619fc35d94490b46315461c819906de018c04680270032007c012873d013a1fec3b286270e0631440e0843f272e17c437e8607233a094a0e0c199003e004405985450a9207340e08c3a8b8703940718bcf0af21a2a08ec123023916ee21c8c1728b21c6208ec0e501c600945e78231023a312414bc5bb0b861a2a08ecbcf01ca038c01282310b7231540708c39011a0f3c08e8c1705360a5c0cd8c51087e312c62687511dbd0a6e4288c4c852f2f3c2dc8c1718aa10e42d180630e31))))) (q (q (q (ReplayFast.packedGroup 6 0x75e3a0872b2855070660b81d7029f30fc0a78233187a0a7c62481c118990a7e60b86211899075e10d8c550022066c71f8c4105361da46e687211e81066e14f8c17084e0a6c38a8c49088610f46268c51189618fc9af852f033606840eb8c39188a31041a38f6303a630f210dcc1700220aa462680b310a2109c2228441088e31246258c511bd2019c3df8def1b8232940198c3d046630fc60b80111ee6086c7148c44850b513461b425d80560e4c1cd8c4726ae312a0c7cc3b002206540c78c51187210fc2a7853e84b30adc62a84411896111c6288067009e214421381d903c230f4620828f28761cf43bd8f4284af310c323945f088a195c12b81d903c230f43c48c4084af10f46258067088631442228c550c8e109c118821f114a36ca10fc19f0342154a0e0c00d18a210b44288233187a00cc0a78445087a31546258c530c7e37946d5872b188e1f64228854b1cf10036221814f0382313c221805300920044621821f07d612bc61b817b0e4a095c059800d18a5095e42882b105560acc6228c4118aa06740328846843f0e4c62380350736312c6d581e38c8e314a0e0c44307da12846239365006a312c629814f1886191c6d5414f8022038471d41199c5a1e2a071c5d518a503861198c3d0066032c61d8c4d016a002c07081bf094631046f28c5504ba1caca308c370fb21f047518c5081c331340658c3b1bee0c341198c3d009202d400580111c361c8439287ab01c230dc18e8c4500ae211c2518c5481c302d46268233187a386c3908743019630ec186803304ba373c6208c3906f2078462282c51e6d00367af87270f3e028c0069440811f02d46f2408d83c60c6c118408b801600442468497186e0c74099405ba8be38b202ccc37033a38ca026c607051500361868dba8017022c6248d6900b631547e9829b00b2013461b808d019e002c0478c3a8017022c624800d187e007c02d8c55001631449828c43182e510c812408f8322377a02dc08b1892003461f829b011a070202cc29b011631240268c37092e313c246800d187e002c628808d00b2064461d811b182e4df462a4059809a30dc0068c3f062a013461b848d011a033c02c8c551fa6108202cc059001a30fc0458c49009a30dc025808d0b5e016c39c8def0eda087a02dc00b18a2007c0088067189610fc91f80b280b3002c62880110162151a006c00b18a200341558c4100ca02341528c4328be013461b804b056231140ce88050ec202c4067801100b230ec6ef819d091a389429f4059801a013461b80b1001631440458c4900b2123424b8f77189d016600682a51886517c0268c37056231140ce82ab18820194071400d801631440478c3901d2039c0268c37011a033c00f802500222f3c14d800d00b231542dc8fd3088e08c4059830d1bf206746229457247d01660068c4d0016314414d808b1892013461b8c1700b230ec60b808b1892007c76f823300b63d92006cc17011631240268c37092e313c2468c4d0016314414d808d019e0094070800d032230ec2af81191896046c62a8c4d011631240268025029e08c47288ede829f022c62483910536168c1ea411b888e3dda08cc43f1a8d03860058c51004e004403380011896379421f84070e5614fc20487d91c71003602584210e7e391c1868741000e08c42d188428017023c61c80e901ce022c624804d186e00945e78499001630fc07082b1001a0c3411885b918aa0464a2f8c43046630f46298c170066008208cc08f18720384006830d1c0e3104032804d186e067c0458c490932038e04680cf1bbd00360058c3f01c20ac40268c37033e022c6248499011e30e407480e7011a033c0128bcf19ce1d343a0829b1bf20194033800d1882312c1ed85a30462179c18f868a81c30a6c622808b1892033c0268c3701c2339c3a687411bc2002c61f819f0932023c61c80e7009602340128df92896003462083db0556168c7e9823118aa3c0c38188c6801704640458c4901c631542d7804d186e067c24c808d019e0a6c0058df881c7013461b819f0116312424c808d019e0a6c7e98dde811f023c61f804d186e065c046829b1cb6305a047c29b011e3154031804d186e065c046808b0b763122047c063009a30dc0cb808d0096052404780e3013a35840678025056608c4186811681c7022c624804d003e00940088427087210dc62a8c51056608c405982e301d6119491f408f989a08ac047829b0b46013461b819700c6022c624804b011a10ac2dd873f18aa1d041568e4318a1023e622808b189235a4026829b186e065c031804b011a033c04e8d6101c2045a045c04d186e012c0478bcf01c6022c61f811b1872065c046806305361cf43fd8c530b8231542d18d790c45046e07380e9052d04660268315186d022e0268c37062a022a047c08b009a30dc62684291896046c04740e3989a009c07183eb08ca022c186804d186e023400f8bcf029e314425084ad023202640c8819d032e30ec6228c391ece039c621868b1d6e15b412b8c40842b00d44288dab089e08546254257982e313c4288bcd17a2314c1fc8e1b0c8e0e9c394872b0f1a20643ec82bb08a2113c2ff825904ae1544415880b0d9216542ee4119804e038c1f5804d182e21442468c37019e505c08c414f90a2013461b819f085a305c01380e307d612340268c37011a) (ReplayFast.packedGroup 6 0xd1c39087431c5e045a02dc013186e016c61e81d3011e1c846e68315042d023e02d8c3d182e00cc047405b823e310c02b8013186e00140518c170022053402d8197033e064461c8c5118763d5c02c87210e5637343ec817b189239dc62a8e43061a0e146dc824282f700140098c37032230ec7ab819f18a2065c61c80a5013e305c0058bcf039605ec62381e3042905ee0238393005607446aa8219095a168c734405b80b600120a6c013186e001405a8c1700ca018c0488c4118723fe43b8411f802630dc00280b5182e032c61d81911cb5038e0098c37000a032c61d819100b702d460b80491c2d015e0098c37000a02d460b8c45033a015c2e68c3e80af004c61b8c17000a015c62180cb1876311405a8233187a00cc42a8de50012163202bc005016a305c0248013186e31140ce80e30e721db4402872100ae30fc18b814c80af015c0098c37188a067460b8049000a02d407188050e42016c623811f005a00cc61e814f83b20014051809f182e002c11885a300564afc1c98c4b1a1e312208fc013186e31140ce8c170092001405a80e31ba9016e60b803500b5038e6228013186e0004004858d00b7001405a8de5182d015e622805700b630fa047c08f0009016e02d800900020c340098c37033a001405a8e21182d016e0098c37033a305c186805b0e8e310a070c1d91e8d016e0028c170456038202bc01304260c92009c013023e30fa009c0050026032c02b80e300b61edc6268057091a10aca2183d8823f004c60b8233187a00cc0028c17002603842d18c4d0196015c2468f5501c7051c2528c4880b71c8402cd4530009004e02b8013189212bc62884a5189e305c621805b0faa3134216854b0319004e6218059187e0a4402b848d01c61c843db8dcd2886086400983d681c7519460b40599886015c00280b50146027c60b800b179e04ac02c8c49094a12ac25984af189e369c62882311dde0fa462a802b18a610ec01686410336047a02cc005016a305c94887b700ae04ac246805918a2001405180930b465102049c4370f6e0f6202cc057091a0014051800b179e12a42588ea31b4e3d5c118842b289d015e00280b5013e305c0058011179e04cc186900100b2312402b8c43029e30fc18e83230636311414994470e421c9c39487ab01261e7c3c68333057a05ec61e81d91e8e311c0718d0682f70c3400280a5182e0044a368df7187607342a2414f80b23124a21805718860a4460b80591892002c00881332002001405a871480af0164624800b002204cc800830d000a02d460b8057188a0c7461f8e1b0e4237343b1405780b231240058011026640041868057187e510c00280b5182e0a740658c3b0326066202bc005019630ec0c98c17189a002c0088133061a02d402480e10b4639146258f5f0ede1c843928c550f56015c4234059801600440999001061a001405a8c170092016409c83ed1876311c62680cd1b921134390872518961eac6e69365031e168c0a78c452706015c61f88470ede31520a7c00b0022016460b8133200200141f68139019a11346258c53031e311c05a8dc90e423734186831d187e36e47ba8c410bca315202cc00500b2047e7ab814680b3001408f80591885047e60b8c4f001600440999001000a02d415b80cd039a386c39587d9031a152c6b28c50823b131c2648aaa80b3032c0a34005982e053c0eb8c49189a087c0028443088a314462a8195033e30ec61b8139189e152c678400583ae312408f8c3f043e001461b819d188a004402a8f4f188205ec3908dcd2655001608e8c4d00b2075c624814f023e30fc1488c1700160044099830d02f61c846e68217043a00142d193651cd2312c0e08c4682f7305c0bd814e823b0684622821f00b2075c6248055182e004412b8c37033e31443b3811c84af313402c81d71892053c60b84a5095e313c628854b00b61f540c641a1843e075c624819d03420a1210fc257188201640eb8c4900aa053c08f8c3f0522305ca2f80490022087c39c8067189610f405982af18aa09642d18dc484b3047c61f87511145095e02c814f023e30fc1488c1728be01240328739043f305c02d814e8437064461d4059989a51ac628814f023e30fc148945f182e086c02c8c4503ae312402a842f0ece315210dc1d71892002c0089001026612bca358c5083af31340a7811f187e0a4460b945f08563d2a08fc11f056631540a78c4d0c8610bc1558c4100ca0ac4622828d00a6517c60b800b00221de461e81d91d5631240eb8c51001a168c1f3822f026630dc0ce945c83af305c024800b03424ae4402802d0fa6097208fcc4d00a6053ca2f82b7182e01240088c530c8e02cc213821b04ae31243c38c5504b2111c220823118a2312c186821f00ce047c61b831d1d62311208fc499023e3d4c00181d68437314c10d83e51891086e2d18c17029e517c3c38c550882312c70a8de8829f310c0a78c528383102c1c7942b0e421ecc1fe419b8a963a3ca15414f982e066c2d1814f033600442d585ad18aa31241548e488337066c0288053186e30fc0e0887d0336070402880111fb2236c3648c4f027a4c0c27681cf1b3602aa0e0c19b00aa014c8148051002204f40a184ed039e136c79280aa8337086c62a8c170022070461f819b1c7e310414d8e650ed107060e080111c760f94624829f28c5)) (q (ReplayFast.packedGroup 6 0x20ba673c5e70d1532969ae8aa698ab3d646174c53837e08c41598c1e98a31a0c25d4c4f9f060be2626c6f30d991cb63968ae49897180445a94670bd1039e073815c98931164298849a988f0dc43844c4586e220ba621cb2b1735310607b8107005530fe28a8ec88c9317ec32445c386be170a2a5c5d10a950c6635d8318987b1aac88f4c3b8a063b6212dc0b904b51efe36b87be8f070d743c147b38a221eca3a5c4e70e9530e62158e84986f077c9b54c17805e4dea5e8c4d127252f3e27693ae979b0a9c6f14b8580a642e25c1c4cd1e011e7e361879e866f05d419b48db8c063a2a45ac60127092296030936c90fb11749c5485b835636da42ac5fd22a521463519272909f1a4c7cc48058dd242123fec36725c11fee6ce92848ff30b8c95647d78c024a923eac50d22fd1f4e34990d88f831a3c82947bf8d2a486a3ddc69524091e0e2fe87828f670d7c76547b18032395a3d5c69d1f791e7e35092708f1b145c72547898a163b523c3c51f23e11df62818f808ef317a42f784450ef91dde8588ad08eeb010c6ca4773854a3d92191c3231d391cf6025819d0e791dc60d68f4e8edf1a04811462f8c1218bc1f291028c1f145c30791be8edb1c4489345d98ade174c26285d886830d04708476b8a160eb426493a08ed313d41fd840e8ecf114c34291dd08e11d8e258833c8ab7142c2ad40978ade025c2e8909d04351d8630693a28693184c1a490c723351d5629683711a291d4e35185d30bfa38322ecc5d91d691d4670686cb0cd23f0a3a7c3f91cd20fda3a6c70d20651d2e08383c3090d1d1e7e29378851b17dc14647438d263b5a3a0d3711d02121239cc3b309051cd608181468e4f13b40a347199f4a1b2a38ac4e31d99196e283814b23a5192628791328c4f0f9c35d845d0969188635a8d7c8bbb0d842fc882a8bb342742c8429183f20a42134c69b04d1173607793168b8703bc288816c8b7727742d6ca2d065e2bb22d5d0df15e116369a981051b3106560ca819310a5157e55c80ef1221154e48485f5121909ae1b0806b0a26349c13545518ae6153e1de8fde8a9715bc83e885b1fe514fe2f785e90a6f0abc31b452fa7661972279c51b090512c60328776895b09440f544ab85a60d5c17c44a98a464432252c56f0435128e3028d308943180c2d0444f8a4641f2226c54b20f910de2b686631f1e17aa219c0110b8d025e2618096886316f4739442d8ca2193c38044298d0e0b8c1708fa91fbd102ea168fb1025e3d821ffcd9d10ae1e8c3f7922906750fae46f835911f10fa602a92ae87b71a4c78943d98db64cd21ebc187007a06121e9c043007e06221c7c0df21550e261ef86bf08ba1a6c1e1929b27ee485c6d3802a86f30d6c7758d9e86a7036c0ac433781b6068c0ac4333807a0202194c5d7040e2b92190c7111e310c7634e92a10d1506d635d822b1b464a3409592dd0d1219f434384b9097636b422181b507d202cc95882a703ae08d218cc4db1b690c5e2ab87fd09e90c2628085291ef213da151c0b105520a8c7ad42bd8bde0a242208fcc855b2cac5d642ab8052094c1579004853f16a424d429b89923832148ced30b3d0a3e303824b06ca0a22146c44b0c910a1630587111a4909a63888f228007042c001425d8c1a08048a442598c024e148a084bd1fad095e98691591da63ea48d44243824e0b7c83d421f8c52225210ec62d1d05086e1d688ba8433181431492190de2109210bc2d7020a0c1a10ac6650cc2144476b420b86da06120f1c6f30dfe4f1a0ebc0430285074e16b921683a31a8456940038416000a0e5c1cd0ad1070616b930e8343134c25b419f8c7e190c67c419b8a4a2df20cccb5d0a5a2e0a0c8cb8523f62e620c7c6810d120ca2070c05301c1063622e939a82f70d842ff90ee829f0d842ff806b0a2609a20a6c69d2615047e1dd9376823719fc3408d7081c71164916409b8f424d0a04cc4c5012f11541d6850f08e10246303824b0bdd023e8af85110a1a2d12045d1a3233e2d1202dc6f1249d01660d18e531e0e036c8bc405786ce1a6c750404d8db21a4c936402d8c264a3a009cb2b0e090046343867f064d003667780aa80171bc496840098c6e11042f7400588361c6a000c013186e176400080050196310c1498c45051e310414a8c55052230fc04d8097002630dc0048c4900b21c84a28848d01161264627811b18a100260008293188a0a3c620829518aa0a4461f809b012e001405a80a5182e002c5e785c11a3e0c6418f91e7091a511ca2887208003004c61b8005016a305c0008099001a00247ab400d80263aa2004ce6f1ad2312460b842d085e314462a85c10019000e16c83088003004c61b80030436000c02c87210f6e1dd40098c37033e31440cb8c3900ae016c61f800101c6310c005800906320c7c0088c49005a30f47a18c4103c23dac79b833f009900b60028f57002630dc04f8c1700162f3c0708c47071a49d41e98c4f091a3b7c08d8c54802300147ab8013186e067c62881971872305c5e7800d03960a5a004c0051eae000c02c87290f1a004c61b81971872015c00080e31886305c7038c4126d2314a001c05700b630fc00080e31886004c61b8005016a305c0248dd5005a000c01a80330842311c61e830d029d00060098c37000a02d40518c17002201940318091000200246208c391bca) (ReplayFast.packedGroup 6 0x163c5714281a4fe2bc20f2c7a50f4e1f7c3ae87f51f0a170c2a691b0831b005c62682551a7e044c568814b026a2b6c1b691510dfa2bc40f282810c522bb42fa85f715c62a9c268818c85034ea475c823f07f63afc6c08eda83cb095469f86db0d2a0d547618845047e480430a93a882270db400b9185121d02e622b871e802f330409a836d22b60b5408986db002e02e4361868f06d21bfc1aa832f06f213348178ef9076636a462a81e50eee28a447a8a1f01ee052c2fd8d2507b2212c76188250eba08fc0b8806905020adc16385bb0bae112c32641e5899a31540f2437999820b5409a836d22b6044c36d80b90d861a3c1b486f3095221f448090b3156220bc0dc83790bea17ec55a93d7153121f62548017065e04d41b6915b02261b6c05c868f06d21bcc1aa845709920dfc76b87e30ebe21f40dc84db105e28a42fa85fb145a4f5c674487d86da367c9fd8552895304d41b6915b02261b6c05c868f06d21bcc1aa90b115962ab426484db26b606e425485f50bf62b3c9eb8a9c89533b5c7cf845309510b56660813515aa04d437982d50bea17ec56c93d7153d0b5600b8113017204d41b6915b0db61b0c34791891592241c1bc826f89b630ba089c13506ca044c533416d877a236a089c3650d860da412a826f0256044c5358d230631044e1b280b9022629842648a6506fe1f8441f909527f629b2089c365002e1bfc1978a1910fe079200fc6ff1df1005e09a836906da05b400b801f00a2350409e814509a2044a0b6c36906ca272443e813506d20db447680b90dfe0d5426d89d713aa052c16a81e513a20dfc3f1875f02da30be0dc935a85ab21f41b489d5029604d44eb86db0d8602e434786fd06aa271435382d5185e42cc22b837f0fb61fb43d087171d760cf42b68c3187f608fc2f74c2f8d860da443e89d502961b6c09a836d11da1a3c1b286ff06aa36a4a0389cf13b217ec37587a91a0e16aa1bfc4c91f09079622e8ef9205e1d2c1d9837f18824a6c0f2921690fb0da41b688ea905f04ac61840b990fa02e20adc0e702b606b477940b986d220bc05c89c498434a6c01585811f7d23e62918ee6905f02e41b6882f01de23d443ec0ed260520be41786ff01da3be2417c0b901da4c0c51046c78de61bf432e43ff8ada20b205cc6ff06ca0da41b680b901da23e44e480ef1df2298205cc0ed026a0db41b4836504aa0ffca1f830d0d861ddc19784db27ce23aca1881cf018e052c05180cb0171135648384c9120112e6294827a87ff0c3407686c306d21bfc77c90b2873314eca17427d847e4ea2139c027003a044a0f1c6bf04f904d60f184c106d20d9412a827310fa343c26a8399026a21fc1bf826e826b0e641aa86f30dfe0d941b681e3098209cc25c836909aa0ffc09a85aa87ff0e640f184c104e6343c43e8365253e0dfa09ac135065e078c36383990de61bfc1b4836d098209cc26a8f8701da1bf42b1877711ea0ffc291814b105e1d7c6cf81b90ad520be3fb885f09f21c143c5c3fb0c2a17a225cc4d51a1e21f44878ad115e222b40a5837f0ac628bc94c882e87ff1ddc28388f48733160413981e3098219fc6178d0f073231047c3413586aa1bcc1b2836906da078c260827309aa343c4ea89c907fe15e41aa86f306d20db413981e30982343c1b284d513aa27241ff89df0d921a3c475850710e60e9c81b89db026a27749e5857313b10ffe475814b0a0e277c43989e110fa30fc29183ff06e227141bfcbd125ce3efa09acf870dfe0dfc09a924a86ff19fc0f184c108ba1bcc37e84b90a7614e471e865c84e709cc1bf47818c6a3ae20fdc1fb21b50dfe37f86f30f010ae63668ad0852714440a5845706fd09ce0f184c106d21bcc13982931e2216aa149c6f304e6078c26086ff0ad606e41b6836904aa0a4c26a82b886ff4cbc9b742b986aa34fc48789df15a22adc517814b0b863b1c41d42938372148c1b6836906ca0d5412a86c30eee42cc137905f0a06115c0a583ff09ee0dc43fb89c50ebe170a13dc14b0a0e0ffa139c1e3098214ec37f86f30ad614e40e6827283e712f41d084ba83c7078c37986ff09ae158c2b58539039a07cc13d827384e604ac0a1427d8976063c158876e84f704ac35f81cd09ae21f46878c2f17a20e4c0598277a536347a139c365253e0db41b48273179a0e146e882b1242e0b8c9e8901b050109ce095836d06d21be4978928d252e2e149e8901b0ee60a020f9c4d70de60db41b4836504aa3c443bb81f304de052c873426f943233bc4e4425b9a3a23e20f9c6f309ae0d940f186ff06da056c37c8cd703e609f413b827318ce333466580bb04b61e2c3928f7b184107ce26b86f306ca078c1b6815b0dfe15ac0e685630a7207cc665826f170a08d20f9c4d706ca0db40f1815b198e0e046678cd704aa0a640f98c6704f6333406282b9184107ce26b86f306ca078c1c0836d02b6333c14c823f198e0da437f8f1119ae1ddc2b185230ad612341aa825500d202ec01b8281058e16ec0f9804d21663e1c09a8c21195e3794189819d1fa907ce2fa81f283c7135c0f140b982b60dfc6668c671842333c05c802f05263862692c1f5040200aa68ecd1d1221347e35f8dbf286934761b888f49a1f11747904d07939220ec4e24cf99782112c5934cf18d261a544e84cef865e34fa674cf11194920be291883b1c1e))) (q (q (ReplayFast.packedGroup 6 0x347694dcf801a4d126e6c00d2341372600693b49b8f00349a54dc5801a4d4a6e1c00d2609095e00682568ffb00343fe4dc1801a4b7a6dfc00d214934d60068d349b77003495f40f9801a03e26dcc00d252936de00692a09b6b003494d4db3801a487a6d5c00d2335369e0068fa89b4b00347dd4da3801a38fa6cfc00d1ec9365e0068f6681670034059402b801a00aa689c00d1a253656309814c9b2716f44684d2f88aa13148e84ceb89863dfa2c2c56f0d5e370a02ac0550b0a162c42748bb8bae1ba41d68ce50cc619947cb8eb2814f143c1d680a70cc619947cb88ba99cb19248284cbb8a3e01cc9654cb39b2e47846cc42898c2601f414444138c7e104a628c02523d928a6035817091631f4c17c48ad8496457404848a7a586032416648a18d1616f600685bc913703d4447c00d24a5222e0388c4c910b181c3804291801a0a4243cc6d91a5d13ce1db84f28313003408592a28153003403e80a905820b2428f8f3303124154200802c90e71984335871e90c711543a147ab841a1844953477f8d1231423b5c35b0cb51b3e1ad82928ca3181c2f5464f8d124052145c207204d0996392884681530db405440ab8bea1bac3348594815301f4309828a814f17ec3b5409f8a22364a02ad13d1efd014e2fd856f26350146087836b257a4e1a006c00d014e02a404f805328060992006c051115a13c4277800c80a3029c4538051114202a404f805500a6099411d81ed059a080c44d8d03101a20f4895909480a3029c054809f00aa014c028902904ca08ec16681ff10e602ac456832f222a21e2055cf9d238602aa053c0a71142014c02a86290b9109960298238814f193c367805500a6029c43c93150ca2174c11c823b113607b415b82c720ba081c98e8fdf10c62214439888b074e0d7428787ab04ca1dfc3c987df21c63ad40769303111d0996431805520ba22142ff82648ca3193c05388790d9e014c11d82c710c619443d588b109da136c05548b180aa014c67547ab80aa44aa328c053047207b4028832506de4c543b780550f56081c447889b116217f47988807101a346441e8d9d1f7212542498cba814f02a40538053061a08e46598651145132ce65986ce84cb099411f8c1e8c9f1b3c02980510c9e0dbc192887904721944659c5d31b291946029805106260c44659464f8c2a193c3678055116244ac419464f99ca21e498a86cf0d1e015402985d3047208ec44d82c70c9e194482e8207263a218c4428873111617fc1ae850f11621b5c40d90f699cb1b3c0298ce50ba608e46cac89b040e0cbc4394ce5861a02a40538a29870e014c0288a2919c91b3e456870d09de4ca43674d93898a3ad26bec56f0ba21642664c5151df532ae128835092b301148e448f18d224202470c8e112b20d84478431599920c5465541e78bd217bc15781e689cb0f042728d7d0dde1bc478e4d818d7236926bcc51d091535c633f868109ca35c25d0c69b24fa11f43ba4a0385c63bca49ec57703b21672497c4d7282524a649789290a6224f24fdc9fb1742280a6b6cb2915713196030806718c935a60318de69acb1a943508ac69ac3052c90547b586ca0d2a3a2c6bf09763fb43448d40875f1d143da83ae9aa31a443498b4a9a9f18348184d4789be14542454d439a2612221c6c38d009d35068ea92fe809f013c21c8df09a7f11645564d27958e2b0c5608abb0c2e4e3a691cabd098a2aba105c1c90a32082a68fc507155934763098d4299df069c0e74451885e190c2284ce9a7e217ba06fc0df2035335e2b581a90ac5333636c85052795214628784c510a1332e048844111a1331e4e7835f11fd32de36b86db152d32be5978ba916f6130c5aa4b9d973a2dbc2968bb698ef088c11a4c678c0e160412485ea98ab06fc2f54c4d86ca092c7154c3f80c638025d0ca0d0a6227f25b2cb65174130be2bf8581188128b634d8d4e94530c5465b49cb81e60602476d0ed0a22143c48e487f936e26fc4e19339137921f65df8bc10ba22ee2411c6fb0dde496a3d2ce85006a4f4a366c06500c231da2e1c6830d0e171a295c4231c461072293c527163617fc4db45278bfa17ec4c944b18bfa17ec4ba4469858e195216ac36d121d0ae637f86f30dfa13b46a8429988823f2a140c2490b024bba137c24903d507561118238826b15cc98e411f89ce047a089c6a90a52361a00bc017026a1bcc08986cd15b5044e08986f3002e0ae2089cc4d002e044c9fd8aec8227005c0ea8c4d156e044c57486ff06da1b6409a915b05aa1a541aa826f15c61744a0293ca84df1bfc00b81d5189a501c55b41d58de607542608f1105aa005c09a836d04aa34fc487814b05320a048d887f70ebe09bc2e14299802e095469f82d506da243c0a5846906d250f40f29323026a0d9494c8c1c83ab0b5400b813506da0da412a81d5189a34fc0a5890e83ab456c37986cd08ae11a469f890f115650f40f28f8526463afc3ed87e305321fb43af879909ee170c25585270a5606f40ea84b08c9b17d47d142d5989a0b522a6c6d90db6272a254c6910bea0f621bcd0a113a90b561b4801713bd044e00b8369189a044c4ef418d8f461fbc19d86731045044e09a801706da31348a8811306d21bf41aa82550d2a34fc5688adb0db6052c0c6943d156e115c14091b10fe21fd43c987df095611dc0f68fef1096) (ReplayFast.packedGroup 6 0x14247958529159901562e98ae715d61b2402a437389ce008e084893f0766008a02ac6a10dae0c8c9db896d0ba62b9c31c868f14d62b5c5608e8b1216456c1ad80551566139c29e8a6b12160d6c296889f0dae228c3478c35159a09ec0a58459140e0dcc1ba8f5d0ed610bc06085fb1c4d015635086d70ba62b9c186868f022e01542fe89db03822602745ca6b1b36276c02a8ab30d36139c08191931f22050c0a383c30d021a24230808d1bc60c9a501c6a1022e17cc2c5913f0fba027a4b6c6bf025638c426d930326b6378c7828a03031e12ec1f183f91b7e506a1f5c3eb06b60d844b64af98a262be2744c68f1f3d3a1627383f696cb2d945c04e83928626e40358b1c9d03028405285429cf702848ed4e798c0250826b1d28b10ad045e36b85090a5a1a3c422884b1a2a3e7c68c87e50fc2064c08b8c3c88b70e9c75a4117a816115475a845b0936127408b8d6328452cfe378841c965b2cb459f4e7796523fa223fc47f07e539c637e92c69cdf0dec1be80b29c9704447254e658a360f242428483076e31021e4c51b08be344c62083c90915397638892189cb707140a2452f8e22182c3b6852f1c51395e37d86f10ca91dd63ba84889a9f0b1c6a74e35a41e02ca24fc3cf022a127a573c32307b31af41158cb486470c8c57383d89c63133422e8bd11b123b849fb874b26b60f8c1ef802b1a76367c111823a95cf175c2e98ae68e6b0f9c35f812b09b60c648538fed031e40742e243239c6a0f642e985d706462b9a2e5c1c90e690c8e71883d90ba6175c2e58ae6811b089c111808d00560ecc19183f49c134d941f945cb8d7a08ac90e864527fe08e42198d251a72172c34d84e708fb051c1fc847d0ee9172e1ec85d715b20f642eb8ac307b2175c1158aef156a115429684c70d7a172c343801106560dbc08a938c8b971a8435e85cb0b8e0f3c30a849b1c123fa202ac35705a6142422a805487b30f645704e5189a604ac9ad81cd038a3944113832525ba372c11d4e5189a64eec0594c4989a607249ad43d9989238d41ec493f9c72085c49f8e510055394e32282391bd200ac74e83f484d717fc1354e5181ea050a725c0fd00550f6657083d9189135862838d609c7f14c422c832706560dbc08a922a87b30f64718d21d04561af432293ff047234942198b87859a072e91f81ca88671af415382a90865191617192fc809f0e4402743d987b22b522d2c2d30d461a3c22a8645022a04f40768d2b0fb6346496985a51fd1191636b9243093a169471843d987b22b822e1c52d0d1e19121ecce3f0baa0f6456f93ff045608e490e86bd0d922b9471a8e4b064e0c9494485c3022a3e4430a8abf156214b45c34e4b9b5a0a9c5e68e11059a403c4e58d249c8f17dc7a84e3f85be175436486c515be1af4115903525ba0cac1b78ae5022a15e42e585c7079e18548c8870710b21fa424f8abe87b32b541ec8ae08f5f1b1436480ef08aa34ac3ed8d190fca0a7c7f4463b8dae1434347884d1f3e212c40d81bb037a200c42b8fe926c6187c3d743d9921218ec1ec48e186be2762322d3311c7e206a31dc63b1892344410281c106c61a7416f86bd04560cac3d8888f0af63a742e5463b8a1a175447085f90c8a18ec56f82df0d7a08ac90e832b15ca38d40918f29047234944d048e18baa2b7c362850d05be1a3c35e822b206a4874195836f024608e469288e10af2171c30a8ae51c8b1b5c636412f825e36ca71ac4db036924fe10b893e9893175456f493f9c72048c01543d995c2175456a86c50d920f6449f89430d7a15e41158e410b8e172c4958615079e30f442c87e9189224c21eccad515c217541ec857915bd0f6671a869d05ae085c3fc8e391a820f6271ac5d515be1af41158e410b8e18544ec850d0d8a1b24347835f14d22b9471a8abf0db61914296881b2661390611591b6950f110c05943d98a1a175436286c90d1e2a1c5d98b6d0a5a4cc41ec8e3f8c8a18ec7944e3d837a211a71dc68509ce30bc3a58143024616f2627c45501de313c2394e39844607dc11c4217840a085a3fcc69d0d7a15e4115921d0ff236cc11c4e3595ca3ca455f4e3386ca3b12717c38f22ad15f637d848288c7118c2be405b8806016a687c44b1f65000e16c80031de205546c9418d86b60dc498085290296063442b44cb8996343a25cc35b097110de30084369c5b0d848a34e298e2215ae28b856a9c4b0db403e851f030d388e2948fda9c43058c41d4e198296141c42287a11075365628b8d949c2f15e47a64e158a3207240c2885b0281383e31986350165381e3198fcf087a3ae2700cde9060d37f60848ef69bf30afc16280b29a77028c69d4df78a3a121423092929aef14046bb428986da0a225d0c51d09c6496a042c0c9010900360068ba09a8700346a14869801a21a26f8c00d20a91d1600687449a8300346a04c2f801a30ba610c00d18411dd600687748ee700343b94d25801a3492620c00d18810ae600682b884ef003413b4779801a1de20fdc00d03f51dc600687708b1b00342c6452f801a14ba1a4c00d069137be0069108886300342184389801a0e22214c00d08510e3e006838e8af700342bd457d801a15f2205c00d081506d600681b4863b003418e421d801a08726f4c00d1e8d379e00693329bcb0034a1a4de1801a4fd26efc00d2785376600692b09bab)) (q (ReplayFast.packedGroup 6 0x4fe02a88db074e180c2b9939d0baa0ef4364831b027e169489a850f16190c6e2fc85f7131d04fe4d185f9226a2d7208bc0550ae64e740469267156a1b2408b817d011a2bbc02a88db074e180c2b9939d011a499412b83bd063616a42878511123613b40e4813e8b531b5c2b9939d0c061694121caa50bfe260a08bc08d15de015446d8573273a1ebc08b808d02fa2cbc1d3860324ca1b5c1de82430636169475a87db1a321ef42968c3d0b5235ea3dec9ad0bfe2c4a18dc9a5160617fc89a8b5e822f02340be8b2f24ca01541868bbd16ea26ec5d181170bfe0c6a3d7c05507db236c81382090c06456434c86bd04561ef41f683931b6a394a317c4c51585169622a84c50b4a3dfc2b6908e8b4b1a3c89b424384862d0c2858afa848714248e241f98d7e1a642b98603204e236c25c939d22b216846f38de9072e0b7c0f3417d82561afc02a817d041207e4728930309b605141c78ee5100235720bec12b0d7e023402a86990d86394498184db047a08e40a28713044e34e4065896d0c223b3c121817d039d168610481f90055167e30188be8afb344c2d2431b877a2c7a184c59f0b421a142be41fb8c2207ea078c31b0285023602a8609011a1c44078903108520c24165860904ae1af4317822b0f5e02ca3bac7111cf116966209308879700641e585a507721a642cd86850cfe1dd23d7c12d065503ee07d9386811b02343cec0550c770f042bac4e707f1023602a81b7011912e634c8573252d023604680550c12095c00c8575024603cc9db813d0286070c0e38dbf010612e41b38155043a1e7493d44b98c12378c979889e811b015404681b7858e080c11e408d99ee015430482570032456421486990ae6350404684c10e9e02bc49f408d99ee0154214860904ae006434c91590ae635043cf88db074e348c0f6863b024615d40db81b90972195c30a90bb122624a455c87af0fc61f743cc87ff011a28344fd8fe2811b157c0464929a176244c34786d7125239dc42b8d2f103524a63d787db0fc634643af870513f64644494897d02e62a7a0dbc0550c12095c091813d01da236c1d3842900321a648ac85731a82348c0f6863b217615d448981b715721ebc3f1879913c2023617c8911130e2aa433686730bfe02320dbccf700aa10a4304825700321a648ac85731a821e7c46d83a70c7642ec2ba89130d1e1b5c0db88570fba206c3d78d2f953217fc4bb41b78dae01543048257024604f406d88db074e10a400c869922b215cc6a08575010e1a3c0db86570bd24bcc1fd836f1b0e4644494897d02f62a7a0dbc6150c121c1c382836f0a464bcc0db80cd04392c0626484c51601348e813805499ef01543048cef84ae00648ac84290d323ed435e822b0f7a0fb4729493f8e9e0fdc052893e986b369c6ea859a95cf18ac7e54a07a8ce194a44fc62b0cad200626d93dc8f5f3fec75a8aba8c63049c1be8324827f03cc09f422f8d7a18c411785c6823b047469145758c1215d412b479d8de24e622bac54f0aea19fc9c483bd07f2417432284db046651a432b463b85ae371a312c1ad1c05169e87582868b4b16842ce83cb1ba912e630492f3059633ba191c0a5015e073a184ce5106e50156191805515ce0c241b9449f9f4e0fe21b9c71109da0fdc1fc8e69088611149f443099ca2015214fc3ad07b509964bf835914d107a62808509166d02fe4c0835914d502361af80ef0e85015602a8ad500aa2b940f4869b1d161a8c02a8ae7064638c42738373157e276426380bf05be099408191931f22050c1e1868108c202345654265866a139c7138aa1157e131c296837311322274573830d1212238431d85f30bfe25fc1258e3b07ee4d942f740bf89ce389c550850b157e131c2968899113a1a3c5348357093e17fc4bf82c7047a07d41008d131d9a242429e8acb186a33dc25c814b00be02fc1ba8f5d04ca281a0f4c05515aa07a402a8ae483d307a402a889f24623a2c16f86a3113a22645588abf0a12115414f89d90b4a242413d836f264e05245658f5d140e0c24150861d225d09ee22a852d0a1209ea14fc4550a5a14243518f0706c603b46978d2b10b21f6c61e87e5053d169629687ae84f748ac7938f2b01da18920f4c89f1d160154186889d15ca29a444c811d15622afc284852d08aa07a44ec81c11b360fac48483310f3a2b2c13d814b06ea0c247ae8e3d140d07a622a852d0a121b5c351868f0b4a0b4c0dc85570ffe200441687e90b4e07a244fc89f06464edc4b64e8b80aa2b9c56f4e3f876636e2402d09d0b2901562e98ae715d61b2440280549c4f0eec1fc493fa6ca1de244fc6bf0256136c98192dd0486088c1fc8045071e477a402c6a105be174c5738323061a2b5c44f8ac1127e366c4ed880515661a6c273810323263e440a183c30d021184566808d811a38fa402c5d308aa389c1ae88051302216416391251879389e22a85090d421b5c2e98117227617f4551898114070b1c1258faa927f174c57382df0d42227c5608ad70d1e242c8ad893f1566139c6af89db06be127c2fe85fb13022a8c1b2824b217e047a24fc52d0dae434c40d81b90fce051424f83f6927f1a8416f85d315ce0c8c186893f13b607044c085fd06c2045a49fc6a10ba60d7c8068a03022e0dbc37985fd0696092c4c0489f95ae04ac71884db1de60514559836f0372) (q (ReplayFast.packedGroup 6 0x2e4c6e38a8e95132a245dc491b96662d942e88b5b12352d960cc8b950a4a2de2599cb2b0ba22d92595c199174d1e764a58b550f3a2e5a51ec5f90bfa2ed24e0c4791699239e1f0839f25050ab659582ad188614945bf44a991ce27044dc84a912e5247e51e8b33123e0c560a58314951325045c68a891b8e294225ac4bf026e12d27a8c57908c53d3e300865c88c741ac231802a9e973f2c29f4dff835237fa7a3c2b50b91066e0cd839519ef36dc67b4f45a57a121a7a1c403052d3d060608e1a9e7f00242f542af855e094a79cc5bd0bd53cd630492a683fb07f47064f2b85ba04ca32dc35b0cb5066e0228047061506460cd819084cf01ac1334bab8a22140c4994b6992822a2452886cf171906465b48bab0a6206420cdd1fb03360642493c9270a0e2cf2791cf2315613ca655d84c515593c8e2628abe97032e0454e850711fd347e68f8900961b2c345554f1d9212052c5654dd99e8a15ec6ec4215842a3832789c6a5098e38325c2d30302561afc16f92dd1ace088c5c2838f10013c460dc81729e0703b438f4eb79d6e2712780c8f50a0e42c250fca1f0a2623d277dc9c506be23d21e5c3cb1c193bd61b890569dd7164433784769dcf1314672434988aa0d22772c4c11dad3b7e1ef83f09da714447694ed9a0ea275276bc3a707f12e06289850512092bde83989dc95e738348d6868f10360a6c2878a9e93fb2d342628b72926f2e04283893693e72bdc2638af28c1f13b484883bd1da2183a4f7c9fd13de131c4f94ed59bde1962769c50312093b469b283f087d347941f44ecf89c640540a3814308c207140994ba1814a1d3a523c6f31741290654d8649155528a645f890912fe26b45148aa0805b3cbc6dd802c94771454a034113947a2904523811314753b2e10393889d930a941184ec79a26091c7e8489b85b2226a219c2a50865172e34a92d288a3138c2e540a78992029a054c36d0151031606284508e9307643a44d77898e35da6bec5f51af922b61b288ac925f14ec4974ec5854e34e2632c06318c935463478d508ed314043b4465f8d2a44821a4c5091da10af615e85ea86870d0c1a443178a020c5a0bdc51302f5085632f82148537142414d4021887200823a4c01b28490a7614e874882e7144c0b94ec38c0e4fba75fc69522313ae64f38ae88fab17fc3ea4eb786ba257a759c71122e93ac64bc836112053aae4bb83611201261e47f836112e924464888361130d09a630682689d5301141e64e858d12118422f8db3060d39de39685fd094d34fe9408ab8863b0ec41df831c8c5f18bc55a4b3996722b62498c5010a1a24c261ac9090a0e2b2a586c51112050fa669f8aaa852f36dc73b40cb8212139c0a18147034a1a7458680cb27fe08ec61a857526263a149b883e9052d3a9e1e183b31c963a9668993089d47120c245845f1c953a868b789da9d33089411c4997a1e627424b7d1f713b124863748355263123ee4cb83611241238e4b788fb06b2238a4b7c35b06c225ba504c3cf263d27d6504850913e93a3e2768e8b977a03cc41182569cef3714012888e9cd3136c9dd4e5387f22cbc1e64e2789da389a5dec1c90e4d2ede5db85d3177938f61d8818884f309e479a465b88b214c432d4627899a189a44dc36311363c1a71dd01f0362051258fcb1f1b8938be1d392449c4f0ef41fc4df393a613144e8493981da1c9a491c9230a12144449c4923968214344914de981de502a4fec4c9098a27f24d2c9a511b937561d38f8c9b8f0d6c70c492b9242502c4954d2f878241fa691c9db06be242a683c14701b20512521c8e1121128fe02a8a430bae28fa67bce4b0609313e0d68dfa986b0f0c2ba4ba38786010c2454b759a261ce6273848509ce1ce46204b5f9f0a502c5b14b5d96b62d9212ec36d00ee097259ac3f707f20f841e64b2d958e131455c4b13a88208ea52ccb3515a928de5898a588797199435386a3234a0f2c51b4a4f875a2aca4d1d0fd16590f2e89d8a4e83fb1a8c4d140fb8c12147498e83c107961a1407d8dd481f307f461a802701f106660cc852920cd2d0e04c8ac0965f136c9354af98ba64dfa52ccaf9124128ae02a8a530ba629621bcc3791a0d22fe45f890893cf28ac19789da8e37242c1b08980821f35e438d8df680a3043c1b58051060a0f0c1d98db693c7278c4f9850f13cd0626597820503ee062218cc12906312cbe1b58e9b0616042c6db418986d636dc0c48304963f0ec41f083f2962714442878918961b04242738147028606940e74b03803a01fa536c66f0b29292628988ea9377075c10849ad9542144c48449a586ba0d8447447ab86d21eaa4d1c6a50d4e29222d3c5a70505263e063828692db18549c7493f93060d744ee44d189a2117428d84f31253310477c491b971e14945b948bf86c225fa3f1c98306b229b23dec66b08e11ebe1af8c4e8f3b0d8489a45c3852e08ea2d4c69d05b2344478381f7040a03d42bd8e2e8b4b0294166431b855208ea184c2c5047906866df818a82fb04ac0d041178782045a09fc50d0b8501563ce8054822f137c77a830908be11842d0408d8a1637cc61e40558f5e02342ea8055204e081c08b89da811b01548138207011a277408bc1170baa015409f83ed156504fe08b85d500aa04fc1ae8573273a0fb44c0413f822e17540be87af0f3e04fc36b86d91729) (ReplayFast.packedGroup 6 0x841188087033613b47298372810f00dc043405d84b6144469f403782ba3d0c01b829703ee15fc02e42af97562cec2838924816f3b4c68f408785160084277819b0702057404382af0e5a02dc0108231146e26341f58d51108a34645728ae120ae2b7a181c15d09da2cd2157c021046240640cd898d02ba021c010823107d60e04277830303da0c6405b86911056202c1578a57162e175419d83ad0b2a15bc4a28a8d1722386452a433b969e2d52157c6911056202c6ac83b71e62198c3388b211c1a0abc5594319a6fe2be42b79037076d0c0e0cd830306170b6c04942af88d60eb41578fa315450abe5918b210d6228e2118c4e30461066e010819b02ba08c459a42a5847a0a9411c42318212193a0cdc4ed004304ec010415d840a3dc209dd18309e2470c6eb8f5f203e044e191874e812708f47648238806f0c2c18181050d121a0c34384848043008401b820503ee3d0c02e857f1b89008601b8e370336244c103820503ee07b41f583810042306429380931b8a009c2bf831907d6306459a8527196e354454489131056202c43f8a8f14ae356c6818b208127136c6e2802702ba0ab429e830519a230a4643813b1cfe3372010c037040a07dc6e2843b006e08140fb80270afe0c640cd803703ee081c102833b08760e0471b8231016e0fac049802113460aba010c48d07be2cd451889131aa2211468c8c85184e0f2c67d8e83005e008464d4093833600dc0fb8207040a0cec21d83811c6e08c405b891303da0fac0498b351aa2211468c882b10161b247988ad70992044a049c0b71aa2244c19d882b1072321461382af269e439460b848d07be238c390809319f510ee1c080371c6e08c40cd8205040e07dc1f584c109b63714157d199016e244c013857f06763834157853d1226354452e8b990bae2e547418c86867715fc013898d055f1f5c6dd886e8463066c4898037040e354410281f703da0fac1188dc51cee009c2bf82af06331f5c6dd839b07e90abe39682af0dae1b6c55c8a9514ee2a142eb80a6855f1cb46a8882b10162cd49bf8af91e6108c673b872d094e096c1f584c109b64d3c8cc8f7d15f20a5c1f090371c5a1f9c07391410c5221b42e440e795862b3c0c884590ed612741898a1a816f1b5c36d8bd511fa29dc035897280bb181474682af0bd100de0cd830b0606041416d833b006e08f411c82c304622c7c18182db047208f416182310d0e4b341858105166900de01b8c190336023c1458d5106760c0c34386830d120c2c08283eb07021214043898d00ba14f41568cff172a321c39b8b2700d6253a01bc19b0516354419d83030d0e1a0c344830b020a03b41f584851226021c4c680e7063200dc08e805d85160c0c16d86830d120c2c082805d079a0e4c25a93131d01017618182db0d061a2418581051f1a3a0414b83df096900de81b83eb131a20ac3ef838119be333c6428c27006e012402e80b70e4224ac58c8e830d422134636843b0c3630fa495d03712560f6c7c283ad153924ae81b8a210d4e38342eb8ab486330c646118c1c86330a2c39690371aa2206c41b86830d1243945db937f0632441c1f38fcf0a850cee18182db06160414076819b098204ec26d833b047a08e416192c1228208c219dc6870d060b3c344828b1256121460c8cb7011e35441f58381010e263437587a906760ab429e8c87172a33740b2894e92570a2c6a886870d061a241f58381233212144898087131a40dc073853d176e20ac7068a5d0fbe2e642eb8cd1190e33740b2892a976f0a2c39691991aa240dc40d882b1c1a215c3ef8af90bae0a5c5db8acf158618547c2918d15710cee19d8a6e890b1a747a1860503cd0c16156853d17ee33446538c8702ce24b44a790c11265066e084935903ee139c18286870d061a2434e84851e8a1bec0cd81e69ed744d45cd4b339666270a45dc821117e261c45d8eaa9eb71b5c7be8f5a9ecf12f42f44f35840e3cd243ed24118d917562ea887c96a734e411e411382262d4a7b2c361121d3d861d68ab69ebf02b47098b129eb721cc5a64f598bfa17d44c14f558bee17d458d4e819eaa150c74080b119993d5e43982149eab02b40508ccc95f31cb457c8c189dbf16f431492829b6f087479c42a5854a0b32327c64f06092ee67b1823a945b0b646db82ab17710ede34890ca80b70edc02d8a2c8faf18043eb85e89c2702b405082cc9b8f056478d4ccd859a4f32621d1450e852da65b48b4a97731a1c5c58db694ff1b6436d8a7e853f244c6578b55176a2c9414f89bf06c2252a5dbc3e12801016602c908b02892ece1d68ccc93830b641a5834d049e3cf402c814491f71b2c47d883710121f744e048fb8d961f0441b88090fba165c23c88fa8bab2edc2ea85d7176527062cb89c096672e6c5938b33129d2e660c88b990bae2dcc5d3ce13171d2e660c885d716b929760c888e2929b094c79f429396aa296c4a58b9705262a4a471c8e3109a2a544a68b9916ae0a4c52e4b95a48234521f2c0b307ca0fda5c5c4031d192d6e26683b31dbd2d062bf85f0966f12f41f74b338db2053a58ccb491f0a2e2a547c94b17762e5c5e08ba906c21aa4711479d964a1e745da8991875a2d52089c11316824c0459b498d932217e42fb85f5131926464c889b50bfe2c624c8c5fb0bfa264252bd0370ba2175c4a38bbf14ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc041b5824d06d20d8c37e869d0f02379c01883f7028e050c69d8d3901ca170a018c02106d6032c37e836306d20c643c0828b040a09341ca83cd122e106c0fb8de70d3a0bec7a88579060207b43798d83074e0e041aa82e90982039c0188d3b1a72342c11d85eb0c2a16e422980e902d20ab4182819b16d105a60738917206e35440b4887d1efe0e720b4c3810ed612a2018c53d206e0e0409e8ead01ca05a4018868b055a1a7c2a98b991c190c66010824d06d20d8c152823d0472028c0508d39044a21b49898319060e3cac09e43198dfa011407a8fc90af617ba0f3cde70b7a079a126c02106d20dac12684ef027505360a685eb10da2ee411c42dd8b7a0a4c1fa424da48a0c6401082dd049a0dac34e847b05f611bc36081470646479c1f7446f85ba093423d820503ee0c64010836906d60d8c37e8147028634ec09285bd12990c6601086fd0a821bfc16e824d09120d8c1c0836906d60d5426d847b03da01740c8c191027a07f669d8d391625064626082e91d5a04e481b89170a7a00c4156846f0322246c0fe4031994e33746688031185101763968e7700ba0c6223dc02106d20d8c37e8632849b0b7412686c10212008418082fd06d20d8c37e869d0b6d093601082dd060209341d0c01b0125093623d802106020bf416e86fd06d20dac1b186ff0d3a03d411b858103c214fc3278f39117621b412683a1046a34e4345814509660fc212dcd3f1832096c2648c2515b911ee010830105fa0b7437e836306d21a7423d84db0d8216de07a8105046e00a42c08d4c846f16f411b425b84b634fc73b805d15f23d5c60c447b85fa1a74266811101fa11ec36088a085bb15e401086fd0b7e0d8c1b4869d05ba0bec2db823b10da17ac2e083f28ed714f41c085531732329c6688167190d039e81b8d5104b61cb473b805d18324d3c8cc882b0fd2039a2dbc5790dfa3d8c70992c30bd634e409e83f31f8e16da16ec0210b7e0da41b5830705ba1f9c11e8e131f1a1daa473d2c3059916fe010836906020bf474c86fd06c615e434e823d04724b042f585ef01ea04142df83a3005518ce319830691c74a7480f48bb8bd621b443fc7ab0469193e2f0864f04431794004822103d518ce34382db046f253405192c30c66315411b44899d0a12223c0c5790f02342c2f7446f832211bc2fc89a889531b9429e8d01055a4664156819117321b2c2fa85f9106e2d7425447e79a762d4a3d5d16108491dae099813c83c302c40528f3f059a078411a408381064a4a39bc5470ac511e61ef84d308f1193e0ae86338636333415982348b4b0ec43028403081d12165cd850316b104de1ac8a6e8107020c050815e804300848eb813688df06441ee933916b90f2e0c883dd1a062d7209bc021031204dc8028485073e008409b846f003a009c01483ca896b0c447964485803a009c0148137004215fc70f83cb8bd22d0437d860704a6028c04183ca83ff3d541188bb4826f00840c48021026e11bc014839f1dde12143eb81ff058e08da242c13700523bbc22283e11a6e08ea237c39b03110e4e41883db1efe203423742ab85562e2a09bc4850726008471e8136872700841c98f24890b04dc010840303110f2e080929283cf14fc058894c82bb028c0528636826f00847928687222204dc16d87d707ee04dc26d80211e4a1a1c3418689020244440ae869d03ce0f2c37d8f3d235d0f2e0a6813d205208a43198dbe874b15fc3eb43938d121a1c1d2818886370aa4166414d829a0acc18d414d8c6e169458941378042387c0c4402180424c1c0a6813711360f2c1c982d91e0e009c20f8daf1b8d11e61d883ee88d707340a2443b8dae46f21e5c02111360f2c01382d91b8d0f2e010814d026e226c2bf83cb0d0239621eecb6516550f2e010889b260e04dc0a682d91e0e36bc34e8e1d083d0e765ab934f16990e5e3658315106e1f745af8b570bf226720a6c13702ba3d0a09bc02111360b6434e813709de053409b84ed07ed0ca636b86d916790c567ad8e0c826f0084983813b0042226c16c869d026e05361ef839d11cd04de1fb802111360b6434e84db026e1b040a64137804204dc68886292201067e36c8ad2826f0084983813b0042226c16c81370d3a2cbc3608e9d029b38741f9413780424c1c09d802111360f848ec8d5f1aa216a4983898d12263c1c0768d1103da009c16c869d1b8e384c0a6823b098204dc1f983a7072a0e5c70e85b90d3e2d0411f819f062a0ca423c87db1a320f2c1568d8716650f2e4c688bb1732367489a8ad28653244c7558ab91652345218ac9131e0e03b468882d906de0d340a4831508f21f6c3f68329055a2b448a284f68653244c4c688bb07b644d436b8329159d0c5629e8ab717320c5455a86410c7e33d218ac53d173228fc1898cc2833f14f44c6891311f60ab46098d0d1a12067c14f414d9382069c71d402180421eac010930f0d0647f40a64303923e29e2142cb5d14a6250c5458315171d05360ae814d050a0a5c1d89244850b00840ff930f05b60a14049429387360f7429f4285804207fc9ac8303029908c62fa85fb16490536010931102ba00840a68613052e4c3c1d886870d123d0c1d283dd07c214fa0cdc6e70bea0a4a0a6c02103fe4374010860703fe4d6438985210299021e2fa85fb154900860438f35010e008434e828502ba) (ReplayFast.packedGroup 6 0x22fc1c3ceab0c92261a194c69d06523c621a9ce6f06990ca66cd83730a410c761198657003d0c661f9946726ca0e92185c2b9040a07dc00f8f07061608dc18ace55079a379c1d2430b803e008476e8d98833318043294191970233120a6c79f1c1a06441c1819916ba1d4c0a641919932064215cc0211d2a3bdc16b8e9b1a22007c10b80f505f60ae4183c5bd060a088c0f586ff0de6180476e85e5222e14aa182c5bd055600aa17dc21705ae1a740e9822305f50ae600f80211dee042415c80290b023aa41828c4b07e50c167548303897a0fca15ccd11003e008477b821701ea0ae40158431072a21ba15cc86d258208d201bd33b1b31008e375875f14d23c74514401f804200dc00f84c1004500de01087f9006d04860fb8217052e00ac180805a806f1a7401082d700aa007c01b83631a2207dc10281ed1b36226c2bf8d410242056e7a1900502ba01fc1d8841e824304844c6815b0dae02dc15c415b8d1e27f455c84c516f22c1c5b18bb316f9048675584c51d6100de01082d70d3a085c09081f702b603d401b82fb8b7a350201bc15b02420c040f680211b36007c02a8037016e263481b83eb05731a3c415880b1e4635647988a4f1545056e09081f703da008410b8d9b003e130402a8d990dfa056c02d85bd129a36cc05882ab0a7e0fec05b898d206e0fac347882b108a202c3f68f231e520fa479884f515d614c456041218042085c6cd801f1dee3a5407a86fd02b616f412d894d0446048212dc227258608d2090c11d0197032c166823480b7048c0a1401f80420b5c34e8121003e1af42bc868b02123a1200fc02102423cec02a82d7003e344478381ed03ee081407e85bd04b63efc3cf86cb106e202415c8b81131a016a05fc7c115c9016e3e08f7d15c9007e010812105f607dc10281ed1e76007c18080bf01fa2e0402d802a817f015405f401f83da3cec02a8d990dfe350c1d3801f0f3e1b2c41b8809017e1b942cb8c34817f088405f42fb8042048477b80fd02223cec02a82d70b7a3efc17e898d05f50bf674a86ff0dfa3bdc79d82ab1c96088c1dd887e85f71e7c5c086cb106e0fac347881b0f822a02132c6a50d462db2090c0211b36048205fc0bf04ca29fc70686a315bd02fe17d86630cc21a8c05f83b685f71b2c7be883710121f8c1328d03017d07462b785b28243008402a82d70d3a085c0e88d111e0e226c0f680ed01ea0bf435e822b206a16a42bd8e9d06de173c30a88330242244417d83970d4a49942fa8b7285fb008410b81d11e0e03b468881f703da226c1b1805505ae1a742bf8d410f3e1b2c41b88351012346415c80b7062a0e5c2f9898d1e86401430a815d0e0a01fc6a583ca85f70c541ce86610cca1d0a15cc8bf1042340c38d41d180420b5c0e886bd0456426488a8dad036215e470785c683a3088405b903707d6008402a868f0dd61f0470687a90cce1e7c35181d11e0a2a444a4836f1f15056e10b82d70d3a074c0ad82231a8216f434280f51c990486493851102410a96768841c850b2bcc41b425f8bfa25a212dc3631c96016e302805a844308842fc85fd15c108864c185f512fd07f6314819b8af243520c8cb1d0bfe26e20bfc6d70db22e6a0b4cf65130903961a880e506a505365ae899f0bf6262a09dc3ad213e086a09bcae9154e0eb4840413180fa0ec468e41218a0624d2073c34b070e03961a581ad06a1017633584730651011651e89bf0bea26da018c1371309008601086fd0062011410391b50335011601080310572008437f80e500620d8c1c0836906d61bcc37e8355027601740b4840920563b7416586150a5611046f78045029a0e9c1df83b1000a28b42f085e502620c040fb82331bce088409086c101ce1d3c29e813d063a13040dc903b08a605fc1568ce31a024e0467e417f922e40dc1c08ee302fe064456e8f7f1ada3a220c8c53d032228ac65882850bfa26a20c8cc89185633cc12f873082ff245c87b87070fba2174238880306062ca42ab41318062008476e86ff01ca1a740c8823901ea04c41fb84db08ce3b7a0b4c03100421bf4379804502d20b2c1b5836902761bfc072836303fa0c040fb82fb04421b0432982371caa05fa126c57f080d08de07383f28443136c9f39431039d07f61658191012608e407a8105037e1d2479c8db702620fca022c021008a00c202ec02106d60da409d86ff01ca00c41b18355008a096c02e80ed03da0642022c36906c601140fb8e9883c3073429c821d1da9066e8ac809283230c2c183417f8d3a38020b4c655277a2c4a0a6d02b242a0b2c6ee83a100fd039e9b2946700520e7c3eb40458c5245049608e70806300841b180e709da01140a18147038a1bfc0728031051609341b486f30dfa11ec0fb820502fe079c72a81251a96158c2008546808b008407380cb0dfe0394018828b049a0d8c1b486fd05fa0c0402280f5046e16f401481e10a7e239c1e68221046a06fc7a640e7804200c41b4836b01ce0c040a681fd028d0536010835506c60dac1b4828b027600c437f80e501ce07b402e83010702136c0c840e780420d8c1b48031049a1bf423d804501ea16f40a640e582123be42738147028606943a0403180420da437f86f3006213b406582a50602051c0e283e5016208a411d831b0b920f9c39b40cb89da1bfc37993ac8063008418c82fb03ee)) (q (ReplayFast.packedGroup 6 0xe76303824b11a250547078f3e872f26c44ca80a713390d4e91f9010850b0a143654115822a079a137c22304dd0c9611184ac863b15cc30185ef15ce307a18cd2d712f10c56347828b106e1b2c33091aa85171f7414543078abe2782182c12b02810c0e34786a118d90bf61e283b50ff90bee1288d3484b720f438e88370f96096a15ec2bd12b617fc4f442dd86be0d7446e42d78bee17e44c542bd8bee17e44aa42ab86c20d7c4ab429f86ca092c15e42978a26105a0d2c1c5039a0872099c14702860694099428b8f7a206a12dc829051a0fec12d4279897a233a12dc615119d090e0938dd0846f17ec2fe8960842f2bf4035899a840f12f43bc420582b64a4c01f808283ef092415e41e78d4a1c620e0c609206105de9b28176831350540ac4177a8ce17b20adc3d3235d053601f8278826f04dc57d85ff133104de2fc85f7131104be0a491ba825b02dc1214111847e0fec73a4109821224cc282891c8213144c2838b0e820b1a3c413405980b22c52029c3ad00a503f62258d7681eb288c9928a1881cb174c85e40d9803a3a4a065cde711b502de2fc85f712e901662618b04807b00f44c985f7137d00864988936803f007c02c836305b2008411591151b32036490e888e811f2d141d68b1480b3007c01082d70d7a08ac88a9099042e191409383850af60ad42e3401f816e007c1b180211b320b6402c808f0c16032c0c49005080618ac7ca817700e60d4a065c08f00b2007c44d90050c560d8c0108e95040a3d0c30580cb06fa0bea065c89b0c160d8c74a902121160c64192408f803e0b64792801f00420d8c0e08e95040a01640ad889a80bb092c072401f8212007c01081c100b201740478059003e00840e082d71d2a03d40828306811f016400f8021038204b477b401f8042053402c8605004207041f5801f196e04dc07680fd025e01146a880f5020a16f41ce82ab052e36cc37f825b019608d43d583a7011e20ac42287df0fda08dc14f81e7051503f602c8021038203f408885bd060a07dc17e413785ba007c01081c11dee081c02281ed07d604da180c5f515d90b7608f8058853f24944968d2b12750a2e5988b3b264a2d1211bca7b14fa34ac54141e7a28a11da0ccd207105504de6a88cb715c60abc5768d57247104be765805982120162090d26f0e9d04266cd802080b72c9c5ac8bbf1782025c5d6405980b2470c02d802105b2016468881f71e0e0d8c102869d1a8215fc67b82071d5203942ef85e3025e08cc08485210e02195c389410989a60fe202cc059016f47cc010405980b6344416c930f1e0e0d8c072823f01da081c0f6801f02d2016437d84ff021214840bf889b09da0dcc2bf8293248e02da02cc01f00b60b649878d11040e149c0b48f0706c60394127823f01da07b408488ed1aa200840bf8137055a2ccc090884b24c218043fa843b1a2a18541b790210292422c97880590bd213041fd8c4309f22cea09bc01f02fe016c6888207021223b416c930f02d20d8c34e8321026d04866a888ed0a4e02dc418884b053e2ec440687e11a060e5a084cd5f00b5016616c83631e0e039402c9020816f3544293833b163625040a789b680b7016c01082d7242e20bc78282271bc5016e01091f300b603b4084802103820a2c81b83eb003e149c47680b703da07dc102830102420c542c68303074904866a88831101a2b8c19d8bb11a060d0205bc0210382016c74a86fd016e085c07a823d1c7216f401592c10fae17ac1ca8236816f008400f81c1051604241f5903711da04da02dc109004207041458d991dee1bcc0fb820500b60c5411b819880b7042401081c10516366477b8205073e07dc0f686fd206e0fac00f80b715c60c74260805b0242079c16e439f8de643fa084c1090042070414582d7003e366477b86fd0de61bfc0fb820521fe122468983b32612453c1cf93b71dba3d3c31582330596101c3eb867f256600421cfc3a70a4e07b481b83eb073e15b457183a18d2239821cfc94d01623d2a1cec223044e25321cbcb71169634ac5cf434193222c9219dc84b10621f8440685950cde15bc23b8b5086573d84553432996ee2d442618ba4863b149c6a88831101a0c741948d0317610c76293831c86533544418880d0b2e0e4c9df833a863b1e744df41379aa204dc57642b98ba22ba209bcae3026e2ada126c5eb049a17b201ec5ff0bf22c9200fc01f0382008201bcec3007a0a3a00fc28b003e00dc1ec8020825b08140fb82d71b321b1c76e82cb04660c1410e812d0ede0c941a080ea825f08140fb82d70d3a1afc6a0832b0afe04ba01bc03700420ae4102801f0c0201741b1889b1e86401431583190c620bee6f782fa863308cc17dd02b07622cfa02ec20503ee017417d86011b320c14091864525f20c9433f940f035a3cdc185c21d0bd5017610281f70466017417dc0f5060901766cc86f3205500de010814d057208140fb805d0212344c2738036829b0b5c78281d302560bec113802701ea1194075889b1ba5017615c8021040a007c18580f500ba053444d8631063218ac6f7823a863316f431886011e7217a412784051c69053615c820503ee007c18a831900420c2c07a82b9040a007c3008f39276e342a02ec30b05720c04010801f063a18ac19487110e9e366c489861501da1e7c02a84c10d9620dc3ee805d029a) (ReplayFast.packedGroup 6 0x2ac434785ff0dd61d7c788882e8047409c02989d9121223844d68ab101de29a436d904900aa008c3038085146208542fb90dd15c1021609584d7040d008e813805314d21b6c4848ab113b203bc47089ad0d1e25fc2ff802280a7014c1aa80851d2a02e2192c6a51dcd074e4e9835f120502e60299041217606440424053810a02e46fe9019017202140298dfd1dee03b402a81d305632a6c55493511531074e05c80851d2a0da437e8d111e0a074c09584db056221b497490a71a9212f42f740b9970202e404280530a7e1e7c192805511fe2a7c4e78a9b1546131c7e088370fba37a454c84e707122a942fa8e0d0db22a721c4c23d058e33840f8897481730c940298085105e4c0c69d832308ca03b429f805515322a7c5518a9d09921a8c05c432580a6021402a83250a7e0dcc181c79f020b1a3c4438883139e2a6c5548aa3154a1b5c2fa861722f60c0c21d8d17020a07c429985350e750c960428389204e021498182731d52491210dc2ed076d014e029914d003e014c10d832509aa2b742638ac689ab021410d83250bf613540cf80551e262b1a26ac08500aa17ec9a68053064a275c55e81f10d4a383436d8584864b0214029882f260634ec191832508cb2f4477093f7020e0f7c6cf83cf98ee00aa192c05304361b0c60e83248733275c05389d0864b0214029882f037217ec02a852b269a2abc4e881f10a8225dc86e8ab48437014c2fd808500aa1b5c10d8267010a14fc2fd868f0dae20ac405881b010a01543e083251e262b04798844d03e22b0c86e8978864b014c2fd808500aa1a3c36b882b1016241c55e8ad71e6207c42c2865b1591099e4eb8f1313a5086e04280531c62014c04285fb00aa1f0426a868f0dae20ac3ef880b1036215c41284c1036a11941e784f3043643742a9405397020214133805307120154347853f0bf62bac271826f074e0f0c1d98cc51b6a15f436d8581064a29c2029c267010a015434780530a7e04ee00f85fb00aa1e7c09d89d1156615bc1b98ab507d22ab436c83b705da193209dc5fb0d1e14ac26289d3120604ec5604053833e135c55c8053036a2baa133c01f04cd0c9e1d6847684cf2e0404282670732064429f86d70bf61a3c415880b00aa1f04260838904de0e9c66289db1fca2602133c08507320644133426f86e614542418d4703961a04342868908be3104111826f046a3a7c19343999702021429f83990bf6021402a87c109821a8436b868f071216345608a6b1216196c566458d8dae20ac40588450a2a15bc6628f31074e120c229871705da23ac4e489d50cb6274a1c4c38909950e6613380850a7e406430385fb00aa1f0426085a90256081e2c6846b0d121a1c1cc8207272116a612a86d70d1e17ec40d8857104a353c2d48553911222345598553156916a636b85fb0d1e20ac3ef80531685163690b8ef30562378c4174267810a015480c82670a7e13ce36b868f079e25dc0298980879f1b5c2fd868f10561e4c23281f1079e45941db446593a2014c4ed43cf8dae03bc2328ab284cf1b5c2fd868f1056202c02a890111d6237c1d68fe483230b7c7618ef11d82006486640fd93ba274c4ea80fd13ad021600f808521760ed482040858d861a3c00f8191229a32942fd80850bae174c2dd89e7228208fc2d586d70dd61e14133832f11ea08f41e782c712bd099e8a0823f003e23ac11e82b7058e099c4a940858d86007c65285fb03224bd48a6868f0b1a0cbc04285bb089613cc1da85b5143113ce361801f194a0cbc04285bb089617ec4af81f117ce16da042c8f5047a0b1c04284f312bd163600f86c3032232948a685a90b1916d636d85b48b1b1b0c00f92f50b7617ec2c685b788961a3c2dad4751e2916a6361801f03224bd465280a72166453427389c50d4e23ac2fd868f047a0b1c042823912a6084c0358c9d17ba306c263881b0abe20540fe8eb90ade33142da85b308721e922c2ca67076a25f21e7c06b0f05066e00f89e08323007c3618191033616141978a1f0b561b0c00f83ce8b0b1b0c00f8ca514921b0c00f85850b55163636c89d48b0b1b0c00f819b079f138c28a85bb079e279c11c82250e72117422f8c411d9d0f3e2fa868f0dae206c40a85d70ade33147f983a7079e0fd20cdc01f0d8616ec2fa85d7194a42cc80c852b098a066c2afd3df13a5066e00f819b0db242c20cdc5f50bae007c347805313ce08f40cd82b70c2a04120c8c01f0322174c3ba89e683231b0c00f85ab0eea1b5c361801f194a17ec3478eb9248a0e9c0c8444d90ae2094226918a8ab71b5c41545538dae185c8c5905720fa4cf408245418d1e391c2ad86611ae504ee2b7805301de04ea10dc4c9075a086c483866f281914fe11582388a570eb418a4521a69a1f040f8839689f328344fc80a713d9124e83e84931fe513d627683e489e707c40358c6e827719ac09d42378bfa17ec92c8236895b160425642918dbe21ca00dc01b052113962bf8b8a8967117c27944a99ae2139213dc6ab04f504fe355813e8913140c912447b8bee3e82237c6d91d2d02ae40880aa88cf1aac3aa438987122f42232c5d30cbd0fae00f8e66879b1a442c243cb8a221eba0cbc1971ad1079607781e4819303246f042ab8556241a1e2c23f0f050ed61258ec3003200741d2868703123bc21d2c0911996101a1cfd2c90a89))) (q (q (ReplayFast.packedGroup 6 0x2cc6ef853907c6102c84986891a8104ee00f901900aa074c09d830283a7331c826832503a512ce35f801f2606191480d44799c7e373a1e4c36d2326139c7c883c307661a1434484611b72349411181eb046a3b1c7b68478823f184c28d83bb09ce047c24184b301ee1a1434483c91a4a088c11a93670849099e0cf802303da453402a83030bf635641d38055090e120c07686ff04ce0b7c02e42678d2240dc1db882b0ce21e4c17c826689ab41c457b8d2322f6074a244c3a71ab2067e36b819e88f3139c0818df6881f15e48a08629116a0c3c12784011b7d0c3e1b3851f061d0ffe704840e80f3147c03c906087d7147c03c9042874b09147d543978422076c7354379842231441f540738c0a352c2f48e8d00e621a21a1c40300550c5e5568501155d0c3e0b58185040d0b764159167076d0aae1cb84f906ba1482149cfb9107a1c7440b883710121a842b78f311fd6462c84686170b6616c48058ded187106160aa80f30309097e200840e842b0f841494207a00a3d34128802a82d703fc90440fd842a1ff207ac01f01ea1b1436485d30bae03f436185bb1d7222d431485ab07f6397485892f502d61194859416b8a0214a436b869120de473c61d84570fe21fd42c58587103e0c5c42582eb02d623aa07ac0f503c31b0c00f85aa834b0e9c78540f5803e03f430286c30d2242c40d292f50a52140407a832f11d60e940f090b3040e1b5c7dc838310a620dc30a836f1c5a38cc4a941e18a521a8436b84c91afe115c7dc838310a60fec41b8615061e0ffc2f440f5a1621b0c0d292f50a0214a407e858303c203d4103838310a60aac30a836f1c66097a155c58301fa1b0c0d292f503c203d428d869b2162140429486d71f72214c41b836f068623d4716895e81eb42c42808529208203d4103c4c71b52157a07ac6a10dae3ee41c188531c1a20dc30a8e770fde319c26880f483c342c436181a525ea14a485984c91afe3ee442983fb040e0dbc45684d4834b42c407e86c3055606940f082dd2165078619788eb0a0e130435080fd0d861a4426284570abe4c4c0f08eb90b76185c2fa93ab13920de41aa90bb06fe092c0f6820108f237341b7933886f31b5c3488fa3061e31b20d2c0fd034a0b761dd9244834b0aac26081a51e0242c435086d70d8642cc26284570abe4c4c75c856f138a23d41af821b84363e8a0f0c5170c0a1c44714876d19ae07820d2c0fd0c0a1b0c2fa85fd0b76257c38882c71c52069432c42aba1621b5c07e86c31f7220dc3d182ab065e23ac1bc85071c5a254c1b2837f049607d410084e51b5615f46e6826f1de2038c85982b52116157c24488d109ae478a155c2ab1e023bec3e042ab8d8617d42fe85bb1a9e257a103c83f100620dc3f787dd122e1b5c10391471c5a269212fc69104be007c35086d71f72383441b82dd055623a49f5895084bf17d412f44d5a0821a8436b829b09923ee441b87910fba41044e28a1911ea03bc2e682d30b1e0be2224c36504960dfc224819a896b1a442fe81f11a5111961dd8574889313941738d24874b27844e489d7031a27521ccc4010bd90dfe1b2824b1ffe0a3c272807b1b56373447780c881eb289407a88f48687092c27283651c663b041a7842d06850c1e56e8ab9060e34ac5634379a0820de44f0432d8ade3afa137c24b01cd08561288dcc840f23744b3896312ca13241bf877d02c63c3207ec01f01f9066e12588950c6a039a0c8c52d0fa104ce16c824b1de20e94a0a802702b103f69ae85fb0d86417c28980fd0bae174c364813306be0cbc2dd89e710ee21ec3ba81fd0b564bd42af868f0dae14b4869808d109a0cb415084490e8d04ce07e85d30bae417c28985fb004607b4361868f138a27744ed877503fa45040cd92f513a608fc36b814f12a6087c8208467139103f636185ab20be144c2fd802303da1b0c34786d701fa0d7c9a68d59076e20ac26083a7075a19c42b787932166279c17c8f8d01da121c230813281fb008c0f686d70a2617ec36189c5042a0e6497a826f21ea410410081f51a261ce4858820713ce087c0c880fc840f3cc44038d19040e4e3c57b8615058e395a137c2671ab20edc1d3856f1f1a279a10ac9c5004607b428986c3042a43d4820820103ea09bc85984e31d4a344c61780f71e4236ec048426f8bf60eb419285970abe201c6a78d1915ee081c98989e6842b1b5c2fd81ed0d86328c9a68d59076e215c26083a7075a15b485985151e42132c4ea8ba31a26274c59b81db1f264632103c4b520ad064634d845d16b64fdc35d8d550e9600aa029c3fb1f59008e81380531542007c103802300a6409c10a8b11032201544848abf15aa23841378f12842b014c813890911c20644011902700a626b4103821515c909be36c8aca842b015436b87c109823c8c29f826f15be0dcc1e183b315c215f430b93ed04464c82103c2070bfe008c0299027042a119457282df00aa014c8138abf12fe2b5476084c70a5a346a232c215040e01540118053204e242455f8ad514d21a9426386cb106e0e263f79325159508562fb85ff00a6409c5708d4f12fd081e8138053003e41220c8d02700a64122011c01f004502e611192168047409c0298023209202165e8845d26061d2c1ef80f71841008e00f902700a626b4011904915ca1b5c042819112fd02164ec890911c2) (ReplayFast.packedGroup 6 0x34c3178b2d01a61b5c14984c5158225e4117835d161a14aa069c6cb106e20243ee818e807313b428b82a507e21bbc41193650f1a158c20f80d9225900563cf811d0d9620dc40487dd0fde091c4ed89d710ea274c4a98871066227442b78d2b0bfa1e6c11a859300720eac0f7801501a6363c4ea42478f3e047436588370fba1a4408786dd0bfa25dc4be898112f234ac2b7845505de20b2087c6cb106e20240878f310b263a845598ad70cd20a6a087c10f03e24b1211ac8091fd627d47854221810e1af4115822127fe0adc29f81ed020a020c123811d046908862c18cb5044108d602a90e1107a1c7441b88090d7a164c2b6866f0b8e1854325862900aa438441a8d1915de2b6411a8ac2848f4ffc21984ed0a5e2e1a0c7c18f0b2d08d602a87090a5a0dbc91081e6831f063c2c8410588ca020a078c2df1bb1020e00f8087010603c42c181050046393c922410580aa020c07880870b06091c11a879f039213b40a380ed24ae12c4082862f1be62cb415886d7052613141d6822f158104163cf84b121c220dc4048105021e274432489ce848f020c96a4235a43a14fca0e9244845f3fac4038d19089e4cda0c7c66f03e20bd423a897681e3021c02a80f11b36359408e84b10046244c36581ed269a0e1c41b40f1831e08bc0f680870962047402a86bd045603c49a68759206a15e4155836f2682171a078c055045e07b404386e901e108be29f818f8f3e021c258811d00aa152c365883710120414087818f0a9a265a0c7c0550a96047404384b1050a1d4436c8535075a27c2087c2f103e20a444bb40f18962047407889e3269903c6258811d0a422e24350854a8107007c041851509c611440118ba303c6077c078925106e607140e6822f09e903c6041808708a2008c85d84b100aa091c07880ed004607b485d84b10d222e040cf882b076e1e4c338856f05f2276a078c02303da351c5c084888107007c04385830106139c11a818f01e22e8408786010226010c1cb936507ed044e0898146821f139c081851d23263e440ad810f174630dc1d98d2105f61804185418f846a021c0c7423589ce020c04385830dfa1bcc37f80f1046a2e8c10880290ca6519c1fb42358dfe008c8c983c303aa2dd2078c6bd04b1020e04186ff010e0c0c011919307862dd4273822301e208d2181c4e701061bfc37e8ba30b06021c10881db03be00a4012822d99d23ce2078c1031d9a051c7629288810703c404382470046040c28e91931f220f0c6c5868908c2344c041822d0959091e27386bd0d3608ac90e93ff0c8a10cc69c847c83d708e411e8227059a34e49d840f1810e03c40f6818e81e3021c0c784e7010e160c0788143028e1ec4089851d2326071c5d1820526aa0ecc07e822303a73a7c11d40f180aa021c2c184e7131a03b408190bb229a16141fc83a71ab21b5c078418f8046040c28e91931f22472c1d983c30d0a1a242308d130106088c17d81ea81e32bac2b78f31076e2044336879905f228342638a00810f007c04340e18d36122c07880e082ef091c9ca4087810e04ee35e822b0c8a4874692853e810f021c09d8c49010e04ec09584d708d64c0c41781c5066e05dc2c5818e82ef021c09d882f038a05dc09584d708d6008c0fa820103a504ee0438d4f010e04ec133c4ed02424a1a0bbc227057e08ea09dc0870276184c276924507ee0ec49b28d4b04ce08f4461817684cf04ec309808709da0fdc9b28d4b248a0ec413a81768277008c10081f5010e04ec0f1c51516e905d69818175105d068607981a0810f021c24980871c620bb40438e31040204ac26d882f2606078c13342ed89b639a44178533047a084e3b9821284cf09cc10090451bca36d47788de28427365c97d408780aa099c043811d042504167988aa319ca2aca043c30304ce04743cf80550d9620dc043861300fa12442fa82ed091e413c78540878f3e01542a58087020a154a181c30304ce047402a8213a1c220f441a88171a320b1c3cf823b0cae084c30a81d115d60f74382430384ce04743cf80550d221b2c41b88090fba13cc18184f905be3b0426a836f1a462bdc846907089f3047402a86cb106e1f7427984f884cf099c1e4d1ef079113560cf915b1035099e08f802303ea08045ba86fb0de2435c08f8023040207d468981ed09ce1354133458b80f60efc68e434986921b2a0dac4d703691616043934c8a971ba437286df0b15124e981882f01fe05d60ba81c3038e063e26d812b03c61afc5c280b310020e140c741e384ee0f7c0f1449195b22ad41a48ac285db1e7c08e86cb106e2024176858513e90bb641b8809106a1b7c348848f0a122b5c55e856f1e6211541768716891f20dc404858515650a4e3488ab305262aac2b782ed092620b424784910a95124e40a88570925162e08e82848b0b413c7f545538f3e015408e89d10a9b33944e745358db22792149cab322f62aaa148ce0d269a0bd41484105803e1e7c02a811d0d9620d468c88370fba2904149832528160bcc082429395662ae455a8293155d12ce25992dd251a372c11a4533905e12cc9468d97046914ae348882b198a1f7c560890b1bd22aca149d1cd052513ce48b85f509e6277227cc9172082047436588370fba383436d854d05ea298c5338d2b14c113ce4868ac31bd22ad2181cf311a46248c9a641d389a6)) (q (ReplayFast.packedGroup 6 0x7ae4dd82ec8297004413b801f002a0a442fa82930296282c5d28b6b0ba21154357808b02fe15bc10d414b852200540f5817f003e00544ef85090bea1a4442587e10ade17441db801505ea052a149c5f5002a1a445a28b3116a2022c5ac81d38d5e185c0e9412783e20bd40934291802a2bb2140c4552262218a13bd1f301560e9c7c680ab074e016c00880150b0604ec9ff853f008a10cc16681ed07f21304045825904ee005400f8ac513be0a0436b866d0796253a140d43d10c509de3028da084b3005455b40aba3e602aa123c4550d5e213a0f2cdeb1af902ae008801f002a02ac8d3909715da04ec5748d7d101e1f84087815d95b62adc374815d03223ad44ff415d85e6052e6958ac48157005456d801f0022052c00a80ab156e07942fa869102ba02e498180d901da0bb40f6833b0cd219ac84f859482bb17d400a82470652057436b8bbe848f35f4478880f0db219ac3f0847109862d82111c69124ba0ca40ea41e5802a022a055c13b27fe14fc2198d3903da1cd455b808b0bea007c34880ab0f3207542608191028e03b487182f90fc219b442541d5872619a43358f970b29052e008801f002a160c5098ba916aa14241118bbb03aa04ac05c930309b60364139894b048e011417681d71bca41146da836f1de22e5c549814b03ca4c8a123d30301da02e406c86910fa60bb40f691770675090e2b786910b223314407866b210507562b7801516aa2ea42848a130d22160c6578b7b08aa1abc75a87db0fc2172c54982df03aa1b7402286751d820bbc7ee8bc083ab005450981d503c5088e008801516aa2ea4284801f1426160c09d81d5008a1cd465781e38d220f6c17a839280b7004400a91f30656016a04bc6d70c2e023202dc01523e6016c09d8011003e078c84b8aed15d22b6c087809683c747cc008805b0276078c00a92cf03d608560bf88f083d7005457441e3802a47cc11892cf003e160c0ea815d098232bc98181df87f22cbc75441d58dae2f020e9c52d0875025e5628ab7012e2a9a0c8ca0b207a27da0aec691106220ac40687df02ba35f40c8415d942642a45aa405b802a47cc008832b00b5049e69589a680b700440ae8015003e47cc8d392cf0b0607ac348812700b602e4981882f01b203b4191817f0a66084c9f1833a80b74b3c02d8329195e23c436b8b7f175a130c5ac41278982136c02dc1270dae016c5bf4127a59e1a4411a88311056049c40687df249217440c8cb51215228420aec583002a07ac00f91830a7e48748d381ed283a1cd41fc84c10656049c36b8bfb19f22eb2093d2cf0d22212c1c9880316b22d1457e8b5503222cc2070c15d06350046070801109c645546648113039a4edc54383f68227049c72d401181c2004407b810703aa078a07bc4e30a2a4c24245846108be0f0c69282430af900460708113020e078c111823b01c2044c08381e3044600a407b824709c60d4c74f82cd00220a8a089c4e30a2a122c7c3930903960f0c752822303a64a22070c11301c203dc2738215058e08f40ef8d24842b044c10a80e0848f02e45e883df005507560fa81d4842b139c3038c2f048e0ecc10a83f4848f03dc0838c411a4a36d414040e18226038409d84e70286051c0918d3b06461f0c12383b3078634941e7424384463b1c121411388ca044a0c7c4e91a89044e8c780e1031e007c2c1811301ee041c27382770422076c142843083bf0ecc1fc418f802a038400f90bb0b0607ac8a7811304b205fc34888451a32041c273818f0baa09dc10881db050a38c40ef92611f26004a142c4bd07ed09de11c822318820ecc2ba418f802a038400f90bb0b0607ac8a7811301da09640bf818f04ee26120c7c69110622034798818f142109de0f889de84b303dc08384e70d7a14fc90e857b001a0fe2089c4e72606051c0a18d3b06461f0c9ff8112848f121c7b783f0846b1a4411a8cc5137903861e48583002a03848f781eb931a3c7c29340e1a3de463c00a801f234e040c348898503d607b48b4817f1062211440691ff0fda00548c791691b120ab4081851d01c20d9c0ad814909ee2b42070cf9108c21a04081851d09ce03840a39289179a08ea0f5d18f002a3e4434284530206362428e869b003e1a448d39169055a05fc1238367047a07ac15b842d0c0217a42f583fb047e21e425a8a04848f3e441218d130786464a121c2231fa24a24121876e846b1a440418cc5142107be36b81ee844f30dc0064221960227ca0f7c1f1031d07160218210831f1a4416e417d8d7a08ac9a340838bfa45f200ac01f002a02140c78083010f04ac26b846b105e07142598227016614e41f1817c8107021c0c780150172020c2c18085105e136c1918533042608f46548210831f0054087c0b901b1041689c831681b304ac35f930309b603cc07f802b071e0f7c25d40d3941a14244fc4083810e12c42c18015010a04ac02a80b9010642ec011901903da08449a684c103ad020e00a8c49010e12c400a808500aa020c96a82ab010e12c402a86a10f8245b43ac899725ba029c115810f139d02e617080b8810704ac04193030cf61a14344876f01fe088c6a0408382561afc26084bb105e4c0c40083df01fe09dc6df4015803e0414041808700aa0c34110801506e63d6401c83a701a6276c4e989d113ba278411785d90a2223aa069cf590f3e) (q (ReplayFast.packedGroup 6 0x38320f4c16d0579038e1aa875913a60b7c07189d4816f078c04283ed0f3e015405b8ac715de131c31d86cb1712086a05bc1e3010a0fb405b85090c762ce40f48aaa816f1b5c0f1808507da1e7c02a863b023a438441b87dd046a383405b8ac3156a116c46d40b782da02da11ac11d21c220d468c899705e64d44693421b906e1f7446d83a7077a0f0475a825b15fd07ae1de83c113c507a626380550a5a0e0c30b863b03d102160f1821b046a02e4095808509b603640f54235802201545728639113a2afc44c84c70a5a438441f8803048e2b94429838305421a844bf80bf217a15549b185ff0329086e0f18055002225bc5728ae10dae1a844bf85f905362ac4113821b0469089e27386bd243a14fc9ff84331a7215d41138146846b2b944b782350486091e286850b14b224248f78aa08487099412185f90bfe2e7446b88d516de2ebc2638853070642f46ba82a10c3a06560ca922284871b5c132868f1c1a206c7898b6f089a2db211ac9b51372268481f89b283c7078c8f98ada83c708d40f180cb042908d68f989df03c647cc10a860904ae18ec46d83a7077a26141218b7f164e17fc11a424391b60ef44c282430bfe2a9a121c1230dae236c1de92cf074e409c0f691a70d2a206c375884b10ae1e643f082431662438c0768143027a130415692268487182461e87090c2a0dbc979865683c7078c8f981f90425078e8f989df042a0fb48f98ac50d2a085431d91f3234e236c1d383bd007a4b3c11a81e315d108d68d38b5909863daa0f1c1d315d9032e30491590d3215cc0f1860922b2409c25c80cb256d08c62f185e5240508be1d3876884471a943518b66843700440428ab0842b47cc109c01115c502fe4b780be83c70b7c2cd859d008e35020ecc36d09da14640e4861300fa3ccc2c581311a3a352c0c380f3250e00ac20081af02be16040fb854703b24b720ebc601043a194a0dac6010c56194a0aed01711c9049e02988b481571b5c869407185be0b1c3068c4d1d823bc4125807106fa02ac18540df85be3b04778837b01560e74162888a819b0d5c4ef40ab8afe05542de8d2500ee0a3a03ac0750199023e3ca8d0280d314740868959270d00e634885f503a5005622c846e80270ae457640118072004c91e801f002a469c6a78015003e004401c8013247a2ba457685d1212e1b9c5788e2f045d00460098583002202ca01cc013247a004400f80150d22160c27680b3010e0dcc06f80390baa049c13386d7248a0fdc09083a726ca15a40dc93b90a2203bc57485d116f611543ad847700d21f8442585f31a9608c201cc0df003e004400980ab0b0602cc0438373007248f416f801502ba49141d3808f036a1b5c4788b7b1d823bc41b7814924162e5a0dac2151781023e5df8bbb0dae17d4047415d86e648f43728503172649141d38485055e08bc5cb40df8022004c91e8258807348f427680150b0601140da8ab701be175409386d724c205741d383ad007235aa0aec69110561f7c3c981e302ba03b423682ef01de051c7d181c9128d037e2c1804509da037c01c83a702fe08d206fcab70b06011406f9143046a090c36b80ed142e051c07781c9129d037e5df86d701bd06d6276923d036a4f042888503172604842e89337129506d691e8ab70a22140c91d8039074e2e4c4878583008a2e5c117848482eb17f410d415d88ee438c22a921081bf08c4590808e8157160c0088013016648f400f80150d2232dc0438373156e02ac92283a7158a1154180882b011e1f7c093847704ce037a043cc49010d049e50985d11421037e22a82f501de0bbc4a583cd128d02ce2768113003e1af40da813b27fe14fc92284331c9e0efc27a8bcf06f1023e3488cc5011e2842055c50315a1023e3488d5910560bd440587df1dd5022e045895d06b22732045c35d06ae25c202dc6d725b1004e008801f002a016c78f8013234e425c55b8adb058e097409d823d02ea2ba40f6856f011e0e9c1d68127011627aa047c6e7100a0572045c56f0dd21b841758aa7158a0eb426182468027004400f80130d7e04ac05c9303105e136c06c83230a66084c11e81d701be102c0d491de8027016c9db8f1f0022005405582c70276022c55b80b316d62eb48098013074e049c047401396d6115432b86150502004a059c0b3074e0eb45538127a7ae1bc47048e5e81670b1c045823d03da007c09386dd0bf62a9c32b8615050202cc4ff81d5142d02ce30a80b324c2088c2b7827685031304315874e84ef09dc339801388e21f6c68c801284ef4514427422396ee0ca40eacd63187902ce5bf8bbf08aa130c809856f0c56213c16782d3152e092c626941500ea02ca093c69103aa130c1948b7f0ade1b5c1d040ab80b63c7c008801f002a1a4412c82230156282c5b589af175a17f40f886d70d5620c440683d9174a15bc1408ee50b2902ae00a801100b6007c78f8259044609dc09380ab13bd049e78f83a7075a049c30583ff07e64d9420e841f0de240ac32982cb1606519a093c015154d02ae00f80ab0ade049c2fe8984824f1a4409386d716fe270c26181f103a9049e3488831105620343ef81270b2909de1ec805a84473c7c045414b85be3b02055c509137a17f4111405b802a02ac0a583a700b6007c8f991a71e5e425a0a5d1f30295086e0f883b6829702ac1d38ee90295) (ReplayFast.packedGroup 6 0x204c82b831103a1047626e8304822b18442b9829f0941044e008838081cb18243888653088217847e58fde80b3016457e40cb859237c203cc629116a032c2078579097a01e42e240cb8c52450406586571ec608e2065c86d058e195a03cc6811f21011e00880f48017002c30580790aa20452021c0cb16ba2dca005c143022a011c00e800b0e220fe473c860109a6010a005c143022a011c8c98143022a0074300804700161c348e08123116a010e50383f28017050c08a8043007e04745848367008e044c0a686f100160f4c09d81a307f20fcc25e88b5098206e430081ed038e136c09c87791e0e4bc40728eb9209243942e988370256328a072c79f1d4225bc8b6811f01c9053608e8143022a010c01f814d038e070c0eb411382860454021803f023a093c5848d510a4e044a0a6c601001606040a9865d0596075a089c17f0c02004478391a721661ddc97a85ab1096211422b85290fea346443c804d02260fec0a4836f264e0604343933f1b7d04760a181150086006408e86f10de608120a1c8db03b6050c17e8f630462195a0a1c60903b6236c6d38f37067e050c315815b0de219740a68d971395056e46d8da7008e15cc34c815b085a49f40ca80a1034e48ba0cacdfb063e08ea0a1c6530de203cc0ad413b83b63cdc19f815a8257149c11b9048824f004475c41238c02507a08fc9fb06ba26aa08ec1db04a63d8c31686010ca904560ed801f0421044e2948d870ff61994093410f8bea0662083c1e520f902467788687012100ee22a86a90a1214b42618c3d03aa490c42b885910ba1f743f488031a56126c2ab803b10920f441d740f78d264472071c1f1003e271a06cc1f11d0d034e27491f5221d03361a28f4881972d745d340bf81ce0a9c46c40b98e1e365205bc3a3080d027e1b4820d1d29004600f8010810b263c2d340218dae3c4c8c384c70c7a35d2008c0850022353c010810f013d00860428011058e027c09580b909b64c0c417823d019609cc100901b1bca02dc0d3920f018e31347014011813e39440428cc1017e015404f801101720084981882f01b22b8456a8a431542032c0dc8ab109921502010c09f017202fc02a80850022134409d9303105e03640108adf15aa2ac407681b90d46132438f90bd08a623e205fc085013e02fc09586110406095c26d8309047a02dc97940cb97a20f7c62040bf80222b8c8e1809f810a027c6a78085198202fc008809f157e015456a8085058e2b948929186817f02fc6608084817f027c78f8212813f0214660809e816f341c0a181a701e6073a059c0cd216a273204fc01115ca004404280b3016e2ac455f8ae1013e1b5c09d8adf0c2e032c02a8aa110a213141c188e10a464cdc48440b781661454008923d010a027c1e480f7020e2dd40fa802315c502ce8f9809f00222b8455f8ad515c62a84565844b00aa35da04fc085002247cc0598abf248a0e9c1dd81d915ca2b8c02a89091562027c26290628167021409d8613002202cc03e91ef157e2b7c56a86af042a015408e8349156102ce042813b23e60044010811f157e2b7c3578ae300aa242408e8ab108aa1c7c07789d8810f11540f4852d022902160428e51010a021c276837327fe044c9db82cb07c9021e059812d010a021c05984ed0226072c27685730c060a143bc83f6810f02cc04284ed010e01540088abf15421a9405b845103922ac40a384c508aa143c78140b780222a8400880871212144c4b78ae100aa1a3c57280bf0dae13144228ab11a32089c56f8617231a2b2a059c08509da021c02a80111c4e2b8455f897f12de17e492283bb016e2ac40598909098a115456f81c9266e2b940a285230c2e4aea05bc3a707762ac426285110629021e05b808501a6045c04340b781a602dc3048cef016e0dcc04240b78246038c04280d3247a41648d384ed1c4e00f405b8b5517822c9428786d710561f7c7458b2516aa143c5bd845520b6065205bc08501a648f40718e8f158a13b405b9059130a2adca1e8af1121e115436b85dd0fbe065676b84768247021491e89de81c7034c08b808481a70214065c01109de2b8a05bc60f11d902160088085016e034c0658ad481a7078c042801115aa18ec557811d157a041402a819521c102de05b869901a602e4095882f09b6036469d8d39047a08243a283df0b424a5c2cc83f881a702dc31d810503c602dc042863b07da015408e8ad922da088c36588370d1e236c06983a70f820a2c5a340d382da0b5a05bc08500222b52042c085016e032c04281e300aa038c0918a01098e18ec8708ab901a6065641b84550fba11c41d388da8247078c04280b701c6182412b8027003218248ac805513a6131c296918710a618541b78c1f25ee195c76e8253265a4bca071c085016e18240f1805501c62b1c21482570c76131c55c8b8921c2115441b87dd0fde0c1c3b392db15a6052490640e383c6021405b86090c7210a412b83d90c76041402a863b023a438409180e30f8206540f488db077a0c620f4c6a10a5a4d447f090bc832b1a84555897715662224446852d230e17fc85e8d750c3a187c0ca40e38eb2265c1ae892112f502de05b81f9010902de04281e300aa02dc0718a01142a131c31d90e101a6086a071c0b7010a038c0f588da81c71b5c0f18085016e07a41f6879f00aa18ec08e90e101c6))))) (q (q (q (ReplayFast.packedGroup 6 0x20dc3ee8ffb045100d600880f500a2004407a86c31b12078410b813b00b63e442638fb9107e200c41a87e5106e1fbc8c3852d10a60a8435086c308a600d40f3849b045210e46c78d7704b23c32005c1e10d42002c361801101ea362400f8217027614b4263805b1f72461c4298837106a20fc15087ef0fca200c11485011e1a35dc22c8d8f26c6030c24e8035032d016e00880f50d86174c2eb812700f207aa005c01f0d8608dc008800b01ea03ac361805b0322275c35080a702ba04ec2968455138a00d42e98127081e08d413d91130131016e07581050bfa0d74008805a801703ac08285fd04aa1d64008800b00b70cbc5138a2110f6016c511400b820a1b0c36b82550eb2004407a80eb03221d4c06b81270bae07ac8a0800b10da08e2075c01101d6029a06bc6c3020a17f43e08236814f035c2eb85fd03c21b5c35080a7003e1b0c10b829b02b9029e0f080d70bae1b0c38980f504aa0d7400f875922da265c05384c9139e3ee4251867d124208a2075c1050bfa09540fe81e109b603ac00f8ea122da265c2e984c91f7220dc0d283f881d7007c0f086d7020a1b0c10b815d048613243a940dd939e12944cb40d7803e07d2068c14301ba283a067c58103ed032e2669180810b15d422e874b1b1236a41d980d70a2a120406880cb010a04f41918d5c81970494015408588ba133488380850c0e0ecc6d48d49205a033c25e83e3048a18dc2f440859b520ecc06b80d1090211743a584cd005604940a083b308ba1d2c6d480d701a200ac09284810a2a1bc43038d89099a0c8c69d8fcb010a092c07585e91bfe31ec7a780cb25f103ae6a4941101d5021630380171ce609340428dc31a910346303858101a1035e77c83b3185e24a430383b31b52034612480cf99d217aa03fc35d02e901560ee81db031235ba027c1f1011d012e9a482f10dae047c0f1403b89fe120c08240218bae2ba2007c52d0a1a00842fb844b0a921aac1ad84090076186430d86d700aa11ec68a84671b1a0dd442287a110961f3c0de8ebd0c2e1d74025835b02c20cd4027806b02ca33647568cbf0e7a10843bd800f01ae090419e404f883201fc619404b82c20cd42468e7b0096151421f8443009e059420c807f071a30b2027c0cf01a23ab466a804f19a5034665e804f1971033e24b842119a6033c0ab404b88120d6c0d781b3027e32b402580d1084205c400780d700d61d8a09fc16102c605940cb8ca10666317202ac549091a14f4010844b0a5a301a01dc50d0a5a1aac2468549187a10ec42e88030ab2301c0b08e7b181a111c2a281af17ca058c0b28bdf06662f5a010c055007604fc8c18020827f2b7c34885f5044e2b32010c35b004200ec296813f10ae31140ff86910bea089c10941ff8022294209fc35b0042143436b87ef04ce4c945c6405580760d6c28691cd00720e2442b403b82da00ec551918306b6008445b813f00762ba40ff805515f907fe1ad850d0a5a1aac36b84c303fe1ffc42b85550e0a18f4622805a83ff1f749ba8eb50be6422209fc35b004218e458d81ff0d22089c58740218a1a14b436b813f0041015601d835b0a1a058419a86d700aa4c943f8883904ee167c57440558a5a09bc5878055004100ee1ad86d7239a215c42c87ef10724c9413b8b0f0c2e14341ad8039239a215c3d187dd10ba200c01d8a9909522a8201dc35b0a1a14b42618455007611cc710855684df14b42a4914d206e28cc539891506e231141ad885710b2099c41c826f04ee09cc58742778d56131c09f86ca84e71524246853d095213c457a8381207109be48c8b0b163a28d40c68a7482eb15bc0ba42678d22398a132c36d11090976273847884b714547538ea284b3030c0cb41c186ba0702129c4cf0de21b4203bc36d00ed03662fe80d8830b0d9c0c2424f8a1e0c9a123c2e325b5090e00889e6846f00442d5423580224d7206ec011209502ee06e80ba8463140c97541e18022078200dc025003506b60fa8a12819b06b4066422980221dda09fc4c7027d07de30381f6844f1b6432d408d8dae02320bcc1791899088e737814a84370d94137417b829e30c40bd421780224bd210ac69506ba17e4425403583ce0c4c429402f805e00d4645421380222932071c0e312d5083610b806b279d056e0ad89c68413004465240e58ae6153c07241c18bfe20aa072c5730c12082445a837303820394467862b125e37ba104d06905323f7a102c7010cfa0d2a071c0e314a107e60088a2e83270044512405b8d5614b422a84c30dae1a4c869886300b6212c21d8d150326030c3f5842f0542034424e41f58d8607ae00885ba83d31a442fe887883cb08a47a3407780ee0a1a0bfc5172159035628b8519004502f6351817e80ff012405e8db101a9006600c82e71de201fa06ac03501a906464f7819081770bfc80d406d81761ccc03641e38d2217d442241d997c21c020ebc011003e42ca0e8c551039b0c7446d41cb802223ba0e3c61307d600b20ccc6ad06e2388a0cac52920de1e2c21d400384de3b0415a80028017002c8a04181856606fc79f417f8d621aa452f40bf85b202fa0aec0112165056e47b80ef1489053638885630aca0734a0986fb20620b0c72483f682870044824413b8022157c56240eb8d0a1a1c07541399032176a095c00b2599048e0ae901711e5047e30b86ad1a32) (ReplayFast.packedGroup 6 0x7c43a4017802e0044197887a802f22cc02e806500aa025400b886506c222bc031806122d6063c45488a30c2e224c2838f5d02e22244076825280cb22bc03187570fda470c2778891112e363c449405d80ba21ec00b886500c6019c45980650eae1fb43d092b51102357c4468ebb11250196032889709de22ba032c8b3115e017443d8095002e21941b0806300c214340b880ed1b0a22040c6889280bb025400b886506c222bc0318061247a225c286806502de05c40dc80ed023a224403c80551b0a22cc440800f00b901e64578095002e21941b0806300c248f444b850d00ca05c4076816f037213a40a3406591661d5c3f688af247a225c0318067010d017678f88a880ab0194031806110c221d43d9888c802f22cc02a8897012a22bc032806300ce018400b80e50ae6224c454850700ba3aec3fb87f50ebe21743d98875013e02e49cf813310f6228c77a888080bb03944548893115e1c3c031888d00ba13847ae86210c2e228a00bc893012a015400b807900c6019c030889d00ba17ec75d83ad014e1fca03cc507115e1c3c34b806300ce018427e87f30f9a01e44428515113a3c24446407980c6019c27e87f70f520da41b290c510e9005e30388af00c6019c443817f06ca005c04488910f4e1fd427e405d915e1c3c44686d111210156032886100ca01541aa835b06be2204459889310ea0b648fc805d06de366403c887a80ab22cc05b886701321434457806500c6019c030887511261a5476d87f30fee1fd43e6875f0f52212c3d9817110d62234076888109d2092c02a88871d7a17ec45481cd113901567329377004a015406740b78a1a22bc031806700c20da445988931db61fdc3af817101da36646c2887b031a2202053c7cd052d0266379836906ca005c457806500c6018443088751102224443587a70f521d7442f87b3188e22346c0887a812b01944304089915e2204443889710d602e443a4065915e13bc032407980c6019c76d8e0b26010196449889700f221940448d910a02018c033806100ca21d427d8095111a3aec3f887f30fbe060c3c1889d2386224446d84c308b5025628086d906ce018c033851d1e2e22a445982150fea3b6a044c01100f2018c0338865110222cc44b887b06b220ec3d387f5010f3b6c4494079810e035c03c8c6500c2019c0328c79016e02246418dad0ee10226033807900c2035c0448099192d022604380b701ae01e4632885b014e019c03086251906030c04484d9096d0226246806700c2319442d8c5b00ca31e404491c10a6d0226044809500ce01842d185c1053a31c2061c0d700c2019c03c80b718ca216c62d80a7192a224424a84f11925026605390c31929021e05b80d700f2029c303806100ce019463c80b118ca02bc0af80e91e92216c62d8c950d2e374c6418087088a178c646868b09321adc448408798ca216c0338061192a325c2f480cd09b2352203cc0a7016e035c34b8061013202c40578441087a0e14092807910b63d2480484010bce1a2c06186b90d6a050445181bf0286021a04cc0a7016e035c07588a501320a247d58df902a204fa04cc06500c2229442d8c5718fa12f406180990d9904fe2018d24824b035c45280b706da04947088e2a824b035c0538125116503ae05380b701ae01842f280eb0d6e1ae435a838111464d940df8079010e216c0ab40eb816e179434b80eb1ba201e47a4900919cd01e605380d700c6018403c8c6881d7179430380eb027e0db48028c6701ae068c0a88ffd01fe00aa0abc143028103ae44b80eb21f222a20a1c89100c20334648849918bd05060308c871902316424c88c5118e14a446040cd8e06224446985251199029e06b8d53014e02bc0d781a903663194712853d09b207ca053c0b701ae401c6a9869718ca3d2445e868b0a860184033806518f2111c2218579014e228a05bc0b7019a054c09fc1c31c49033606b806300c20194066824b18c1033605b80cd068e3eac08fc01124a903360bb8155038e02de06b806100ce02dc032824b18f102de12580d7114a054c008811f019a23bc34b80b7189a1ae492a412580c2019463f8c7d0e0631d208fcc4d049638cc452844102a637e2053ceaf014e31c206bc07d023e1c343b080d71166426c44381250bf62272092c89d020a018c0338061024a23245578ebb075a3c3a092c89300c6019c0308edb0fe61f3420b83ad1119035e459836d023e1c343b08105112e035c3ed88930e1a018c0338edb0a521fdc3fa87a910ba2204446886b188a115c43a8cb310f503ae033806101ae1f24075411f80fa019c030889701ae1f2445480eb8f12221a06bc8930fda018c0338edb1165030e42d84bd0d2e1adc7f884bf016e02bc80440a7802206fa04cc4991121021e6398c9f0b5e323a03ccc63218631aa02dc24b0c0e22b40488c4f0bd9014600f81ac80070b640014035806a1b0c00f815d042e132408281e100a20e9c02d80871dd204ea02dc01101ea007c01a86c302ba01441d68235074e085c26481e10016174c2eb812703d63e3410c840f027601f4253827a80a3007c3618011006a057410b84c9020a078435080f502c201442e985d7024e07ac0fe813b08aa14b413d8eb503aa35ec15087db0fba10e431187e50ffe207424e90650aaa1d940ce8dbc80a3007c361803502ba085c26481e11f72)) (q (ReplayFast.packedGroup 6 0x8456386ad01fa2b0c55e801f13a61a542e88617157e47f4278867f00c64e74096897906ba464421d4021957a03f4561801f13a60044511800f0a0204645608021157e012c56340218022288c55e800f02322b04358850101fa2b0c00f89d30d2a2b1c29e9191198200844bc8ced06ba17e41888d148233460c0704115a3062b0207ec74d01c103c603e824b051e313406f84e504020afc6d5821a81c3007c09d4007800e0992062c00701e1030e0038f508183001c23140b9800e484a05ac0071d6502c600384a2815f001c19040ad800e34ca052c0071df9027e003917480df001c698406da39e3fec1fd87db119e34644b640618d8600be00f82088043180c49e8c52801f00bc8e1802f001e12a45698abb012a1aac0108105159214b42618061187a075442c83a709e21fa450483ee80c300bc3a68acf15a6185430b8acd212209e483b400f805e003c275801f00222b2c4ea802f00c200bc2788abb15a62b243558a250d221b5c0078d4501a62b3404a83e9020a02e2033c24b0c0e1ed407388ef056a093202fc6130892332c46880fd0c6d01260818e14808315cc04f40338c2a185c033400f801e008600f84ef0451003e017874d159e2b240108a65120a007c1148ad3001e0102010cac900662b4c0c982d10d2a241428680210dae012456785730c06015446d902712f60e9c0f685dd02f61e4c54e82f9078e03bc04a404995962414017850d159e1a5401085f523862aec0e99183159901068e18aba8067007c4ea402f803e08a200dc0ef05f207b42b8801b0125008e1d68a6d049d008600f8ed8802f009412882e5219e033a004c3ad0741001e003800927c1001e004823b000e00440df86790dea06042f54007802e2f2c00493db005e09540118017181600cc60a85c118020fcc2d18e1b0e421c8c3db872f26e6210c602838b000e01040108bda80670a543218119057500be112822b0046005c37b86990df21bb434b869b0dea1a74024805f0b82302c60a8295085e190c0198be926aa232c0e2802f17fa2f6c21281d91a0a104403681f5041900ce5e180330d2e1a7432181ad052a1a6434d8d051172098413181f10e562ed45a487d924c60a6c062405f8092089401180170b461a6434e8c0122520fcc9aa8be9006622e439087b726e630142f28df517d5012600b8bca808707d49244023802e00245f940178092002400b8bf10c7e2fd42e08009002e2f145f883f317da10ac06085a307aa386c1c5800707221c8c5f7872f00822f4c010c0090d321a6c34e8225047a4d54a0e8255081201ba00bc5a300121a6434d869d002e4f6c01086410c8e303c2e08bff07e6089411e935504aa017c39087230f6e1cbc9b98c03072a0104a0e884117b1008600b85a30d3a017c0fa81390e51005e5e386470091004e2e88020801319e437a8017014a02bc056869b001202d400b80af014a02c437b86990cf219dc37c86ed0dea381c0da8f3f059a09c4136824b07e6004c2118e550046057c93d401387e61bdc34c86f90d361014200847f1caa4a4c01140098012005c02180130cf21bd49ec40138dda06d433b86f51c0e002434b8013055a3042009c6990d2e2b8c34b8012816b005c1fb80af014a19e437a80ad887a1de2021c0af014a02c427683e502424f2200bc01709da37245e786f70dda010c66b8df8808719e437a88e6802f010c00b40498d2e1a740f540438012045200bc6970d321a7408e80431bde37e434c8697008a1a748d3869b020a002437b867d0df21bb434686f50a8a2f240248011249a49545fc8c19040a3c6c6d18f3d181202d45f18f41033a1c9400b843b046d010e00880a1015a002434c867d0df21a5c06181a71b3e37c41a680430d321a5c34e8bf901a200d460c40c38012038408a86990cfa1be434b869b0d3a049409d80d102ba08dc26180350dae09ec60c839f069a054c6088149045247a44ef8a2f0b0e030a092c6970d3a085a08ac6970d3a045410b4043855a00d402141158d2e1a7409d852d046d038605080ad1d2204f4076836f0d361a5c34e813b02ba085c793823680134c4c09581330d2e1a74008812515d2045433c86f5046e07ac30b8c15055200240c0907901c104ce34b869d024a2ba408a85d103d5049634b869d024e0494095c6990d2e1a7406841258cf2045437a92c31e7e12342e9812b182a18dc22284411816109c6008c05072204cc3dc87c507fa10345ed8271024904ce7a98c008257045434b869d03ea185c11b41258cf21bd4453411d806a034208ac4db022a4eec6f74115a78a4b9207ec245258638aa075c4570a5208bc7fd40e985820e9206bceed1c45033e1728caa819b25bc4e7832513a5030e82c8ac5287a115482386b2817315bc16886b3079a19343f082f71a5501661108058816f1b648e940a7830e38140c5409f8256074204ec1a724a9026616493d4812f15cc9f981fa812b004401c408986ce03f201cca2101122ad400f89d102ba2ae48c191c309de13c45598aab020a2abc369867f012a2ac49a482f1007102562778aaf23862aac00f8cf101122ad4031939d153204dc4cb809681131d340eb400d877231042bb859b001a167200bc017108d021e00b873e80f3005c04e4067a74e2ba2032d2570069018e1de93f90cfe1b4a030c74d159d01763498e7c80ab080c08a4017802e) (ReplayFast.packedGroup 6 0x33408c85290016087c4568e330296055c1fd8615017a428c76d4015814e02a40b0801480ef01dc6c9408f800601ca00ec10101fa007407f835d0022023c168810682130b1c08a40a78262029c29280a881f3140428280f881bb1b5c42287ed032a41bc35483fb116a055a011c5fb0045031e34a81c0817f1a44087409f86ca066a04cc363017d025e3548156810306dc02540738212119404a851100c5019e00591f880b70b4c168807280930394001401d81fe07c4080400b8022002c23288ef0092016c00e840680a343ac1da401da4be00741ca9193010101261638c4c80330d9400b807b083600ac02880db0031002e12583650c1a002c163828280170124005824b1a9e0dbc04b804b01ba019a03ac6d7046d019e066914102ae012c2b781ed0d5200bc04a83ad0b2a201c68c81371b0d0126005836505b20044033400b9406092c1b2860d009202641bf837d0016088a024c24b013e012434382df01763d34665925f056a3a4409e404986ca0d4416380750cae0124627409f834e047c089809f034e05340e780c71899053686481cb1b7d027e08987110c1a027c2ae8561029a1962022ce23001d000e00180448067000c019415b8006056a0b0c0032499038e00180e282bf000c0fc415780062ba2059c0030165022e001808a8247000c0914109800604220a8c00302d1051e0018340807b000c01e4031800600c20a2c0030a4d050e00182d48283000c60c413f800650f209cc003246904de001927e8267000c8d3413180064342096c003210d04ae00191688253000c84b4127800622aa092c00316f504860018a4a823b000c537411980062b6a08ac00315d9041e0018a388203000c4c940ff800627aa07ec003164903e60018b1481eb000c4ef40f3800628ba078c0031489037e00189ae81ab000c4c240d38006270a068c003175103360018af0816b000c5e040af80062a5a054c00316fd029e0018bac8137000c52f407380062872038c00314f501b60018a1680cb000c52d40638006243a030c6951a1e0e9c00d4047868e42da01ac07101bd000e00880030d861a3c02586030ae6409c0f68047003e05b446d8061074e078436b803502f6417a01ac01f006a029a023c0030d86012c8138603008e083c07c40478d86000c025919503c2075c30188db04ae0e9c0798bbd042e1324036800e806b000c36180059982012a001c005002200d407a84ed06da011c001810100c5011e008800501ea00d43619257039213b42c181f50e4e175c683845101fe075c0238061064a077c09d404782623494023828880a3146c6a1402d851202a412480f301fe00b2024c89f0445011e03e86131a9600b42f28c66801708741cc4005813617f4005804700ca0124361807303ea00140e484510bae01840eb872703c2014428780ed03dd026e04d80a792a6004488d409b808e01ce174805100690196032804680a302bc02486c30d1e078436b81c908a2495c0eb80510bae001403080f7075a143c4068591105619bc3ef8939049d001600881c909da146404d86050ad615a41f586f301a60514683892f095e16f465d80a700e600141f840af8d8617d492b80508137011c04d86c3016a075a04dc04701a2026c06a80348137026c01a81c9030a0d9c0b5801109da169406681450362022204dc03506ce026c02485830d8602bc4c684ed01f903461b3809b0092003c28180f10a3e045406885f5006a0d9c28f8106822b175c083803481e3026c007836701e2175c01a8519020f02bc0fa40f181360124361850301a203762fd820881a307b4361934d006a130407e409b85b20372024c01f01a2160c3ac90bb232e1a8401a85190136004402486cb0982072406981151a0e051407f812903be03362de85a5040e37ec0444049806a034485d8759232e265c3748355106e012430285a507d6003c27681c90aca36ac22b914a809320242c190bb006a146404d80d1132e03c402480cd07ce134c1fb40f180220cbc75b40d181a200d407884df04b503c616d80dd80223c9407a40d1a17602d6228803481370d542eb80af127d018e1b58e1480930374750404585d20114228815c808b13b428c8045009202d407882e9008a012411b8519016a07ac02581c904120eb49438523020e049c04d931300c5026e94381c900220342024c04b05d2011408c836d0092026c0ae404989c6012208cc1c90a3217d408c409b802228bc0088c1905d208dc65b90b5008a072428c804b0d2229bc92881eb0d5a181c0708e45108a026c019404585d2072428c804506aa1bcc1b38a4702ba0ba411b8011145e1ab402589850bfa306434884ed0ace148c68a80e18a06003a052c663074101160708045009613b4174916301f901162f980a5008903f608a8519039203f408cd25103d504560e4814681fb18e4007810302ba03fc07682370dae14640e4818500221a4422b850310561f7c127823104120e9c30285bd0b4a0c3c0698f8d04be39b404440e185d200440258691011648dc3888237196e30640f5804509da01240ae8e1501da03840078503103620ac42b87df20ae08c46ea812681c3004427680d38392238c99b40d18a76238a031c011203d014e22c8c3d1eba215c0a487ef00a60242025c01f01a1008607084ef01c22af401081050a1a034c481402181c204540088a2301c2))) (q (q (ReplayFast.packedGroup 6 0xee00680110196021400f805900e611940a2804b0d2202f407a86d722aa462400e86fb0de2003c29490fb08750076065808500b2012c3488465028a20ac405902f074e036406a40138196012c3488465010a0514008800d017a34542919155008a4622006c08508ca032c01e804d01da00342658a3b074e012c9898157003e0164027805308a201ca006d313009a133400994070df6046c0064013803e032c04280591bb6012c0ab804d01da119401e84cd0022117402b804f074e00ec41580910f26004c02181ad21e20192009c03d02ae012c02c804f1bb620c438e8013003a0a3430b80d302ea01b202cc08b0012048a02bc0cb0096055c02680ed010a119401e804f00a63624039404f8dae19b406980b5009e01b2026c0cb010a119401e84cd08ba2e0c77f923300960e9c039800f0db2007c091804d02ae014e2b783a111e2010a026c4cd08ba3e1c7c48627036649bc2a14047816600cc09940258012180c01240359062409c3e681ed0faa04440a740298a3e00a4017801f0bf6012c2fb85ff03d606dc06a40298052011c37d80250a3a003c0269059002208dc0a08034809b003c28c851d008e0134066809502321a4c0cc8d9b01e501360148047001e1bec012851d015e01c434980351b36050201ac4ff1a2a025c36c84ff108a346468a8665006900a600f8519001e00a406640478df6009400f80b2806b13fc37d88790e1618549d24025808e00242b980410022003c01281d70a061a4c36c8035019a045407985f90d5a21143f68195023214640e4818504ad011e01991d70265010601980410011009602b800901f611443894009806a00cc1b3804b00a601340958025001e475c0998009008e085c2fe810d0d221b64415880b23fe02c4086851d0db2212c40180b702920f5c4ac81b923d635e2023c04b03e203d2004c03323ae04cc004800f0db2014c026812b006a012c2fe81d701ba011c02c83a103e202a202cc5fd0d22009c11b404783ae013402583ad005d009e36c884b0fea01ba004c0250012042c7834009806604cc00480530c021bec012804d025600d402585fd0d220d9c00780a7004e04ec1b78459016e05241eb834d03721a2416f8069046e03d48c481330dae04ec29680ab1b1a32bc22580588013003c8eb80350096014c026812b0066180436c81331b12451c42b80750af243547208615046e08240048705005314a410b402580ee15e403f8025018208948d940258066014c012808906de475c026812b006a012c2fe8691001e009e099813b218208da012c36700fe00cc029802523ae04cc03b804d025600d402585fd0d2200a401380b9008e003c68986d9014e031442587f502764ff40a491c6808f01fc03b80b923ae00cc0298025026601340958035009617f43488367243a0f840528047069a052400780a7027202da023c8ef24be011c6d28fb6814b0d2c0f280e680ff003c34491d70066014c01286fb026601340958035009617f434883670db220ac42587df0fea08dc052807f0cde362409985fd0d22029c05b91930292362a052c209042e05743be8457025e093a004c6630db204cc02585fd0d5a05740718008804b00cc8eb813300a601dc2bc804d025600d402585fd0d22003c36c884b0fea00943418dab0412030c389805703ae02a406680dd075a07c40528194818715e445a862907361712012c035009617f401991d702661a44029804d0256003c36c884b0fea009403b80c3014e033c02b8713116a0fec8b88020819f00cc029804d001e009403b80c3019e058401a804b0bfa04ac8eb81330d221b6442587f50af2075c066819501b9033e01980350096014c026812b00ee475c00780250186029c09986d9228e215c81a817d06de185438580cc80ef007c03b81ed0096055c2b78053009a04ac01980350bfa1a441b381330422033c0a4800f0db2009442580bf07421bec30087f501a20e9c0a38d8f205e049203bc15700a601340958033006a012c2fe869106ce344409980770c02003c36c884b0fea009412e81d708ae03343548fa301ba1df416780d681bb014c08c4025804a00a42c080dc80ff1b64167885501e901de68881eb02ae014c026812b009600d400980f5033e01fa03ac075026601dc0ab404d80a61194302804c80a7475c02940df8c2e055a06ec02b04a208b2037c56d0cc60652026c01f042e00cc02680a9003e4164082815d01aa00cc0378713026608dc1b380330082012c00786d90f0e17f442587f50fc220ac22b80cf01ba03ac342856d0afe16f426187bf1b82091c090404d803e052410b815d006601bc38980410096007c099800f01aa007c2fe804d016314a411b40a9803e03d203bc0d5022a01dc07a409181a2037c4eb807783e202fa01ac0d5006702440a981550066011c01a860724aa37ec03b40339d8200cc84d80a8812300cc0e48367006614640c3803321360244054c2d900a5024684d80331ace09d474d8053800603d2019c00f06ce02a4019824b069e002c08a40338c7202c407c80cd01520d9c303824b01223bc41a780330d0e0b6416f8ccb11a203d420382b51c8646241cd900300a63fc401040a981520462058c713016102a600880cd0a52052405488ad1c660fec30a8edb0fea217438286ad01e502a6054801102a6001c92a8178800f1c4c00340a98292) (ReplayFast.packedGroup 6 0x3c93b85310032442c9fe400582a2018c06a85fb0dae000400680210d2204640468615000a112c08a801f01ea07c4882826a800b018c0a8807301aa02a408c85fb00020034010852d0d221b5c6c681bb024e06f404686ab1a2a0a84035884b0f9e105421a80790f5a021c3e38fb307523f9c22c8227000a0b441bb401980961a44000800d0042018c06682270239005e2288000802b119c07940138206072438a820b117a15a2003c69110561e4c27193091e4203b41d3803b05f100160f885fd0dae1a44418882b03d210ec05b8d2d03061e4c1fd86150ada0be42f881670789000e2328001800204540018073000a02a4096809500c60ba409f800701aa1a5400880f305a2067c2ee879305f207c400e4007833e02a400880f305a20ba4001813f012a04b434a8073000a1bac422884b10561e643f082f9000e11dc1d38cc100960cb42c481570f763e340104007812a115c00740038022009405482e902ba001400080a905d2011c08e814100061a5408a80f3019a03543568007005e0384356801301be3912003c6db0d2a143c02e80f71c8a1ea43e686150c2e09fc0ab823f0af2307c2f8804b07f60eb4209808280070504000811d0db602a417480470d2a001408a80f3019a1ab4001802f0a1e017472287a90c2a185c13f827d02ad000e8578003000200a400340138d5a1b6c4228e450f42185419c823f1c2d000600f80f5002a0394047801501ca012c00f80f50002047405980cd0dae004c82c80051036211442b87a100220504079827f0d5a08fc7228615002e10dc1d0401781ca012c38881f101aa1834234401582be001400f9059019a0004059811d023206640074001819a1b5c00f80f5012a004c002800b026600040108455002a03940828ceb02310056002804b001200f40af4013803e03d404a90590c72001400980d5001602cc08e80170f32005409f84ab03da042411e40158026035404a904f002a00ba00bc0cd0dae0174375802f209e01ca009c0170026010400881408027007c07a835d04aa033436b8095074e41640028073027e212c37587e10f32004c08e8001004234ac7178118802f007c07a835d04aa033436b83a720b2001400b8073027e1bac3cc8013023a000401090c1001d004e00984aa802f007c07a835d019a1b5c1d39059000a005c40d885724ae04643848ee90041005e00f80f50092041200ac3ad0101004e0f681f122e6012a002c0050026005408a81b7009617ec017401581aa17fc0174013802e012c2fe80d50026002c08e40138036004c0a18019002a018a00dcd4f0031004e00580110282004c01080390036026c00780a70d9d006e6b0800e802b147c056807d01d216940168faf03423492009c01f01ea004400285ad019a005c02580130022002c0a081fd02ae02f42b786dd0dc6007c16380f50cae016c30a8f6910ae20b400a800e8027005c009804a8033001408a4017800a154408a40058bf203542fa8004802b115c0ae400b802e002c019836504960d3c00a8019034606ac09e40199c66006c10e401580aa012c00b821f02ae15bc005814b017a3b0471986150066019c09480f5115a1a441b2801506fe00da00ac0ed059e0fec03981ed01760be40068269001e1e3c00a80a70da9005e00880270046497c01980550496181c025807306ca00647ff85a703da00fc00b84e51b5600ac778809f01b6003c0ab86d91e0e03d409480bf0b590066013802311de00cc00c824b0132032404e925505ce06c49e8813c804f008c019801904960a3c626809d24aa50540d880bb0279008e019824b115a38cc3da85e10882008c12587b505ca0b9c71988ad0882006c66d807b0685006e12587b505ce0d94022834e8033092c303836500361a1c17385ef004e0d3c0218019008b02840ac404384961a1c3288ccb00470d941478c4d046634dc02f86870496181c01185ee804f092c00d86870ca2332c30385ef06ca497c7368019051e3134119805f004712f481440198032014200dc24b0c0e0d9410d8ec1282a028c92a82b50b4e31342f6801988060062000c0250002006c0138022807b0b4417481230d2a01cc36b882b01aa04fc3c98f9a804f135c29740238002006c072804b002202a4174812300e600340a2802f004e056c078809b01c60eb436b8023007719c41d0402785a20ba4091807301aa04fc04a81f100470eb417c90e90f2e1f84011401b802203cc05482e9001a04fc05482d100020044174812300e6035411b86d700360824063879305f207b40f8804b25c646d4049401b800202a417482370d5a085c06a800d02ba0b44091869500e6182c007801b0bfa1544025401b88ae1b5c0138d2c8003045400880d501520ba411b800d01520ba401d821700c603cc2fc869505d2048c03986d7042a1d742ad8793001a0b4409f809505f2135c0f8804b1c4e0ba409182f903e2012c104849f00d605cc00d80010372341ca0d403b80c60ba409180f305a217e434a82e900e6057411b80ef0dae156c3c982f903da07c402580612712082200ec04b11b6409c1d381ed1161004e2fe80d4801b003409a8013099a46e2009c0cb02ae007c6c482370022032c0068465010a05140258691017a007c02c80f500e6133436b8013028200ec291843b0c2a180400e86f10dfe395c0da8def03664b243438f670efd)) (q (ReplayFast.packedGroup 3 0x3342ff80f50d2a00040068021004a047400880150009002608a80cd01ea1a5400080030012045c08c40098dae17fc28980350005001e0018135000100160008451042d000e002800b000e012c001802f0bf6006400740078002001400580130002003401080cd0232000c017850b000a002c08e804b0bf61a4400f80b3002d00160258003005e17ec0668001001a008434880050012047401880070232142c00bc46702bd001e00b8005803e012c0668003005e001406a815101ea012c0f8800100c601cc001802f0bf6033436b8691029e08fc003804b000600bc2fd80cd0dae1a4403988450fda000400680210d12) (q (ReplayFast.packedGroup 1 0x19fc3a78d3d26ca111437785e8800300140018d2f0001001600f8001000a11940174005800e0354099800900c6002c2858004801704cc06a800900c6) (ReplayFast.packedGroup 0 0x84f10002460c8fe91c307ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31603 : (runProg 6 (evenMask 217) (s31603,get4 s31603 0) p31603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h84 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31603 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z902 84),(R Z5389 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u117 Z1900 117),(R Z6646 u116 116),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨(R Z295 u69 69),(R (R Z4371 u32 32) u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1123,(R (R Z5565 u109 109) u127 127),Z1123,Z1123⟩,⟨Z2180,Z7002,Z2180,Z2180⟩,(R u121 Z2956 121)⟩,⟨⟨(R u76 Z478 76),(R (R Z4981 u32 32) u96 96),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1331,Z5718,Z1331,Z1331⟩,⟨(R u62 Z2351 62),(R Z7794 u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u126 (R Z3210 u125 125) 126)⟩,⟨⟨Z699,(R (R Z5242 u32 32) u96 96),Z699,Z699⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5817 u109 109),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u121 (R u117 Z2551 117) 121),Z3531⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3824,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z944 84),(R (R Z5433 u32 32) u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1973 u104 104),(R Z6775 u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z2846 u53 53)⟩,⟨⟨(R u71 Z320 71),(R (R Z4450 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R (R Z5602 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2220,(R Z7048 u104 104),Z2220,Z2220⟩,(R u57 Z3019 57)⟩,⟨⟨(R u76 Z520 76),Z5015,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1386,Z5745,Z1386,Z1386⟩,(R Z2396 u109 109),Z3351⟩,⟨⟨(R u7 Z725 7),Z5279,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R Z5842 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2612 u116 116),Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1046 u53 53),Z5468,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2019 71),Z6889,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2885⟩,⟨⟨(R u7 Z341 7),(R Z4591 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1212,(R (R Z5620 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2242,Z7287,Z2242,Z2242⟩,(R Z3069 u127 127)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5045,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1476,Z5769,Z1476,Z1476⟩,(R (R Z2450 u109 109) u127 127),Z3413⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5311 u127 127),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R u100 Z1752 100),(R Z5872 u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2658,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4071 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1087,(R (R Z5511 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u121 Z2119 121),Z6920,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u65 Z424 65),Z4931,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R (R Z5640 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2280,(R Z7562 u116 116),Z2280,Z2280⟩,(R u62 Z3183 62)⟩,⟨⟨Z652,Z5211,Z652,Z652⟩,⟨(R u62 Z1520 62),(R Z5794 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2493,Z3469⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1794 100),(R Z6162 u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u117 Z2757 117),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3776,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z906 84),Z5398,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1924,(R Z6678 u104 104),Z1924,Z1924⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z302 7),(R (R Z4429 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1127,Z5575,Z1127,Z1127⟩,⟨Z2187,(R Z7007 u116 116),Z2187,Z2187⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 Z482 76),(R (R Z4985 u32 32) u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1339,(R Z5725 u109 109),Z1339,Z1339⟩,⟨(R u62 Z2360 62),(R (R Z7846 u104 104) u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R Z3234 u64 64)⟩,⟨⟨Z703,Z5258,Z703,Z703⟩,⟨(R Z1605 u127 127),(R (R Z5822 u109 109) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2570,Z3546⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z950 84),(R (R Z5437 u32 32) u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1981 7),(R Z6853 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u117 Z2852 117)⟩,⟨⟨(R u71 Z328 71),(R (R Z4459 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2228,(R Z7158 u104 104),Z2228,Z2228⟩,(R u57 Z3029 57)⟩,⟨⟨(R u76 Z526 76),Z5022,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1390 u92 92),(R Z5753 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2404,Z3357⟩,⟨⟨(R u71 Z740 71),(R Z5284 u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1718,Z5850,Z1718,Z1718⟩,Z2619,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1056 117),Z5476,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2032,Z6894,Z2032,Z2032⟩,(R Z2899 u64 64)⟩,⟨⟨(R u71 Z363 71),(R Z4623 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1224,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1224,Z1224⟩,⟨Z2254,Z7323,Z2254,Z2254⟩,(R u28 Z3091 28)⟩,⟨⟨Z599,(R Z5050 u127 127),Z599,Z599⟩,⟨Z1490,Z5776,Z1490,Z1490⟩,Z2454,Z3427⟩,⟨⟨(R u76 Z797 76),(R (R Z5327 u32 32) u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1756,(R Z6018 u68 68),Z1756,Z1756⟩,(R Z2662 u116 116),Z3671⟩⟩,⟨⟨⟨Z247,(R Z4223 u109 109),Z247,Z247⟩,⟨Z1101,(R (R Z5515 u32 32) u96 96),Z1101,Z1101⟩,⟨Z2136,Z6929,Z2136,Z2136⟩,(R u57 Z2942 57)⟩,⟨⟨(R u65 Z431 65),Z4937,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,(R (R Z5645 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u76 Z2284 76),Z7627,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u62 Z3193 62)⟩,⟨⟨Z663,Z5219,Z663,Z663⟩,⟨(R u126 Z1544 126),Z5799,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2505 u104 104),Z3498⟩,⟨⟨(R u65 Z856 65),Z5370,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1805,(R Z6394 u116 116),Z1805,Z1805⟩,(R (R u117 Z2766 117) u125 125),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z915,Z5410,Z915,Z915⟩,⟨Z1937,(R Z6702 u116 116),Z1937,Z1937⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z308 7),(R (R Z4435 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R Z5580 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2191,Z7021,Z2191,Z2191⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z486,(R (R (R Z4990 u32 32) u96 96) u127 127),Z486,Z486⟩,⟨(R u28 Z1346 28),Z5732,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u62 Z2367 62),(R u126 Z3304 126)⟩,⟨⟨(R u7 Z710 7),Z5265,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R Z5829 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2581,Z3564⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3840,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,(R (R (R Z5442 u32 32) u96 96) u127 127),Z969,Z969⟩,⟨(R u7 Z1990 7),(R (R Z6874 u68 68) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2858⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4466 u32 32) u96 96) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R (R Z5611 u32 32) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2234,Z7224,Z2234,Z2234⟩,(R u57 Z3033 57)⟩,⟨⟨Z538,(R Z5030 u109 109),Z538,Z538⟩,⟨(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),Z5759,(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32)⟩,Z2413,Z3375⟩,⟨⟨(R u71 Z748 71),(R Z5297 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1739 100),Z5855,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2634,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3879,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1067 117),Z5497,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2055 u36 36),Z6898,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2913⟩,⟨⟨(R u1 Z389 1),Z4666,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2272 76),Z7367,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R Z3120 u92 92)⟩,⟨⟨Z626,Z5193,Z626,Z626⟩,⟨(R Z1498 u125 125),Z5781,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2465,Z3445⟩,⟨⟨Z811,(R (R Z5342 u32 32) u96 96),Z811,Z811⟩,⟨Z1779,Z6031,Z1779,Z1779⟩,Z2667,Z3679⟩⟩,⟨⟨⟨Z287,(R (R Z4261 u32 32) u96 96),Z287,Z287⟩,⟨Z1105,(R (R (R Z5520 u32 32) u96 96) u127 127),Z1105,Z1105⟩,⟨Z2157,Z6965,Z2157,Z2157⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z461 u12 12),Z4946,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1299 28),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z7656,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,(R u126 Z3202 126)⟩,⟨⟨Z677,Z5233,Z677,Z677⟩,⟨Z1566,Z5805,Z1566,Z1566⟩,(R u121 Z2535 121),Z3505⟩,⟨⟨Z882,(R Z5374 u109 109),Z882,Z882⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u104 104),(R Z6514 u104 104),(R (R u100 (R Z1866 u68 68) 100) u104 104),(R (R u100 (R Z1866 u68 68) 100) u104 104)⟩,(R (R u117 Z2771 117) u125 125),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R (R Z5418 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1950,(R Z6727 u68 68),Z1950,Z1950⟩,Z2833⟩,⟨⟨(R u7 Z315 7),(R (R Z4445 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R (R Z5598 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,(R Z7027 u104 104),Z2207,Z2207⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z515 u12 12),Z5006,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1378,Z5740,Z1378,Z1378⟩,(R u126 Z2390 126),Z3322⟩,⟨⟨(R u7 Z719 7),Z5274,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R (R Z5836 u109 109) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2596,Z3570⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),Z5462,(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,⟨(R u7 Z1996 7),Z6885,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2878⟩,⟨⟨(R u7 Z337 7),Z4554,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R (R Z5616 u32 32) u96 96) u127 127),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2238,(R Z7273 u104 104),Z2238,Z2238⟩,(R u121 Z3048 121)⟩,⟨⟨(R u76 Z579 76),Z5037,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1469,(R Z5765 u109 109),Z1469,Z1469⟩,Z2432,Z3385⟩,⟨⟨Z758,(R Z5302 u127 127),Z758,Z758⟩,⟨Z1746,(R Z5862 u127 127),Z1746,Z1746⟩,Z2652,Z3644⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3883,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1078,(R Z5502 u127 127),Z1078,Z1078⟩,⟨(R u57 Z2095 57),Z6908,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z2928 u104 104)⟩,⟨⟨(R u65 Z415 65),(R Z4691 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),(R (R Z5635 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u100 Z2276 100),(R Z7389 u104 104),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5202,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u62 Z1509 62),(R Z5788 u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2478 u64 64),Z3452⟩,⟨⟨(R u65 Z840 65),(R (R Z5346 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u36 36),(R Z6082 u104 104),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R Z2689 u20 20) u36 36),Z3696⟩⟩,⟨⟨⟨Z291,(R (R Z4318 u32 32) u96 96),Z291,Z291⟩,⟨Z1114,Z5544,Z1114,Z1114⟩,⟨Z2162,Z6976,Z2162,Z2162⟩,(R u121 Z2951 121)⟩,⟨⟨Z472,(R (R Z4966 u32 32) u96 96),Z472,Z472⟩,⟨Z1313,Z5711,Z1313,Z1313⟩,⟨Z2319,(R Z7730 u116 116),Z2319,Z2319⟩,(R u126 Z3206 126)⟩,⟨⟨Z687,(R (R Z5238 u32 32) u96 96),Z687,Z687⟩,⟨(R Z1576 u32 32),(R Z5810 u127 127),(R Z1576 u32 32),(R Z1576 u32 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3521⟩,⟨⟨(R u84 Z894 84),(R Z5381 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116),Z6590,(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116)⟩,(R u62 Z2787 62),Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z903 84),(R Z5390 u109 109),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u117 Z1903 117),(R Z6654 u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R Z296 u69 69),(R (R Z4425 u32 32) u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1124,Z5570,Z1124,Z1124⟩,⟨Z2183,Z7003,Z2183,Z2183⟩,(R u121 Z2957 121)⟩,⟨⟨(R u76 Z479 76),(R (R Z4982 u32 32) u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1336 u92 92),Z5722,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u62 Z2354 62),(R Z7828 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3231⟩,⟨⟨Z700,(R (R Z5244 u32 32) u96 96),Z700,Z700⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5818 u109 109),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2560,Z3533⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z945 84),(R (R Z5434 u32 32) u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1974 u104 104),(R Z6802 u68 68),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z2848 u53 53)⟩,⟨⟨(R u71 Z321 71),(R (R Z4451 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R (R Z5603 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2222,Z7059,Z2222,Z2222⟩,(R u57 Z3020 57)⟩,⟨⟨(R u76 Z522 76),Z5016,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1387,(R Z5746 u127 127),Z1387,Z1387⟩,Z2401,Z3352⟩,⟨⟨(R u71 Z733 71),Z5280,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),Z5844,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2613,Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1049 u53 53),Z5470,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2021 71),Z6890,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2888⟩,⟨⟨(R u7 Z343 7),Z4594,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1215 84),(R (R Z5622 u32 32) u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2243,Z7291,Z2243,Z2243⟩,Z3071⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u92 92),(R Z5046 u127 127),(R (R u76 (R Z596 u68 68) 76) u92 92),(R (R u76 (R Z596 u68 68) 76) u92 92)⟩,⟨Z1479,Z5771,Z1479,Z1479⟩,(R (R Z2451 u109 109) u127 127),Z3422⟩,⟨⟨(R u76 Z785 76),(R Z5312 u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u100 Z1753 100),(R Z5947 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2659,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4202 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1089,(R (R Z5512 u32 32) u96 96),Z1089,Z1089⟩,⟨(R u121 Z2123 121),Z6923,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z427 65),Z4934,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R (R Z5641 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2281 76),Z7602,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u62 Z3188 62)⟩,⟨⟨Z653,Z5212,Z653,Z653⟩,⟨(R u126 Z1533 126),(R (R Z5795 u109 109) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R Z2501 u104 104),Z3471⟩,⟨⟨(R u65 Z851 65),Z5363,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1796 100),Z6222,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u117 Z2758 117),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3778,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z907,Z5401,Z907,Z907⟩,⟨Z1925,(R (R Z6682 u104 104) u116 116),Z1925,Z1925⟩,(R u126 Z2812 126)⟩,⟨⟨(R u7 Z304 7),(R (R Z4430 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1128,(R Z5576 u127 127),Z1128,Z1128⟩,⟨Z2188,(R Z7014 u116 116),Z2188,Z2188⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z483,(R (R Z4986 u32 32) u96 96),Z483,Z483⟩,⟨(R Z1340 u92 92),(R Z5726 u109 109),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u62 Z2362 62),(R Z7851 u116 116),(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R Z3235 u64 64)⟩,⟨⟨Z704,Z5261,Z704,Z704⟩,⟨Z1659,(R Z5825 u109 109),Z1659,Z1659⟩,Z2572,Z3547⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3833,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z952 84),(R (R Z5438 u32 32) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1984 7),(R (R Z6854 u68 68) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u117 Z2854 117)⟩,⟨⟨(R u71 Z329 71),(R (R Z4461 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R (R Z5608 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2230,Z7179,Z2230,Z2230⟩,(R u57 Z3030 57)⟩,⟨⟨(R u76 Z529 76),Z5023,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1391 u92 92),Z5754,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2405,Z3359⟩,⟨⟨(R u71 Z742 71),(R (R Z5291 u109 109) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1720,(R Z5851 u127 127),Z1720,Z1720⟩,Z2620,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1058 117),Z5479,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2044,Z6895,Z2044,Z2044⟩,(R Z2900 u64 64)⟩,⟨⟨(R u71 Z368 71),(R Z4639 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1227 84),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2269,Z7339,Z2269,Z2269⟩,(R Z3092 u64 64)⟩,⟨⟨Z609,Z5054,Z609,Z609⟩,⟨(R Z1495 u125 125),Z5777,(R Z1495 u125 125),(R Z1495 u125 125)⟩,Z2459,Z3428⟩,⟨⟨Z799,(R Z5332 u109 109),Z799,Z799⟩,⟨Z1758,(R (R Z6022 u68 68) u116 116),Z1758,Z1758⟩,(R Z2663 u116 116),Z3672⟩⟩,⟨⟨⟨Z267,Z4227,Z267,Z267⟩,⟨Z1102,(R (R Z5516 u32 32) u96 96),Z1102,Z1102⟩,⟨Z2138,Z6931,Z2138,Z2138⟩,(R u57 Z2943 57)⟩,⟨⟨Z436,(R (R Z4939 u32 32) u96 96),Z436,Z436⟩,⟨(R u28 Z1289 28),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u100 Z2285 100),(R Z7628 u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z664,Z5220,Z664,Z664⟩,⟨(R u126 Z1545 126),Z5800,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R Z2506 u104 104),Z3500⟩,⟨⟨Z859,Z5371,Z859,Z859⟩,⟨Z1817,(R Z6486 u116 116),Z1817,Z1817⟩,(R (R u117 Z2767 117) u125 125),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,Z5415,Z917,Z917⟩,⟨Z1945,(R Z6703 u116 116),Z1945,Z1945⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),Z5584,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,Z7023,Z2194,Z2194⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z491,Z5002,Z491,Z491⟩,⟨(R u28 Z1347 28),Z5735,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u62 Z2368 62),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u7 Z713 7),Z5266,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R Z5830 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2582,Z3566⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z997 84),(R Z5456 u109 109),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1992 7),(R (R Z6875 u68 68) u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5612 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2235,(R Z7225 u116 116),Z2235,Z2235⟩,(R u57 Z3034 57)⟩,⟨⟨Z545,(R Z5034 u109 109),Z545,Z545⟩,⟨(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),(R Z5761 u109 109),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32)⟩,Z2418,Z3380⟩,⟨⟨(R u71 Z749 71),Z5298,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1740 100),(R Z5856 u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2635,Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3880,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1070 u69 69),(R Z5498 u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2083,(R Z6899 u116 116),Z2083,Z2083⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨(R u1 Z392 1),(R Z4671 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2273 100),(R Z7378 u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z628,(R (R Z5195 u32 32) u96 96),Z628,Z628⟩,⟨(R Z1499 u125 125),(R Z5782 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2472,Z3446⟩,⟨⟨(R u1 Z814 1),(R (R Z5343 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u36 36),Z6058,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2668,Z3689⟩⟩,⟨⟨⟨Z288,(R (R Z4262 u32 32) u96 96),Z288,Z288⟩,⟨Z1107,(R Z5534 u109 109),Z1107,Z1107⟩,⟨Z2159,Z6968,Z2159,Z2159⟩,(R u57 Z2947 57)⟩,⟨⟨(R u76 Z467 76),Z4950,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z1300 28),Z5708,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2310,(R Z7658 u116 116),Z2310,Z2310⟩,(R u126 Z3203 126)⟩,⟨⟨Z678,(R Z5234 u127 127),Z678,Z678⟩,⟨Z1568,(R Z5806 u127 127),Z1568,Z1568⟩,(R u121 (R u117 Z2538 117) 121),Z3506⟩,⟨⟨(R Z887 u20 20),Z5375,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),(R Z6526 u116 116),(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116)⟩,Z2772,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3818,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u20 20),Z5428,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1957,(R (R Z6729 u68 68) u116 116),Z1957,Z1957⟩,Z2834⟩,⟨⟨(R u7 Z316 7),(R (R Z4446 u32 32) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R (R Z5599 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2210,Z7031,Z2210,Z2210⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z517 u12 12),Z5009,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1381,Z5741,Z1381,Z1381⟩,(R u126 Z2391 126),Z3326⟩,⟨⟨(R u7 Z720 7),Z5275,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R (R Z5837 u109 109) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2607 u116 116),Z3582⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R Z5465 u109 109),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116)⟩,⟨(R u7 Z1997 7),Z6886,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2879⟩,⟨⟨(R u7 Z338 7),Z4562,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u20 20),(R (R (R Z5617 u32 32) u96 96) u109 109),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2239,(R Z7276 u116 116),Z2239,Z2239⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z585 76),Z5040,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1470,(R Z5766 u109 109),Z1470,Z1470⟩,Z2434,Z3386⟩,⟨⟨Z762,Z5304,Z762,Z762⟩,⟨(R u100 Z1749 100),Z5866,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2655,Z3645⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3884,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1079,Z5506,Z1079,Z1079⟩,⟨(R u57 Z2099 57),Z6911,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨(R u65 Z418 65),Z4702,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R (R Z5636 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z7392,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z5205,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u62 Z1510 62),(R Z5790 u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2480 u64 64),Z3454⟩,⟨⟨(R u65 Z843 65),(R (R Z5347 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,(R Z6094 u116 116),Z1791,Z1791⟩,(R (R Z2691 u20 20) u36 36),Z3707⟩⟩,⟨⟨⟨Z292,(R (R Z4319 u32 32) u96 96),Z292,Z292⟩,⟨Z1116,Z5549,Z1116,Z1116⟩,⟨Z2166,Z6978,Z2166,Z2166⟩,(R u121 Z2952 121)⟩,⟨⟨Z473,Z4976,Z473,Z473⟩,⟨Z1319,Z5714,Z1319,Z1319⟩,⟨Z2320,Z7778,Z2320,Z2320⟩,(R u126 Z3207 126)⟩,⟨⟨Z689,(R (R (R Z5239 u32 32) u96 96) u109 109),Z689,Z689⟩,⟨Z1590,Z5814,Z1590,Z1590⟩,(R u121 Z2547 121),Z3524⟩,⟨⟨Z897,(R Z5382 u109 109),Z897,Z897⟩,⟨Z1871,(R Z6611 u104 104),Z1871,Z1871⟩,(R u62 Z2789 62),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z904 84),(R Z5395 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u117 Z1909 117),(R Z6666 u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R Z297 u69 69),(R (R Z4426 u32 32) u96 96),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1125,(R Z5571 u127 127),Z1125,Z1125⟩,⟨Z2185,Z7005,Z2185,Z2185⟩,(R u121 Z2961 121)⟩,⟨⟨(R u76 Z480 76),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1337 u92 92),Z5723,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u62 Z2356 62),(R Z7830 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R Z3232 u64 64)⟩,⟨⟨Z701,(R (R Z5245 u32 32) u96 96),Z701,Z701⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5820 u109 109),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2561,Z3534⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z947 84),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1976 u104 104),(R Z6825 u68 68),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2850⟩,⟨⟨(R u71 Z322 71),(R (R Z4457 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R (R Z5605 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2224,Z7073,Z2224,Z2224⟩,(R u57 Z3021 57)⟩,⟨⟨(R u76 Z523 76),Z5019,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1388 u92 92),Z5750,(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2402,Z3353⟩,⟨⟨(R u71 Z736 71),Z5282,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,Z5845,Z1706,Z1706⟩,Z2614,Z3593⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1053 117),Z5471,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2022 71),Z6892,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2890⟩,⟨⟨(R u7 Z344 7),Z4595,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1220 84),(R (R Z5623 u32 32) u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2245,Z7298,Z2245,Z2245⟩,(R u28 Z3080 28)⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u92 92),Z5048,(R (R u76 (R Z597 u68 68) 76) u92 92),(R (R u76 (R Z597 u68 68) 76) u92 92)⟩,⟨Z1485,Z5772,Z1485,Z1485⟩,(R Z2452 u127 127),Z3424⟩,⟨⟨(R u76 Z791 76),(R (R Z5314 u32 32) u96 96),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u100 Z1754 100),(R Z5986 u68 68),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2660 u116 116),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4203 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1098,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1098,Z1098⟩,⟨(R u121 Z2125 121),Z6926,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z428 65),Z4935,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u100 Z2282 100),(R Z7603 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R u62 Z3191 62)⟩,⟨⟨Z654,(R Z5214 u109 109),Z654,Z654⟩,⟨(R u126 Z1535 126),Z5796,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2502 u104 104),Z3472⟩,⟨⟨(R u65 Z853 65),(R Z5365 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1797 100),(R Z6273 u104 104),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u117 Z2761 117),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3780,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z908,(R Z5402 u127 127),Z908,Z908⟩,⟨Z1928,(R Z6685 u104 104),Z1928,Z1928⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z305 7),(R (R Z4431 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,Z5578,Z1129,Z1129⟩,⟨Z2189,Z7016,Z2189,Z2189⟩,Z2965⟩,⟨⟨Z484,(R (R Z4988 u32 32) u96 96),Z484,Z484⟩,⟨Z1341,(R Z5727 u109 109),Z1341,Z1341⟩,⟨(R u62 Z2364 62),(R Z7852 u116 116),(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u126 Z3301 126)⟩,⟨⟨Z705,Z5262,Z705,Z705⟩,⟨(R u1 Z1663 1),(R Z5826 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2576,Z3550⟩⟩,⟨⟨⟨Z35,Z3835,Z35,Z35⟩,⟨Z958,(R (R Z5440 u32 32) u96 96),Z958,Z958⟩,⟨(R u7 Z1986 7),(R (R Z6864 u68 68) u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u117 Z2855 117)⟩,⟨⟨(R u71 Z330 71),(R (R Z4462 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2232,(R Z7183 u104 104),Z2232,Z2232⟩,(R u57 Z3031 57)⟩,⟨⟨Z531,Z5027,Z531,Z531⟩,⟨(R Z1392 u92 92),Z5755,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2407,Z3372⟩,⟨⟨(R u71 Z745 71),Z5295,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,(R Z5852 u127 127),Z1729,Z1729⟩,Z2623,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1062 117),(R Z5486 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z2052 u36 36),(R Z6896 u104 104),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R Z2904 u64 64)⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z4647 u109 109) u127 127),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R Z1232 u96 96),(R (R (R Z5627 u32 32) u96 96) u109 109),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u100 Z2270 100),Z7349,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R Z3118 u116 116)⟩,⟨⟨Z615,(R Z5055 u127 127),Z615,Z615⟩,⟨(R Z1496 u125 125),(R Z5778 u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,Z2461,Z3430⟩,⟨⟨(R u76 Z802 76),Z5338,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1763,Z6029,Z1763,Z1763⟩,(R Z2664 u116 116),Z3675⟩⟩,⟨⟨⟨Z269,Z4243,Z269,Z269⟩,⟨Z1103,(R (R Z5518 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2140,Z6937,Z2140,Z2140⟩,(R u57 Z2944 57)⟩,⟨⟨Z440,(R Z4944 u109 109),Z440,Z440⟩,⟨(R u28 Z1290 28),(R (R Z5650 u32 32) u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z7630 u116 116),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,(R u126 Z3200 126)⟩,⟨⟨Z675,(R (R Z5222 u32 32) u96 96),Z675,Z675⟩,⟨(R u126 Z1546 126),Z5802,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2507,Z3501⟩,⟨⟨Z864,(R Z5372 u127 127),Z864,Z864⟩,⟨(R u100 Z1846 100),Z6506,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R u117 Z2769 117) u125 125),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3786,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R Z5416 u127 127),Z935,Z935⟩,⟨Z1948,(R Z6710 u116 116),Z1948,Z1948⟩,Z2825⟩,⟨⟨(R u7 Z310 7),(R (R Z4442 u32 32) u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),(R Z5585 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,Z7024,Z2196,Z2196⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z493,(R Z5004 u109 109),Z493,Z493⟩,⟨(R u28 Z1349 28),Z5736,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u126 Z2386 126),Z3318⟩,⟨⟨(R u7 Z714 7),(R Z5267 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R (R Z5831 u109 109) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2585,Z3568⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),Z5458,(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R u84 (R Z1017 u68 68) 84) u92 92)⟩,⟨(R u7 Z1993 7),(R Z6878 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u117 Z2864 117)⟩,⟨⟨Z334,Z4543,Z334,Z334⟩,⟨(R u71 Z1175 71),(R (R Z5614 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2236,Z7262,Z2236,Z2236⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z573 76),(R (R Z5035 u109 109) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1447,(R Z5762 u109 109),Z1447,Z1447⟩,Z2420,Z3382⟩,⟨⟨(R u71 Z751 71),Z5300,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1741 100),Z5860,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2637,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1076,Z5500,Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z6900,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z2926 u116 116)⟩,⟨⟨(R u1 Z398 1),Z4681,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R (R Z5632 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2274,(R Z7383 u104 104),Z2274,Z2274⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z631,Z5197,Z631,Z631⟩,⟨Z1500,Z5786,Z1500,Z1500⟩,(R Z2475 u64 64),Z3449⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1788 u36 36),Z6067,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2671,Z3691⟩⟩,⟨⟨⟨Z289,(R (R Z4263 u32 32) u96 96),Z289,Z289⟩,⟨Z1108,Z5536,Z1108,Z1108⟩,⟨Z2160,Z6973,Z2160,Z2160⟩,(R u57 Z2948 57)⟩,⟨⟨(R u76 Z469 76),(R (R Z4953 u32 32) u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1302 28),(R Z5709 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2316,(R Z7724 u104 104),Z2316,Z2316⟩,(R u126 Z3204 126)⟩,⟨⟨Z679,(R (R Z5236 u32 32) u96 96),Z679,Z679⟩,⟨Z1569,Z5808,Z1569,Z1569⟩,(R u121 Z2541 121),Z3517⟩,⟨⟨(R u84 Z891 84),Z5377,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z6530,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,(R u62 Z2783 62),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3822,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u20 20),Z5429,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1971 u104 104),(R Z6760 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2842⟩,⟨⟨(R u7 Z317 7),(R (R Z4447 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,(R Z7032 u116 116),Z2212,Z2212⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z518 u12 12),Z5010,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1384,(R Z5742 u127 127),Z1384,Z1384⟩,(R u126 Z2393 126),Z3335⟩,⟨⟨(R u7 Z722 7),(R Z5276 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z5840,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2608 u116 116),Z3583⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),Z5466,(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116)⟩,⟨(R u71 Z2016 71),Z6887,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2881⟩,⟨⟨(R u7 Z339 7),Z4563,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5618 u32 32) u96 96),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2240,(R Z7278 u104 104),Z2240,Z2240⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),(R Z5041 u127 127),(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,⟨Z1472,(R (R Z5767 u109 109) u127 127),Z1472,Z1472⟩,(R (R Z2448 u109 109) u127 127),Z3388⟩,⟨⟨Z773,Z5305,Z773,Z773⟩,⟨(R u100 Z1750 100),(R Z5867 u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2656,Z3647⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3885,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1082,(R Z5507 u127 127),Z1082,Z1082⟩,⟨(R u121 Z2112 121),(R Z6912 u104 104),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨(R u65 Z421 65),Z4922,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u76 Z2278 76),Z7458,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u62 Z3181 62)⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5206,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u62 Z1518 62),(R Z5791 u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2484,Z3456⟩,⟨⟨(R u65 Z845 65),(R (R Z5349 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1792 100),(R Z6095 u116 116),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R (R Z2692 u20 20) u36 36),Z3708⟩⟩,⟨⟨⟨Z293,Z4350,Z293,Z293⟩,⟨Z1119,Z5557,Z1119,Z1119⟩,⟨Z2171,Z6979,Z2171,Z2171⟩,(R u121 Z2953 121)⟩,⟨⟨Z476,(R Z4978 u127 127),Z476,Z476⟩,⟨Z1320,Z5715,Z1320,Z1320⟩,⟨Z2321,Z7779,Z2321,Z2321⟩,(R u126 Z3208 126)⟩,⟨⟨Z691,(R (R Z5240 u32 32) u96 96),Z691,Z691⟩,⟨Z1591,(R Z5815 u127 127),Z1591,Z1591⟩,(R u121 Z2548 121),Z3527⟩,⟨⟨Z899,Z5383,Z899,Z899⟩,⟨(R Z1894 u53 53),(R Z6622 u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u62 Z2790 62),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3775,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z905 84),(R (R Z5396 u109 109) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z6677 u104 104),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R Z298 u69 69),(R (R Z4427 u32 32) u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1126,Z5572,Z1126,Z1126⟩,⟨Z2186,Z7006,Z2186,Z2186⟩,(R u121 Z2962 121)⟩,⟨⟨(R u76 Z481 76),(R (R Z4984 u32 32) u96 96),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1338 u92 92),(R Z5724 u127 127),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u62 Z2358 62),Z7831,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R Z3233 u64 64)⟩,⟨⟨Z702,(R (R (R Z5246 u32 32) u96 96) u127 127),Z702,Z702⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5821 u109 109),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2563,Z3545⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z948 84),(R (R Z5436 u32 32) u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1977,(R Z6852 u68 68),Z1977,Z1977⟩,(R Z2851 u53 53)⟩,⟨⟨(R u71 Z327 71),(R (R Z4458 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R (R Z5606 u32 32) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2226,Z7142,Z2226,Z2226⟩,(R u57 Z3022 57)⟩,⟨⟨(R u76 Z525 76),(R Z5020 u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1389 u92 92),(R Z5752 u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2403,Z3355⟩,⟨⟨(R u71 Z739 71),Z5283,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,(R Z5846 u127 127),Z1712,Z1712⟩,Z2616,Z3595⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1054,(R Z5472 u127 127),Z1054,Z1054⟩,⟨(R u71 Z2023 71),Z6893,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2897⟩,⟨⟨(R u71 Z362 71),(R Z4619 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1221 84),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2248,Z7316,Z2248,Z2248⟩,(R u28 Z3081 28)⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u92 92),Z5049,(R (R u76 (R Z598 u68 68) 76) u92 92),(R (R u76 (R Z598 u68 68) 76) u92 92)⟩,⟨Z1487,(R Z5773 u127 127),Z1487,Z1487⟩,(R (R Z2453 u109 109) u127 127),Z3425⟩,⟨⟨(R u76 Z795 76),Z5325,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1755,(R (R Z6010 u68 68) u104 104),Z1755,Z1755⟩,(R Z2661 u116 116),Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4211,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1100,(R (R Z5514 u32 32) u96 96),Z1100,Z1100⟩,⟨(R Z2131 u109 109),Z6928,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z430 65),(R Z4936 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R (R Z5644 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z7615,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,(R u62 Z3192 62)⟩,⟨⟨Z657,Z5215,Z657,Z657⟩,⟨(R u126 Z1536 126),Z5797,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2503,Z3491⟩,⟨⟨(R u65 Z854 65),Z5366,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1799 100),(R Z6383 u104 104),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u117 Z2764 117),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3782,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z910,Z5406,Z910,Z910⟩,⟨Z1931,(R Z6686 u104 104),Z1931,Z1931⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z306 7),(R (R Z4434 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),Z5579,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2190,Z7019,Z2190,Z2190⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z485,(R (R Z4989 u32 32) u96 96),Z485,Z485⟩,⟨(R u28 Z1342 28),(R Z5730 u109 109),(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R u62 Z2365 62),(R u126 Z3302 126)⟩,⟨⟨(R u7 Z707 7),Z5263,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),(R (R Z5827 u109 109) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2579,Z3563⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3837,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z961,(R (R Z5441 u32 32) u96 96),Z961,Z961⟩,⟨(R u7 Z1987 7),(R Z6866 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2857⟩,⟨⟨(R u71 Z331 71),(R (R Z4463 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R (R Z5610 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2233,Z7184,Z2233,Z2233⟩,(R u57 Z3032 57)⟩,⟨⟨Z535,(R Z5029 u109 109),Z535,Z535⟩,⟨(R u28 Z1398 28),Z5758,(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2411,Z3373⟩,⟨⟨(R u71 Z746 71),Z5296,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1735 u36 36),Z5854,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2632,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1064 117),Z5494,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2053 u36 36),Z6897,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2908⟩,⟨⟨Z387,Z4651,Z387,Z387⟩,⟨Z1235,(R (R (R Z5629 u32 32) u96 96) u109 109),Z1235,Z1235⟩,⟨Z2271,Z7366,Z2271,Z2271⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z625,(R Z5056 u127 127),Z625,Z625⟩,⟨(R Z1497 u125 125),Z5780,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2463,Z3443⟩,⟨⟨(R Z808 u96 96),(R (R Z5341 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,Z2665,Z3677⟩⟩,⟨⟨⟨Z270,(R Z4251 u127 127),Z270,Z270⟩,⟨Z1104,(R (R Z5519 u32 32) u96 96),Z1104,Z1104⟩,⟨Z2145,(R Z6957 u116 116),Z2145,Z2145⟩,(R u57 Z2945 57)⟩,⟨⟨Z459,Z4945,Z459,Z459⟩,⟨(R u28 Z1291 28),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u76 Z2287 76),Z7631,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u126 Z3201 126)⟩,⟨⟨Z676,Z5232,Z676,Z676⟩,⟨Z1553,Z5804,Z1553,Z1553⟩,(R u57 Z2509 57),Z3503⟩,⟨⟨Z871,Z5373,Z871,Z871⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z6510,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,(R (R u117 Z2770 117) u125 125),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z938 u20 20),(R Z5417 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1949,(R Z6713 u68 68),Z1949,Z1949⟩,Z2830⟩,⟨⟨(R u7 Z314 7),(R (R Z4443 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R Z5586 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z7026,Z2198,Z2198⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z514 u12 12),Z5005,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1358,Z5738,Z1358,Z1358⟩,(R u126 Z2388 126),Z3319⟩,⟨⟨(R u7 Z716 7),Z5271,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z5835 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2586,Z3569⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5459,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u7 Z1995 7),Z6884,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2876 u127 127)⟩,⟨⟨(R u7 Z335 7),Z4547,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R (R Z5615 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2237,(R Z7263 u116 116),Z2237,Z2237⟩,(R u121 Z3047 121)⟩,⟨⟨(R u76 Z576 76),Z5036,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1461,(R Z5763 u109 109),Z1461,Z1461⟩,Z2426,Z3384⟩,⟨⟨Z754,Z5301,Z754,Z754⟩,⟨Z1743,(R Z5861 u127 127),Z1743,Z1743⟩,Z2651,Z3642⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3882,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1077,Z5501,Z1077,Z1077⟩,⟨(R u57 Z2089 57),Z6905,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨(R u1 Z401 1),Z4683,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1265 121),(R (R Z5633 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u76 Z2275 76),(R Z7388 u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R Z646 u69 69),Z5201,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u62 Z1507 62),(R Z5787 u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R Z2477 u64 64),Z3451⟩,⟨⟨(R u1 Z823 1),(R (R Z5345 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1789 u36 36),(R Z6081 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2677,Z3694⟩⟩,⟨⟨⟨Z290,(R (R Z4317 u32 32) u96 96),Z290,Z290⟩,⟨Z1113,(R Z5541 u127 127),Z1113,Z1113⟩,⟨Z2161,Z6975,Z2161,Z2161⟩,(R u121 Z2949 121)⟩,⟨⟨(R u76 Z470 76),Z4964,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1305,Z5710,Z1305,Z1305⟩,⟨Z2318,Z7727,Z2318,Z2318⟩,(R u126 Z3205 126)⟩,⟨⟨Z683,(R (R Z5237 u32 32) u96 96),Z683,Z683⟩,⟨(R Z1574 u32 32),Z5809,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u121 Z2542 121),Z3519⟩,⟨⟨(R u84 Z892 84),Z5380,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116),Z6589,(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116)⟩,(R u62 Z2786 62),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R (R Z5432 u32 32) u96 96),Z943,Z943⟩,⟨(R Z1972 u104 104),(R Z6761 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2843⟩,⟨⟨(R u71 Z319 71),(R (R Z4449 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1148 7),(R (R Z5601 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2214,Z7035,Z2214,Z2214⟩,Z3018⟩,⟨⟨Z519,Z5014,Z519,Z519⟩,⟨Z1385,Z5744,Z1385,Z1385⟩,(R u126 Z2394 126),Z3337⟩,⟨⟨(R u7 Z723 7),(R Z5277 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z5841,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2610 u116 116),Z3585⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z5467,Z1023,Z1023⟩,⟨(R u71 Z2018 71),Z6888,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2884⟩,⟨⟨(R u7 Z340 7),Z4582,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),(R (R Z5619 u32 32) u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2241,(R Z7284 u104 104),Z2241,Z2241⟩,(R u121 Z3060 121)⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z5042,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1475,Z5768,Z1475,Z1475⟩,(R Z2449 u109 109),Z3390⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5310,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u100 Z1751 100),(R Z5868 u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2657,Z3649⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3886,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1086,(R Z5508 u127 127),Z1086,Z1086⟩,⟨(R u121 Z2117 121),Z6916,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z4924 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),(R (R Z5638 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 Z2279 100),Z7535,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R u62 Z3182 62)⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R (R Z5209 u32 32) u96 96),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u62 Z1519 62),(R Z5793 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2487,Z3458⟩,⟨⟨(R u65 Z847 65),(R (R Z5350 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1793 100),(R Z6149 u104 104),(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u117 Z2752 117),Z3710⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z4370 u32 32) u96 96),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1121,(R Z5560 u109 109),Z1121,Z1121⟩,⟨Z2177,Z6981,Z2177,Z2177⟩,(R u121 Z2955 121)⟩,⟨⟨(R u76 Z477 76),(R (R Z4980 u32 32) u96 96),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1322,(R Z5716 u127 127),Z1322,Z1322⟩,⟨Z2348,Z7791,Z2348,Z2348⟩,(R u126 Z3209 126)⟩,⟨⟨Z692,(R (R Z5241 u32 32) u96 96),Z692,Z692⟩,⟨(R Z1600 u96 96),(R Z5816 u127 127),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u121 (R u117 Z2550 117) 121),Z3530⟩,⟨⟨(R u84 Z901 84),Z5388,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1897 u53 53),(R Z6634 u104 104),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u62 Z2792 62),Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31603 ok31603)
