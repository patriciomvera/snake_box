import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s22479 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8855256894083166552088) (lf 90117) (lf 90117)) (node (lf 1008894837821505680) (lf 9150593966940080570422) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 125908377182341) (lf 15906480301)) (node (node (lf 42334217805837) (lf 9150404801462079504412) (lf 42334217805837) (lf 42334217805837)) (node (lf 7046766631) (lf 119861129461846) (lf 7046766631) (lf 7046766631)) (lf 1827023) (lf 958525)) (node (node (lf 86321931657349) (lf 8412526040109193527340) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449468971) (lf 7969849198544423469064) (lf 7449468971) (lf 7449468971)) (lf 14564384981) (lf 3522875)) (node (node (lf 120407194837147) (lf 8855392017465150701620) (lf 120407194837147) (lf 120407194837147)) (node (lf 991285) (lf 7010555469509138186272) (lf 991285) (lf 991285)) (lf 123709890961569) (lf 3449251))) (node (node (node (lf 1335431) (lf 8855401009271242670104) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 8412670162993851039802) (lf 55528894308389) (lf 55528894308389)) (lf 8486466157489704943750) (lf 1080995317645164718)) (node (node (lf 647215) (lf 9150593952646429409308) (lf 647215) (lf 647215)) (node (lf 96768366002340) (lf 9150666044325327929434) (lf 96768366002340) (lf 96768366002340)) (lf 1843345) (lf 3178761)) (node (node (lf 84023517438318590189256710) (lf 8486340038001930223660) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3288703017) (lf 666609717644263436) (lf 3288703017) (lf 3288703017)) (lf 16711884953) (lf 3457357)) (node (node (lf 10478020867438799912972) (lf 8855464075059188760628) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 499757) (lf 8191210142822503530532) (lf 499757) (lf 499757)) (lf 15839568036) (lf 819754097288069172))) (node (node (node (lf 11074117765) (lf 128653061865496) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 131953878499386) (lf 125905692565637) (lf 125905692565637)) (lf 99740291233317385788735498) (lf 974965)) (node (node (lf 2214731785) (lf 6715425583125804515368) (lf 2214731785) (lf 2214731785)) (node (lf 1053944579064430763) (lf 128658162139236) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119311307415701) (lf 3293463)) (node (node (lf 1677910037) (lf 125355869110316) (lf 1677910037) (lf 1677910037)) (node (lf 1499317) (lf 1071933684510949388) (lf 1499317) (lf 1499317)) (lf 14832853149) (lf 3318163)) (node (node (lf 6375612447) (lf 9150422830154240180278) (lf 6375612447) (lf 6375612447)) (node (lf 860289795624386718) (lf 8191210149419573297200) (lf 860289795624386718) (lf 860289795624386718)) (lf 66527500755045) (lf 1035951068658057312))) (node (node (node (lf 9740061023700435124228) (lf 6715425576528734748700) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005338443943) (lf 8265105231896812109908) (lf 127005338443943) (lf 127005338443943)) (lf 182524098150412) (lf 8121147447)) (node (node (lf 1812127763) (lf 8633895973994342301736) (lf 1812127763) (lf 1812127763)) (node (lf 97318390292621) (lf 122054045925470) (lf 97318390292621) (lf 97318390292621)) (lf 122060287959190) (lf 3309863)) (node (node (lf 88520954929289) (lf 100067638165556) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228309015) (lf 8191102048734865047574) (lf 4228309015) (lf 4228309015)) (lf 1008928926708973774) (lf 3391851)) (node (node (lf 14966841503) (lf 9150539923744552026166) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 8781650082664010203198) (lf 55531042086981) (lf 55531042086981)) (lf 131407546245323) (lf 6715389545532692463640)))) (node (node (node (node (lf 155659) (lf 9150422813661565763608) (lf 155659) (lf 155659)) (node (lf 2617548835) (lf 8855464076158700388406) (lf 2617548835) (lf 2617548835)) (lf 12027736546106338197510) (lf 13503521126143398363182)) (node (node (lf 112710479093893) (lf 8264979100320919928860) (lf 112710479093893) (lf 112710479093893)) (node (lf 57727649128485) (lf 123159664394326) (lf 57727649128485) (lf 57727649128485)) (lf 16040714443) (lf 1941725)) (node (node (lf 117108257235077) (lf 9150395803058917769260) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702699) (lf 5682263784414951669772) (lf 11879702699) (lf 11879702699)) (lf 123709622509721) (lf 3350935)) (node (node (lf 120409073868947) (lf 8486466143189543338036) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 8191210140623480274976) (lf 1531963) (lf 1531963)) (lf 141302345441441) (lf 3219847))) (node (node (node (lf 1597603) (lf 8412724187497681911832) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 117660227125306) (lf 95119098552483) (lf 95119098552483)) (lf 1777863) (lf 202317723713640)) (node (node (lf 1433745) (lf 9150611967044938924060) (lf 1433745) (lf 1433745)) (node (lf 96768365985928) (lf 9150612004428334268512) (lf 96768365985928) (lf 96768365985928)) (lf 6107603027) (lf 3293449)) (node (node (lf 100615582834835) (lf 9150503889449974857772) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849709) (lf 6493974566855176880140) (lf 132503030849709) (lf 132503030849709)) (lf 12765696389844703002698) (lf 3424597)) (node (node (lf 88521223348365) (lf 126455917625396) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094009373) (lf 8781505954281794551846) (lf 4094009373) (lf 4094009373)) (lf 1892455) (lf 1008906381149601846))) (node (node (node (lf 13221798021) (lf 6641584557038233780252) (lf 13221798021) (lf 13221798021)) (node (lf 8412526037914533249156) (lf 116561923440716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 129207314784459) (lf 974947)) (node (node (lf 10805715085) (lf 8412526037910170271784) (lf 10805715085) (lf 10805715085)) (node (lf 26941055131685) (lf 136354877866086) (lf 26941055131685) (lf 26941055131685)) (lf 118761551593620) (lf 3244315)) (node (node (lf 1677910025) (lf 9150666019036560490540) (lf 1677910025) (lf 1677910025)) (node (lf 1532087) (lf 7010456383720266088468) (lf 1532087) (lf 1532087)) (lf 14832803997) (lf 3514795)) (node (node (lf 4228112407) (lf 8043699250522946633782) (lf 4228112407) (lf 4228112407)) (node (lf 499761) (lf 8191237178713918963774) (lf 499761) (lf 499761)) (lf 62129454227497) (lf 6346382606463792283672))) (node (node (node (lf 11342520453) (lf 8264952078723155656732) (lf 11342520453) (lf 11342520453)) (node (lf 8486285992611741450374) (lf 8486511196778003169364) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 121509793849485) (lf 2039929)) (node (node (lf 10403111059) (lf 102265856147496) (lf 10403111059) (lf 10403111059)) (node (lf 792728653582860428) (lf 7010429355525432049672) (lf 792728653582860428) (lf 792728653582860428)) (lf 1777753) (lf 3244331)) (node (node (lf 119307817394313) (lf 7822338320538517733428) (lf 119307817394313) (lf 119307817394313)) (node (lf 12282290327) (lf 7969849206241004863510) (lf 12282290327) (lf 12282290327)) (lf 1008928926440472734) (lf 3244399)) (node (node (lf 53328528777241) (lf 8486466144289054965814) (lf 53328528777241) (lf 53328528777241)) (node (lf 14295802051) (lf 8781650087062056714310) (lf 14295802051) (lf 14295802051)) (lf 1071986469458493610) (lf 7896017195049270280216)))) (node (node (node (node (lf 548883) (lf 7896161310237346398232) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 126456051843126) (lf 11476967587) (lf 11476967587)) (lf 13893165251) (lf 132507192058063)) (node (node (lf 918828891648401540) (lf 102265050841116) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7046832169) (lf 9150639020528540401750) (lf 7046832169) (lf 7046832169)) (lf 1695949) (lf 17248952545)) (node (node (lf 117110136283269) (lf 8264961094718503436332) (lf 117110136283269) (lf 117110136283269)) (node (lf 11745452199) (lf 6272559594774731063308) (lf 11745452199) (lf 11745452199)) (lf 15101272277) (lf 3195205)) (node (node (lf 1286173) (lf 8634058110177997701172) (lf 1286173) (lf 1286173)) (node (lf 12819325099) (lf 999887085186564128) (lf 12819325099) (lf 12819325099)) (lf 7181492323) (lf 3441021))) (node (node (node (lf 2483101701) (lf 123155503644696) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 123157785346106) (lf 99517413531813) (lf 99517413531813)) (lf 1613961) (lf 16175194349)) (node (node (lf 1695879) (lf 128653330300956) (lf 1695879) (lf 1695879)) (node (lf 90068884478223274941366282) (lf 126458870415456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 48933972369429) (lf 3211535)) (node (node (lf 118209782161559) (lf 116559775957036) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030833297) (lf 7969759128750899150860) (lf 132503030833297) (lf 132503030833297)) (lf 122610245001371) (lf 3359063)) (node (node (lf 990879889489084564) (lf 131953475846196) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4228341791) (lf 7969786166841337839658) (lf 4228341791) (lf 4228341791)) (lf 61029808136231) (lf 12214919222))) (node (node (node (lf 581639) (lf 6715389547731715719196) (lf 581639) (lf 581639)) (node (lf 88858040197222780681601030) (lf 8855446073854818779212) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 981897982156300482) (lf 811091)) (node (node (lf 11879456905) (lf 98967321215016) (lf 11879456905) (lf 11879456905)) (node (lf 24741897609229) (lf 738667312957390860) (lf 24741897609229) (lf 24741897609229)) (lf 52232775721031) (lf 3490077)) (node (node (lf 1677893641) (lf 7896026217641687826484) (lf 1677893641) (lf 1677893641)) (node (lf 1532051) (lf 8191210134026410508308) (lf 1532051) (lf 1532051)) (lf 53332690034775) (lf 3457381)) (node (node (lf 10805829783) (lf 9150503894947532996662) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 7969885257028256448574) (lf 5033730115) (lf 5033730115)) (lf 13282196222757368004648) (lf 8855139800492854706200))) (node (node (node (lf 11342651529) (lf 9150395794262824747036) (lf 11342651529) (lf 11342651529)) (node (lf 1384489) (lf 9150611997831264501844) (lf 1384489) (lf 1384489)) (lf 5302214727) (lf 17181909208)) (node (node (lf 29139004497941) (lf 125355600674856) (lf 29139004497941) (lf 29139004497941)) (node (lf 1062946280693858444) (lf 7969669054559328321544) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 66526963769431) (lf 3178801)) (node (node (lf 972861642219094152) (lf 8633995059783214399540) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3691421721) (lf 8781650060673777647638) (lf 3691421721) (lf 3691421721)) (lf 1585320401457315872) (lf 3408241)) (node (node (lf 123705863954589) (lf 8265123229802647207990) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377182403) (lf 1071978764487688286) (lf 125908377182403) (lf 125908377182403)) (lf 15906726117) (lf 98966247473176)))) (node (node (node (node (lf 1204357) (lf 9150539907251877609496) (lf 1204357) (lf 1204357)) (node (lf 1400995) (lf 131953610063926) (lf 1400995) (lf 1400995)) (lf 15503843527) (lf 1080995317913796814)) (node (node (lf 385041) (lf 116558702215196) (lf 385041) (lf 385041)) (node (lf 92919941079177) (lf 125358956118106) (lf 92919941079177) (lf 92919941079177)) (lf 1974477) (lf 3318163)) (node (node (lf 7822230220957683957892) (lf 100067101294636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 7305577262904345001996) (lf 16040452263) (lf 16040452263)) (lf 136903762026649) (lf 3260743)) (node (node (lf 18143888187405) (lf 8855446060660679245876) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094124085) (lf 7010555471708161441828) (lf 4094124085) (lf 4094124085)) (lf 13134604255219359170596) (lf 3383707))) (node (node (node (lf 10000343173) (lf 8855473066865280729112) (lf 10000343173) (lf 10000343173)) (node (lf 125906229469349) (lf 126456320278586) (lf 125906229469349) (lf 125906229469349)) (lf 1663051) (lf 16175194289)) (node (node (lf 927837191354318982) (lf 6715389554328785485864) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 131956428636256) (lf 102815948431523) (lf 102815948431523)) (lf 12544308436063486623764) (lf 3326223)) (node (node (lf 7896026202252887867526) (lf 119858310889516) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8855234388183685070992) (lf 7969849200743446724620) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 122060489179290) (lf 3391835)) (node (node (lf 1302559) (lf 8264979114614571089974) (lf 1302559) (lf 1302559)) (node (lf 105015844192430) (lf 8781505956480817807402) (lf 105015844192430) (lf 105015844192430)) (lf 15973802150) (lf 1035945571099918422))) (node (node (node (lf 1630343) (lf 8412490002516081475612) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 126457528238156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1679437) (lf 958549)) (node (node (lf 1450129) (lf 7896026211044618059816) (lf 1450129) (lf 1450129)) (node (lf 11068316686594672508940) (lf 855771898385514528) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 103367511432038939215151126) (lf 3162407)) (node (node (lf 5972893705) (lf 8486322028001467220020) (lf 5972893705) (lf 5972893705)) (node (lf 12148056213) (lf 7969714098252183502870) (lf 12148056213) (lf 12148056213)) (lf 123710025162959) (lf 3178857)) (node (node (lf 12819095707) (lf 8265096208204882935862) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 8191327250706466537534) (lf 13624713411) (lf 13624713411)) (lf 13355992209000575549514) (lf 6715371531134182948888))) (node (node (node (lf 352267) (lf 7822239228152575868956) (lf 352267) (lf 352267)) (node (lf 3288670247) (lf 128657088397396) (lf 3288670247) (lf 3288670247)) (lf 7449731143) (lf 1007723)) (node (node (lf 86321931657363) (lf 6862999537914772619308) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 7969714090555602108424) (lf 4228259887) (lf 4228259887)) (lf 53332287332377) (lf 3522869)) (node (node (lf 50031738724379) (lf 8265096207105371308084) (lf 50031738724379) (lf 50031738724379)) (node (lf 991287) (lf 8191210137324945391642) (lf 991287) (lf 991287)) (lf 15101321433) (lf 3506547)) (node (node (lf 123705863905425) (lf 8412724203990356328502) (lf 123705863905425) (lf 123705863905425)) (lf 15369674949) (lf 16175177933) (lf 7896026202248525037592))))) (node (node (node (node (node (lf 155653) (lf 9150404799263056248856) (lf 155653) (lf 155653)) (node (lf 1008894837821472912) (lf 123157516910646) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8412670172895966150788) (lf 1957999)) (node (node (lf 80999653353768227677749252) (lf 100066027552796) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 57727112241161) (lf 8412724221582542372950) (lf 57727112241161) (lf 57727112241161)) (lf 1958095) (lf 208915397509180)) (node (node (lf 99516339658901) (lf 8486313016404165951532) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 855758702970912776) (lf 4228243495) (lf 4228243495)) (lf 136903762043093) (lf 3244351)) (node (node (lf 120407060603027) (lf 9150539922645040398388) (lf 120407060603027) (lf 120407060603027)) (node (lf 335897) (lf 7969786161343779700768) (lf 335897) (lf 335897)) (lf 15101304993) (lf 3473785))) (node (node (node (lf 1597575) (lf 9150548914451132366872) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 9150539925943575281722) (lf 55528894341157) (lf 55528894341157)) (lf 1630405) (lf 1076488969238724782)) (node (node (lf 81605370723245044590002182) (lf 123155772080156) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792726454291169416) (lf 131956025983066) (lf 792726454291169416) (lf 792726454291169416)) (lf 1974417) (lf 3211529)) (node (node (lf 84023517546404981246148614) (lf 8633913990591875072044) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7583703085) (lf 8781316788803793485836) (lf 7583703085) (lf 7583703085)) (lf 9150593986187843240088) (lf 3490125)) (node (node (lf 88521223397525) (lf 9150611980239078457396) (lf 88521223397525) (lf 88521223397525)) (node (lf 499741) (lf 8781505953182282924068) (lf 499741) (lf 499741)) (lf 15369535652) (lf 1116991672695062580))) (node (node (node (lf 13221601413) (lf 9150666008041444212760) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 136351925076026) (lf 125906229436549) (lf 125906229436549)) (lf 113813212455107) (lf 958563)) (node (node (lf 3288473609) (lf 7822230227550390878248) (lf 3288473609) (lf 3288473609)) (node (lf 1053944578930204834) (lf 131956697071716) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 121510330671253) (lf 3326231)) (node (node (lf 18143619768329) (lf 9150620983040286703660) (lf 18143619768329) (lf 18143619768329)) (node (lf 1532085) (lf 5903633724897170210836) (lf 1532085) (lf 1532085)) (lf 15101305045) (lf 3375457)) (node (node (lf 2080595991) (lf 102266795671606) (lf 2080595991) (lf 2080595991)) (node (lf 516145) (lf 972874283515314224) (lf 516145) (lf 516145)) (lf 66528037642343) (lf 15033491552))) (node (node (node (lf 9740061028098481635332) (lf 6862999529118679597084) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 127005875314855) (lf 9150548947436481200212) (lf 127005875314855) (lf 127005875314855)) (lf 13758980293) (lf 7986798679)) (node (node (lf 10134659219) (lf 8855256902879259574312) (lf 10134659219) (lf 10134659219)) (node (lf 95119232770189) (lf 5460866824533992112136) (lf 95119232770189) (lf 95119232770189)) (lf 118761685827734) (lf 3326247)) (node (node (lf 119307817394327) (lf 8633913994989921583156) (lf 119307817394327) (lf 119307817394327)) (node (lf 3691307031) (lf 747680008495218710) (lf 3691307031) (lf 3691307031)) (lf 8265145767599913156766) (lf 3441003)) (node (node (lf 8191210140627843104918) (lf 116560447045686) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953940565910645915652) (lf 1071961172301643838) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 131407411765419) (lf 6862963498122637312024)))) (node (node (node (node (lf 286731) (lf 102264782405656) (lf 286731) (lf 286731)) (node (lf 2885984291) (lf 9150611981338590085174) (lf 2885984291) (lf 2885984291)) (lf 12027736550504384708614) (lf 132507192090855)) (node (node (lf 112711552966797) (lf 8412553052910864777244) (lf 112711552966797) (lf 112711552966797)) (node (lf 7046766629) (lf 9150611998930776129622) (lf 7046766629) (lf 7046766629)) (lf 14966972615) (lf 17181802716)) (node (node (lf 117110136316053) (lf 98967589650476) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 5903624713299868942348) (lf 11879702695) (lf 11879702695)) (lf 16711885015) (lf 3408193)) (node (node (lf 837756402579759250) (lf 8855401024664405458996) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638576050203) (lf 855771897110446112) (lf 34638576050203) (lf 34638576050203)) (lf 17248821409) (lf 3375485))) (node (node (node (lf 873787397950718084) (lf 8486511163792654336024) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 9150566947541339553850) (lf 99517145063587) (lf 99517145063587)) (lf 1630345) (lf 1657386792662138928)) (node (node (lf 1695889) (lf 125354795368476) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 125359358771296) (lf 1400875) (lf 1400875)) (lf 6107619411) (lf 3326217)) (node (node (lf 118207768879251) (lf 112161729380396) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849705) (lf 7010483400919983849484) (lf 132503030849705) (lf 132503030849705)) (lf 12765696389844703002650) (lf 3473749)) (node (node (lf 121506840682645) (lf 9150639001836842729524) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564735) (lf 8191246172719034187814) (lf 1564735) (lf 1564735)) (lf 61029942616135) (lf 1035927978913873974))) (node (node (node (lf 73735) (lf 6715371533333206204444) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 9150548943038434689100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 120410416439491) (lf 974931)) (node (node (lf 11879456909) (lf 8633886966795087544360) (lf 11879456909) (lf 11879456909)) (node (lf 33538393350187) (lf 131957099724906) (lf 33538393350187) (lf 33538393350187)) (lf 120960574849172) (lf 3293467)) (node (node (lf 48929945346057) (lf 136350985551916) (lf 48929945346057) (lf 48929945346057)) (node (lf 1499299) (lf 6493974571253223391252) (lf 1499299) (lf 1499299)) (lf 14832738461) (lf 3375461)) (node (node (lf 6375596055) (lf 8265060179407863906358) (lf 6375596055) (lf 6375596055)) (node (lf 401441) (lf 882809987549134910) (lf 401441) (lf 401441)) (lf 66527500738601) (lf 6715317487938654404632))) (node (node (node (lf 92919001391241) (lf 8486313007608072929308) (lf 92919001391241) (lf 92919001391241)) (node (lf 8486322021408760414342) (lf 9150593983432754987092) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 13758931085) (lf 8121147481)) (node (node (lf 1237139) (lf 9150548923247225389096) (lf 1237139) (lf 1237139)) (node (lf 1062946280693907620) (lf 7969660047360073564168) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 53332287348821) (lf 3309867)) (node (node (lf 720660063086346376) (lf 8265060178308352278580) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015642742935) (lf 8191210135125922136086) (lf 105015642742935) (lf 105015642742935)) (lf 1004422578034032798) (lf 3285391)) (node (node (lf 6509830173) (lf 8855401025763917086774) (lf 6509830173) (lf 6509830173)) (node (lf 15369543875) (lf 1071965570348154950) (lf 15369543875) (lf 15369543875)) (lf 129758144315562) (lf 8412526029114077249560)))) (node (node (node (node (lf 548899) (lf 8265096191712208519192) (lf 548899) (lf 548899)) (node (lf 1351843) (lf 8855491097756464660534) (lf 1351843) (lf 1351843)) (lf 14430036163) (lf 132507192058031)) (node (node (lf 918828892453732493) (lf 9150503880653881835548) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 57727649128457) (lf 128657222615126) (lf 57727649128457) (lf 57727649128457)) (lf 1843407) (lf 141303889133792)) (node (node (lf 6641530511650192507012) (lf 8412535047308448284716) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 6493920523659648335884) (lf 12819226795) (lf 12819226795)) (lf 123709622493337) (lf 3162439)) (node (node (lf 18143888236565) (lf 119858847760436) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911211163) (lf 1071944679627227168) (lf 105015911211163) (lf 105015911211163)) (lf 1876069) (lf 3473789))) (node (node (node (lf 4630585349) (lf 8855464059666025971736) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 8634103149472806371386) (lf 95119098552453) (lf 95119098552453)) (lf 14564237449) (lf 132507192107185)) (node (node (lf 1433759) (lf 131951865233436) (lf 1433759) (lf 1433759)) (node (lf 90068884532267569981440010) (lf 8855491120846208843872) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 46734814781461) (lf 3244303)) (node (node (lf 118209782145171) (lf 9150548925446248644652) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030800529) (lf 7010555458514021908492) (lf 132503030800529) (lf 132503030800529)) (lf 122060556427466) (lf 3408215)) (node (node (lf 990879889489084556) (lf 136351522422836) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11732412989545260630046) (lf 7231979454286396899370) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 108203214782563847118798918) (lf 12483354682))) (node (node (node (lf 1122439) (lf 6862963500321660567580) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 9150593979034708475980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1053955576194228418) (lf 13651140118578578866258)) (node (node (lf 1187977) (lf 6863008542915004121128) (lf 1187977) (lf 1187977)) (node (lf 33538393350181) (lf 855760903269236748) (lf 33538393350181) (lf 33538393350181)) (lf 52232775720983) (lf 3522845)) (node (node (lf 2214797321) (lf 8043600170231632674868) (lf 2214797321) (lf 2214797321)) (node (lf 1482805) (lf 8781505944386189901844) (lf 1482805) (lf 1482805)) (lf 52232909938767) (lf 3506533)) (node (node (lf 12819112095) (lf 112162400469046) (lf 12819112095) (lf 12819112095)) (node (lf 5570601027) (lf 8191246185913173721150) (lf 5570601027) (lf 5570601027)) (lf 13282196226605860044840) (lf 9150287705672744402968))) (node (node (node (lf 6198790635083801870468) (lf 98966515908636) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2751782949) (lf 9150621005030519259220) (lf 2751782949) (lf 2751782949)) (lf 6375989323) (lf 2097401)) (node (node (lf 46731190542357) (lf 126455112319016) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 8191029983444245594120) (lf 1433647) (lf 1433647)) (lf 53332287348761) (lf 3244337)) (node (node (lf 972865490711134344) (lf 9150503893848021368884) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8120623157) (lf 1071939182069088278) (lf 8120623157) (lf 8120623157)) (lf 193520556818464) (lf 3457393)) (node (node (lf 123705863954585) (lf 8412697182392592056374) (lf 123705863954585) (lf 123705863954585)) (lf 14295867589) (lf 15906726093) (lf 6863008534118911098904)))) (node (node (node (node (lf 1335429) (lf 116558433779736) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 136351656640566) (lf 1351717) (lf 1351717)) (lf 15503909063) (lf 1080995317913796782)) (node (node (lf 647185) (lf 8412679153700431380508) (lf 647185) (lf 647185)) (node (lf 97318121824393) (lf 126458467762266) (lf 97318121824393) (lf 97318121824393)) (lf 1679505) (lf 3326211)) (node (node (lf 1237015) (lf 7527109346167288709164) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 7453151215494289850380) (lf 16040583343) (lf 16040583343)) (lf 16711950553) (lf 3293511)) (node (node (lf 10478020867438799962132) (lf 9150593965840568942644) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4094124077) (lf 7969786163542802956324) (lf 4094124077) (lf 4094124077)) (lf 13134604253569890156580) (lf 963853892201398296))) (node (node (node (lf 11074084997) (lf 9150620972045170425880) (lf 11074084997) (lf 11074084997)) (node (lf 125905424130181) (lf 8855491099955487916090) (lf 125905424130181) (lf 125905424130181)) (lf 58829979623499) (lf 16175177905)) (node (node (lf 1187857) (lf 6862963506918730334248) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 136354475212896) (lf 129205167038635) (lf 129205167038635)) (lf 12544308434414017740820) (lf 3162391)) (node (node (lf 7896026205551489900678) (lf 9150593961442522431532) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1080961229026328720) (lf 8191210129628363997196) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15101305051) (lf 3473755)) (node (node (lf 2214846491) (lf 8412553067204515938358) (lf 2214846491) (lf 2214846491)) (node (lf 105015844192414) (lf 972870984980430890) (lf 105015844192414) (lf 105015844192414)) (lf 15503769766) (lf 1117010364392734806))) (node (node (node (lf 1122313) (lf 8855211860285916020764) (lf 1122313) (lf 1122313)) (node (lf 100616656707747) (lf 9150639015030982262860) (lf 100616656707747) (lf 100616656707747)) (lf 182524098199620) (lf 958517)) (node (node (lf 1204243) (lf 8264961092519480180776) (lf 1204243) (lf 1204243)) (node (lf 11068316684945203691532) (lf 87969185464352) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 103367511405016791359471638) (lf 3211559)) (node (node (lf 88520954929301) (lf 8633895980591412068404) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148048020) (lf 8191075027137100775446) (lf 12148048020) (lf 12148048020)) (lf 123710025162911) (lf 3309929)) (node (node (lf 14966579355) (lf 8412670160794827784246) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 972881980096708670) (lf 13624729795) (lf 13624729795)) (lf 13355992209000575549482) (lf 8412471985918548705304))) (node (node (node (lf 614411) (lf 8264961085922410414108) (lf 614411) (lf 614411)) (node (lf 26940786663433) (lf 131955623329876) (lf 26940786663433) (lf 26940786663433)) (lf 7449862223) (lf 1007707)) (node (node (lf 99516071190675) (lf 7527082324569524437036) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 8191075019440519381000) (lf 7449485359) (lf 7449485359)) (lf 66526426865689) (lf 3359035)) (node (node (lf 85231410240267290920763402) (lf 8412670159695316156468) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120623129) (lf 855768598575562778) (lf 8120623129) (lf 8120623129)) (lf 123710025179297) (lf 3252619)) (node (node (lf 725166411895472272) (lf 8486511180285328752694) (lf 725166411895472272) (lf 725166411895472272)) (lf 14295801989) (lf 16175177901) (lf 8412535036313332006936))))) (node (node (node (node (node (lf 286725) (lf 100065759117336) (lf 286725) (lf 286725)) (node (lf 1008894837687255184) (lf 8486529194683838267446) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1630279) (lf 62129856929895)) (node (node (lf 95118293082253) (lf 7527109337371195686940) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288670245) (lf 8855446079352376918102) (lf 3288670245) (lf 3288670245)) (lf 13893198023) (lf 2105581)) (node (node (lf 117108525703317) (lf 8633886968994110799916) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 8781505937789120135176) (lf 7449468967) (lf 7449468967)) (lf 119311441764505) (lf 3277119)) (node (node (lf 120409073885339) (lf 116560312827956) (lf 120409073885339) (lf 120409073885339)) (node (lf 991273) (lf 7305766425083811184672) (lf 991273) (lf 991273)) (lf 17248821465) (lf 3506553))) (node (node (node (lf 1335443) (lf 117657945423896) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 116560715481146) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14564253893) (lf 1974385)) (node (node (lf 1187975) (lf 8486529180390187106332) (lf 1187975) (lf 1187975)) (node (lf 92919873962120) (lf 136354072559706) (lf 92919873962120) (lf 92919873962120)) (lf 1080987069697327248) (lf 3227913)) (node (node (lf 84023517546408279848181766) (lf 8855274919476792344620) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 91882494582086001678942224) (lf 7010456379322219577356) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1794139) (lf 3342675)) (node (node (lf 86322065875085) (lf 125356405981236) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094074925) (lf 7231979452087373643814) (lf 4094074925) (lf 4094074925)) (lf 129757741613220) (lf 12080701492))) (node (node (node (lf 11074183301) (lf 131951596797976) (lf 11074183301) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 8855392030659290234956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 120410282221763) (lf 958547)) (node (node (lf 3288604689) (lf 7896017203845363302440) (lf 3288604689) (lf 3288604689)) (node (lf 1053944579064422562) (lf 136354743648356) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 120960776315076) (lf 3162395)) (node (node (lf 2214797335) (lf 9150638997438796218412) (lf 2214797335) (lf 2214797335)) (node (lf 1482915) (lf 7010438369321756573716) (lf 1482915) (lf 1482915)) (lf 15101304989) (lf 3408225)) (node (node (lf 4228112411) (lf 7822338321638029361206) (lf 4228112411) (lf 4228112411)) (node (lf 516129) (lf 7305793463174249873470) (lf 516129) (lf 516129)) (lf 66527500754985) (lf 15435874315))) (node (node (node (lf 9740061028098951421958) (lf 7527082315773431414812) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 127005875364007) (lf 117661971955796) (lf 127005875364007) (lf 127005875364007)) (lf 14832738507) (lf 7986798647)) (node (node (lf 10403094675) (lf 9150404808059149271080) (lf 10403094675) (lf 10403094675)) (node (lf 97318390243469) (lf 5534689829625983565832) (lf 97318390243469) (lf 97318390243469)) (lf 999917878962077846) (lf 3162411)) (node (node (lf 119307817394325) (lf 8855274923874838855732) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638307581975) (lf 7305766419586253045782) (lf 34638307581975) (lf 34638307581975)) (lf 1008928926708973726) (lf 3457387)) (node (node (lf 1318945) (lf 8265105215404137693238) (lf 1318945) (lf 1318945)) (node (lf 11953940565911115702276) (lf 972886378143219782) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 130857723322570) (lf 9150359763266782461976)))) (node (node (node (node (lf 548875) (lf 9150503878454858579992) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 125356540198966) (lf 2886000675) (lf 2886000675)) (lf 12027736550504854511622) (lf 132507192090831)) (node (node (lf 774704907479523460) (lf 8855274910680699322396) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 57727112224777) (lf 125358687682646) (lf 57727112224777) (lf 57727112224777)) (lf 16040714439) (lf 17249018097)) (node (node (lf 99516339626117) (lf 6863008545114027376684) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819243183) (lf 6051198665889813790732) (lf 12819243183) (lf 12819243183)) (lf 14564384921) (lf 3522881)) (node (node (lf 981886983818403986) (lf 9150548929844295155764) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11585104751533025091626) (lf 8781505950983259668512) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 6913040483) (lf 3391869))) (node (node (node (lf 1089541) (lf 8855446045267516456984) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 119859250413626) (lf 125905424130211) (lf 125905424130211)) (lf 14564253833) (lf 202317723713584)) (node (node (lf 1302663) (lf 8855473069064303984668) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 8855473106447699329120) (lf 58827831877675) (lf 58827831877675)) (lf 102157552558725185994768402) (lf 3244301)) (node (node (lf 100615985504407) (lf 8412670155297269645356) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318390276241) (lf 7010501415318493364236) (lf 97318390276241) (lf 97318390276241)) (lf 12765696388194831515674) (lf 3490133)) (node (node (lf 121506572181645) (lf 128654940913716) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228341815) (lf 999890383721447462) (lf 4228341815) (lf 4228341815)) (lf 61029942616103) (lf 1116992772206690358))) (node (node (node (lf 188423) (lf 9150341751067296202780) (lf 188423) (lf 188423)) (node (lf 8412526040113757855876) (lf 117661435084876) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 129206509461699) (lf 1007715)) (node (node (lf 1187981) (lf 8855247895680004816936) (lf 1187981) (lf 1187981)) (node (lf 26941055131661) (lf 136355146301546) (lf 26941055131661) (lf 26941055131661)) (lf 990910679573102740) (lf 3391773)) (node (node (lf 5972893719) (lf 7527091336166825705524) (lf 5972893719) (lf 5972893719)) (node (lf 1499283) (lf 7010483405318030360596) (lf 1499283) (lf 1499283)) (lf 8265136760400524181660) (lf 3391845)) (node (node (lf 6375858207) (lf 8412634131997808754742) (lf 6375858207) (lf 6375858207)) (node (lf 1441185969645944864) (lf 8781532989073698357310) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 66528037642281) (lf 6862891440528599253016))) (node (node (node (lf 10268844169) (lf 8633886960198017777692) (lf 10268844169) (lf 10268844169)) (node (lf 8486322024707362447494) (lf 8486529211176512684116) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 8707854107422429315212) (lf 8121032793)) (node (node (lf 1269907) (lf 9150593959243499175976) (lf 1269907) (lf 1269907)) (node (lf 1062946280693907596) (lf 5903633718300100444168) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 66526426882133) (lf 3326251)) (node (node (lf 7969714099905612644488) (lf 8412634130898297126964) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 104465886920854) (lf 855766399552307222) (lf 104465886920854) (lf 104465886920854)) (lf 1843297) (lf 3309935)) (node (node (lf 6509830169) (lf 9150548930943806783542) (lf 6509830169) (lf 6509830169)) (node (lf 117111747289283) (lf 999917871512141912) (lf 117111747289283) (lf 117111747289283)) (lf 130857655943338) (lf 8855247886883911794712)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412670144302153367576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 128655075131446) (lf 11476983971) (lf 11476983971)) (lf 15503777987) (lf 131407411994831)) (node (node (lf 918828892453707908) (lf 112160655638556) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7046766601) (lf 131955757547606) (lf 7046766601) (lf 7046766601)) (lf 1974479) (lf 3187075)) (node (node (lf 7822122132367603810436) (lf 8855256905078282829868) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 7010429357724455305228) (lf 16040452267) (lf 16040452267)) (lf 16711885013) (lf 3211591)) (node (node (lf 18143888236557) (lf 8412724202890844700724) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155389082) (lf 7010510435711887654948) (lf 104466155389082) (lf 104466155389082)) (lf 57731139018789) (lf 3506557))) (node (node (node (lf 4630814725) (lf 9150611964845915668504) (lf 4630814725) (lf 4630814725)) (node (lf 125905692598437) (lf 9150611983537613340730) (lf 125905692598437) (lf 125905692598437)) (lf 1777801) (lf 17248952559)) (node (node (lf 1695903) (lf 136349911810076) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 9150639026026098540640) (lf 102816082665643) (lf 102816082665643)) (lf 48933972254741) (lf 3260687)) (node (node (lf 6715326495144419672198) (lf 117659287601196) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 797232803100295312) (lf 7969786150348663422988) (lf 797232803100295312) (lf 797232803100295312)) (lf 122060556427418) (lf 3424599)) (node (node (lf 990878240020267148) (lf 7527109351664846848054) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105015911309471) (lf 7305766430581369323562) (lf 105015911309471) (lf 105015911309471)) (lf 131407143297191) (lf 1035944471588290644))) (node (node (node (lf 1237127) (lf 7527046286976412385308) (lf 1237127) (lf 1237127)) (node (lf 88859811120682653817520134) (lf 125358016593996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1053962173398221003) (lf 991349)) (node (node (lf 11879587985) (lf 7527091329569755938856) (lf 11879587985) (lf 11879587985)) (node (lf 26941055082509) (lf 720658412006014998) (lf 26941055082509) (lf 26941055082509)) (lf 48934106488855) (lf 3178789)) (node (node (lf 48930482233353) (lf 8264961099116549947444) (lf 48930482233353) (lf 48930482233353)) (node (lf 3557072917) (lf 882786897804951572) (lf 3557072917) (lf 3557072917)) (lf 12913148743045081579550) (lf 3539301)) (node (node (lf 14966595743) (lf 7896161326730020814902) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 891817186803892286) (lf 5033746499) (lf 5033746499)) (lf 1925227) (lf 85772107743256))) (node (node (node (lf 106507) (lf 6863008536317934354460) (lf 106507) (lf 106507)) (node (lf 22542605918217) (lf 126458065109076) (lf 22542605918217) (lf 22542605918217)) (lf 7449731147) (lf 2040024)) (node (node (lf 46732801155093) (lf 136350717116456) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 675614717875765256) (lf 3288719403) (lf 3288719403)) (lf 66526426882073) (lf 3424565)) (node (node (lf 972865490711117960) (lf 112162266251316) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 450601) (lf 6493974574551758274586) (lf 450601) (lf 450601)) (lf 1585320401457315872) (lf 3482023)) (node (node (lf 123705863938201) (lf 8855419040162426601526) (lf 123705863938201) (lf 123705863938201)) (lf 15369609413) (lf 15906726061) (lf 7527091320773662916632)))) (node (node (node (node (lf 1597573) (lf 8265105198911463276568) (lf 1597573) (lf 1597573)) (node (lf 55528357404707) (lf 9150503897146556252218) (lf 55528357404707) (lf 55528357404707)) (lf 127007486173379) (lf 8855513644349823500462)) (node (node (lf 385055) (lf 117658213859356) (lf 385055) (lf 385055)) (node (lf 97318121808009) (lf 9150639022727563657306) (lf 97318121808009) (lf 97318121808009)) (lf 16175079629) (lf 3482023)) (node (node (lf 47832447000599) (lf 7822257251347178405932) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 7969660049559096819724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15101272217) (lf 3342663)) (node (node (lf 10478020867438799962124) (lf 123157382692916) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094124061) (lf 7305766427282834440228) (lf 4094124061) (lf 4094124061)) (lf 13134604255219358924836) (lf 10201653272))) (node (node (node (lf 13221568645) (lf 126454038577176) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 9150639005135377612858) (lf 99517413499013) (lf 99517413499013)) (lf 58829979639883) (lf 17248952497)) (node (node (lf 1140957193) (lf 8412490009113151242280) (lf 1140957193) (lf 1140957193)) (node (lf 837765199746654370) (lf 126459138850916) (lf 837765199746654370) (lf 837765199746654370)) (lf 12544308436063486509076) (lf 3227927)) (node (node (lf 7896026205551422750854) (lf 123156845821996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1080961229026295952) (lf 855760901994168332) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14832853205) (lf 3490139)) (node (node (lf 2214846487) (lf 8633913996089433210934) (lf 2214846487) (lf 2214846487)) (node (lf 105015844126878) (lf 1071950177185366058) (lf 105015844126878) (lf 105015844126878)) (lf 130857387475110) (lf 14362402902))) (node (node (node (lf 79790579942186610048679940) (lf 9150359765465805717532) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127004935774371) (lf 128656551526476) (lf 127004935774371) (lf 127004935774371)) (lf 182524098199564) (lf 8121147495)) (node (node (lf 1543675923) (lf 8412535045109425029160) (lf 1543675923) (lf 1543675923)) (node (lf 11068316686594672459788) (lf 855777395541000234) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 122609976533143) (lf 3227943)) (node (node (lf 84122774184073) (lf 8855256909476329340980) (lf 84122774184073) (lf 84122774184073)) (node (lf 1499191) (lf 720658410730946582) (lf 1499191) (lf 1499191)) (lf 122610245099727) (lf 3342697)) (node (node (lf 12819095703) (lf 8486457137089800208438) (lf 12819095703) (lf 12819095703)) (node (lf 111063963566275) (lf 8781623061066245931070) (lf 111063963566275) (lf 111063963566275)) (lf 13355992209000575352874) (lf 9150341748868272947224))) (node (node (node (lf 1155085) (lf 8412535038512355262492) (lf 1155085) (lf 1155085)) (node (lf 57727649128487) (lf 136353669906516) (lf 57727649128487) (lf 57727649128487)) (lf 1695947) (lf 1007675)) (node (node (lf 117108257235091) (lf 7822230229749414133804) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 720650714149552136) (lf 3154468903) (lf 3154468903)) (lf 66526963769369) (lf 3440955)) (node (node (lf 85232590957989897410068490) (lf 8486457135990288580660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 434217) (lf 8191102054232423186464) (lf 434217) (lf 434217)) (lf 15101321377) (lf 3408249)) (node (node (lf 8264866511433774596240) (lf 8634085132875273601078) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 15369543813) (lf 15906676941) (lf 8486322012608304431128))))) (node (node (node (node (node (lf 548869) (lf 8633913979596758794264) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 8634103147273783115830) (lf 1335331) (lf 1335331)) (lf 12027664488512300269574) (lf 110620845065368920025317422)) (node (node (lf 95118293049477) (lf 7822257242551085383708) (lf 95118293049477) (lf 95118293049477)) (node (lf 26940786647049) (lf 9150593984532266614870) (lf 26940786647049) (lf 26940786647049)) (lf 14966972619) (lf 2105565)) (node (node (lf 99516071190661) (lf 8855247897879028072492) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449600047) (lf 5534689831825006821388) (lf 7449600047) (lf 7449600047)) (lf 15101272279) (lf 3309887)) (node (node (lf 120409073901723) (lf 8265105214304626065460) (lf 120409073901723) (lf 120409073901723)) (node (lf 991257) (lf 7969849211738563002400) (lf 991257) (lf 991257)) (lf 15101272225) (lf 3187075))) (node (node (node (lf 1597587) (lf 119856968712216) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 9150548933142830039098) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13356277897) (lf 62129856913457)) (node (node (lf 1302673) (lf 8855464061865049227292) (lf 1302673) (lf 1302673)) (node (lf 96768366002312) (lf 8855464099248444571744) (lf 96768366002312) (lf 96768366002312)) (lf 5839167571) (lf 3260681)) (node (node (lf 84023517546408279781031942) (lf 102266124582956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 97318524526761) (lf 6051252709085342334988) (lf 97318524526761) (lf 97318524526761)) (lf 52232909840411) (lf 3391829)) (node (node (lf 121506572230805) (lf 9150620987438333214772) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094074909) (lf 7969849215037097885734) (lf 4094074909) (lf 4094074909)) (lf 129757741613220) (lf 954863182198259719))) (node (node (node (lf 13221666949) (lf 136349643374616) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113757855906) (lf 9150539935839179931724) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 129206375243971) (lf 1007735)) (node (node (lf 9731940489) (lf 8264952085320225423400) (lf 9731940489) (lf 9731940489)) (node (lf 1417261) (lf 131956831289446) (lf 1417261) (lf 1417261)) (lf 120960776315028) (lf 3195163)) (node (node (lf 48930482233367) (lf 128654404042796) (lf 48930482233367) (lf 48930482233367)) (node (lf 1482899) (lf 7969669061156398088212) (lf 1482899) (lf 1482899)) (lf 14832804045) (lf 3490145)) (node (node (lf 6375596059) (lf 7896125297933001785398) (lf 6375596059) (lf 6375596059)) (node (lf 4228259873) (lf 7969876249829001691198) (lf 4228259873) (lf 4228259873)) (lf 66528037642341) (lf 16644104312))) (node (node (node (lf 10268778629) (lf 7822230220953321111580) (lf 10268778629) (lf 10268778629)) (node (lf 6715398561535624495238) (lf 8412724220483030745172) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13758980237) (lf 7986667575)) (node (node (lf 1220755) (lf 100066832859176) (lf 1220755) (lf 1220755)) (node (lf 130304007577765) (lf 5903624711100845686792) (lf 130304007577765) (lf 130304007577765)) (lf 122060220711062) (lf 3195179)) (node (node (lf 119307280490633) (lf 102266661453876) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819292311) (lf 7453340372176197894166) (lf 12819292311) (lf 12819292311)) (lf 1008928926708908190) (lf 3162479)) (node (node (lf 2214830105) (lf 8412679167994082541622) (lf 2214830105) (lf 2214830105)) (node (lf 13758931139) (lf 999907975907491910) (lf 13758931139) (lf 13758931139)) (lf 130857723322538) (lf 94568200896536)))) (node (node (node (node (lf 286739) (lf 112160387203096) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 8855473083357955145782) (lf 11208532131) (lf 11208532131)) (lf 98531217821735768159698950) (lf 132507192090799)) (node (node (lf 918820095555379332) (lf 9150422815860589019164) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3288670217) (lf 126458199326806) (lf 3288670217) (lf 3288670217)) (lf 16040845519) (lf 17249018081)) (node (node (lf 117110136348821) (lf 7822239236948668891180) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 6124985642184786214924) (lf 16040468655) (lf 16040468655)) (lf 136903762043033) (lf 3547567)) (node (node (lf 981886983952621714) (lf 117659824472116) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11585104751533025091610) (lf 972865487422292000) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 7181475939) (lf 3416479))) (node (node (node (lf 872488965) (lf 9150593950447406153752) (lf 872488965) (lf 872488965)) (node (lf 125905692565667) (lf 9150593969139103825978) (lf 125905692565667) (lf 125905692565667)) (lf 1777861) (lf 202317723664432)) (node (node (lf 1433735) (lf 9150638988642703196188) (lf 1433735) (lf 1433735)) (node (lf 90067113590792198824411146) (lf 9150621011627589025888) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 48933972369477) (lf 3162383)) (node (node (lf 118208171548823) (lf 9150539918246993887276) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030833321) (lf 7969732107153134878732) (lf 132503030833321) (lf 132503030833321)) (lf 121510733373595) (lf 3539285)) (node (node (lf 720662262378037388) (lf 9150666023434607001652) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228341807) (lf 8781650069469870669862) (lf 4228341807) (lf 4228341807)) (lf 57731273252903) (lf 12214255623))) (node (node (node (lf 319495) (lf 6641602571436743295004) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 9150566957436944203852) (lf 56628540153895) (lf 56628540153895)) (lf 129207314768067) (lf 1007699)) (node (node (lf 10805715081) (lf 9150395800859894513704) (lf 10805715081) (lf 10805715081)) (node (lf 33538124898341) (lf 136355548954736) (lf 33538124898341) (lf 33538124898341)) (lf 1761367) (lf 3440925)) (node (node (lf 2214797333) (lf 7822239241346715402292) (lf 2214797333) (lf 2214797333)) (node (lf 1532067) (lf 7969849205141493235732) (lf 1532067) (lf 1532067)) (lf 1826911) (lf 3424613)) (node (node (lf 10805829787) (lf 8486421108292781178934) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 7453376422963449479230) (lf 4765294659) (lf 4765294659)) (lf 13282160193960349040680) (lf 8412417942723020161048))) (node (node (node (lf 11342585993) (lf 8855247889082935050268) (lf 11342585993) (lf 11342585993)) (node (lf 8486322024707295297670) (lf 8634103163766457532500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1695823) (lf 13872496543863466164312)) (node (node (lf 1220629) (lf 9150611973642008690728) (lf 1220629) (lf 1220629)) (node (lf 1062944631225090188) (lf 7010438362724686807048) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 48934106603545) (lf 3457325)) (node (node (lf 972865490711134356) (lf 8486421107193269551156) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 450613) (lf 8781505945485701529622) (lf 450613) (lf 450613)) (lf 193520556818520) (lf 3342703)) (node (node (lf 88521357631641) (lf 117659958689846) (lf 88521357631641) (lf 88521357631641)) (node (lf 125907840311491) (lf 1071975465952804952) (lf 125907840311491) (lf 125907840311491)) (lf 16175177963) (lf 9150395792063801491480)))) (node (node (node (node (lf 1106053) (lf 8486457120597125791768) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 9150666024534118629430) (lf 1368227) (lf 1368227)) (lf 14430101703) (lf 131407411994799)) (node (node (lf 253969) (lf 8412670146501176623132) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 136353804124246) (lf 97318121824421) (lf 97318121824421)) (lf 1843405) (lf 3252619)) (node (node (lf 7822230218758660702340) (lf 9150404810258172526636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226791) (lf 7231790286609372577804) (lf 12819226791) (lf 12819226791)) (lf 14564368537) (lf 3227975)) (node (node (lf 15944730714125) (lf 8634085131775761973300) (lf 15944730714125) (lf 15944730714125)) (node (lf 499771) (lf 7969759141945038684196) (lf 499771) (lf 499771)) (lf 13134604255219359170628) (lf 3539325))) (node (node (node (lf 9463472261) (lf 125354526933016) (lf 9463472261) (lf 9463472261)) (node (lf 99517145063557) (lf 125356808634426) (lf 99517145063557) (lf 99517145063557)) (lf 118760544960648) (lf 141303419363505)) (node (node (lf 1695919) (lf 6641602578033813061672) (lf 1695919) (lf 1695919)) (node (lf 129204361732267) (lf 128657893703776) (lf 129204361732267) (lf 129204361732267)) (lf 12544308436063486623812) (lf 3293455)) (node (node (lf 7895918115861830975622) (lf 9150566939844758159404) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080961229026328744) (lf 7305766414088694906892) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 120960977551514) (lf 3359067)) (node (node (lf 990879889489035404) (lf 7822257256844736544822) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 860289795624386718) (lf 8191210146121038413866) (lf 860289795624386718) (lf 860289795624386718)) (lf 15973802182) (lf 14228185172))) (node (node (node (lf 1368199) (lf 7822194192156302082076) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952419553286) (lf 9150621000632472748108) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 1053962173398212802) (lf 958565)) (node (node (lf 1319057) (lf 7822239234749645635624) (lf 1319057) (lf 1319057)) (node (lf 11068316686594672508964) (lf 855771897982861344) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 52232641372183) (lf 3195173)) (node (node (lf 5972959257) (lf 8412535051706494795828) (lf 5972959257) (lf 5972959257)) (node (lf 11363716799950764670996) (lf 7010483406417541988374) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 123710025195735) (lf 3359079)) (node (node (lf 10671579287) (lf 8043735279319965663286) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 7969903271426765963326) (lf 13356277955) (lf 13356277955)) (lf 61030076604459) (lf 6641584554839210524696))) (node (node (node (lf 221195) (lf 7527091322972686172188) (lf 221195) (lf 221195)) (node (lf 57727112241189) (lf 9150639019429028773972) (lf 57727112241189) (lf 57727112241189)) (lf 6375989319) (lf 17181909208)) (node (node (lf 46732801187861) (lf 6715425585324827770924) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 7010483398720960593928) (lf 3288719399) (lf 3288719399)) (lf 66526963769429) (lf 3506485)) (node (node (lf 1269787) (lf 7896161325630509187124) (lf 1269787) (lf 1269787)) (node (lf 450585) (lf 7010483408616565243930) (lf 450585) (lf 450585)) (lf 193520556769312) (lf 3359091)) (node (node (lf 123705863938193) (lf 119858981978166) (lf 123705863938193) (lf 123705863938193)) (lf 13758931077) (lf 16175177957) (lf 7822239225953552613400)))) (node (node (node (node (lf 1204359) (lf 8412679151501408124952) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 112162668904506) (lf 55528357437477) (lf 55528357437477)) (lf 127008023044291) (lf 1080995317913600174)) (node (node (lf 647199) (lf 8412724189696705167388) (lf 647199) (lf 647199)) (node (lf 792726454291169416) (lf 128657491050586) (lf 792726454291169416) (lf 792726454291169416)) (lf 1974497) (lf 3514795)) (node (node (lf 84022336846697872777953286) (lf 8412553061706957799468) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 8191020978444014092300) (lf 1450033) (lf 1450033)) (lf 136904298930329) (lf 3195211)) (node (node (lf 10478020865789331144716) (lf 8634103146174271488052) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499765) (lf 7969849213937586257956) (lf 499765) (lf 499765)) (lf 15839568068) (lf 11275395112))) (node (node (node (lf 10000375941) (lf 9150638986443679940632) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 128655343566906) (lf 125906229502117) (lf 125906229502117)) (lf 99740291179273090748661770) (lf 1153054011731837104)) (node (node (lf 3288473613) (lf 8486276985408123666472) (lf 3288473613) (lf 3288473613)) (node (lf 1053937981860438178) (lf 9150639028225121796196) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 121510599237781) (lf 3277079)) (node (node (lf 1253401) (lf 9150611975841031946284) (lf 1253401) (lf 1253401)) (node (lf 1080961228892078224) (lf 972854492306014220) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 14832853197) (lf 3277151)) (node (node (lf 4228128799) (lf 8855274924974350483510) (lf 4228128799) (lf 4228128799)) (node (lf 105015575691422) (lf 7969849220534656024624) (lf 105015575691422) (lf 105015575691422)) (lf 62129454243941) (lf 14630838362))) (node (node (node (lf 9739988966106397196292) (lf 94568469331996) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 100617059377319) (lf 136353133035596) (lf 100617059377319) (lf 100617059377319)) (lf 1495237412451287052) (lf 8121147479)) (node (node (lf 5570207763) (lf 8486322021404397453352) (lf 5570207763) (lf 5570207763)) (node (lf 97318390292645) (lf 118755511042136) (lf 97318390292645) (lf 97318390292645)) (lf 122060287959238) (lf 3260711)) (node (node (lf 119307280507029) (lf 9150404814656219037748) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228309031) (lf 7969741119849947774998) (lf 4228309031) (lf 4228309031)) (lf 122610245099679) (lf 3359083)) (node (node (lf 14966579351) (lf 8855392018564662329398) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 999903577860980798) (lf 1613893) (lf 1613893)) (lf 13355992207350703931434) (lf 92369177608216))) (node (node (node (lf 24740957921293) (lf 8855256896282189807644) (lf 24740957921293) (lf 24740957921293)) (node (lf 2751782921) (lf 9150566962934502342742) (lf 2751782921) (lf 2751782921)) (lf 1695943) (lf 1007677)) (node (node (lf 117110136283283) (lf 8264952087519248678956) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243499) (lf 8191102041038283653128) (lf 4228243499) (lf 4228243499)) (lf 123709622509781) (lf 3506491)) (node (node (lf 102815008792731) (lf 8634031088580233429044) (lf 102815008792731) (lf 102815008792731)) (node (lf 434201) (lf 7010528447911373914144) (lf 434201) (lf 434201)) (lf 15101305049) (lf 3424633)) (node (node (lf 1008894837821505688) (lf 8855446061760190873654) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 125908377247941) (lf 15906676909) (lf 8633895965198249279512))))))
set_option maxRecDepth 524288 in
private def p22479 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1022041c075010510fe03d843e880f0144203440f80a2103a206c05108190956027825484b3013c12c4253809e094a12bc04f04ad049e0268126824301340904123809a048a092c04d0249047e026811e86af196c1ab44bd8cb212f225dc659097512e632c84b8856701e4159444180f611021c6c67d071914b633d852c8a5719ec295438f8cfa0e3a25bc659096d1d961d08bf28b3b195c2ce45978cae165a2ccc6570b311cd63c087348e9f1e043a747498f1e1e2a366c78f0d991c3e3c387668e1b1c3c38647018e1e1c0237cc70f0df11b4e38786d28e8f1d243a3473d8e921cf2396c7490e591c8e3a487228da31d24368475f8eea1d92390c7750e411d463ba87508d371e6434d47578f321d7a384c7990ead12b638484ac8ed71c243b7475d8e121d723a0c7410ed91d6e3a0875a8e7f1dac39f47118f121c4236bc7890dad1a0e3cb86828f1b1e54341478b8f1a1a0a3bcc78b0d051dde3c986828e4b1e4434146538ef2194a34dc7770ca512b639284ac802b1a6c00a4cc9809e3322630c0e1009a318264ac0571929327e33d8c9e80e7014c0394c25808a3092133c05704cd09be02b826e84d7015c135426980ae09a2136c05704d904d602a81348277015409d413d80aa04f209cc055027104de02a813697f3015c5fc4ca98636322a377c7750ddd328e02a81d102c204d2650c50b0ce11c1e0e2804f06ca32822a9c553024e1b0438383b28aa7154c65183b2989f15ec0ff442180b210823bdc27b0ef51c1e3a087068ef7030c65446e186c61b8236ec303038a0e2c62783b30dba1dec3814c278076309a362c7870d89337621a816e99b7009c2014cd981ca00aa66bc1d10171335609784e29543106c27146b593ea0de455040a38d6a028a669c0d919a311fc05c4ccf81b2333624080b88d7b123405c46b381a202e2357c04b0146012c35786b30f0e1dec35086bd00ba047c138835d04cd332e38986a098d731ac0514cc985fa313a663c0d91985331638a871f8f121c7a661c3090171330602580a30d5e1e1c3508061000a093265fc043011d32f606c8cb898db028c636812099770dac1e04cb980ae0c2c05c4cb3838a01dc6594cb78082025265ac3650dc132ce0708365190132c624d80b8995f11f422b4cad862a0b1235cc6b9014532ae025814302411a5e025869680cb012c032424d849a094a654c1490dc1328e65180a2994f050c060827b05ee1b82652c5a90c45017e025805e98eb012c019805e98b3029c05986090c4a0cf2370c04b18ea1d043708251001e001462c4c7580961aa43608c7498d731ac12b4ca38d6a1c163b587048dd71d04375471d8e121c72358c6b101451ab635286ac9943038408f42af87160aba64fc4ab0aa214aa64ec5511555312602b8c48993701e41574c9986160cd264bc21506220b1264ac30b04cd324e341877d0f1e1e32648c41b09cd1a7e34f872c98930c2c62447398f1e1ce2647cc6f0dd11dfe3c0877e8d6f1adc05147278f1e1c9a646c46b012101ce067816100e5322e24180b89913123c2b34699818e1a62372c7870dc9321e2bc84e2990b08342d8825899071dec36e46a58ef61a92640c04d014631b409346fb8f321bea63fc0d70b0e080a378c6f10649301e3298683180e1dda629c5990ca6314c3a54c7984520a82373c7890dcd31ae63586dc98cf013c63c46d98086024234cc03701191a5636c86e10d2a1a64350871b18cd1c5e35980a28d2f028c35786b30d2a1a5c350871718cf319c0304c7d8ef61c5a63dc6e10e821c6a63cc20d04a531de1ea84d7081d31d602e8003023d31ce0e983bc98e311f405c4c6998d2028a637c77b0d7931b635e8c6b8ef61aca634c6b5183a047a633c00708111aee3c386ba98cb013401880c10286312e02e80a318961a82631c1d90779315662a86d898c3070c08f4c5f8f0e1b6262ec05300e51b1e3c486c6988f029c62347138f0e1c4a62dc30d07791afe35f876b0dbd316608f805d18af1aec62ac7870d41314e3cc877698a31a6437047618f1e1d82126c6e101461a6435b4247848e006c1264c4f841a0942626c0e9031d1bc605186f118971e1c3574c49841e099a3b9c62b0d3b1a743b94c4781520ef21ddc01d005209121dcc3bb01660ee2622c3f31887151c2624c418a2a19c234fc69f0f0930fe0bc819a987b142c33a4c398d0615cc61c878c98771a343384c398f1e1d1261bc505186b152408284c698671b3c394c7810e511cde3cc87368e631e643984c31872a0d3c15f46f58f021bd2617c66709e6047426c4c2d86260af2615c311057d30a62cf86890989309e02980d1053a01ca612c35901ce044a2c5c3db0b15308e24283db08ad19de34786769843029c0558566983f1c6460ec76b0d7d306e058802a9833195c2ce8c178d061d3c3c08790840b123c05c41ff840a029c0ff451b8a3619da60ac0b30401304e06a833a98230c3c310458b890a11422c1c58b0b061a2a606c2390b4d15961ec8c0c8ac3159405a8560981f12042b34c0d88c6302e23e84509813152c34545298cf610ec29486830e6e301e3cc878a980b085415e4c038efa1d363c7874c98031a0c37787750f252ffe24984a101712ff61cb83a311192fee33e83ad072e0e325fcc215062209ba5fbc67b0aa212ac2944bf586f20e144714bf386460b5a337c6550cdd) (q (ReplayFast.packedGroup 6 0x2eac3d487430aeb1eac3e087b50f722bcc25381e50ae92bfe02b805500a62bfc0a48b60975702c4057805900ae16a43108b91175a2eac2d58bae97232e445f385ad17d12e462d785b117e12df6290879c8f5302bc056805700aa0db41a483bc8e6307b43d445758aea1cc46174afb80ae014c5be8afb05062e426f7c5ff047e16923a1c05900ae16ea398c7310e8537b607a8c529bd70a6c62e801b04cd37a62f185b69bcf0bdc12646e182921b8234ac69504a537961a482c49bc715040db4de18412377e18282529bbb045c08985490989376e30a85b699770c5c65d4623815602a4311445187b211426ecc21704cd375e293817c9bab073418383b29ba7070c07081269ba30bf412c4dcf87060dfc4674d778a0e35dc5ff4801870e20026e6c7770ebe176237fc6ff0e7a14aa39dc75f0e751ff63fe85c10ff530ce04083a91865372e32e866e995732ac21b4dc98a2a31126e3c58f0b2d37160e98d7289671944259859a88c30ea42304dc38d1206cc0d8803f01213706391875288c302043bb872108c12fce5f9845a9b7f18142c885d89b7b0fac1fe802a9867068461984ba99b7006466d4d079a0e01826ddc071055136e63328591180d2d6e2c68657180d2bce08e8b5b02a62bca6dbcd750ae1194e3298db58e5a12da6d9c517098d36c6038850d083610da6d7c07102e536b607781b4973311d430487410d6d2cce16882c916652cb659682cd173136ae2c785989b5312a425c4da78b1e0ab421d85de8e5f1be43974da58eee1a7431447738ee61dda6d1c7770ea2165a6ccc75f0bb534962388d249a6734cc2ed4b778cfa0e6c6cc41998eee1a7431641938332064c5a68197165506660cc8b768d3f1a7c25c4da19a6e1c925a4cd57096d2c9632a866f0efa1d343a4864d0b3106665a481991649064e0c981951629367e188821504d1367662b811e9933035414b8c989b370c2c107829704d1366615687790df60e326cbc07905ea1ada662c47107aa103c66284409b2b15ec2b44d9381b212926c8c5b10819363e0708c6c9b1b114c22b853f0a69362e18181cd0e2d09d613a820904493626083835a8297052c0924d8781aa074c05c4d8581aa075405c4d8386120b7c6c0c211057935fe067803b18b935f6209802a9aef01546bb4d7b8b1e166a6bccb1d02962c1a6bbc05909c91bb63b586ec8d5b16d4137443f8bae10fa041c6ad010535d63a3878c9ae70c4c05c4d719846162c2f985e681bb03740708b0898db01346364d6f84160b4464d4d6d85ea082c16482b09ad711e42d584089ad3075c074813c93430c2c14d8338867f032c0484337867e02a419b48cd8a96022c0db45c9919a268446785c9134526862e685c7119123364d788cd0b9626824b3c39f12cd221e1d1888696bf0d845af4d678b1a1662629c4a709d612e2384c7090e951a06340867f0b1a314a6b2c5430989358e34686729ac317bc3454d5f819a12923b1c74f0ec53576346868a9ab71ddc34e862e9ab303340484d578e5a1e326aac53d098d354e393874d0b2e194425b45dd8ef21d5c2ee4d5187f213226a7c3f90999353611c835a9a9701c40ba4d498eee1d7c2ef4d478a2213126a2c7290df9350e2a08d3a9a8304c428684e09a7f1d142b74d3d826214142704d3b830a14d269cc3f9185134de39484b89a6b1b4c3414d338eae1de20fbc4f7097203bc0db81e50aed07c60fb81f1017134c621184c49927324c3374d2f80f601e46944d2d821e0d6a695c1eb033934a62c785de98fb013c38d8c7d18a21c5c00582529a4f14fc29b4cf981ae33e2692c3d51a47102466580609a43075406b8ccc8eeb013426b8775183e049a68fc03301860a4c0304d1d8a8a06da68dc037011d346618786390906187268bc55d0a6534560eb80e90315344e300846c9a230d8408f4d0f81da0d0c0c546778cee0802686c1c906ca047a685c53b0aae14ca374c2fd041a0e2c1b286e89a1315243454d0798aa094a383c3650e0e1afc1284d058062018a647cc8f05651ba637482b29a07122c2104d0180aa077405c4cd798be335a67fc1df026933f62f985ea99af0d7c664463d80aa335a31dc63d0c761a2a67dc52502f933e62be820099ef0e2c0e2817a99eb0ef41a483be99e70c340f08cce840b07841024cf181ce0452677c5eb0c3d33b62808c4499d70f3c203460d8c1a02e2674c0e3027932a60ee80551951339e009840899cb0d7412b4ce385ee16b43138606840b0c6c1024ce186c631821f1c2530db61b8c388871d0eba0f8c20584ed0ba1337e26b812699a70f5c2104cb3899e16a421042138426092a3cbcc510d520192374c7970dd132ae23f8420994f038c09a4c8d8e1a1a0a642c31b0d7931de0668c8c98d717d41764c6580ba315c6304c598f1a1d1c2b74bf38e461e323ccc57d04051e5e6418cc88f2b050c630479384ae1e4663d84088d5f015c3574553839a154a3c7c47b18b10936027824c8f17013c635469580a21a523c4c1bd18c91b7602786dc855f01e4157455588f615523c3c30319651e060288c848eeb11cc63b476f80b2334a3b6c1bd19551d9e0de8ca680c3012c030405d80960172031c04b00c5177633c85dc8bbf19e42ef45db8cf2176a2ecc6790bb1166e32b859a82f701dc0bd4251809e0942158c079056105f603b817c88170144205440980a2) (ReplayFast.packedGroup 6 0x8d417546d38cf219641d181eb0dee1b4c4d946f787020d3c1a483510f421bda386c2410932350c21c870d10d22ad41c0899690d3196433c88691552228452983a314d921a64ca838110d126561d183810cf219644ca8a6d12d51c363868e5491530e044d6470d8cb2090424c8d43087219e473c870d10e222a444983e1073e1e343bb87230ea234da386c6790cb20e8c0f58e7b0da71a0c07b870d0da6387c0d0817700fa0e5417683ab1c9539ee33c8659134625cc536c78d0eee0f84391875108be29b46bd4e799a8639e41c088729cf313dc32c8e3983d60e8c71c4e4b863e0f3271cc6790aed389e39684bc9a6f37c422f8a6d843601f4177495b8702256a465c385119608d44bfc32f08b70aa415cc85905e1090622d82b9093209040138e08848316842cf824107b2306c22946918d2214ec34546f79b7a167a0c4c1890a69177637b86f90e5a1a0c32784ba88b725fc15584991cea350c21c845b10ce17745a68a788bbb196c5378e4b14da1774390c6030b6d116e4bf839f12fe12646a184391c4e116c2748c3a88b70aac69b8b4d11622d3407b8a5d07c212f4395872108b534de56082ab115619e432d80f71a6d355e6ab84bc9c4f25fc21c82ab1c7125fe1558d430872389c4bf4e7787c22b92713ce27135939d61ed848508a539ce1c288d09caf268c72b8b4d135539c61b789e091db0df4476495f86de2202467c8cf06ea257a72fce5f130921361be884c9cdf19e42c78e6d982e16626e6c6790b1e373251eca3d115e05e454e4e6b83d6079c4144e698cc227ba733c74f1af5384601581131c21336626284c707b23362436c39f10d939961bc89f89a7f195432b89a28e731ce469f48c3870a230a706c37d11e9254e1bf8846929f0de44a7486386f2254a3c2c0d703de02e20fbc54b0efa1e14393874703ed1cee1cf88628c8b1cb43a94643865e0a82296ce0d0c8619142ef873b0a5938363bc8d490e6e3832731c3d90b3d38c61cf8e3090d70e8c4354e61873e395a72fc38114f9397628484de9cb70fd42cf495586f2255272cc5c70c55395e1d188709cab38d44d64d379a9234dc3924e538912187a69bc6511a6d394639684ba9c9f16342df8da29c9b08d42d34e4b8b223522713c6591c62389a724c0f701ea1f52723c351005539161c08aba918f231c1c2899a9c73196c71a839f1c71390e0f58db691930e144644849870a21224bfc86712fd2bb657681729c831e841c08e3f86de1eb2646c39f191a0f3271ec66f0cbe263a680cd0102dd38ee1b78a149c7338747194e3786f221f271ac381159921be1d1886e9c670e045624e31874621ca717c6550cb2260a6a4c6791a9138b627486749c5707ac2bb4e299a6a387a713ce1d134938963b185989c471df43374867873e0e8c433497f92f625fc5a6c6571c3921b61d1886c96972d2c1e18b4c9c4310a42de495b86f2256a4aec95d06f226ba408c4f11021387e0f5819a9c3b19e42c78d489c370c5430f49638cfa19e44b14e1989ee13ac4c647a18f460de43d0486387460e5c4314e1786f225822eec6790bb9363e33c89ac966712246c746e184fe1b82596cb331659362e0278d8a8eeb072c3ba470786061c1a3bdc2f70ef5136e32f84da987f0e7461f4deb861637aa6ebc1c71bad373e1c38dce84eb00c413a4d9188f236426c3c30d1b0d36560ea8d949a23072468842af85fe0aba2aac1cd0aa91e0618087809a8f150c6a34d3b8a7a34ea6bac1db1ae932ee0ee8cba934303444d04e158b7e359a356c3190d5933e60ea8cf88a371a3c28d4c0586223012709c4531c230f642654e0f8b621a52706c6510a59382e00e8e0988fa114a703c6891a7538167028091012a02ac69d84549c0b00fc2654e038eee1c8422e4c018646300416c4e018a0213126ffc515098937f628684e49bf70c2c136426b841e09aa6fcc5f10b411eae1b187aa95ff050c57f4c49852e3122674c3cf08152bb609d8ce902e91a5657686949bef05240314273841209cc1284df583c2159a6e8c20d1ba137ce0228118910f0e5c443489d913a0e745144df187c235ea26dc4ed094e136a6efc543098d295e53983e114ad020e01780829a37028404f82510d7e049242cc0c71a35057601c80e302ba045242bc85510b20f8442b4373900a1fc41b988469b1f178c6c64c2b842a30aa041c0bd010601726bac4870a62159a5a3c5f3088e179219ac0d503f6080c19a833d0a8a1a445b0461b841e09ba30cc619016e186a575caeb02922d1a535c4ef09e613d45354d23873e301a633c5b11bbd30be2a384ca97f712a425b45779aea15da2c2c5790a4a158a2bfc57f0b0a1a2a5f4c1cb17cf135c0904baf8a92131a5d6c3650ecd2eae1568bfa972308341264b7d85fa319a5b0c5fb0d152d0e2c6859695ff0c0c65a4afb8386363a579c0ad014a04fc101879e95db004c0028d2295cf17dc2cf479f80aa014c3cf4ae5894e12da3e0c0b1015a016402a84e30ad1093e12786748f730534576479f8aea1e7c0a787b5828a2b923cfc0550aea014c398caed02822b9a2bac15302a205245a1424f8f6a2df428a80ad0162142c2b48aff09d2016402b80530f521d0c2ba8b910c720a9c3dc879f049e1cc457d47b9827e02b405282028aeb02b4058856900aa014c2ba47b596fa02b4058850b0ad21454274805500a6))) (q (ReplayFast.packedGroup 6 0x14dc24389a30ad238041ff83d908a5140e62083f907021524568856f154a140c5408577104e13cc54f86790cb624e41d289048aef1524367456f8a9233642a4856f074a251c4a5892b0a0610ec39c89348adf19ec32d85490f1a1d1c2b7867b0cb634d42cf86850ce62a5c61b857703da211a69ac67b0ef21cdc2a4855117ee327c6db843b02ee07940d881ed020a203a2b7cacd0a062a4c2a8856e8e73154439c8bf69a571a143384cd989d21312649c549020a145c2664c4187f20e0455d88ed0b3d2d3628a8674964f146433a4ad18bfa167a281c503098929761c086f6934702cc0f08c3092db17f472d496b8bfa30220cdc2ab03351b3e28c86ce92bf19ec54f42db8cb61c943bb86f50dde0d5c16d807d1b59240e2908674920319ec52e48ff81022b42462c223183107a60f48db6916304d427346cf820a1332011cd6300451a362748d54848322843674023804626b471a80238482008c3468c4091431bd41ab485d877e30c2391c2231295008e01188b08ddb0e14462449d8742240a117c90b133a1fc41d08904833f1954649419b87560e52011c2410a7a14d40bb81891a76066c0cf849d004626cc37688b50cb60e9c55d86791a6a08ba376c65b0cf20e7c52f878d0da22aec4a588b50d230204695449d833e26cc120819f033634ec1cf88b50a7a0ffc265849d0cb603bc29a81770cf238a455d445f845a16820cfc499033e0e04376419f8702067a22ec65d14b1067e120853d1a76062429a80230caa066c0bb867908720e8c3c686d10e4611740cf8d2b12ea0204485445d933a08be1d185f71c3e03bc2658e1308020f6460d819d845e16820cdc499033a090469d86910a7a062429a845f03360e7c32d867900461174450885d04461c943a78d7b07be131427485170aee07b43e9445d848214f469d81890a6a008c0ce858f0d22117c0cd843911fe24ec5298223010211741ef8e05098a132c28b81ff105e044c0f38dc1164d23fe29e853502ee380a0cec45f1589066e0bb8679087234fc484884f11fe127443889a31a7e19e44cd87250f1a395c0f5874f0da2066c0ce80ef05a2132c1ef8d7a91ff21c40bb802312e6266c040878d0da234aa22fc38108be1bb61208d3b10e5117e34882411a7614f429a818907121264427865502ee19e4312843900461c943c6877f0e9e1b44391819f1a56387c48080ef1b9a2d3426384cb1c260c0427483df08de1b4c6bd86090dda35ba011c47d08a600a4011801d1c22144c66c419f91fe25ac040845f033e0f7c07784ca920325b404089008d2317ec120853d0d2214d40bb8d3b1b6a37ac29e83490dee257c701c6790cb60e7c3c686d11c3e03bc07884c70a2e211a6f5c3811b69370629e8049008a132a6dac5dd136534de19782f09693371c554cdb50ea529fe25484a714fd213e1d183a1109d29e61f088fc94db0e1c3f84a5d895223f2524c3e11aa5291e1d0878c9403246449a811d0fcd267e04081a092e313dc4fc48c781e61fc2120c2411163126442fc47d08a917761a48e168483177453c82411c0e177442f8898912b135c58f485f912a217c1d386790cb609042ee84391162231c2fc8a4711db1a1433948b18bf624c244ac38110bf17744c2484d81a237aa3d0c67911d9177612084391c0e213445885f90bee17ec56087a1128e29741d380f70bb91e866c787a0909b10e433c897110be0e9442688ed048217dc70388ab109a25c444a885e932f1d6c38d489581020e9433c86590872380a426c2411c0e21342fc8894909b25c442f82410bf217dc2fd80f7074a21324bdce270ea5217e1208e0712e217ec4bd899710be0f841d386790cb210e45f949978bf217ec495497b8bee17ec4a0497192e209042fd890a92e310e412085f90bee0e8433c897511da26924b4c3811101253e1bf881a920b07b42bb48fd8cb22d22465c13109c1090624c824090af0ccc19580b88adb106c26f445d88be37042cd42419a8615b444c856d14f2253c2b682410872215c32d845c90af19e447e896912f60ea404086571c0521561c0898488bb19e41d3878d0e46292422e89308adb350c2b688b1129e09046a1856d10e621541d286790872225447688aa90ab196421c885510ae0e7c46548ed87c219643c687251c3a1c8c3a7845f05a237c22b6c94f048223b42b680f7074e251c52e8ac10bbb196411183e10bba0d5a2b6c4391b1e24141d4894f0ad923b64a788ed048225c432c8679074e1e3439180f70872213422ec08108b9213632c86790d061be44268a5492e30e9c21c892b128219644b8499589da13dc541497187c2232a476c8ed129f398c70448ed848210e432c89a512ea0f8446583a91215232e33c8bf2918f020470148698e9e37c23b1c7631be12136495822306ad212624480b88f4324141d4856d8cb224144cf897107c202043c6872308bd14be020808e848312646a182410ada35742978395069e0d243d08849077d1e8605380b508a600741ec808f05da0bbc197859f04911c363868e7113051c361c0894e8adb15b472f46f786de2802369c5c11b9515b6348856d04821c3437b88c7070223b22b6c4990ada1c343698acd0702350c46546d38482350c2b6870d0da61e82424c0a9016e0ca422982ed003a023a3d0c6f70f42213443847a18dee0e0442446d384821b4c38646f7865e) (q (ReplayFast.packedGroup 6 0x24162a08532919f015405683bd06d923164608905119d23061c088c0874b0e944624c4186f22012618c4e319fe137a50cc66114311fbe1a7874886e719a41c3837288730aac21c47238e4626ca2efcdcf0fdd10e621c85de983702a405383be8bb3163c2ec4c038702242a600c38113612fee1bc89e297e70f8452f4a839c7e1e8a4d5cc1b0ef1268e1bb881a8d1f125c03e451f8d1e147c33842cb8b7e18141654953905213d4541481f89e213f440f494f8682251e1c089a492730de45064937820a36ca03ec07d06920d0c3f4493584ba16ea495c4f51061241e1f684ca91db01c4152486992a626ca431c3a1126d21761158237005520de13184150b7520761c089928fd30e0470b47c186f2285203ec07d06860d243d0c9b306de286a39ec3e112f637c237bc3790aef0e044ab455d8dee266a294c38110c5126e0388436859f0f846f8864517f50b2e32b82cb0e921de473787710eae18ac164818485970b2c3b8874d0ec236ac167818488db195c33c886887ef19bc6018daa86a313ec276881c82b70e1c3fb407d869201f41a18a0306de267207ac85d157102260bb81b080fb30f40ad80f500fa02241a88a99068629545608a8d134a12ac2a8865b0a510d4607a8089074225021a7c39f0fd1066e2558c40811301f40ad895f0686066c61e8657011224ac4a38935069e242a044c351011226ac4d640898cae0e843bc873708762fdc5f987a1131e0f7c532857701110d464ba836f0692274a0cdc15b1206066a1a7c4ab0aa20e7c29442d3906e0dfc4d242cb8b1e18ac16582d31c4a061216ec94f130901f661e807c8337209c1a1837f132501f603e817702b6257c07a819b12822a3454c83a1193e1cf43c6865b0686269216dc39f120d066e481815b12be0d0c3e0808986de0dfc1a4880480fb01f407a8343134a0dbc1a48a0c80fb195c04483430a96126c0ad895f03360e7c03e83ab06920e5415582dd04460b6a16ec65712be246449a89390956199c691858f128d01f62a5849b06920e7c4af836f0cae286448c832304461ddc64686ef03ca0b7403e81b28337257c3f489ad1362242c4c7832311da1d24396870b069e06d40d8807d03ca30040cd83cc869f03bc0828c53130902260ad834306a2152c2ae834f0a96311408b801d01120fdc695846c8f831fc44c784f30f8115760d8855d19b11f0632b88b70fd227dc3f8434f8a961454650834f0abb02cc0e98c30893717e46ae41858b1e176a0adc541030a126c3e08d430a16157429b8e7508a6138c013801d07b238241a18ddd02b635640d947c18a8206146a18537134637fa24dc541030a126c2908d991a861f0469384451a69305e33c8c171b8d36660808089036930061d08c00893715040c283431b92350c4d18351069e126c1014cb18eee163c6cc4ca18a9631fc1a74a9d892232c235ec0590d7921a64348724948f0f846f5450f8cae39ba243c4e109c6122c2b3434f836206cc01f8116845f0c646ec40f5868603d44b6834f030a15041178d4313460d4429b848708a615a400e8e09022e143c33a48ed8cf2291a07ac0f5068623b44d640f581ea23b41a1899281eb03d44768343133903d64b68a9d068603d254ec8ed045e2a741a18984953b23b432c84a906861fa43d289750a5222dc6508685153936e611c85a299eb0c8c3b94c1b8e6e14aa4fbc1ed1b6d23b61a988ec9213382402181b491db0d3c4848d430a9e093c4764909873e24241a789ab069225b44fb865b12be1e3439e8c1b08762fcc5fb83df0b3e1a14650836f13dd306e1b789d293ef0dbc4fb49ab869238ea4c8c3230c5525ae1fe85a292130dbc1a48a0291db23b454e485d8c0a2ac21a7c22f13220d3c484899b1c5e0e8442e434f935608bc07a818512d60d3c4c885411a86153c71786930d16306c0f287e91b1e261427b8db69837268c6e180a919ea30c24d5c99d13230e041cf8e450cb621764b580f5069e350c2ee85410d261a2c0c289a30a9e0d2461c81e51b8602a442e45dd8cf22b321a7c1850a822b9c1fe83eb069e0d4460d84530a6d03d607a8993045e03d42ee898312d625cc4cd89911c5e12a44d5843b12121e8c1d087790eee14a43ab869d0aa226346dc89af1b7e0c8c4d3862d08361c822eec0f50bb936e62fb8a9d8b3e0d3c1a88dbc81eb25ac1c08aa5073e2a7470e80f5159a13a4254865b157613ac1a48a5f0a52153c54b8db9143503d670e865b153a1e3439684a9097203d439e8acd15760d2452f843b0a522fdc2a78a971436211c2868db99b7215b45644e1d845e29f2708c5f70b4138260d881b501920242703c64b11f9257e33c895e9c0b0e7c1d0890891830de41c288c09c07198432e89dc8fbb0df43ee4e01890215a26ffc4870ad137ae25388fc92d725ac24c86929b6b198432e8a10845f0fe411748fb874223ea6d6c5910c0a176a4c8c67b0cf226426b7c5bb0b6e098430f422f845e15246ff48b7932615444c7422f8a92380411747e98742242a281c3a1116d08be69f81050a06043c4d9822f0fd22672117cd8f1366195411749078742241a3f4c4fd09e21fa269fc549099534ee6b4816a9a6b0d3c7234cd9836206d40648202953b19ec33c8a9c98831544294490586de0df4472446d995e11b239cc309057d1b3e11d85a28adf197c33089e48a0715242818d3b030a) (ReplayFast.packedGroup 6 0x1ee60ac87b89263252c49e84f71261186e30d82a89d771ff44014eb9918e206a75bc12f02e137662a08dd885670e2c1594eb5879e35aa759c04702313306182828319813ac660e8eaf8d4e018a3c4c47b0f1138ae1d18e2a9c93182c2dc4a258022101a463ce49118e21ca101c1d5040527be4f183ad14491cc651483ad13dd15d62f78e350c1e18fa0a7c575029e1cc2756c1eb187d169e1fa85a69d57129c27684b89d3b12a407984b89b9b195c6e64e4783d63a747234b7584c60a9a594cb29032e2dd2754c5d30eba1b8a753cb0d0b2a2c5a37ec6030df93a9613185ba9d4708c46a1412b81fa04ac28281709d43009c69386e90a65032e065808e9d3f08c41754e9d87521d2274dc50d1a953a661f08dc69073086c15447eb870e0e043f544ad8b8220e200ac4ad002929a653480b8997f332c031446b88d632fa74bc26f053d368e2c68da29aef0de443f4a698ab235da40bca6909fa205a415c4f709f620aa74ac135004a09ba749c319054d3a46195825f054d3a3e18c80b89d1b184c72547dd8fba20c2314c6050c511e7e18f879e85af0e6c16b4d539aa6388a745c03f012917fe2ff823f0b413a2611a8e878bfe1682742c54707fe1312741c511080539fe34481b2914b171c4524e278262138a063c68905d900de01b80c68b4f17f42d34e1b8c161792707c35f1c1d1f4e18a8e4a8f971f4c1bc87ca9c1f0c0c12b4c7b84ae31ec67447938b5e0c0c3c94ded926a1eec0154ddf88f2383a6ccc0bd00c1357e2a384cc99bf171c60b4791962e2c3c58c847904120f3c3c84bc5879e083423c8790850f00c41434ba585260192578c14502a6055c5784b9d84320af2143c28700b91ed62888dde8dd3076c0c5414f829e07942ba87b484932c545838b09161e1ba458842458076092412285ff0b3d2e565ca85af173a16545e24b95972a16545d24c0f83be303a651cca3003201ca66cc2150622099a666ccd903a206c2074c0e91c4d32c624283db08412bce2d68de10dc61d742e74aeb98fa1024006c00d00260932451caeb1146079c4184aeb83da07ac3ea4a838892349a4a6c0e302711f0e1bc838112991efe09881728f7b042c1ad47bb883e16ea3dbc5c70f67195c59286490c8e39b23d6c10b0a2e13223d2c44f0a651e8e5fc82a08f3f163c3a8875f1cfe16623cdc0491c3d1d162338d5e8dfb195c65845718532083c133437188ee33aa160c0d300a60784666424f88e20f5420341fd8bca0b020d1c1c30241045e0e58cde8163178c70d40af8186018202fc6a700bd005e74281a3015e1eec058801f002e14542908116816302bc3dd81a315e614843cd40af8f4a02bc1b887a3015e068c3a280b1015a15a412787bf0f621f0c09f80ad014a1e7c0fe85410ae21bf43948ded0a2a1eda3d1c0af027e068c00f8017022e14543e347458f461ea41b887ac8ae3015c02a836d07560d2429a87b302ee3a0a057c79d0ae22a0c1a480ae8ae314840d1c7c300aa014c0d181710ae21e742798aea8ae30154029817115e61e6a0d1c1a30f4a3a1c05680a500aa014c74441a38f7a03bc05880ad0ad21f0c02a8053003e005c6cc87b70232045c62987270e8a05cc0f281a3035615c429a87be9d13041410081729d0f0dfc3ce4e8587021e9264fc179193d2d865b0807c926f152449b4e8387320e3a740c5171aa91a7e34f866e9cff061410d82ab05d539f604782f09cf70c5410c8de49cf316d46df4e73868209223bdc3630ef52cbe2f78b2e8a97022c2a5484f873e213a59ac53b166938ee2a08e3a833b17fc0ce4e718a7a13122a9c04d0aa51e3e183878e9cdf195c6db4b9980f62e62634c04d18d11e462d8879118cd2bee03b8afa9cc7195c3a44e5f8cb20e5c6ab4e5b865e08c41544e578b3e117c6de4e55868e04f2725c0d7191539061d0832307992e0e03881310a1a05c2367c34d06961d0c41b8dbd0d9e233a55bc0b3016a187a54fca93156e154454f40c7818e0242057c0af1c8129765c18bbf07962e1a4aaca5d12a9345e2a08d169c8f1c2c1e64d3b9a7606ba722c1e10779345e48285371a2e076c05c4c77880231da5d8c60b0c260b123ebc1cf031d0ca617782f106520b122efc5df07021f5a5cdcb7715212e5e1218db285af0ab416b48f9872e23e259ac5570a6928fe33e8679147d28b633d867d14592cc61f884ca965f182c2f342d585aa2ec459a82d117350b5659782c905aa2cc2597cb2f059a2e5a71fc103040538ee0c185349c6b0c2418785e69c5f0c2415e4e2783ae04da575caeb02a205045784e2583ae03a409a4e1f87b200aa158c5d70561387632d8e2e9c2f040c0b84dff9bfe14da6e4cdc91295383626b8afa9be3290c1d68a1a9bd70e141c387de9bbb0e141bc88e69bb3060429a4dcf87ae36ca461c3811185372656682ad1485370e2f5860f057931de1f88db2919f0d2c6e140af80ae02bc4674043808631da094c12902d9370e1a6802a9b7f0c6413446ed87021bb26d9c347068a00aa3dfc7c30f7e15443de4d998f6e13ac3de4c8d991a0e047064d5d82620db26a1c10306b521a64348a6d870229b2695cdb50cdd2e0e1e183c51705348e1d6880a9a270dfc46847dd904e154441245df8bbe373c3ee47d79b9e0e143eb47d9870e0de41c287d899ff0e1c4024ca1815602d41014c8d9ce626ca2a5c54b1a25)))) (q (q (ReplayFast.packedGroup 6 0x346c36086c30eb61c7419b8d6b0b5236fc591416980162c84138828b05222c34589803b041e312464c8e7305ce10c42cf40cf8536338a005c33d001605a41388b0f1642033c0298431162e120c2158b19079e09e45888dc5062a2c54690863d163e2c1c23b83650f2509e6005848302d209c4067805304f20c3c4cb8b1284f32c3c10682fd0556120c7258d210c7a074c0e78b07163e2c54584824909a60d9435f85d51949002e2188b21161e2c8c2d6830502d209c41f18435163a2a2c14e8b130cda174c3ac8c5f0e1e383c1298279162a002c2ea8c2c87c72c8458785ad02d209c43138b13053a2c347538de10dc61d7419b833d886a2c7219bc66d0ba105a65878b21019e0cf459183e3162605a46138c5d161a00f413b842b0f2105a61f18b13164216b4182816902c22c7458382810cda0d8c12b86e30eba10c42d68b170ba617443128ea7066e0b7c2158b11178a2c621f1cb210b5a0c1413e8627086a2c741f18161160e19b41b18ea904ad0f8e1f18b191642189c13e8d7f084e2a2e5868ea715e50cf6587833d16260f8c58c848d132f033c0298ceb01720c6c51243e3964209f421a8b1d05ee16bc2188b1707c6058458384d506c631ea1f1cb2104fa10d458e8431162e0f3c2d782f7019e31746bf802d161a3a9c10483e2867b0c3c067863906791dae5908e8f019e265c62e8169163a01cc583831703a6014c6b6866d01722c6423784d51a4210c43b58b1f1bfa1c640e58c1d1a360d742b88ea70b4619d45454997862e074c067805304e20a6c5898b211ada02e458c848300a62c8c2d586271a4210d423e8b1f163a2c6c33684d1049e265c2e94e8f862e074c029803b007a2c5c747827105362c4c5908d6d16320f3c2e7ce4b1646189c2e74e8f862e006c133836b160e0d7413485a900a6033c0e980b908de00f458b8d6d16320f3c2048d210e3210d458f8c1d163a072c68d4d6d80a6033c0e9831719a1346e26a814d024933ae0e98a2499c70f0c5894c858b5e16b458c8c85164509e60628b0b04f2026405d805316fa095c588835f06c62c545838dc5195211fc591824d1631334e1e38b0a99970bcc185830d161e2c5410683650d7f096435f8dd2983706f40df8463960e0dac58a4227844e034c57142278416086c2da8b19164216a405d80ab00620a340308d250d421a8c58d86e501b21b5c58982c91ada089c2ea8ea707b2118c22947d3962a0d7460d4797886a2b8a009c5d505890046008801302421afc12946b38e321c6c60e8c510242003c129457980a61aca13fc3c51629099614a840919960192036c12d00aa04fc1ae846f19d62b8c2bc806d04ca2c6423c8ce316463a3c587426580aa04c4675857900da2b8c04d846f025a04fc1ae82651962334c58d8b17164211d463a80b9052a2c8c3508319062a317c5878cc91621099602a8ceb0af205d4571809b025a04fc1ae827f164611d423d8b1b163e346c6908265161d09fe2d487d30b6a2c445878dd104fe1e5a2bcc46f026204b42148b1908ee15e458f4d1b80b6346c75f8b189a3704b409f835d1a362c54633805501ae338a75fc35d027e04c47628b1f08de04b42148ebf02e93b1604d80a108f611dc5918b19196210ac2d485b508462b8c5878b21162e0a0c63a8c5504ad331e17b82fd1626331c5884ec3890615e62bc85689a3704c4096805508de11dc23c8b1f164608142b4857900d933ae0b08c67162a10ac58c847904e60c6c591406d81ae01b40ba4ce3813602842378479164602e418a830f16222c4c106827b0f2e0942633c3c516152e462d78b20917b00c4692489596222c3458982e905920a2445e42c196160a1e1e58b12850b081444a4123850a048a139c47705822c7a091c273161e053414387190e3a30743558123024a000c04b81c90396017458a8b1f15c60c5c160428784e62c3c0a68b9115c6030c14386a10d76048c0928011013e101a5c8c76b08f211dc5918b1f06320b04512c3c316291dae6758431162d09ce0a682f706c608241398d1b0dbe1b8c60e871d144a048a2e7c5ab1d4e35ac4cb85ce8de70a540314393890a16f2192c079172109365908627057e16c423c8435163a19b42e987590e26317c12642bf84fa2c82126c4090026319a0ddc0970b5a09f45be86e30ed630b42ea85d7163606ec61141c788562c62005c6270b5a09f417b8207001600141068b1106260afc16282c707260c9458486f30d4a01845718ce3163e11ec0e3824c99c70c4c1604c2d99c611e423d8b19163e0164616820d16220c4c6908dae985b189c2d6827d05ee094c76286e30eba174c62f86a107230e1c5d2424d85ee013c12686f1040e08341638b11072230b2660c5ad1a0e33020ddc1b9013e3b1c06b8b0b037607047614ec7890a016431385ad04fa0bdc6b98b1116fa1b8c62f876b0d42181c2ea8e7508c62c5c68f8ec588562b8a761cb1f0a622c22683c0010016341a3bdc77b160d3b060ea848b08363afe2be85689d7b025c0e48b0709ba03a409f816100ca2b8a65acb071af232d274fc3c7162938ce38d86a91ad6001c0304daf87962c2a4b9c39f12e5259e1cb8966934b38cc4d24a6789f613f45334d238bf60cbc74f4b598a1a36ba51cca39075a284257cca0d075a28da48cc919075a249a49ecd231009186e30d826c8f731ee457c814916b1) (q (ReplayFast.packedGroup 6 0x1ec0048b0f0d421a9435d8d8b162a07740ec8b0719c22c2206ec009161e0a0c0678b1f00ca1a8435286bb1b162c540ee81d9160e2c2426980dd034500860048b0f0506033c00781b90852108c0aa8b1700ca00cc35186a90e221d6c0a58b2300420bf417b8b111626178c0708d18804305540048b0f009e06e462580771612075c0ec802082970a0c1828cc081c3106c2d48423162e10a458e8e751846116424b846512da03841088ea70ba226541f240e181660b140c38534807b0864162400f80122c3c141803d1646026c0678b1f08ee2c6400786a100ca10a40aa40cf80122c3c0dc81df03c2075458380cf162900f604d80a100122c3c0dc847b076a2c7c0ef81e1004332d458a400f98be1b1435d80a100122c3c01085a916fa094c12b8b11040e003c01e8b0706ca2c540e981e116162c7c3b684d305f100f60dc80b50166075c0ef8b09163e11cc58d83db0bc60b1422b838919f5008635d86e50136002458781b9007a2c540108b1f03be075458380cf95fe2c2a01ec1d303ba07640f08b0b160e037458f876d08e6133c6588b1a8043026c0508009161e06e405a854f08e62c6c1ed8429196a075c5848d8d16661754588820d0565002601080091616002c0e883e315c50026004826d02a6008601e86bb00422c5463381d100e60582062c0c501862c2c0058ae2804300f435d80e1001206e40ee81d901a22c1c06e8b19019e048459180210d5904961e583c31616074c58a40d1837207740ec81e1160e03745f38b1e807b0024350803d01a22b8a01ecb21001200f40928b13052e3414586412581862e92070c00901c22b8c092829716262c84061814b0d422e920a5c0e100120494571829716260d740a5412581c22b8c1ae803d161a00c403186a10d76049458a835d0d76319c0b0c1d1039e2c1c6308b0882971aec512812583a607740ec8b0b06e22c1a070c00901a3002c1468b0a8013168c01e8b07024a2c8c07080d100110386005828716150026583803d03722b8c21380e10182002458e816102960a2e60e86a700c904965838217024a0a2c148c14915c50a2e583800b050b051458540e19616074c58a81d5163e073c58480b3042e09a413381250b520d745918c6108f60c1c36080e10e82030c142400995c600f4060814300122c8c092820f161a00c402e86a10d7609fc0dc81d900420374090400995c6050c060803d03720ed406880090002000c0188c69161a0bec180827f16260a2c5884009828600f406880c103720a4402e80091b390a46213804b007a06e406080d118ca312c584830703b22c520b0cb1d09a61aba01ec0b30b9e00f42b88160807b173c01e82e7160d00f62e7811b164200f41488b1282c3058458645cf96420a545714125816609a473c8b1904ce0d742d481b90b9e2c7c23b85a3160e135c09245a383ba07442d146af963e173e0f085ce850f00f414345cf83aa168e13f8b0a824b0494361871d0429055658e8d7902aa0744585442782a62c2c0e883e382922c1a1dac479067b10a458c42858f1e2c4a10ac4d70819033e13880cf03a62c2c10a814304db0a3457140cf962a033c571814915c62c54183827f1616073c0ea8b09163e11ec1368031161a0a5c07080c3162509b60e780dd04e23ac4688421583b22c2403b828d15c609b4142821506790a3614d8286850b078458f847b03b22c2403b80dd037202cc57180c104da38341428b1884db0a3459040d18c060d7405380b304ce3364136820f16222c3403c8301076a08540688ae2876b0d8458a43718f2a2c2219ec20f16190cde2118b1681c3038403b81b906c231a2146c0b5014e02b4571809906020c1c17d8b11162a2c4c6e281dd03b207845858b0701ba2c7c0a1828b161a00c4146805d0d421aec3b68be909a62c6417cc42916390a2e62483b51b050a1603b8afb0d5e134c0198b1d04cb109458b41bb80b202e46b98317061a2c445878b1300f2083464280c30376379a12ec5ab197e103210ac1d303c22c2c3c48b1e81a3097418b801b001631740688b19085a106468040d1880a16da010c2151622083c586802101a216d4113828516310346267802901a22c6426b84d5163e2c740f08ec281a31234210406780ce2c540688b110142026417980d919721dbc241847d16322c8c58d85ab07aa0a2c571826519b2312413888bd161909961b58b0702920992145c29b19b20b9c01e406785f20c1c03340d185ea0c04033cb13164603642418cb8807b002c068829b007a337462e403d964200ec01e85a3007a00ec7538b0d160e002c585829b028a0a2c03387da85cf002c585836b04fd05a60058dae82c30a2c590412396360f54204400b80160cf2039c361160d002e005807305322c342188b1708562c640b4876b162a014c0918b0703a2058413cc0eb0269048e1b0812282d310c4005807304be10ac58c816916420a6414d8b1300a62c5c1e78279160e07442e74279801601cc14c8b0d162e10ac58c80530ed62c541ae8123067901ce590842b163205a421a8b1d00161dac58a866d00e6328c58384d506c2239461e88d880e72c840b48435163a19b421880731d4e19d42d188ee8247072426a8d1b02461b0c589871d06160dc46908b1e80e70d742158b19164205a421a8b1d08622c5c1e7800b0ed62c5401d820f00e639cc58385930392) (ReplayFast.packedGroup 6 0x36c00f80090906392c59080b91616095406986a115c61aec0a1814a80e7000412785b680bf000458c80eb160e01dc0e180db013a320426a8b1d09ae2c7c634813f009a1ac436383c702f62c2c0c88c4e8043000458c80eb160e01dc0e180db013a320426a8b1d09ae2c7c634813f009a1ac43638cf703220f1c6278b0a801f2c54000801f001216dc18c800f08de02e406b80d916163a7c589400f81d600042db8319049e2c1c0e180771632013404e80db014630740398117163e123c1324001801e00040398b14800300040618b0f00420984007835d004e006400f80091a6a0eda010c00f01d62c1c02f8020819f0c341898b131622031413d832480bf003c1ae8025192a33641338b1316220c5c062805f1629030e0758b0706c6003a02fc3ad024d00060758b0701b6009c02f8421099e10a42158ae31af2000404f809b0242315c0674001804e017c2158ae308462c5c019842901d635e45908421099e2c1c06d801f0012047c58f81cb0242000460e80bb01861a9c05c8b1300c60c2c1418b0e823f017c00780eb160e007c004811f162633cc06c8b1519720d94587411f80be10ac5718b2101d62c1c00f8009018a0a4c00081bd03922c2c58a80d7040a06ec5914001804e017c21084cf01d62c1c04e80db023e04840008c6c823f03ac1f1405f801e0d740758b07004a02dc137802186c62c3a007c47f01d6008460e86a708562b8c0078b0f00be2c4c08f8d79084a0a1c58b411f818a2e9459040cf8852108c067405f80120922007c42b15c6008460e86a70d82314404e8177001e2c4c04d805e801f0274007811e819f35e4067411f823e01820bbc27b015e047e0028250804303ac58380210386089a010c0eb160e036c08f8021052103561418d070f150086005842d00422c2a02fc0eb160e036c02f830f06160c341848b23161e2c545888429164216b46e88c5108561b045718d791a19017e0758b07013a036c00f8009017215e405d80d515c62c2c0a181bd023e31a4000cc1d0002017a093c00902ee2c4c0938b0f04930c2c3b7407381d601ca093c0eb160e072403c804d013a0d94093846f091612340518b1f16461c146ea417782ee089e0768b08824f03ac58381c9013a036c0138365024e1c0c1d9412798de320c0938cb31ba105de0758b0703920eac15580db02ee0a2c0be8525050a089c587828d1636308c2ea82bf04910a3606d80eb160e0724145817d013a01e42928285044e2c3c1b28553163e0834013828d0842133c6408dd3087a323a146cec119a50a162458485163e149c58d422780f202740758b07039201341558227014630746cb8741004e00941428b23051a16a46b88b211636189c2eb8606851b03ac58381c9013a036c0138421099e0d846404285863216d41424227804a089c59184751ae22c6a145c6c90d4a108c2158b1715c60a1e68f8b20850b09bc210835d099e374a13ec6cb0dd61b24641820d06ca0abc190825084db0c5c512401388de036c012848d091e122458c8b1f1636149c6eb83d500250966004827d05062c4c2bc8ae2849f007c00480bb19150826673825883b30cd4585415581ae036416040a189022c7a009c4410712004a04ec09d01d62c1a04ec2f3003e00240aa824f164600940ec834d04de185405c826704122c6404e80db014201bc5718149029700245f48121163e133c26a8569163a15ec0a542658012045c08f8127163e133c26a8569163a15ec14240a185e600240aa824f164600940ec834d04de185413382710b52082458c80a10132009c00c86c3183a1c743538409042a103400383d5079e2c7c26784d500c22c6c58b856b0ad22c7457185e10a622a0c74185710b41095606b80d901a62c2c5898ae302862e92127c307162a0bcc004834d077d089e1a686ac84130d340ec82f3004a00243568b2305f61dbc589415583b200240aa8b2305f62c4c0338b2082ab076417980db004a0824246848f09122c6458f8b1b044e09bc1ae8155160e135c08b8c1f049d055601281d905e6089c137836b162a39ec0aa4227804e006400f8d35041216a42448b1b091e2c7c2468b1903b20bcc06d802500120b1458882ff162a0f0465d835d04231dd4583420983b20bcc0138019003e009400480b9040e0b1458882f5162608241138b0d119e3122104c61d066609a2103c01f004e006469a41d9961e007c0e7c305164600242418cc683470c1426b85b10d7d05863b78b1882ab0bfc588414b961606f468887d3023d02be13d80ae828f1234004830f0af104961878c8a81c31b8c62f871d0d421024003806281bb058c63f40d186020ac2067cc75162d00860a38b1c801f0a0c590400980122c3c590828100422c840078ae300122c3c0688b0703ba2c540678e0e81a303440078ae3001600840928b1316420024587811b06c605bc6138b0d0412033c12a40d1801e1e5a010c6e30e3a2c840078ae300122c3c21a842b08622c7458c8b170b5e33a426884d500422c7a067c5af038d00860ef8b06801f2c840048b0f0506003c0608b0b03a2073c0e98b0716122c541b2842702c21c1c60e80051d5d003e0078009161e0a0c0dc8021163216bc5758303162a033c14580d08043109c01040cf83a607745858143160d00860108b1b00f600245878283019e2c7c00780dd163a038463a826481c3))) (q (ReplayFast.packedGroup 6 0x1409f8e9506d62c54012821704d101860058ae30062349423e8b1a80bf0084591800b15c600241828051198602e45888073061a2df458a86df18be1c1439f86a100be2c6423c869480bf002c571806500c204fc019801f162e10946bc4051860a002c5718009016e11bc028869502c101460058ae300020024008805f000a1c6c09f8c5119ca04d2001c00b15c6000c0188b0d18920d741b482108017034c0288b2300a6002400580131625002e0288b2300a6002464580511646002c0518b0a80a32c8402885ab038d0146590842b08620144587809b161a09dc3c8409b88562c6423c8b21013610c458b83cf08121c6c6288051161e034c0298009049a2c4c0508b1105022df2050ccc306120b7c24a833880a302ec3e2842b163211e404d8431162e0f3c204871d01a601440058b0b0012367c58883010186306c35c80c5162632e41858d9b092a09a4050819d0671030e04d8d9f16222c846fd826b16260ba45868289059222fa05dc42b0e410286590809b08623a9c586842b163211e458b83cf08121c5437380d300122c4444a820b19720c2c23e849516360ce416380d0813710ac0b48b130012002c585809b0af20c3413f409b963209c40b48b13053a2c3414d8b0f00122c8402980a100262c8c2d68de10dc61c7404d847d024502860b48b1305362c3c02981cf164200240b48b13017615e4237829b161e09c40058b0b01422c8c0a3848f16322c7c2d781c115d50286590800902d22c4c05d857908de0a6c587804f053a2c34138800b161616b46f08c8301861c5c0e080a081872c8458785ad0c0601ec3e28393163502ee0b48b1305362c3c1388b2100162c2c179830f061a0c245918b15162216b40df832508f2071a051c31b1d3d02760e581cd08c502660048cbc812f085c1b4826e80ef09ec17b80c5000200243528c8300ca05dc09f8d7906ba04d202dcb07039232d2016c77b15c5001602a80c11616016c0628b130136026405d800900e604943b78ccf00be2c8c58c8b1f0e3616ac628875b00ee025c58e82950cda09742e8802d000a00c42c98253161a2c3c10782971ce6312204bc0c11616002406e40778002002426784d1026e058c58e4011818a2c4c004805b00e61dbc58c809b01322c1c1f1801109ae2c7c6678057052a2c3c2d7836301c2095a008c3e3160e0314589800900b601cc3b78b190136025c04c8077163e333c2408057161e09642d780110d66102203bc3e3160e0314589800900b601cc3b78b19013601dc02f821500ae16bc58740778e321c7460e86ab17d2000c379407395c60314589809b00020024187830b06122c8c5878b110b5a0a0c5be86e30e3a01cc58c8d6b1b2203841e784cf027e2c5c09b842f1af101ce57180c516260c2c5878283061e2c8c2d6830916222df462f86a10dbe1cfc382830d162a01cc00f813f00c600cc19b401f8002002409b8135099e13741ae8b1f1baa155436e83890a4a007a039cb07018a2c4c1858b0f05060c3c59185ad06122c445be8c5f0d421b7c60e830d162a0524688800300c5009657180c11616009458780c51626026c05d8271001201540928b230b5a383c62f86a101ba2c740ac806301c200cc19b8b1880bf002405d80c516260494591876f01722c6423e8d6b07aa2c6a012c0c5162602ec138800900ae0c2c14b829b197204943b78b0d15c611f45918b190062030458d8b0b07aa35ac38e86ab00c637dc0ac8b0701ba2c72010c0090025007e0c78b088027036409240018002089a007c5e31959003663e800d081d000600980731646003c58780eb160e070c04e8009061e093c00085790dc22b8a000c073164603ac58381c300ee000458c804d013a11bc244848f0d722c6c58f871d07aa135c203401381d62c1c0078b0f06c62c4c051800f161e000458c80eb160e007c0048013162a008423782730172035c57187671615008658980c500e62c8c0758b07038601dc0008b19013a036c0048c81099e135c26a8b1f1d862c72009c0a3018a01cc591800f161e03ac58381c300ee000458c804d013a009400480c30d621e1c010805f0d8e1c7c26784d709aa2c441c48b1f163a004c16285d50bc62c6c1ea84410a4a158c2bd8cd2818703ac583801f001211bc05c80d301ae2b8c5d68b0a814703140398b23001e2c3c0758b070386000458c809d01b6002405b831b062a2c545888365071609f4010817d08ee149458f856b190e3222039c00f161e03ac58381c300022c6404e85b108f201cc0618b13018a09340518ae306ca033c58a40c380e602dc0008b19001e2c3c2d880eb160e070c06d800906120c345888b15041a332c1c583650346133c26a8781163e2c7436d86c70b0a05f2039c0011632003c58785b101d62c1c061836300e5030e0758b07001e2c3c1b180a380022c6423c80eb160e070c04e8077009a1ae438e86b718a2003c58785b1041101ce0008b1901d62c1c06d801f001202ec05c848108fa2c7c3ba8b1a801f000458c80eb160e036c00f80250012003c03980bb018a2c4c1858cb9024a333c137847d16462c7c1ae8b1b164216ac3ba407380e603ac58380a306220c5c1858b11162a2c4c1b080208147003c012834d04dd01ce0008b19003e002423c847716462c7c18c8e4b199e0b02007c0010b6e003c18b807301d62c1c0e180011632) (q (ReplayFast.packedGroup 6 0x5045744151968a0544577429b857631aa13bc23106b508861e283ab07862ca45a540f581ea2aca027c27711210136026804f16c5087e468821f0442242a14ac98f09da2612149c293052a200c27687f8852b13bc27d89ec85271fdc4ea84f513c10a465648acf0b7e2b12147ca7d09f22aea146c1af1bc6075a145c8db11ca13dc46b424184820682144c3e112f601b2143c25b0549008628b8020850b13a40b740e78cae305a01cc50d026205bc0738038804b0094282824d04ae0f5c262428382622d62078c8c71d72226407889848233009c00e8118807304c40b787bf00720462140c6170bc909fe0bc84a90dfe0e3a13ec96910c109ee11482330055020e0ca808284ef0eb44414273870223220f3c1ed03ce2222136c82d03d61f42134c72f06ad09961c387ec8433086464b8cad0b710326064853681db03b40c6425d8cce286a12cc37913cd095e07e8109005509562228ea084a707543cc41a38a2e068a005c0d9001509462a38906849f00bc6cc424d8a0a389a124c30d18e5089e23e87448163122405842178a023542051c1a9014508562f8859e842317bc70d41d783ae3132066c0cd08d5083632c8652841319ec29642058bde370a0ecc5fb0651073e1d08690839b19e416541cb861636120e4c67715d9071e1f084f71aa50716703807a8387152408285171a9d070618f862e837f163407085bf0c8a01b20dec54116c106ee2fd8d08834704241fd84c8833b19646d0419187d213120c5c179135505f6247861e811312a46d4852b01de02220bdc2350b4d017e32c805e82ef03cc34f41698a1213920b1c41b02c335bc24185b682ab25741b78381142d052e3f487a0828f2b2456786051599050e2af8dd88267299427d8824824f17ac2f283150c41049627180e31861048e1cc83568243040c0ba411f82620eec01d88ce822f12bc60340e189d639da06ec6370c661a2a06dc34d069636f457340d589c2137c0998d7c81a30e841cb885280b301646e740cf8cb2355a064c18b031a076c299400788ea001a049c0c90125031602280410369030e392864d0b2d02ee2a1810b098d02be20983fb119d028e064803f011d027e11f809e81430e044ce409f8d1231dc2d2409d8a1a2a8204dc9550ab9026601482bd05860c545a3407b89ee067a03cc50d093501de2fd82331a6d01d62f78e1b165e162c6f440738c1e1832036c3e10b2d019e32586471b41018620f85b68077011401d817080bf03cc6d0405b94d6016c27d84fd14c1015e02b831910910176415881680b729ac5438a6b09f2298a028c5511529012e025882f103213ac411404b80960d44409404b89ee2042019c07505ea0b34378402d95e21ee2012c505098d00861f98d5e803f06c46b4807102d500462fa82bb0bd5003634381b680170c3c31c833a8013119c7058d58800f0f4421f40058c32188424485ea80030554000400388ee1c4c20640018002001c58c80590006001458782f700162b8c062804b001211fc0068b2101720c54588807900221c5c352801e802300340038b1900b211fc00480b906362c5418a8b1100162b8c0018005161e09ec0e681c5037e004458f8b091616332462a8ebc801b2c8c0038b190002000c0028b0f05ee002c571842900ee2c843b486270b5a1822000c007163201640018005161e0bdc0058ae304f60314004846f0002003402d8d79162a35cc58880211646108c58b803300ba1a845908c5f0b5a2df2010c021163e000c0028b0f05ee03140058ae304f60004006805b162a001c58c8059040900860018005161e0bdc062800b15c609ec000800d00b62c540038b1900b2002423d847316462c6c18d8c70801b001c19e4001800e2c6402c800b15c6000c0028b0f04f60004004800d026a04dc1ae84dd163e11ec2398b2316362c8463883151622332462f86a1003f347c19b400d800e2c6402c800b15c6000c0028b0f04f603140008009027e01b409e84dd163e11ec2398b2316362c846388ba519520c543508b1519ae2c42003c0010012003404f801f000e133c09b806d027900360028b0f1722000c17b800b15c609ec0628694800f007c02a800d08e2001c58d400d8006001458782f700162b8c13d80c517220032003c00918e2000c0028b0f05ee002c571827b018a377c5918b21062a16bc5888b7d0dc6317c38e86a10816001c057401f80060014587800b00590046002835f161d0016002826d0005001602b800300162b8c0048c711636004458c828f0009004602b800919a1001602b8b2107aa000c062800b15c6002405c8483164616ac3138e331ad61d6c38e85d30d560e42001cb13164200240018005161e015c04c847f163216ac0098b22800b000c00485ad0b5e2c8c58c830f0d79000e001805500ae2c1c58780050f561ea400140058e86000e0058ae3052a0084591800b15c600240028003161e16f41828051198602e45888073061a2df458a86df18be1c1439f86a100ca04fc00f8b071af207241b283b501a9000e00280211646002c5718001001232e42378419163211f4240806716362c7c1ea8d6b0e3a1aac0018c49161a00c40308063002204fc09a400380162b8c1ea8d6b0e3a1aac03d830b0012098c04e80030d2e018c060813f03b10016004805f161e02641858d9b161a00140308160800b002c57180090022) (ReplayFast.packedGroup 6 0x18ac1a1831f0c4a01fa1d7c0710216145c0ba817103a2080203fc65506f201fc51f87490e160f340f58a0280ff28fc2d48af912321de43bb87570dde28543d789c30b1e0ab41d883af0bb6352416c807f173119160858e808c7f092457c85cb0c7e0eb4473461d84920de430e463f91d2172c51b463386b60d14117841501fd11c612488d30b9626ea236c24913c6092431986550eee1d4433689d308da281c1f08a790ca2166a236c46d141904ae038841b0256068c03c893508e118f601d824a8c6f145c73846338cf22852315c37904920e044b046278492244c2e588b88c3b239c2e58a0c8c2f092450385cb11c1183632f866113d118261bc89ce8c0f0de446f40cd8bf60cbc0668e4c8a4f149c17545e986f220022f0c66902a9174e11c8d428ba32a642a88a8c8b9f09241b945c983b615a22e2c3790b0916d64898a0710fa273433c84608b630e5c1d089248b5f19f433c8a3a8b5b193c25b45a787022542134c3a704d1168e29d80c88b430e5c1d0891e8b3f0d0c2c5c2191a4516161c387fa8af7092437b45718492230215cc0ab06750a8e15c82a28ad70c3c153456387de2b422afc32d00d60aa2296c3a1072e22ec2e6892482d304c40b443f987f2145c61442498702092429685c3068226a2296c52d0702157a124c52b0d9e09222afc3411361117e33c8aca87cb17c46fc8215069a3a2422f83e506920bd22aec23b045a00aa2aac3f91a8d0ff605480b7094908d62cf83fd07d60e62066c235019a0bc22a9c5f70b42090c573853387d60eca298c4a3086210bc0ba8171062218f2296c0db049114ae1a0847e825303e409445278a5e0bb227fc5051d0913ee05580b5040112761cf849c89f30e9c07b819c88cf145c6aa84671ce10926124894e89bb20a427b881489b719142cd44d587022622124c2490b820d04269c381135113461f484c8897312e426844418cfa1102268c8f10b8a2af225cc5c10b9623ca0fec1fd0bd1126e455894101022952242c7b50992132c280853d0ac109261a082488903101426d43bd892a0ef2124c24908ff19a464640ff822203fa068c3a301a111ee0f9817284cb1a24343863e8493099424f8248826704cc27684f510350ef625180b887570e8c7214249870209241c383410fe1092641b826504c6392432a834d077a01c41d58e9116ea0a9418f832f072209241a78d8f12162674723887288f311e454484fd104911e6278892a877b098c752836d0b72123409686130172101c0358b7484930d2412483bd025a05ac080839888eb104c271447187d200aa231c5c1158d10fe077819c81cb03940c64265887e17042e38ac708c611c41a0843f0b8e0992239c473150a13d4416447389fa13c44104471887e171c131834d106e01c41528391180111be283813100e21efc0f9836904be0db41a48c5b054d11ae283807103ea1efa07fc0ff0055017e253805e88cf0fa412b4465861e16e2231c6690682118a109cdc10425118e1c085c888af19e456044418cf228ca21fcac30b9a23c4561843f06821faa21fc071128e10fc2e18abc84d3129c07b8269097110fe1318837069a0e44152443d84c20c72213c0e5022905de27d81768177144c05d442589fe3592211c3a91cc510862ab84e088332cd42ab8d1509c105be2a281f50362075c0b7440f83c602e217ec6150c2e02e20ddc1bb0a920bf2188c0a918290b7e15482a70a5e0b7a0dac311036910360ba817103de04f2205c0e91999102605386d885c738946664017802e0b8a012c0170049072e00b81ca84f7005c13d4257802e095a08fc017023d101e00b8856815f005c057409f802e027a06dc01701b5035600b80d480e7005c03943ed802e31c21f2c0170f35004e00b801287c7005c53443d5802e37b21e8c0171d190f3e00b8e4a878f005c72b43c1802e1e121dfc0171a2d0eee00b8e1e876f005c5cb43b5802e31da1d9c0171b650e6600b88ce8727005c54e4391802e21721c5c0171a690e2600b8dbc86e3005c6c2436b802e361a0f8c01703e102e600b80b886d3005c5ff402b802e00aa1b2c6010d150d7621d85d886a3086c28743398b8e0f8419c8336867b040c46641c787c2071c19cc6490c962aa42cb43379492388a19ac4fb00bd0cce0bc8e9d1a8a0e3a194c60101160bba192c69d0f3e18aa190c2ad0ec90c5e00b87a500550c4e08e8ad486231f5c0db430d87da310a09bc0eb026d0c2657a815316b90c1e0a4814515f90c16323864f0d3d0c0e253819c85ff1cdc64f418b873a062a17ecd6100f9072629e84ca815b18144c840a5812206ba02ac08b0c020bc200bc7a9002e0de43d84017802e1f1a029c10f1a7d005e3d487b1002e0ddc3ce4017987a005c05680a500aa014c2908e170391005e28d8c3d002d0bee2c685bf0b2d0be632b8e4e85ef1a2417a422f8b7608bc2db42f58bca17ac18a8b9c85e7325c17542e7916e267214cc4150b6d09ae32b865914e1016e32f8e688097016c025426784ce0de41ba88ea84cf23641c289ec848b083c14c8431048a0d04133831904d610ac2db426b88620a64107826b06820912171c25709910b7e64b82ec85970b2c505838511b90b2e1bc837511dd0b264818c8c858319ec6d142bf873e0e8c43241239336048c51742658702099215dc67d14850ace12d829e85630b8c15442af8292))))) (q (q (q (ReplayFast.packedGroup 6 0x281c33c85c3140a195411789e70aee042c322802113e6066c4e641a385be0de409585c7049213dc0d189da85bf092409585c70b8908be280856d0a9e31620d1c62b034608ba151c81f12a5061e1e0861082ab14740fa81208257006c124866902aa006c1248379030e28241b982df142619e4176845f02563a8c32984ad082a1bf42db412b80360de40c382df08be09241b98a130cf20bb44ff865510fe0a8c322834302561de44fa89bf05fe27aa0c3c01b049219a40c3815485db0bb41bc845f0a3a006c124818705be0dcc05d80710236120433341878492006c0c3446388c62b0a256ca1300fa245415689be867f0f9c32942e585ca0cfa22fc01b049217a212cc5010487106c1e641dd895a20ca08dc62b03ba046a0c3c23b17e9046e124811b0cd2061c2e382ca830f006c293811b8486006c240845f0a3a171c22b801b0902195439287290e6a061c2e38071049219b408d82588903106c2498d6e88bf006c121851d08be195439287290e6a01c4336801b049211040c3811b9d562b9407783df02e210dc08d848088830de44f542438c560924220823b03a7090c0e941dd848608ec0ee4243848625aa293c24917e908ee11d85331b71110615185c7049238dc31582a30b8e09241a184410cda19541bc8e2b13f1133620a83b28547006c12482a31aed061e1bc81868547006c12484cd06f20a8a266c65506f227fc71c8a128997171c2bd43fb87f6170c452423b847625aa0c2c4cb030a2762265c4f709e2275225cc9ff09ee277a229caa70b822ab21fdc8ad0b82229a1cac9dd09da27a21b9c2491412170450742f189ee13b44c342ed8492006c2f042df849228242e588e2859f225c755889a856b27fc27889ea8563276c27689e6854709240c384f713fd08f632f866113d5081e1cf886a837705d40718172830f09244ef85c713b501fe241861e8047092433481550b8e1bda00dc02303761a54124807f003606ec0c38499054506ee2b8807f00363a24353401b80fe008c00d81bb040e08f4313822f87660fa43d64207849218ca0f1c3b903fe078a0dec3fb008a13320ddc5710037126400d41138322044c01583e90995064628b8191098d006e03f801b0b16008c1248677003601fc2518023037614bc0de41918a2e064412b41bd89460cbc2fd82ed0a4e099464b85bd1c4234c20ddc32f0bf60b7a00dc07f093e008c00d82f3037618d414c838a803701fc251832f004617ec00d8087040e09ec20a83e907ba217c2338c250391021e19782b480471264043822f0046061c03f40cd8b8228e2043c07f004603340de8087045f01fc0de802303c30cbc1188d23192e0a82043c087047a077612481d387661054117408780fe09241a2822f03b2105404383b2837b0d0c011c57100fe3a2425186a70cda008a0c2c4ed13c9008e03f85fb065e008c16f8495030a02e4309826102fe0a9a0c2c24900fe19a42fd832f019a0b7c10d80b3030a150431f818103aa06c407786f70e1a1f0c39e895a830b01fc2fd832f04920b7c10d82ce82ff10ac12285bc8047125401180b90c2609842dc402380fe0334179817f03ba07840e9802304920e2c20a83dd086210bc0b9837282ff03340bf807f093e1254179832f0bf609241ca838b055610542db86030c6a06f422a83dd08620ac40c282f085e7021c03b40cd894603320c2c21b03090ad62fd845a830f17fc25c40cd892a01fc2a980cd030d0a8e19785fb0546348a0c3c553030e0ad216fc2f305410ad615a86a885472fe411882a2856b01fc15a858b0b9d0ad61a185ce830f01fc2a980711cb61a9c03f85fb0aa60cbc24c8527055601c472d82490c3a086c0c38603030b19a437b870d0f86256c3b18184830f187403f855305be17ec19784990a4e0ad405c80711cb6099414c866d08a6061c10d8249059f19a437b870d0f86256c16785288c3b01fc30e8552830f061c29b42df80fe154c24c8071065e17ec16f461d865e36ea176c32f0bf60bc417682291761006e00d82291cf9154e124861d0aa62302358c73109da27ba30dc61b054d1abe1d0839712411aae1bc88d28c1b192c330865d1c06273c53c8a0489bb1974306405d80ba170426e461180e2040c3088d3a8d5309241bc83870ff91a9e12486f70b821a961bc838112b11a5e4fd84f713b901fe34b866900fe09240a586a50b8224e42fb8347078d1a961bc8a108d3f0de44fd46978492377226eca6709b91a56029869187f60fa41d94677926e0dca333c103068e1032329c10d046e0eca31fcdd90779050e0a18e3b116104be097809c80ff127c03f462784921f62090c071024118460818e9a879b0d1c618413d940613dc4f1410d86b604341d9407f8c560f3424c807f0492189c30b80711a86040c1a38237072210542db86110c260f0469d816b0122029c09e46278c560f3403f8249083616dc30886130c2e040c1e08e9a8c2f0de467f43cd80fe01f42b885530c7e0f322edc261077911c61d08397121911b61cf83a111f10f361bc86550c2e189c5bb84708763106c66a407f8c56154c03f824906f2220a03fc49f00fd0eb61d689ef09ee28c203fc62b068603441d8861d0c561894124821907720e1c1bc807f07860f2c2ed83cd08d9176e0ff87f30ffe1f841568b7e88db36ec10d849908d90f3625183ae876318ac1a180d10492) (q (ReplayFast.packedGroup 6 0x73e32a867906f2006c30b81a105ae0bfc392877f0f1a1b44334810b06860d44221887d13f2273416589131376004c0e78a0502f2372c34689f28887143c10d87bc86a3042c13b87bd06a20b2a17fc34305fd0b5e0d083790cf2185c00d86550206110c3bb86ef070a350c1a1821b0a1e26ec46e827712262ddc1e182d68887185c1bc81a1072e1004751838508730d0c355440180fa11c2180c9b7137226ec0e389b484fb25c44ed41a18036100433c83790caa10e41ea878d0da2185c00d8669060209f41c0809b0f861bdc0f588f701ce02041ef81a10a2e03bc26443018cf20de432a843907aa1ddc3af878d0da2185c00d8669058e09f41c0838501361f0c37b81eb0a1e039c01a83df0c6e145c294843b1a521764180820b044a132436a80ef0dca30fc64d4439803619dc200440d8cf219543bb875109ee12d46e38e64880319a404d87c30dee071c38640218c2e042c01040bf8efa1dfc3a680be83ef129c0fb41d78a0a310a0b6ce891189002628481f50a8a040c68e81b1006e05b4004834303ad00260048d0a87e319a404d84f70e190cde11f8d42857f219c19b82be867b07d419e409f8216027a178c2f112ee13c44bc409f813e37bc598840107650cc60388e5a83830e8c1d087c8821b014c1f8810c807b17ec0548331007a0baa02ac1c100a90f561d1839f10c10f464ef8dad13b90ede1cb83a112350ec61e6833988260eca19ac30b04dd0ca63028324827717dc60640a5827635a44a680a703a2029217fc3a3072e21d2176c3a307422142135c2ff109d09761858464838f13dc0e342558cbe0972129c53f04a908be06b82528433195413541c58cf234ca061c4f7038902fe32b80c2806702fc01940678c82019a086c3b70219058e19484390a95016673587cf03da227a011c04719e1004e011867f003619541ea821909d2004c1a180d106e6174c1a081031a8616842388347043608dc2c78661186a36ac21e874b0d3612c4257807102422d5420681ef00b216dc1e88162802713a41188ea306861ef444384ed1b76227420d83b1002616da10cc3d50046006c10c834301a20dcc2e983411a861684238821b0cc20fda10cc3d500463a241188ea30686167c13b87bd110e08bc5fe810706720cd430083b305da0f9c20a821907ba089c177444187420e5c3f1443d87420e5c48e44079cb217a21eac02306860d041cb8379070e1fca1d7c3a3072e1f321c8c10f175d0dce1d0839712450cd61d1839711090bb6038851d082a0f9c21b407984c20c9c14f40238046167c0118079023709dc0838231023601fc15ac4cd0b6d01e61a1807882c30ca402a8327058901e603c80230682006c32a8277066a03bc0b0841b024a13a40cf864b0cc236840ad416186820cd403c81608237098419382a080f3008c3348079092e046c2c5869284b3228c5c5411b8a8e0d9203cc341147e0d1c03c801b023613a4151407988361404618402384760d041a18023093e01e211ec2371b1101e619a801b047a0dcc11e80230c2e0ee420d8079126a126466d82c3092a106c03c850d00e209646a58eb70a620f041e884070879096620d850d020e0f541d885da847b185c34a825883cf079c6a3416180360a8c334839a80470d041a1802302c2058c15a80bb047a006c2d7819f14f613b422042b5847a006c1a185af033e0de415a41618682008c2f4406d81fe0e441ad40238682008a030c41502c1008e011861700e2040c6a1821b068e058c02d840d09d20bb2011c34300c2125c00d802300e2018428e8655147e1d243b8806d086e128424984150c5e0c7c6dd82a7045608dc130802b017207cc0dd406d80460f7c32a8a3f0e921dc400d862f063e36ec10d8c1906f216d2011c061092e28fc011801b0cd201b4274824307370de414940618046006c32a8a3f0e921dc430b8373083601842488d6e86e7016c079819e80c301c4286841b086e0ff403f862f00c20c7c20182371b750c86190819e866b19f433c837913790c8632f86610ade27544e381c713cd03ce1bc818480db1954392874f0e921df433786490c961984190815b00da36843fa80f310ed0c86330864b13b61fec19a887c80471a5401142ed80361edc22b819e85b7110c6b7411b8d220d1408d40238686008c05d82598216145c6a580d7075d008e01186911a8d079e1f480ff0f69008e1a0801b03ce008c12c82a3833e197c33083870ff1079e0ff867d0cf22b6c0f3880680470d041a284e9188a008c1ef811b899239c41b980fe8047008c12c82a2804719541bc8cdf13fa13f43ff401b85da008c124866906420bb408d801b07360b6c2e683a9873e140a1cdc01b02360bb41a1852c86e7105442f83dc864317fc46242ed85da18aa17fc07d08d90bb611d80238036008c1a1801b05da092408d839706f226fa176c4cb0686171c08d824906f20e5c4dd42df873e255a117c3970746222a0d1cab702fa22c20cdc07d0b6104ae095888d0736216a095c39d0752249208dc62b0256170c2e6811b06f2092411d81d311bd046e1bc812b0b9a170c2e38249140a237416f819b0a3a068c08d81f502421bda0d1c19b05be02ec315419b86f204ac2e682490b8e237416f8a070cf2170c502865513f2066c08d87770dde1bdc5038ea31a860d0c489821b064226ea0cdc1a305be04ac12483790b8e) (ReplayFast.packedGroup 6 0xc8c50b41d194ee2ddc511418583a206121eaccb703261f2a0acc15916d205245804159829a056457742818bd60a0415e43d3801224f43f28809106a20fc32b8b7687a318ec15443b58602074c1da4125805a253465381250166029c20f830687871f9c3ee8b2d176d0ed65b5814517110e761ce8153028a2bba1cecb5702922bda1cac34306c70ecc04c82d886bf195c7364351906a0de43fd42058bde08142f2433d804e14f422780c8866f02cc053833a86670e1c1bb888086430ee40ff893d04b10c262b087dd17b10c1e19d8e9686032db40a28b8a85ff29fc0ce42ed904620bc40c8835107620340df884285bf19ec33e8a2a85b308241d942d78e7230ac15342b184a600aa156c3e105810a2e52884f714890a1623185c30b8e2af213fc0510b8e2a3464e8a9883a7074c028400584120ff4002426780a204aa11fc2bd000900f6552803d14f9087622785a2825704ac52088b3154609fc53d403d916a00f452142178a0e0ec2104c44719f9047628083e9082610da07ac9ff105a03d4542811d16e107a66ff853482ff01bc17e817e83b316fc2e38ac883a7074c0eb85bf0ba1075e54d8551151d074e55885bf1555073e55d8aa50aa22a5a0e1c44d094906c61fd8655145a04ac02881dd03d2114a0d0c4831b25057e273815f09bd06161a3813482f7063c73f417988a2049a0b6c04707b20eca08bc4470765045617e82610bca113405c4005800a179a086c3150579030e1a080c281cf039c1b1835f16d1039e5af8ba681bf0c1c18440c39caa05c2056c027003a045204fccf106b501262fe83ef0b49011e023804906b5026e3028a8e80a3014455c407b94420ab4496405180a22a8a033c0d7094900f61ce83328047008c1ad40218a1204c4210401b80ce067a004c7c10fd2002411d8ddc802700f404781d880130de450687e900420de400d80090025005632a8117033d004e07386550cf21de42c789e302da037a004c0150c2e004c3f4837900f600541bc8617013e002417640138026125c00a407b80f602b2009c7e90342008433c83790c2e006c00982b1033e0e8404f891280270de43f481a10042005433c86170036195404d819f0e92039c3b883850186235c00983950c52127c4ef40c389da0f844e3409b813602b604f82ec813707d42a281031a8606c410d8d69050a0fda03dc33d0d1e11c2010c0150c2e02ec3f44015802a25b403d801506f219e400d86690caa0084061809b0e921dc4086838502f20a2c27b801312221a5c0568499097105e633c807b0042030c1bc809b0caa1d243be84430036037c086c07b00420de433c80c3013619541a187770ebe005448789b7070a0ab446b801309320f42061c02100f600541bc86790c2e006c32a809f018604344fc858f01ce037c3bc816d895e19ac34d410d8c2e0de400a807b0042006c04f80c30cd213dc06f82cb088609dc75183430efa03bc083887d13761b3475683b304a627ca06fc6790a1e067c10d864b087e0d6a061c6790caa27641c288d70f1a09dc75183430da203bc0838879136e3ab41d9825313ad027e1cb838505fe3a8c21c402180f6008400a409b88020bb203dc0150cf2006c33480df00f6026c386809f01860f7c568409f8cd2231400a817b04d501ee06f83790cf2185c00d86690dee026c462870d013e039c03d83df0cba197c3528db10b4d027e33480df0e1a0fc446286f7002a0de430b801b013e1df43378dcb0c96197c3528b490b4e0f7c6d840df802a0de433c8617003619a408684ff01be026c2d381638cbe13c40cf40df87fe151c06f826b020a152c59881c9195d043600a83790cd2026c0b184f10219058e37b801506f219e430b801b02c6039c0cf83df0cbe075c2d34163802a0de400d809f0efa19bc32f810d99da169a04fc7610e9a0b7c135858f1b8e36ac1ef821b02c60f5200ac01506f2027c08683f10cd20e1411d828a821b006c1bc8015013e04343f4867902f2067c32e838502da2354009860882db19e41bc801b033e192c1c2816d033a03bc1a1865d0caa1ddc37781851a9a1aac45c884b055a2ddc04083c305b105b61bc816c830b185c2e981d30c0d05e61bc8015013e04343f48679047e37bc1ad83df01de05e406789d882f337bc1ef8679070a0de400d819f018605b646b80131c05043600a83790c2e043417f83370801043600a816d04d5027e00a83790c2e06143f4810b013e04341a181c309d235540e7887b139624444f889b9087605e41568208839f042c27882170cd208ec13341c38c2e005400d81850fd2042c33c819f034214141da84c88343197c3348267002613720b6c66902d9061600a83790c2e070c06fc2ed013e0f5200ac3790cf2006c32a81a105ae0bfc3bb87250ebe1dfc0e78385030a133c221858f0a1e039c6978351006a0d0c180832108ae004c22f866b081a301c3d389c5121e037c1e9821d1b4e005222fc60d033d115e46d88d5038e235a190c1a10caa19e41bc801b05ae0bfc392877f039e110c1a883850eee1d443c686d10642115c4e284f71395115e74c887913b2243c0f5899e88870de400d8669059609f40098dcb14090d460d0801b06f2073c1c286790caa185c16b82ff0eee1a74334850f04360d6c07783210516004c19886970c5212e2190c3790036067c30680670026235a0c2c1850641))) (q (ReplayFast.packedGroup 6 0x56402c855b03f6057202ec285052101662838076807f0864068804f15f237c451c80cd0cba359c3a8837b0eee056c3278176807b03fc04f806900460aa4152833706160da2011c343004600fc01e82390462358c1dc893d00b224f41dc81e703821d2438588a30fce3904422403f8686044402e803d187a008c0ff80ff007e0d1c33a8139086a053a01fc23104560b0c1dc8c3d046e07fc4a6803f09460234060839d053a228c5c08b5716562dfc1668a008183034461d84e9187a013c51f82d4807f08e411b8427187a2534056823104560b0c1dc821b03fe186401f80c1073a01bc14e8245063a03d468183b9018207fc180861902fe049202cc1ff00b105fe0ff88a303262e142d58b8c824b0ee40ff80c1073a10d409240f583c60fb429c40c1818205fc54a84ef14f500fe30c894d147e03441dc81ff0ac20ed40e1803f02fe2a540e984f301e904461a1811083272a3c2798ab08223017401e8c3d004608dc11c8231043607fc07f83b9068e19d43398d63027213a434283b301820bd4227811082ff034457c8a39060a16342df835e824b0ee40ff8a5c822315841da40c181a2013c57c8a39060a16341af85bf04b1017601e8c3d004607fc33a8359068e04e40a78245085a16ea01fca3f01a20ba201ec343036200f40118231077208e407f823703fe0494060829d007e0c040888a5d00ba0a3a088c3b903fe008c1188125046e10d4060c39d007f389413c8359014e023401f403d807a008c11c8231045603041e98b2f057a30146c180b302fe0a9a060c023077208dc0ff80ff01820454121802d00960a7452e40c181fe148c21a841b004608c41dc803d03fe0d640a785b71c4a182c24c8009196e37c401f403d868600f203bc42b09c900f60118239007a0d4403b8321018220ec2df88428183171c0ee407781fe008c11c803d06a224f41dc81ff00ee090c0258b8717b609b42e3884680ef01dc07f8023007a03042914077804608dc03b81148183106c11b823103fe0d1c1ac8c910b7616dc13081a3072a1ba4088406597aa2e2c58180c100ca1a84389842f19d22f2a03bc0ff0a46106c01e8023046e08c40ff8e2504f20d642dd85b7180a2adc16c8110807b008c118823901fe01dc14e8193077207fc01e812502bb0c041c38290807b1a641dc81ff1c4a057401e419380460a741dc81ff01fe10d4121804b14b901de1dc8023046e08e411881ff032601dc110827901be03341ce422181660cdc30d4193805a045607583b1027101de0118231077208dc0ff80ff0a46106c1ac814f068e16ec7128135052e029c046803d807a00fe0c98332807b07fc110804e804707fc07f835b06860d14011809f077236e401f8069022a01dc15482a5064e09bc01e8c3d0cea19cc4a684e90d0a0bbc1558307127a0ebc0f3880b071a1c0434180598cae016456b4307877207fc1ce804f060a0e8c174430583fe19f445187310626270a174c04f05ab1cc402f89ee84b32a5412c82c58cfa290212cc05f06ee277a01ec343007a24f46dc83b906a20964423403d83fe00f421b802d0836253201ec69305520cb41a184e90a46106c2db8483094a0d9429f83871be200f212cc2a303fe0962151c5c70bd1079e0ff88a315b104560348db906860ee40ff82a9054a0c2c1378115129a079c0168675127a012c5cf8bc7170e2f6c2ca805883cf01a415482a50616148c6b180d981b20cea08ac41b001616da05bc1150ace308405b8306824b0e1c6f8401b860a006a08ac0b3014e0c1a07fc0ff0456079c07f8115024907261bc8846819b2be40668df083870ee41808af9147216341af4115868604520d8cc41108d045607f8231022a10d42808347027214540ff814f0d2230bc0e480ed0221045621a8501129a12fc07f8515022a08e4118863b054e30140d88d610bde18d42f341b1877207fc00483d31be20e7208ac11501fe04961ac86910991045634880ff04620d0c06883b90a020d1c09c83590a2a13a40ff8239185e12140e480ed0222053c21682450b760ed457c8df10546171c0d84111877224f41ea40ff868a0ba46228115010e079c34882e9022a0d0c33a835b02220ec44a68125188a216403783451ce2131407285610d12078c22d82ef01fe0c9c2bc82c50822070c1ee412583fe0ee40168691127a39c42b087dd06122e2423c87cb03d620ba08ac34503ce0d0c1748d390cea0d6c08883b1022a1a444a68e71098a03942b0868703c604942ba83bc824b15840ff83b900120f4c6f881cf06022f245d08595158904563488125188a01bc1a18111076225340ff80950cea0ee473884c501ca158434481e3061e30144d082d5078613143448e710ac20d141da826101fe0a6408a807e85ab034448c8af91be20f4416a85c708e50c3e2b081ff07720a8419d8e35061e16e400483d31be20ed21e8c93d1be20a8c27a837b09fa2792092c1ff188a044404a867506860ee41a2869101fe0ec4738812501ca15843ee893d16f22e2459d81950f950ba61ad85110a2a140426084bf129a0f44174832f0bf6126422d42e99b7207fc1a183b90d261a2c1b285f5001237c4423839d0602216421683fb192e213417443fb801216ec1fd43d186b612fc21a83d105520fde06c83f687f72b245ca837714150fde15282a907e30c2c19d42a3945a0a8c6f843ef922e) (q (ReplayFast.packedGroup 6 0x8640a3894b00ba33d45674069847a045c034822b01e5025611d80030a36025449c8ac4817b28fc00486570e4a1d3c5668a7d00ba3a6452f4095813e008c11e8095000602ec06883b90a36030c10d80c901f602f2070c3b3004e087205ec05d0cae1c943a78c1906be359c3248a57033e02f45fd40c99be228e4066858d06be19f41bc89c28187008c038809f068a01b205ec4af07c202f45ad860914ad02f622e8a570cca274200ac6570e4a1d3c6f88a3913de36d42c680151685027e0118003013e128406180c8805f01c42d4827116722c0405e802f0766105421b8bd1077634945eb40c380e20d646a581f319f215b406140c980e236ec1f882a4813f008c28e80038046240c001407b8cb22b7403d8a6e812f308c16d406d85520cd4152406986b6041c1b1400380d203441dc802300da086c1158239046e08640388003012e00242ee82c31be20014392874f02162b3402d8d7b0a1a0f7c19c8436812f000c03682370456045c079400380d201b411c82370046000c04f83b3043200246f880050bba034439287290e9e01c410d8097082610dc1ef8d7b128a22bc2308a5a813f01b411c80690432000c0048df1000a177406887250e52008c2868096813b29dc52d8a471521025e55d8a9714be038453e405b839e15846e48bb6800b025c55f400380da32dc0348023047208dc115821b0772000c6f8809d076601c4013813301a237c403883b9000a027c20a843707fa159415e805b0bda073c2b0800b16762edc5ec8bc1059a24c204fc2bb04322b14392874f159e076460c8e1514ad027628683b3004e03fc0c681cf0ac2027c5bc8b3b02ca0442001c06d046e0ecc092802300e201b411b822b004e04cc034806d045608e409283b9196e04340028003013a0de413e409d89362ce2002c027089e04540648689000a179418a823e800701a40368239004601c409283b9196e043407d821b01a2000c04e8415086e0f7c60c805b0279027610c87250e9e19b46b3869f09ee29d202dc09d181e15b2001c0fb04321c943bf827116722c0402d87b70da6093c267841302561a840018bd0824b0ee40368cb7021a01a40118071046e08e406884e90a1a0ecc02dc05b01f6067c07f854d027a35842f7863b024904f62b0826704fe171c24d8b3a81ff009c22780fe824b0a9c31a8c050bcd0436034802300e201b411c8219046e08ac10d80d1009e04341d98919004e0494099c20507760f6c21b412595f2049433e89ef1482287c51885c7038d049657c82190e4a1d3c0928a39019a359a092c7250e9e105421b83df08c230642cd85c70ca20a2c47e8a44821b2be448c804f01a213a428687b700b62c9406683b3082a045451684230e660434597860b180a16f208ac027089e03243448280821b2a5435a80510956062c26c8361137d042e12983b281f719f45698891143e020449340f38be633f408685e4815b1edc50c8b2480db008c036834500e20a94154832b04de0d6c0838639056901b601183b9015a01b46f8834505860d6c08380f300c301841d940f3828e186405bcdc9177101b60568df100d2008c036835b020e03ec1dc83630216025405b8561039e2f6459d893114be020445a40ad80d2008c11d821900da0d6c08380fb01de0344004836302160254056811501e602de11d835b020e02dc20183d702be303c27140b780e20d141ad81071b6202dc1d9841302bd045651680d10e4a1ca41dc8b39093628b45fd80cf1b520f841bc89c8815b02b41d6813c815b08ec57c8a2d04321d243be80090da602b451c812f0ada106c6ed856680db0d14011835b020e03ec077806901a213a40b381650a1a01b470882a9054a08641958e2f04de2cbc00485dd1be20492076ca27173624ca036c34501a208ec10c80ed1be20aec03682b106c60bfc046406d9be20aec10c80d107720254341870100da04540858125811a06742538a96822b073c2b08b3b02232e240ca88b481db08ec10c80d10772002402d8363012a042c51680ed0ac202b4392819f04ce1ca413f85c716f22cec5c48195059d042e07f844f076503fe17b80c8815b08ec57c805b043228b4392819f0e52171c35a8da913dd025e51a8b77127d02360e8892e80db0e3c5178e29111d01a61dc802302161ef4115834700d2025c6f8806d04a2023465b80ed013e1414268409f839e15845bc8b511676065c45a40978a32131c3438670811b094429e833d0192112c70940698046042c0048517098e1324344816d05e9008e1a18022807b14ec0c440238046146c01e81b080b30a8c1a8403d804603fc28d803d046209dc04f8069077201646f8808d129a05642c3839c811b141c1e681590836329c05980970549016601180ff0a3600f41188277013e125c03480ad093e00242fa8059129a02342c1802c818316242c0868a811b008c28d803d0012017e2fa857e80b3141c1e6841b082e049c20c8c0a807b008c24f803d036100fe2f487b706a100f601e8239007e023407f821b00b20ee402f8159053a091406080f586ee0a4a060c3b901ce2efc1c383ee80bf03fc01f80d109d20e1c15d8a9714fa017c45a408d81d604e202cc0d1009e2be46f881330f6e096201fc0ff007a08e411b821b0772008c2838115048600fc0ac806f00b101de0048619028e2f740a68b6e80b3141c12183b90a0e) (ReplayFast.packedGroup 6 0xa64014800d046210d4036400d8006001414c800c801f28b43548db51a56067c3be85a1087a29241db400d889a113c0138029044e0ff4252823f014e035c0bd400580060014021800d0ca60f5c018803f0091003600186530006001402180290d5a003c0268d63005232b46918009077237c4209800d00b5013610282310c85003e002800f0093105430c400f800a000c021848d001e17d404f400f800a00a4356801d004e000c021848d08261054017800d001e3044344809105420d640da404387b6194a01fc5f90c6a302201ac777019e23f43a884b28063152c329809904110016018803500060cfc0024035808e000a018c0050932000c3298447088a025c30c400d8a82241429b848f0b9100160028003001a011c2178674804728b401183971451003e05480ab0c410016001800f1d460014038812103de002c74983ce800b000c0078ea3001a0d140188205001237c451f85d31a86086c27485170a1a0864002808d01da0954253804707be0274106858f06e500c6001800f1d4600c4038803e8063000c0078ea3001a0ee4038850d006216ec1308c05006a00240be8df1120a016a01ac00302063a8c11e82f5006a1a246b48e08806b00c40b585bb04c218541e0400f808608c41a2800f065e348c5d887a2801f003c0218231006a10c40d082a88087010c2188003001a011e1ee86528087000c0078043077200341c88437008e002c31a8631054e1a2c18c85410c36084400483cd1be2029402581590611010e007803f086200d201fc00d000610dc021848300160ff4252807f0552360406b85eb0d120d640db403589060182007c3b9001a180c001827109d2194c0148027001e0b1c11882771a5a03bc1ee852307be0e24219806d00f20aa472d831f065a1a4c0d183bf0bea28b4027868b05c2069c0d5803f006a01240268377108d01364f08e5f13810126151805906f6161201ac0351606054c5c5403f95f237c44f784bd0e561a74203400f801a003c21983dc801f000c34a852307720034007803f004e00a4036823907ba081400486231be201241e984e704060e72024c359009100fe007802709d20ee400680030422002451f8df10d2a0f7411d83df086608641e9808d000a00fc1ac82af02a201260c2813508120a3201fc60306b60aa407780dd097a033c2a0872b06e60edc431875f06b9003e006800f07ba10cc018c031063215aa018c6210572186a007c02709d20ee400680030b521a54291823b0f76133c1ee826107be10cc0d185d505ea1a24007821b06b2242417184e703b63224292803100920abc220803f108d01265b38cc516c900c66f88af9123200c41d080ac801f000c34a8523099e009c27483b904e20d6c15480ef066e304c09a800f073a019422080590576033c40c400f927a00c406f400d800600347518653003a1224038800f0092356400584a30c220a9c0f7805680931224026400f9d4616ec1308d59030d0036031867500c6003413b82310006194c014800f07b2014c24483b90a16253402486730d0a0bbc175808503520694193840e80c7003400186530052003c6918277046212240588693009e17d46b78618809f0bbc0d6868a809b0ff431040338cae01ea006c0030ca600a402783d900a6007424483b904e200341e680a50cea08ec0258d590016018431286310c6a128c34585410ac2115430780730c1609bc0dc80e705420d6401980cd1d762da40a08b4e80672fb40268be5167e2f0c5dd847700650186252806f086d013e2f182c2801b000c329801d001a35d421a8d59045e002c1548359035d012624485230ad215846b1844f156d00c657c82a31be10036001865307b2014c00e84891ab2002c01884e70a4610d46b18673055212941ac80d7001900c60c2828d06b210d41544023949a2a045328a8d095229e200ac06b03f205ca009c1d71561000e1a180030bfe008c4818013092e000c1188087000608c416383b9004604fc1a9827100e200540048df1023600c200ac02300e2000c1188345002a01b2017c3db0822049a00ac023000608c43de827701de004c28e85f5047a0ecc1a280e1002a03940388219068e0b1c1dc813f04e236ec14c84150abe0c7c065860305fa10dc2c1802f025e0f7c01a866d145a29f453f84bb0e561cb434e878d0c5a2ff201acb7b17162c0c0418b3c802b28b40278af9006a03341d18014806b37c40388dbb053210542af831f0c060bf421b812f07be1ac402440138006008c1988023047a000c009860107660d1411882c7077204fc1a982710d260d9403883e7016a00240308df10532051c5d18bcd160a00d403140b587ce045c1ee8411013f105409340618c02186465682eb05de0c9c2348cef083a0f72009c023000608c41a282c7077208f409f835304e2027c00480131be201c40308031828e18645d18b050062018e03186a30dae089413a820b17522fe45dc40618046000c118809f068a08f40098060813f000c11885f512fe008c11e80030bea0ecc11887bd0d261a2c2a6844f0bca027c09380b5091e343c29c409f8bea179430a8d931b7501266f889ef097a1cac34e8e5917fa0b1406740038092127c0014005801237c4002409d8e4a399c04e409580123722024c023047a025404f823900920eca04fc0230006025403480bb013e146c51f800901a2)))) (q (q (ReplayFast.packedGroup 6 0x109203cc34b08cd01de03b8ddc80c3020403040778cd2000c0a54073843e1eca037c22311fd01b613188ec807f0f8401f406b933a26140e3897480d302fc4c283e112e9019656f819e80c7195c1604061874e090202fc0af0499016e4b783e112f901661c08962802f141400b40578cf22a4a029c381052901267438048807f195401f877d0cde191c703403f8e4e00fa028c39f10dd0126024804f806229b2026c19f0cf222a2025c65f0cba1352024c0311c2211fc03883f71b75011e18f8dba8087230c27686ec808314140988486807f16b43a44031868200c201bc0031bd500c60018ddc800b00c40da8041000900ce5178a2309d6289a018c0c51c1100b632a8772801f0c6c007402794be29f45648acf037e2aea011c53503be07a200fc25b04be08fa00ec78d0eee1cb43a8859b0ca2163425d8a72802700ac07184e0801f318c722853480070d04001400d85fa16e2003c8af000e38a455a40098cf62a92003c3a3115d001600f81b48007001424f83430006194c002800302aa00340078009000a146c6f883b9000e18640a38b53004e004c423813902822dba007c003001a0024002851b1be21a5401483b9000e040c009894d003a17fc018800f106a00cc05e400f8012051c30c8077086a003a00ec0090a3637c41dc81470c320122009c00d0012001428d8df10772001c30c81470a0e2f74423807702ae06145c6400f96de0524582400d800e00140018653003a003475181031a8607d4034800f1a3900360018653000a151400e800d005a0d141a38317000e000c329801d04620e541ac8005001e15f468e400f85ca024401b804e801b001428d823b0006001c329834500da003422784310856011a006c003000a001c24b8d2d06b603bc1a3800d0272003c2fa8013108e03d46f883b900ba2f6c060830080270e6c02e8012801f003c42380f51be20ee402e8bdb0b0e0c02007c39b001d004e695877d00461c9c75589a313c500360018653003a00142a2800d005a350c009402d86b208c41a381b5072a382400fc091014e063a003c343000a001c0018545005a040c0fa801e805b000c3298415005a09dc00e8347000a000c2a285b70b760c6401f8ab702fa394c48283dd031e0f9c704403f8b7616dc18c801d0c2a0e540f88d591a3900b620a85b70b760c64016807e80670e5c404402d8b6e16ec18c8003021e001c002851b0c2a07c4016884d006600fc1498377039100fe1dc8a5c806710d4016c007068e16ec00180050a3616dc18c861503e204e4019802d036100ce1ac82a9000a16dc02f800a800f0d0c0028003001a001c009c0030ca6001400e8216801b342c2ab865307b639740a14007820614240b740058686000c32980050006001c00981e1000e00cc6b1800c80670fac09d400d80060ee40028007002600a4161803f053228fc0048695094600cc562804307be0f641eb83e70db2012c564858d001a1ddc3a885970b3616ac5e78bb5166e175c168894480970ee405b404380060014003801300121a5401f8029058612641dc8033158a28fc5218a7d001a1de437d804307c202545d9404393a224a45d58a5a807f000c0028007002600246b18df08027128c00e802700522d1c2f785e50bce113c0098231065e0adc14c826f0541004e04882bd1c5e02cc132803e801b0e844a54007801a0f9c002800d168e28fc00180290062158c1dc80530132012c0198059008601343bc87370012051c61e8007085219d2003c45900ae15840098bd317be2f245db8eb50b561c5438f8a9b151e2ac40038bf6802701440098605153d010e2b183b917c6010c02b81d30ac22f8202bc4451a4e01844824043968e00241dc8c3d0085012e0018053000a00345a380290062158c02c8a3f001237c451c8af913de163432b8c3d0e62198c253804b009a301a025c00300a627bc002800d168e00246f88059005200c42b18c3d0e62129c7168a390cc62be432b858d0096101402d821b00ae16342d987090b31012e02989ef168e00246f88563187a1cc42538a390cc62be432b858d004e012c02bc5bf0336015a030c1811c01015e51f8c06809730f43988bef17d6148449e813916e6051426b8b9317e232846ca4043968e051c04c80b6806308c40b0400d805200141dc8003001a010c1eb80531b72015c2098411009600240188061046209dc751806d00b62534176842d00ed01860068057085608841fe876f0c3500c600180091be238b4018823100b701b42168674806328e4398866300a627bc2538af9147e00c42df819b16b500c651f8a390e62198c4f784a715f2163401880ef06b6086c340835e80af1054006404d8b620dcc30286ae8097007401380290bca17b434485f5057a02a40598091007e15a418b400d80520014001800d009a01640258057046201b4219867480af013402c843100ad012e013802907121a54004801d077237c40a38be300b608c4751806d08660ec40258bdc80b72b3c56285bf0d5e02f202cc0050531013602683dc80af0ff406c861a809f02a430d404d801a00142db804d00de217c22584a4809b11f46c983fd0c35012616180b6801b001400685e50bea17b401483fd057900fe0c781b51c7e06ca018caf913de28e4398858d060600c42df85b080630c0c14483b6801b0f64226800d086e034c252400d800a) (q (ReplayFast.packedGroup 6 0xc427d8066804f001453e802505f60be43a9867d0c9e1cb425b8349006500960028ac8803b00144818ace8037266c70c8982802f001448180070022001c02d80050006240c70280710cae006c00b834b17060a0c01880ef014613ec01b8099008e20e400e402189d629f200dc50d002f009c54b401194be0f8453e400b825a11ea003c025126e000c002865700160044077810901fa145c04380710cea39840108007065e128c6dd8051007e023c10d811308ce031c1de812d02e607946f2829b0012073c3928c390dea048a003c9370016021c28b8675000a004408480fd0042000c730804f01de006c01783490cae17743bc8737028e001c00b8dcc80430d2c12684130055005e0108016805f01c42338229050d006e28b80710bea006c1f4802f086d008621d8aa4803704241cc400785be28f40034011926e0102005c0110a2e01c41f98ced061a002c65540179496294c50e8893193e293a008cb27000a24dc03880410022005c1a5811d04ad005e001884f008203bc0058e8b006e010c32b81cf00e23a44001884f0a2e0ef4096817303ca30e455d40118b26002c02e8005126e000c427804101de002c74580370086195c3c687470eee1a7400d83df002200841a5824d0826005a010c1cf009a0082008c6570eee1d446b38011134d013611189b28087195c39286f50eee1d44038800308ce18dc12d83df054a086c2cd858d06ae269a01bc037116a2aec4d9894b14be086c0f58060801701c41318b75001616e2020c0710a2e01aa01bc8b51366252c0378a5e8037195c00d8da31285008649d89490ae60f2c317401b8cae0e946d189a6801b098c00640118cae01fa002c005006e29b4002c34108fe164c00880050042010400d80158262142400a828303e6025412f80b90ab2105c0b4401b8082164c00880050042213c1248b8301de0e044c2801b09ee267200dc01b10a901060528004806304c45c1850d01f2040423a802a804333b461b834100f600841098040800b0d040028031070a0924008804307020ea403940458be611242488126800b001424b824900620234022804b0022014c135804c80a7001424c8005006201c4022824900220234053877d0e9a018c10d82a504be195c034808d014e014c3be40698be611242488621069207f2031cd67093a1eca029c0830fdd0116008806d043600c40028249092e195c04680a70efa1d342cc864d0fdd00c6043800586820012014c49f00e22dd4250825d0675001612480050022014c053877d070226140348a4911f50016002802586960092002c3410022164c002851700c6091c0388031126e01ac022824b0052083c65582a7098618ea035c17502e204b403540318022086c124807900ea09ac0184005800a00442c98063048e016e0388b7504ba0362002c0050436018a002c0630a2e00442c9824700e2016c0b881751aaa03ac096806b0a92324c0de800507d20e2a035c0d70401016e124801101de0414427805b0f65018e49b802080b7134c6b387550df20d5c035401186820042028c25b18f10046536847f0022013e1a6883704f601b2018c50f1151004623f801100620a0c0f98071007e04c4284801507c500c623f8011006207d428e807102e604b41b4803f84be0c9c153403188fe004424b80210452004401f80258a860642008c669191a0044052847f006200440128039002208cc05040398a1a124401c80991b76011e0e588ca8063004401282490042086c1198047006219bc3be874d009d011e09884e9013d009667680210452009429e80419a7a09342458505008237d40ea8d5d048a1efa008c47f002212641248011065e021404680a70efa1d346dd821b0b3a359c02d401180220214046804b049219bc3c1869d00c6022c04e8055043618bc1e487b680230044042824909320242008c085011a012c12486570cde1df43c1874d0122013c02380110c0201341038051065221b2008c0111c6202a2023c21b0492011c04b4085926e0212054c0830e91021604380210452119c28b8e31010900c632e8030814f0e0471e40a597060404050c50d0262027e23a8398813b0e044cc898b03ee260204ac071012a0d246ae8c5b053d0266001803900e202546ae836b053d017e1c0805e812f1cec046866f0f061a740cf867d070218bc4b2404f9ace081c3d9403f80060924718804f070200fa02dc38100b502560018b83069a37ca048c0210436012c04682bf0f6502361c082f0810f151c1f985170989021604180210436092460c83df0492132407783490cae28b41af87250b1a1bd41ab89a8810719ec40e40198032060c07c8e0880ff2284392402f882a00ba018c03114b1017e4c084ed13150046224801080632ac40e38a74804300c41a08003009219a401082ca806300840248946804301dc1a08e3100620084027c38112e9008603b834100420e0402f804f00d70284278898e809f01dc12480210702017c02780630a2e26744c78adf02c5018e1c0806280bf013c1c08669191a008403b807105060c4427d8063049a34f402f841306e20acc00b4063849201aa010c0770042013c1c08341049219a4646806d0682144c4d480791326018c1ef8d64804301dc295804f00ee0e040108249000600fe4c28295007d0086001806d0042092432a898513260ab44d4407b80be) (ReplayFast.packedGroup 5 0x3232003c90306820014003837d07061fc2003cd130fbd00161a4800312ce001c61e80070a36002400380050006195c0068b4d0cea19cc2748687001e1f74418895f0f1a1cb43bc8737075636dc0f2881b0faa0224413400f92be195c1bf82e713ee0042006c0071ac600240028003002e19cc3428687001e0dfc32b8d8f0eee26b4009800d0b7e073430283251215003e00780e90045005e0038009000a19d433985150d0e20c400280030cae210433c858f0f1a1cb400b800f104a20f440d86630099003e131800e802f209440d8c5301de102c078400f86920db400785b88013001c61e80070a36005c0038d63000a000c0048675003600342748013002216fc1bf81ed131e06fc4ba80450ac20b9c5708e6e80370034422858d0cae20c44128663037e0134407867b008a209a00bc007000a000c33a851505b9004e1bf89b080230dfc4ce400d907a0dfc4d440099ac6098c33a85bb069a0d2441b842d16ea0a9413d833704c604dc1b68c470019001e002800310d100160028003000e002428f8010800f000c003800900e2004c24f851f000a164c02e851d092e29f45648bf3004e03bc4d9817501ee07d445a401588d60052009c04f005100260038003000a00246b180131c0a3984015832f05e6013c6dd80a1005e086c2c6801707c212644b9401789b600da009c007002604c41a582830a1a00c427d8099008e36ec01d8cf901a9004e0048d63000e001400b8a7d1576004c1978dbb0436195c01a8032802f00246b180051576001400380090006358c00e801b002e26ca00dcd6307c212640028a5e802f195c54b894b09d6088c019401387c2126452f4009800a0024001890300230e7c4d9400992060044003800906960a0c286803109f602640238017069600c40018b83023214341418dbb046633e4009401780060d2c018850d0262164c31e80388013001c0088043000a014400e8017155e2a1c253866300122d6a00bc017000a009400485bf0b1a000c00286570eee0d7c34e821b00aa014c00d8e2b10e1014e32b878d0e5a16342df835f000a0d546298a9680a3001400180110086005c0288009801201142ee40518cae1c943a78ac90e463852026c4a7180d010e0088071009e2dd419b825d072501064d98269116900fe25384f9116900de015839f00362b944c6403589d62a5a019c0350c9a193c554859a804f163432b85971b461d4c3278e50802f00145674011800e240c00b8005002100760028a7c802f00144818017009e000c00e8027005e16fc17d874d0ee20f24317402f873e269a015c39f1305009e1cf89ae803b240c0038017009e0074013834b0506))) (q (q (ReplayFast.packedGroup 4 0x17c0038049045a01c4041885509da005430c82d71152026c0168bbd16820b3460140158be208542498178802300144a38000801f125c004400180020024007851f1919003e28d85de80030004004800f0a36155400a88688003000424f80088003003c36780010012146c4d940018012146c5678009001e146c00980111c0a00640008a968033146c038851d001638740fa81bb078e17c41b485dd028e097c153831f0331000624b80710a3a001c53e84a7129622d452f80f70102000408c8cab07be3acc61981e50375004e004851b10d1004600785550011003e00280090a362b12006c50d023e0122004c009001a3232003c6990126001a006c00f01b6003c00682490702300c1a789b10d9e0f9419184d31b1e26b4302802c801f00340028946801b002455d800d01b60042006c00d002e0a0c1a5803119f23502006c0091366004400b801300122a5c008865b002e0fe40048e0500321774007807d0042003200cc011002e0fe400482151bf20f7c1f583f5043615747028a7d09d624040208aa50a82006200dc23f003e38d41534017801221a2009c06d106e0d342ae400f828e2b346e4800f1591004600480051589003e2c881c4801b00fc53e40099206002400282d2801319cc3428234800b0d0400240079d1605d2002c007000a) (ReplayFast.packedGroup 3 0x1a004c377001100361b78006800300040a5400b8002286a003c007001300041bf838312c2000c473400780022012002c07700030d0400082c9002d00060008e89002e001448189a4800300140008013000e0024006827280130024003846f0025001e000847f0012127c00980090a3a01c40058001049219540088555000e07d40948173078e17c41b4825f06920d9c153846d00b20c7c0078d5b00bd003e5c783c517b5001e000801300120044367800f009208b402585550a3a092432a884f00ca017c003885509da005445480570136369200ac0710a3a17c41e3801b037615f401e40078aaa1474025884f00ca)) (q (ReplayFast.packedGroup 1 0x148400040038002000c003800912061f7a005c67500010016004800c8003000400280030015003600687f0801723d4003c375000e0e1400540079206) (ReplayFast.packedGroup 0 0x58003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22479 : (runProg 6 (evenMask 217) (s22479,get4 s22479 0) p22479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h63 h64 h69 h89 h94 h96 h100 h104 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s22479 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4810,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z808 u96 96),Z5492,(R Z808 u96 96),(R Z808 u96 96)⟩,Z1758,(R u126 Z2818 126)⟩,⟨⟨Z267,Z4964,Z267,Z267⟩,⟨(R u28 Z979 28),(R (R Z5795 u63 63) u127 127),(R u28 Z979 28),(R u28 Z979 28)⟩,(R u104 (R u71 Z2012 71) 104),(R u62 Z3190 62)⟩,⟨⟨Z477,Z5202,Z477,Z477⟩,⟨(R u7 Z1145 7),Z6852,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u100 Z2270 100),Z3596⟩,⟨⟨Z629,Z5379,Z629,Z629⟩,⟨(R u32 (R u28 Z1407 28) 32),Z7435,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2493,Z3861⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z879,Z5545,Z879,Z879⟩,Z1817,(R Z2876 u127 127)⟩,⟨⟨(R u7 Z316 7),Z5040,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5835,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R u104 (R u100 Z2074 100) 104),Z3351⟩,⟨⟨Z515,Z5230,Z515,Z515⟩,⟨(R u32 Z1193 32),(R Z6899 u116 116),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u100 Z2288 100),Z3675⟩,⟨⟨(R Z678 u46 46),Z5405,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z7536,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,(R (R (R Z2608 u113 113) u116 116) u122 122),Z4254⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4900 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,(R (R Z5585 u63 63) u127 127),Z909,Z909⟩,Z1897,(R u57 Z2933 57)⟩,⟨⟨(R u7 Z339 7),Z5073,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1073 u69 69),(R (R Z5859 u63 63) u127 127),(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2177,Z3428⟩,⟨⟨(R u28 Z549 28),(R (R Z5302 u63 63) u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 (R u89 Z1265 89) 121),(R Z7036 u116 116),(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,(R u126 Z2384 126),Z3756⟩,⟨⟨(R u7 Z714 7),Z5429,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1605 u127 127),Z7702,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2668,Z4654⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4937,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z950,Z5754,Z950,Z950⟩,(R (R (R Z1950 u40 40) u46 46) u54 54),(R u57 Z3022 57)⟩,⟨⟨(R u1 Z398 1),Z5098,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1105,(R Z6703 u116 116),Z1105,Z1105⟩,(R (R Z2238 u105 105) u123 123),Z3505⟩,⟨⟨Z577,(R (R Z5326 u63 63) u127 127),Z577,Z577⟩,⟨(R u28 Z1347 28),Z7224,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2448 u127 127),Z3803⟩,⟨⟨(R u71 Z751 71),Z5471,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,Z7795,Z1729,Z1729⟩,Z2748,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4824,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z814 1),Z5496,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1788 u36 36),(R Z2850 u63 63)⟩,⟨⟨Z291,Z4972,Z291,Z291⟩,⟨Z983,(R (R Z5801 u63 63) u127 127),Z983,Z983⟩,(R u71 Z2019 71),(R u126 Z3207 126)⟩,⟨⟨Z481,Z5206,Z481,Z481⟩,⟨(R u71 Z1158 71),Z6885,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2275,Z3613⟩,⟨⟨Z644,Z5385,Z644,Z644⟩,⟨Z1447,Z7458,Z1447,Z1447⟩,Z2499,Z3868⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4883,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z891,(R (R Z5558 u63 63) u127 127),Z891,Z891⟩,(R u104 (R u100 Z1849 100) 104),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨⟨(R u71 Z321 71),Z5045,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5841,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,(R u57 Z2089 57),Z3357⟩,⟨⟨Z522,Z5266,Z522,Z522⟩,⟨Z1212,Z6935,Z1212,Z1212⟩,(R Z2316 u46 46),Z3710⟩,⟨⟨Z689,(R (R Z5411 u63 63) u127 127),Z689,Z689⟩,⟨(R u62 Z1520 62),Z7604,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2613,Z4342⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4905,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z914,(R (R Z5716 u63 63) u127 127),Z914,Z914⟩,Z1905,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z362 71),Z5082,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1077,(R (R Z5868 u63 63) u127 127),Z1077,Z1077⟩,(R (R Z2186 u105 105) u122 122),Z3445⟩,⟨⟨(R u28 Z554 28),Z5310,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 (R u89 Z1274 89) 121),Z7059,(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,(R u126 Z2393 126),Z3763⟩,⟨⟨(R u7 Z722 7),Z5456,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z7773,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,Z2679,Z4734⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4945,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z966,Z5769,Z966,Z966⟩,Z1959,Z3071⟩,⟨⟨(R u65 Z424 65),(R (R Z5114 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1123 u94 94),Z6739,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2242,Z3521⟩,⟨⟨Z590,Z5363,Z590,Z590⟩,⟨(R u89 Z1381 89),Z7261,(R u89 Z1381 89),(R u89 Z1381 89)⟩,(R Z2452 u127 127),Z3821⟩,⟨⟨Z771,Z5476,Z771,Z771⟩,⟨(R u100 Z1740 100),Z7831,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R Z2769 u125 125),Z4790⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4859,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R (R Z5502 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u100 Z1792 100),Z2857⟩,⟨⟨(R Z296 u69 69),(R (R Z4978 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u28 Z988 28),Z5812,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u104 (R u100 Z2057 100) 104),(R u126 Z3304 126)⟩,⟨⟨Z486,Z5215,Z486,Z486⟩,⟨(R u71 Z1167 71),Z6889,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u100 Z2279 100),Z3633⟩,⟨⟨Z652,Z5393,Z652,Z652⟩,⟨(R u89 Z1484 89),(R Z7486 u116 116),(R u89 Z1484 89),(R u89 Z1484 89)⟩,(R u57 Z2518 57),Z3876⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4888 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z901,(R (R Z5571 u63 63) u127 127),Z901,Z901⟩,(R u104 (R u100 Z1857 100) 104),(R u104 Z2907 104)⟩,⟨⟨(R u71 Z329 71),(R (R Z5053 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1046,(R (R Z5846 u63 63) u127 127),Z1046,Z1046⟩,Z2140,Z3384⟩,⟨⟨Z529,(R (R Z5276 u63 63) u127 127),Z529,Z529⟩,⟨Z1224,Z6978,Z1224,Z1224⟩,Z2336,Z3716⟩,⟨⟨(R Z701 u94 94),(R (R Z5416 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u32 Z1556 32),Z7639,(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2632,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4922,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z938,Z5735,Z938,Z938⟩,(R Z1919 u69 69),(R u57 Z2945 57)⟩,⟨⟨(R u71 Z366 71),(R (R Z5087 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1082,Z6047,Z1082,Z1082⟩,Z2194,Z3456⟩,⟨⟨(R u28 Z560 28),Z5318,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 (R u89 Z1280 89) 121),Z7142,(R u121 (R u89 Z1280 89) 121),(R u121 (R u89 Z1280 89) 121)⟩,Z2402,Z3780⟩,⟨⟨(R u71 Z736 71),Z5462,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),Z7778,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2690 u36 36),Z4748⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4950,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z970,Z5777,Z970,Z970⟩,(R u7 Z1990 7),(R (R (R Z3118 u116 116) u122 122) u123 123)⟩,⟨⟨Z452,(R (R Z5182 u63 63) u127 127),Z452,Z452⟩,⟨(R Z1128 u94 94),Z6760,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2248,Z3545⟩,⟨⟨(R Z596 u92 92),Z5369,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1397 28),Z7291,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R (R Z2477 u46 46) u64 64),Z3827⟩,⟨⟨Z788,Z5481,Z788,Z788⟩,⟨Z1746,(R Z7852 u116 116),Z1746,Z1746⟩,(R u126 Z2803 126),(R (R Z4798 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u89 (R u65 Z854 65) 89),(R (R Z5507 u63 63) u127 127),(R u89 (R u65 Z854 65) 89),(R u89 (R u65 Z854 65) 89)⟩,(R u100 Z1797 100),(R Z2872 u127 127)⟩,⟨⟨(R u7 Z305 7),(R (R Z5020 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z999,(R (R Z5827 u63 63) u127 127),Z999,Z999⟩,(R u104 (R u100 Z2068 100) 104),Z3326⟩,⟨⟨Z491,(R (R Z5221 u63 63) u127 127),Z491,Z491⟩,⟨(R u71 Z1174 71),Z6894,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2284,Z3647⟩,⟨⟨Z663,Z5400,Z663,Z663⟩,⟨(R u62 Z1507 62),Z7513,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R Z2582 u54 54),Z3881⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4895,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z905,(R (R Z5580 u63 63) u127 127),Z905,Z905⟩,Z1871,(R u104 Z2914 104)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5058,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1054,(R (R Z5851 u63 63) u127 127),Z1054,Z1054⟩,(R Z2159 u46 46),Z3390⟩,⟨⟨Z543,(R (R Z5291 u63 63) u127 127),Z543,Z543⟩,⟨Z1231,Z7005,Z1231,Z1231⟩,(R (R Z2347 u105 105) u125 125),Z3735⟩,⟨⟨Z705,Z5424,Z705,Z705⟩,⟨(R (R Z1601 u96 96) u127 127),Z7659,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R (R (R Z2661 u113 113) u116 116) u123 123),Z4602⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4931,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z943,(R (R Z5746 u63 63) u127 127),Z943,Z943⟩,Z1924,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5093,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1100 u54 54),Z6315,(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2212,Z3498⟩,⟨⟨(R u28 Z566 28),Z5322,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u89 Z1322 89),Z7198,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z2432,Z3793⟩,⟨⟨(R u71 Z745 71),Z5466,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),Z7791,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2740 u54 54),Z4753⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4956,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z975 28),(R (R Z5785 u63 63) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,(R u7 Z1996 7),(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z467,Z5194,Z467,Z467⟩,⟨(R u7 Z1137 7),Z6789,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2255,Z3570⟩,⟨⟨Z609,Z5375,Z609,Z609⟩,⟨(R u32 (R u28 Z1401 28) 32),Z7367,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R u104 Z2485 104),Z3840⟩,⟨⟨Z802,Z5488,Z802,Z802⟩,(R u100 Z1752 100),(R u126 Z2812 126),Z4804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4811,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z809 u96 96),(R (R Z5493 u63 63) u127 127),(R Z809 u96 96),(R Z809 u96 96)⟩,Z1763,Z2825⟩,⟨⟨Z268,(R (R Z4965 u63 63) u127 127),Z268,Z268⟩,⟨Z980,Z5796,Z980,Z980⟩,(R u104 (R u71 Z2013 71) 104),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z478,Z5203,Z478,Z478⟩,⟨(R u7 Z1146 7),(R Z6854 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2271,Z3609⟩,⟨⟨Z632,Z5380,Z632,Z632⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7440,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R u104 Z2495 104),Z3862⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z5549,Z882,Z882⟩,(R u104 (R u100 Z1845 100) 104),(R Z2877 u127 127)⟩,⟨⟨(R u7 Z317 7),(R (R Z5041 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1019 u116 116),(R (R Z5836 u63 63) u127 127),(R Z1019 u116 116),(R Z1019 u116 116)⟩,(R u104 (R u100 Z2075 100) 104),Z3352⟩,⟨⟨Z517,Z5231,Z517,Z517⟩,⟨(R u32 Z1197 32),Z6900,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2291,Z3677⟩,⟨⟨Z679,Z5406,Z679,Z679⟩,⟨(R u62 (R u32 Z1516 32) 62),Z7538,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,(R (R (R Z2610 u113 113) u116 116) u122 122),Z4306⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4901,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z910,(R (R Z5586 u63 63) u127 127),Z910,Z910⟩,Z1898,(R u57 Z2935 57)⟩,⟨⟨(R u7 Z340 7),Z5078,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1074 u69 69),(R (R Z5861 u63 63) u127 127),(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2180,Z3430⟩,⟨⟨Z551,Z5305,Z551,Z551⟩,⟨(R u121 (R u89 Z1268 89) 121),Z7038,(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,(R u126 Z2386 126),Z3758⟩,⟨⟨(R u7 Z716 7),(R (R Z5430 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z7728 u116 116),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2671,(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4938,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z952,Z5759,Z952,Z952⟩,(R u104 Z1951 104),(R u57 Z3032 57)⟩,⟨⟨(R u65 Z415 65),Z5099,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1108,Z6713,Z1108,Z1108⟩,(R (R Z2239 u105 105) u123 123),Z3506⟩,⟨⟨Z579,Z5336,Z579,Z579⟩,⟨(R u28 Z1349 28),(R Z7225 u116 116),(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2449,Z3805⟩,⟨⟨Z754,(R (R Z5472 u63 63) u127 127),Z754,Z754⟩,⟨(R Z1736 u36 36),(R Z7796 u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2761,Z4770⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4825 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z817 1),Z5497,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1789 u36 36),Z2852⟩,⟨⟨Z293,Z4973,Z293,Z293⟩,⟨(R u28 Z985 28),Z5805,(R u28 Z985 28),(R u28 Z985 28)⟩,(R u71 Z2021 71),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z482,(R (R Z5207 u63 63) u127 127),Z482,Z482⟩,⟨(R u71 Z1161 71),Z6886,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u100 Z2276 100),Z3615⟩,⟨⟨(R Z646 u69 69),Z5387,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1461,(R Z7459 u116 116),Z1461,Z1461⟩,(R u104 Z2500 104),Z3873⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4884,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z892,Z5564,Z892,Z892⟩,(R u104 (R u100 Z1851 100) 104),(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u71 Z322 71),(R (R Z5046 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1023,(R (R Z5842 u63 63) u127 127),Z1023,Z1023⟩,(R u57 Z2095 57),Z3359⟩,⟨⟨Z523,(R (R Z5267 u63 63) u127 127),Z523,Z523⟩,⟨Z1215,Z6937,Z1215,Z1215⟩,(R Z2318 u46 46),Z3712⟩,⟨⟨Z691,Z5413,Z691,Z691⟩,⟨Z1553,Z7615,Z1553,Z1553⟩,Z2619,Z4350⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4906,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,Z5723,Z915,Z915⟩,Z1908,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z363 71),Z5084,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1078,(R (R Z5870 u63 63) u127 127),Z1078,Z1078⟩,(R (R Z2187 u105 105) u122 122),Z3447⟩,⟨⟨Z555,(R (R Z5312 u63 63) u127 127),Z555,Z555⟩,⟨(R u121 (R u89 Z1276 89) 121),Z7071,(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,(R u126 Z2394 126),Z3775⟩,⟨⟨(R u7 Z723 7),Z5457,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z7774 u116 116),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2681,Z4736⟩⟩,⟨⟨⟨Z184,Z4947,Z184,Z184⟩,⟨Z967,Z5772,Z967,Z967⟩,(R u104 Z1963 104),(R u28 Z3081 28)⟩,⟨⟨(R u89 (R u65 Z427 65) 89),Z5163,(R u89 (R u65 Z427 65) 89),(R u89 (R u65 Z427 65) 89)⟩,⟨(R Z1124 u94 94),Z6744,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2243,Z3524⟩,⟨⟨(R Z593 u92 92),Z5366,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1384,Z7262,Z1384,Z1384⟩,(R Z2453 u127 127),Z3823⟩,⟨⟨(R u32 Z774 32),Z5478,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1741 100),(R Z7832 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R (R Z2770 u113 113) u125 125),Z4793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u89 (R u65 Z845 65) 89),Z5503,(R u89 (R u65 Z845 65) 89),(R u89 (R u65 Z845 65) 89)⟩,(R u100 Z1793 100),Z2858⟩,⟨⟨(R Z297 u69 69),Z5010,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z989,(R (R Z5813 u63 63) u127 127),Z989,Z989⟩,(R u104 (R u100 Z2061 100) 104),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z487,Z5216,Z487,Z487⟩,⟨(R u71 Z1169 71),Z6890,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2281,Z3642⟩,⟨⟨Z653,(R (R Z5396 u63 63) u127 127),Z653,Z653⟩,⟨Z1487,(R Z7488 u116 116),Z1487,Z1487⟩,Z2560,Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4891,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z902,Z5573,Z902,Z902⟩,(R u100 Z1859 100),Z2908⟩,⟨⟨(R u71 Z330 71),(R (R Z5055 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1049,Z5847,Z1049,Z1049⟩,Z2145,Z3385⟩,⟨⟨Z535,Z5283,Z535,Z535⟩,⟨Z1227,Z6983,Z1227,Z1227⟩,(R (R Z2342 u105 105) u125 125),Z3718⟩,⟨⟨(R Z702 u94 94),(R (R Z5417 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1579 u63 63),Z7652,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2634,(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4923,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z940,Z5736,Z940,Z940⟩,(R Z1920 u69 69),(R u57 (R Z2948 u25 25) 57)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5088,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1087,Z6067,Z1087,Z1087⟩,Z2196,Z3458⟩,⟨⟨(R u28 Z563 28),Z5319,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1288,Z7144,Z1288,Z1288⟩,Z2412,Z3782⟩,⟨⟨(R u71 Z739 71),(R (R Z5463 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1668 1),Z7779,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2691 u36 36),Z4749⟩⟩,⟨⟨⟨Z188,(R (R Z4951 u63 63) u127 127),Z188,Z188⟩,⟨(R u28 Z972 28),Z5781,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u7 Z1992 7),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z453,(R (R Z5186 u63 63) u127 127),Z453,Z453⟩,⟨Z1129,Z6761,Z1129,Z1129⟩,Z2249,Z3547⟩,⟨⟨(R Z597 u92 92),Z5371,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1398 28),(R Z7292 u116 116),(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R (R (R Z2478 u40 40) u46 46) u64 64),Z3829⟩,⟨⟨Z791,Z5482,Z791,Z791⟩,(R u100 Z1749 100),(R u126 Z2806 126),Z4799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4867 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R (R Z5508 u63 63) u127 127),Z864,Z864⟩,(R u100 Z1799 100),(R Z2873 u127 127)⟩,⟨⟨(R u7 Z306 7),Z5023,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1002,(R (R Z5831 u63 63) u127 127),Z1002,Z1002⟩,(R u104 (R u100 Z2069 100) 104),Z3327⟩,⟨⟨Z493,Z5224,Z493,Z493⟩,⟨(R u71 Z1175 71),Z6895,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u100 Z2285 100),Z3649⟩,⟨⟨(R Z675 u46 46),Z5401,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1509 62),Z7518,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2585 u54 54),Z4014⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4896,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z906,Z5581,Z906,Z906⟩,Z1879,(R u104 Z2920 104)⟩,⟨⟨Z334,Z5059,Z334,Z334⟩,⟨Z1058,(R (R Z5852 u63 63) u127 127),Z1058,Z1058⟩,(R Z2161 u46 46),Z3422⟩,⟨⟨Z544,Z5296,Z544,Z544⟩,⟨(R Z1232 u96 96),Z7006,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u126 Z2377 126),Z3738⟩,⟨⟨(R u7 Z707 7),Z5425,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z7683 u116 116),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,(R (R (R Z2663 u113 113) u116 116) u123 123),Z4614⟩⟩,⟨⟨⟨Z141,Z4934,Z141,Z141⟩,⟨Z945,Z5748,Z945,Z945⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z387,Z5095,Z387,Z387⟩,⟨(R Z1101 u54 54),(R Z6343 u116 116),(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2213,Z3500⟩,⟨⟨Z573,Z5323,Z573,Z573⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z7199,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2434,Z3799⟩,⟨⟨(R u71 Z746 71),Z5467,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R Z7792 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2741 u54 54),Z4762⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4959,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z976,(R (R Z5787 u63 63) u127 127),Z976,Z976⟩,(R u7 Z1997 7),(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z469,Z5197,Z469,Z469⟩,⟨(R u7 Z1139 7),Z6790,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2258,Z3589⟩,⟨⟨Z620,Z5376,Z620,Z620⟩,⟨(R u28 Z1404 28),(R Z7368 u116 116),(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2487,Z3854⟩,⟨⟨(R Z805 u96 96),Z5489,(R Z805 u96 96),(R Z805 u96 96)⟩,(R u100 Z1753 100),(R u126 Z2813 126),Z4807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4812 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z810 u96 96),Z5494,(R Z810 u96 96),(R Z810 u96 96)⟩,Z1765,Z2826⟩,⟨⟨Z287,Z4968,Z287,Z287⟩,⟨(R u28 Z981 28),Z5799,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u71 Z2016 71),(R u126 Z3201 126)⟩,⟨⟨Z479,Z5204,Z479,Z479⟩,⟨(R u7 Z1148 7),Z6855,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2272,Z3610⟩,⟨⟨Z635,(R (R Z5381 u63 63) u127 127),Z635,Z635⟩,⟨(R u32 (R u28 Z1412 28) 32),Z7454,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,(R u104 Z2497 104),Z3863⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4875 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z885,(R (R Z5550 u63 63) u127 127),Z885,Z885⟩,(R u100 Z1846 100),Z2878⟩,⟨⟨(R u71 Z319 71),Z5042,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5837 u63 63) u127 127),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,(R u104 Z2080 104),Z3353⟩,⟨⟨Z518,Z5232,Z518,Z518⟩,⟨Z1205,Z6923,Z1205,Z1205⟩,Z2295,Z3706⟩,⟨⟨Z683,(R (R Z5407 u63 63) u127 127),Z683,Z683⟩,⟨(R u62 Z1518 62),Z7597,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R (R Z2611 u113 113) u122 122),(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4902 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z911,Z5714,Z911,Z911⟩,Z1902,(R u57 Z2936 57)⟩,⟨⟨(R u7 Z342 7),Z5079,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1075 u69 69),(R (R Z5862 u63 63) u127 127),(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R (R Z2183 u105 105) u122 122),Z3441⟩,⟨⟨(R u28 Z552 28),Z5308,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 (R u89 Z1270 89) 121),Z7044,(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,(R u126 Z2390 126),Z3759⟩,⟨⟨(R u7 Z719 7),Z5454,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7769,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2675,(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4941,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z961,(R (R Z5760 u63 63) u127 127),Z961,Z961⟩,(R u104 Z1952 104),(R u57 Z3033 57)⟩,⟨⟨(R u65 Z418 65),Z5100,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1114,Z6731,Z1114,Z1114⟩,(R Z2240 u123 123),Z3517⟩,⟨⟨Z585,Z5337,Z585,Z585⟩,⟨Z1358,Z7258,Z1358,Z1358⟩,(R Z2450 u127 127),Z3806⟩,⟨⟨Z758,Z5474,Z758,Z758⟩,⟨(R Z1738 u36 36),(R Z7828 u116 116),(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R (R Z2766 u113 113) u125 125),Z4782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4857,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R (R Z5498 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1790 u36 36),Z2854⟩,⟨⟨(R Z294 u69 69),Z4976,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z986,(R (R Z5806 u63 63) u127 127),Z986,Z986⟩,(R u71 Z2022 71),(R u126 Z3301 126)⟩,⟨⟨Z483,Z5208,Z483,Z483⟩,⟨(R u71 Z1163 71),Z6887,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u100 Z2277 100),Z3619⟩,⟨⟨(R Z650 u69 69),Z5388,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1469 u25 25),Z7460,(R Z1469 u25 25),(R Z1469 u25 25)⟩,(R u57 Z2509 57),Z3874⟩⟩,⟨⟨⟨Z35,Z4886,Z35,Z35⟩,⟨Z894,(R (R Z5565 u63 63) u127 127),Z894,Z894⟩,(R u100 Z1853 100),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨⟨(R u71 Z327 71),Z5048,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1032,Z5844,Z1032,Z1032⟩,Z2105,Z3375⟩,⟨⟨Z525,Z5271,Z525,Z525⟩,⟨Z1220,Z6950,Z1220,Z1220⟩,(R Z2320 u46 46),Z3713⟩,⟨⟨Z696,(R (R Z5414 u63 63) u127 127),Z696,Z696⟩,⟨(R u32 Z1554 32),(R Z7630 u116 116),(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2620,Z4362⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4919,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z916,(R (R Z5724 u63 63) u127 127),Z916,Z916⟩,Z1909,(R u57 Z2942 57)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5085,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1079,(R (R Z5871 u63 63) u127 127),Z1079,Z1079⟩,(R Z2188 u122 122),Z3452⟩,⟨⟨(R u28 Z556 28),Z5316,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 (R u89 Z1277 89) 121),Z7073,(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,Z2396,Z3776⟩,⟨⟨(R u7 Z725 7),Z5458,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u32 Z1630 32) u64 64),Z7775,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,Z2684,Z4737⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4948,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z968,Z5774,Z968,Z968⟩,Z1975,(R u28 Z3091 28)⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z5176,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,⟨(R Z1126 u94 94),Z6749,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2245,Z3525⟩,⟨⟨Z594,Z5367,Z594,Z594⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z7263 u116 116),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,Z2454,Z3824⟩,⟨⟨(R u32 Z777 32),Z5479,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1743,(R Z7849 u116 116),Z1743,Z1743⟩,(R (R Z2771 u113 113) u125 125),Z4796⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R Z5505 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u100 Z1794 100),Z2863⟩,⟨⟨(R Z298 u69 69),(R (R Z5011 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z990 28),(R (R Z5815 u63 63) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,(R u104 (R u100 Z2062 100) 104),Z3318⟩,⟨⟨Z488,Z5219,Z488,Z488⟩,⟨(R u71 Z1171 71),Z6892,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u100 Z2282 100),Z3644⟩,⟨⟨Z654,Z5397,Z654,Z654⟩,⟨(R (R Z1497 u94 94) u125 125),Z7492,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2576,Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4892,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z903,Z5575,Z903,Z903⟩,(R u104 (R u100 Z1862 100) 104),(R u104 Z2912 104)⟩,⟨⟨(R u71 Z331 71),(R (R Z5056 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1051,Z5848,Z1051,Z1051⟩,Z2151,Z3386⟩,⟨⟨Z540,(R (R Z5284 u63 63) u127 127),Z540,Z540⟩,⟨(R Z1229 u96 96),Z6988,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R (R Z2344 u105 105) u125 125),Z3719⟩,⟨⟨(R Z703 u94 94),Z5420,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1591,Z7653,Z1591,Z1591⟩,Z2658,Z4570⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4926,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z941,(R (R Z5742 u63 63) u127 127),Z941,Z941⟩,(R Z1921 u69 69),(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z368 71),Z5091,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1088,Z6175,Z1088,Z1088⟩,Z2198,Z3488⟩,⟨⟨Z564,Z5320,Z564,Z564⟩,⟨(R u28 Z1302 28),(R Z7150 u116 116),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R Z2427 u63 63),Z3783⟩,⟨⟨(R u71 Z740 71),Z5464,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),(R Z7780 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2719,(R (R Z4750 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4952,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z973,(R (R Z5782 u63 63) u127 127),Z973,Z973⟩,(R u7 Z1993 7),(R (R (R (R Z3121 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨Z456,(R (R Z5192 u63 63) u127 127),Z456,Z456⟩,⟨(R u7 Z1132 7),(R Z6762 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2252,Z3566⟩,⟨⟨(R Z598 u92 92),(R (R Z5372 u63 63) u127 127),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7296,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R (R Z2479 u40 40) u64 64),Z3830⟩,⟨⟨Z797,Z5485,Z797,Z797⟩,(R u100 Z1750 100),(R u126 Z2807 126),Z4802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4869,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z871,Z5540,Z871,Z871⟩,Z1803,Z2874⟩,⟨⟨(R u7 Z314 7),(R (R Z5028 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1008,Z5833,Z1008,Z1008⟩,(R u104 Z2070 104),Z3335⟩,⟨⟨Z503,Z5225,Z503,Z503⟩,⟨Z1177,Z6897,Z1177,Z1177⟩,(R u100 Z2286 100),Z3651⟩,⟨⟨(R Z676 u46 46),(R (R Z5402 u63 63) u127 127),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u62 Z1510 62),Z7532,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2586 u54 54),(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4897 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,Z5582,Z907,Z907⟩,Z1885,(R u104 Z2924 104)⟩,⟨⟨(R u7 Z335 7),Z5067,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1070 u69 69),(R (R Z5856 u63 63) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R Z2162 u46 46),Z3425⟩,⟨⟨Z545,(R (R Z5297 u63 63) u127 127),Z545,Z545⟩,⟨(R Z1233 u96 96),(R Z7007 u116 116),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u126 Z2380 126),Z3739⟩,⟨⟨(R u7 Z710 7),Z5427,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z7687 u116 116),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R (R Z2664 u116 116) u123 123),(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨Z162,Z4935,Z162,Z162⟩,⟨Z947,(R (R Z5749 u63 63) u127 127),Z947,Z947⟩,(R (R (R Z1948 u40 40) u46 46) u54 54),(R u57 Z3020 57)⟩,⟨⟨(R u1 Z389 1),Z5096,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1102 u54 54),Z6457,(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2233,Z3501⟩,⟨⟨Z574,Z5324,Z574,Z574⟩,⟨Z1341,(R Z7200 u116 116),Z1341,Z1341⟩,Z2438,Z3800⟩,⟨⟨(R u71 Z748 71),Z5468,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1706 u105 105) u113 113),Z7793,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R Z2743 u54 54),Z4766⟩⟩,⟨⟨⟨Z247,Z4960,Z247,Z247⟩,⟨Z977,(R (R Z5788 u63 63) u127 127),Z977,Z977⟩,(R u104 (R u71 Z2007 71) 104),(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z470,Z5198,Z470,Z470⟩,⟨(R u7 Z1141 7),(R Z6791 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2261,Z3593⟩,⟨⟨Z625,Z5377,Z625,Z625⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7420,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R u104 Z2489 104),Z3859⟩,⟨⟨Z806,Z5490,Z806,Z806⟩,(R u100 Z1754 100),(R u126 Z2815 126),Z4808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4822,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,Z5495,Z811,Z811⟩,(R Z1787 u36 36),Z2848⟩,⟨⟨Z290,Z4969,Z290,Z290⟩,⟨Z982,Z5800,Z982,Z982⟩,(R u71 Z2018 71),(R u126 Z3202 126)⟩,⟨⟨Z480,Z5205,Z480,Z480⟩,⟨(R u7 Z1149 7),Z6884,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u100 Z2273 100),Z3611⟩,⟨⟨Z641,Z5383,Z641,Z641⟩,⟨(R u32 (R u28 Z1413 28) 32),Z7457,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,(R u104 Z2498 104),Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4882 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z887,Z5557,Z887,Z887⟩,(R u100 Z1848 100),Z2885⟩,⟨⟨(R u71 Z320 71),Z5044,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5840,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u57 Z2086 57),Z3355⟩,⟨⟨Z519,(R (R Z5234 u63 63) u127 127),Z519,Z519⟩,⟨Z1209,Z6932,Z1209,Z1209⟩,Z2310,Z3708⟩,⟨⟨Z685,Z5410,Z685,Z685⟩,⟨(R u62 Z1519 62),Z7601,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R (R Z2612 u116 116) u122 122),Z4329⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4903 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z912,Z5715,Z912,Z912⟩,Z1903,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z361 71),Z5081,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1076,(R (R Z5867 u63 63) u127 127),Z1076,Z1076⟩,(R (R Z2185 u105 105) u122 122),Z3443⟩,⟨⟨Z553,(R (R Z5309 u63 63) u127 127),Z553,Z553⟩,⟨(R u121 (R u89 Z1271 89) 121),Z7049,(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,(R u126 Z2391 126),Z3762⟩,⟨⟨(R u7 Z720 7),Z5455,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u32 Z1614 32),Z7772,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2677,(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4942,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z964,Z5768,Z964,Z964⟩,(R u104 Z1954 104),(R u57 Z3034 57)⟩,⟨⟨(R u89 (R u65 Z421 65) 89),(R (R Z5101 u63 63) u127 127),(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,⟨Z1115,Z6733,Z1115,Z1115⟩,(R (R Z2241 u105 105) u123 123),Z3519⟩,⟨⟨Z587,(R (R Z5339 u63 63) u127 127),Z587,Z587⟩,⟨(R u89 Z1379 89),Z7259,(R u89 Z1379 89),(R u89 Z1379 89)⟩,(R Z2451 u127 127),Z3818⟩,⟨⟨(R u32 Z770 32),Z5475,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u100 Z1739 100),(R Z7830 u116 116),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R (R Z2767 u113 113) u125 125),(R (R Z4783 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4858 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z5500,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1791,Z2855⟩,⟨⟨(R Z295 u69 69),Z4977,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z987 28),(R (R Z5810 u63 63) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,(R u71 Z2023 71),(R u126 Z3302 126)⟩,⟨⟨Z485,Z5212,Z485,Z485⟩,⟨(R u71 Z1165 71),Z6888,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2278,Z3620⟩,⟨⟨(R Z651 u69 69),(R (R Z5389 u63 63) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1470 u25 25),(R Z7484 u116 116),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R u57 Z2512 57),Z3875⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4887,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,Z5570,Z897,Z897⟩,(R u104 (R u100 Z1855 100) 104),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨⟨(R u71 Z328 71),Z5052,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1044,Z5845,Z1044,Z1044⟩,Z2138,Z3382⟩,⟨⟨Z526,Z5275,Z526,Z526⟩,⟨Z1221,Z6955,Z1221,Z1221⟩,Z2330,Z3715⟩,⟨⟨(R Z699 u94 94),Z5415,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u32 Z1555 32),Z7631,(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2623,(R (R Z4365 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4921,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z5730,Z926,Z926⟩,Z1914,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z365 71),Z5086,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1081,(R (R Z5872 u63 63) u127 127),Z1081,Z1081⟩,Z2189,Z3454⟩,⟨⟨(R u28 Z558 28),Z5317,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 (R u89 Z1279 89) 121),Z7141,(R u121 (R u89 Z1279 89) 121),(R u121 (R u89 Z1279 89) 121)⟩,Z2401,Z3778⟩,⟨⟨(R u71 Z733 71),Z5459,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),Z7776,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2689 u36 36),Z4745⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4949,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z969,Z5775,Z969,Z969⟩,Z1977,(R Z3092 u64 64)⟩,⟨⟨Z440,Z5181,Z440,Z440⟩,⟨(R Z1127 u94 94),Z6755,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2246,Z3531⟩,⟨⟨(R Z595 u92 92),Z5368,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z7264,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R (R (R Z2475 u40 40) u46 46) u64 64),Z3825⟩,⟨⟨Z785,(R (R Z5480 u63 63) u127 127),Z785,Z785⟩,⟨Z1744,(R Z7851 u116 116),Z1744,Z1744⟩,(R u126 Z2800 126),Z4797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4863,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u89 (R u65 Z851 65) 89),Z5506,(R u89 (R u65 Z851 65) 89),(R u89 (R u65 Z851 65) 89)⟩,(R u100 Z1796 100),Z2864⟩,⟨⟨(R u7 Z304 7),Z5015,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z997,(R (R Z5816 u63 63) u127 127),Z997,Z997⟩,(R u104 (R u100 Z2067 100) 104),Z3322⟩,⟨⟨Z490,Z5220,Z490,Z490⟩,⟨(R u71 Z1172 71),Z6893,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u100 Z2283 100),Z3645⟩,⟨⟨Z657,Z5399,Z657,Z657⟩,⟨(R u62 (R u32 Z1504 32) 62),Z7508,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,(R Z2581 u54 54),Z3879⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4893 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z904,(R (R Z5576 u63 63) u127 127),Z904,Z904⟩,(R (R u100 Z1868 100) u116 116),Z2913⟩,⟨⟨(R u71 Z332 71),Z5057,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1053,(R (R Z5849 u63 63) u127 127),Z1053,Z1053⟩,(R Z2157 u46 46),Z3388⟩,⟨⟨Z541,Z5290,Z541,Z541⟩,⟨(R Z1230 u96 96),Z7002,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R (R Z2346 u105 105) u125 125),Z3733⟩,⟨⟨(R Z704 u94 94),Z5421,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1600 u96 96),Z7657,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R (R (R Z2660 u113 113) u116 116) u123 123),(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4927,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z942,Z5745,Z942,Z942⟩,(R Z1923 u69 69),(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5092,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1098 u54 54),Z6313,(R Z1098 u54 54),(R Z1098 u54 54)⟩,Z2207,Z3489⟩,⟨⟨(R u28 Z565 28),Z5321,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1313 u25 25),Z7193,(R Z1313 u25 25),(R Z1313 u25 25)⟩,Z2428,Z3784⟩,⟨⟨(R u71 Z742 71),Z5465,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),Z7783,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2735,Z4752⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4955,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z974,Z5784,Z974,Z974⟩,(R u7 Z1995 7),(R (R (R Z3123 u92 92) u116 116) u122 122)⟩,⟨⟨Z459,Z5193,Z459,Z459⟩,⟨(R u7 Z1135 7),Z6784,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2254,Z3569⟩,⟨⟨Z599,Z5373,Z599,Z599⟩,⟨(R u32 (R u28 Z1400 28) 32),Z7298,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R (R (R Z2480 u40 40) u46 46) u64 64),Z3833⟩,⟨⟨Z799,(R (R Z5487 u63 63) u127 127),Z799,Z799⟩,(R u100 Z1751 100),(R u126 Z2809 126),Z4803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4870,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z877,(R (R Z5541 u63 63) u127 127),Z877,Z877⟩,Z1805,(R Z2875 u127 127)⟩,⟨⟨(R u7 Z315 7),Z5036,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1017 u92 92),(R (R Z5834 u63 63) u127 127),(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u104 (R u100 Z2073 100) 104),Z3337⟩,⟨⟨Z514,Z5229,Z514,Z514⟩,⟨Z1182,Z6898,Z1182,Z1182⟩,Z2287,Z3663⟩,⟨⟨(R Z677 u46 46),Z5404,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z7535,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,(R (R (R Z2607 u113 113) u116 116) u122 122),(R (R Z4186 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4899,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,(R (R Z5583 u63 63) u127 127),Z908,Z908⟩,Z1894,(R Z2926 u116 116)⟩,⟨⟨(R u7 Z337 7),Z5068,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1072 u69 69),Z5858,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2175,Z3427⟩,⟨⟨Z546,Z5301,Z546,Z546⟩,⟨(R Z1234 u96 96),(R Z7032 u116 116),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u126 Z2382 126),Z3754⟩,⟨⟨(R u7 Z713 7),Z5428,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z7701,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2667,(R (R Z4646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4936 u63 63) u127 127),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z948,(R (R Z5752 u63 63) u127 127),Z948,Z948⟩,(R (R Z1949 u46 46) u54 54),(R u57 Z3021 57)⟩,⟨⟨(R u1 Z396 1),Z5097,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1103,(R Z6695 u116 116),Z1103,Z1103⟩,(R (R Z2236 u105 105) u123 123),Z3503⟩,⟨⟨Z576,Z5325,Z576,Z576⟩,⟨(R u28 Z1346 28),Z7223,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2440,Z3801⟩,⟨⟨(R u71 Z749 71),Z5470,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R Z7794 u116 116),Z1712,Z1712⟩,(R Z2744 u54 54),(R (R Z4767 u63 63) u127 127)⟩⟩,⟨⟨⟨Z261,Z4963,Z261,Z261⟩,⟨(R u28 Z978 28),Z5794,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u104 (R u71 Z2010 71) 104),(R u62 Z3183 62)⟩,⟨⟨Z476,Z5201,Z476,Z476⟩,⟨(R u7 Z1143 7),Z6815,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2269,Z3595⟩,⟨⟨Z628,Z5378,Z628,Z628⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7425,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R u104 Z2491 104),Z3860⟩,⟨⟨(R Z807 u96 96),Z5491,(R Z807 u96 96),(R Z807 u96 96)⟩,Z1755,(R u126 Z2816 126),Z4809⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22479 ok22479)
