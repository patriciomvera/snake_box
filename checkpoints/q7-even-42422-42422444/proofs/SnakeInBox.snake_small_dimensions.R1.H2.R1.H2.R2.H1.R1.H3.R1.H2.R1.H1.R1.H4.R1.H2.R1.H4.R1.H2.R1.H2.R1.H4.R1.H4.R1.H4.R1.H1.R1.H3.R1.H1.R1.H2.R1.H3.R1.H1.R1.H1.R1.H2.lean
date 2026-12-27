import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s36601 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13422878792) (lf 90117) (lf 90117)) (node (lf 126455045701766) (lf 1053952271081603112) (lf 126455045701766) (lf 126455045701766)) (node (lf 16040845519) (lf 8412679184486756958292) (lf 16040845519) (lf 16040845519)) (node (lf 132507192058063) (lf 891789696731480076) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 614411) (lf 15435874344) (lf 614411) (lf 614411)) (node (lf 1450033) (lf 8043699245025388494892) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 1103472077786349576) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3187075) (lf 7674674279463350894614) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 117661971955796) (lf 12013756563) (lf 12013756563)) (node (lf 15235342531) (lf 112156629106742) (lf 15235342531) (lf 15235342531)) (node (lf 53332690001999) (lf 6789077433839769534472) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211569) (lf 7453250307880231714852) (lf 3211569) (lf 3211569))) (node (node (lf 2214846491) (lf 1116978477548388380) (lf 2214846491) (lf 2214846491)) (node (lf 114362699792520) (lf 1117024657037197370) (lf 114362699792520) (lf 114362699792520)) (node (lf 1071983720075411622) (lf 909801898499457032) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391835) (lf 936842187961401386) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335431) (lf 117656804573224) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 981902372551442472) (lf 31338833158153) (lf 31338833158153)) (node (lf 132505178579145) (lf 9150621005030519259220) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107217) (lf 7674539170375017906196) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 918828891648401540) (lf 12080070708) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3959873587) (lf 1026915279752134700) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 1103500666968145956) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 7305631313796454940698) (lf 3178765) (lf 3178765))) (node (node (lf 117110136283269) (lf 125358956118106) (lf 117110136283269) (lf 117110136283269)) (node (lf 56630687899719) (lf 1080983764853276726) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510288929) (lf 7305631303900850290696) (lf 6510288929) (lf 6510288929)) (node (lf 3440955) (lf 891802893152731172) (lf 3440955) (lf 3440955))) (node (node (lf 2885984291) (lf 9150566931048665137180) (lf 2885984291) (lf 2885984291)) (node (lf 120410416439491) (lf 963880277863219272) (lf 120410416439491) (lf 120410416439491)) (node (lf 57731139051561) (lf 666609715228344332) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539301) (lf 909828284765208632) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630814725) (lf 136348502524000) (lf 4630814725) (lf 4630814725)) (node (lf 11544125602) (lf 1080990361923141672) (lf 11544125602) (lf 11544125602)) (node (lf 14430150867) (lf 9150639020528540401750) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 747678908983590932) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 14362001462) (lf 2214731789) (lf 2214731789)) (node (lf 1098979476296319140) (lf 7822320306140008218676) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119311374647496) (lf 134703731245130) (lf 119311374647496) (lf 119311374647496)) (node (lf 3211543) (lf 891797393312874522) (lf 3211543) (lf 3211543))) (node (node (lf 50031738724379) (lf 136354877866086) (lf 50031738724379) (lf 50031738724379)) (node (lf 8486430125394151096454) (lf 963880277192015930) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772442819) (lf 7453232278088559411208) (lf 15772442819) (lf 15772442819)) (node (lf 3293511) (lf 7674674288259443916838) (lf 3293511) (lf 3293511))) (node (node (lf 55528894275619) (lf 981879282806915112) (lf 55528894275619) (lf 55528894275619)) (node (lf 121510062301387) (lf 1117002666804510792) (lf 121510062301387) (lf 121510062301387)) (node (lf 131407411962059) (lf 7453178237092054122508) (lf 131407411962059) (lf 131407411962059)) (node (lf 3309935) (lf 936857579513495620) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1630343) (lf 125354795368476) (lf 1630343) (lf 1630343)) (node (lf 130303739125901) (lf 1080958476085542956) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531272257522515988) (lf 1080989262411497568) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2039929) (lf 972858889278619668) (lf 2039929) (lf 2039929))) (node (node (lf 11879587985) (lf 116561655005256) (lf 11879587985) (lf 11879587985)) (node (lf 172627285393450) (lf 1116991671688233012) (lf 172627285393450) (lf 172627285393450)) (node (lf 122610245001371) (lf 630578721601978376) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326241) (lf 828750299346173984) (lf 3326241) (lf 3326241))) (node (node (lf 1279039888305635340) (lf 774704904257503260) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 57729796874309) (lf 1080980466318344250) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616135) (lf 7674674271766769500168) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260753) (lf 936839988938145830) (lf 3260753) (lf 3260753))) (node (node (lf 810742502000967812) (lf 119852807667752) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7449747535) (lf 8486484170782192386124) (lf 7449747535) (lf 7449747535)) (node (lf 15906676941) (lf 6272640659568023879692) (lf 15906676941) (lf 15906676941)) (node (lf 3219847) (lf 936859780147445834) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 14630838362) (lf 155659) (lf 155659)) (node (lf 31338833174565) (lf 112156629106728) (lf 31338833174565) (lf 31338833174565)) (node (lf 53331750395977) (lf 8486484175180238897236) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943823) (lf 7674737324360576057356) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000833945388945089052676) (lf 98967589650476) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494582086001678942224) (lf 7896161321232462676012) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881943) (lf 134699302060040) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260675) (lf 82470351962134) (lf 3260675) (lf 3260675))) (node (node (lf 46731190509587) (lf 126458065109076) (lf 46731190509587) (lf 46731190509587)) (node (lf 46734143692867) (lf 963886874261880886) (lf 46734143692867) (lf 46734143692867)) (node (lf 12913148743045081579550) (lf 675614717875765256) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375413) (lf 6789194542823244169252) (lf 3375413) (lf 3375413))) (node (node (lf 6375596059) (lf 8486403079600620503068) (lf 6375596059) (lf 6375596059)) (node (lf 1663051) (lf 918844281589432392) (lf 1663051) (lf 1663051)) (node (lf 57731273498665) (lf 8191327221019652587528) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162463) (lf 7969822198936891752496) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1597603) (lf 1035937872303685643) (lf 1597603) (lf 1597603)) (node (lf 57728186064937) (lf 1035947767908483112) (lf 57728186064937) (lf 57728186064937)) (node (lf 1080978823360118984) (lf 8486484176279750525014) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507124990128) (lf 720657308803399700) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 385041) (lf 117659824472116) (lf 385041) (lf 385041)) (node (lf 1482805) (lf 1116987273641721900) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 134701986119728) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326221) (lf 6272640667264605274138) (lf 3326221) (lf 3326221))) (node (node (lf 954862087049461892) (lf 136354072559706) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 98531217821735768226848774) (lf 128649974775862) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6913040483) (lf 6272631650169745866760) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 972867686445547556) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 1116978477548699676) (lf 11476967587) (lf 11476967587)) (node (lf 1053962173398221003) (lf 8855401035659521736776) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66527500509225) (lf 7969660049559096819724) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539303) (lf 7453376419664914595896) (lf 3539303) (lf 3539303)))) (node (node (node (lf 10000375941) (lf 1117019160485757030) (lf 10000375941) (lf 10000375941)) (node (lf 15704875170) (lf 810742494550982700) (lf 15704875170) (lf 15704875170)) (node (lf 14698602707) (lf 1053962166686449754) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 792714902841458708) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 16107044918) (lf 3288473609) (lf 3288473609)) (node (lf 31339772698647) (lf 8412616116499787612212) (lf 31339772698647) (lf 31339772698647)) (node (lf 136354006204616) (lf 5682227753418909384712) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326231) (lf 7674737332057157451802) (lf 3326231) (lf 3326231))) (node (node (lf 120407060603027) (lf 774704900767809564) (lf 120407060603027) (lf 120407060603027)) (node (lf 1646665) (lf 1035937872303685690) (lf 1646665) (lf 1646665)) (node (lf 55531981545509) (lf 747672311913824264) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162443) (lf 8781478932684030279718) (lf 3162443) (lf 3162443))) (node (node (lf 55528088969221) (lf 1053936877918584872) (lf 55528088969221) (lf 55528088969221)) (node (lf 130305886871693) (lf 9150611991234194735176) (lf 130305886871693) (lf 130305886871693)) (node (lf 1071986469458690250) (lf 6125039685380314759180) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3391859) (lf 972888576092618820) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79791760605864921497911300) (lf 136349911810076) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 94564442914860) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237781) (lf 1117019159478976608) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712106168) (lf 7674755343157132083220) (lf 16712106168) (lf 16712106168))) (node (node (lf 1204243) (lf 125357748158536) (lf 1204243) (lf 1204243)) (node (lf 1515697) (lf 6442926134) (lf 1515697) (lf 1515697)) (node (lf 999920078253801626) (lf 6124985639985762959368) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227943) (lf 891800694129475616) (lf 3227943) (lf 3227943))) (node (node (lf 88521223397517) (lf 8855211860285916020764) (lf 88521223397517) (lf 88521223397517)) (node (lf 57729259970569) (lf 119853210615866) (lf 57729259970569) (lf 57729259970569)) (node (lf 61029808136231) (lf 909801896486141960) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 7305703380186586021930) (lf 3391829) (lf 3391829))) (node (node (lf 8412526040113556504708) (lf 136347495350312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989319) (lf 1053954470105055308) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 747674510937079820) (lf 1957999) (lf 1957999)) (node (lf 85770966892555) (lf 1071971067906293840) (lf 85770966892555) (lf 85770966892555))))) (node (node (node (node (lf 548883) (lf 15436144742) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 1117004865827602472) (lf 26940786663433) (lf 26940786663433)) (node (lf 101553310987325458780586000) (lf 1053958868151566420) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129856913489) (lf 972854492306014220) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 95117487743109) (lf 112161729380396) (lf 95117487743109) (lf 95117487743109)) (node (lf 16174686381) (lf 8486457131592242069548) (lf 16174686381) (lf 16174686381)) (node (lf 999917878962176198) (lf 1103472078725873686) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3547567) (lf 909809595080851478) (lf 3547567) (lf 3547567))) (node (node (lf 10182981046450943836164) (lf 119861129461846) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 55531042086981) (lf 981902372551442486) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967038159) (lf 693629113969360904) (lf 14967038159) (lf 14967038159)) (node (lf 3506485) (lf 7969786163542802956324) (lf 3506485) (lf 3506485))) (node (node (lf 10625756950164884652048) (lf 8486421093999130017820) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99740291179273090748661770) (lf 9150503904843137646664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500755017) (lf 5534689831825006821388) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342687) (lf 972874282441408560) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409359877) (lf 1117009264881107028) (lf 1409359877) (lf 1409359877)) (node (lf 89464347826474012186542088) (lf 126450683084840) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1080978823360086160) (lf 1035945568885276758) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 974947) (lf 6125057704176870785044) (lf 974947) (lf 974947))) (node (node (lf 647215) (lf 126455917625396) (lf 647215) (lf 647215)) (node (lf 1387139475112869908) (lf 9150638997438796218412) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 12691792317210438565960) (lf 134701986414640) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260687) (lf 7969741122048971030554) (lf 3260687) (lf 3260687))) (node (node (lf 10256632915856606773254) (lf 16107044960) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 118211393167559) (lf 1053967664244621366) (lf 118211393167559) (lf 118211393167559)) (node (lf 6913024035) (lf 7674584199774221926408) (lf 6913024035) (lf 6913024035)) (node (lf 3227973) (lf 765703203097755686) (lf 3227973) (lf 3227973))) (node (node (lf 12013854883) (lf 9150638988642703196188) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 8486484168583169130568) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 675616914483101708) (lf 1925227) (lf 1925227)) (node (lf 3391851) (lf 8781541992974418231352) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1105927) (lf 98966515908636) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 8043591158634331406380) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 8855464095949909688410) (lf 14698569875) (lf 14698569875)) (node (lf 2007253) (lf 7305739396888977145876) (lf 2007253) (lf 2007253))) (node (node (lf 5436219409) (lf 14362001466) (lf 5436219409) (lf 5436219409)) (node (lf 31339772813353) (lf 954862083492184116) (lf 31339772813353) (lf 31339772813353)) (node (lf 1558297154224275482) (lf 6272523563778688778248) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277083) (lf 7969732118148251156512) (lf 3277083) (lf 3277083))) (node (node (lf 119857237680274) (lf 1026906483658653724) (lf 119857237680274) (lf 119857237680274)) (node (lf 40136939708425) (lf 112156629106746) (lf 40136939708425) (lf 40136939708425)) (node (lf 13134550210374361710628) (lf 765686710423339016) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3342667) (lf 999890383050145830) (lf 3342667) (lf 3342667))) (node (node (lf 88255274414891845003001860) (lf 981883680853491752) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 990906280989769868) (lf 8855491107652069310536) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1071985919098699946) (lf 7969714092754625363980) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3539315) (lf 114356189265988) (lf 3539315) (lf 3539315)))) (node (node (node (lf 79174032212100) (lf 475176) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062944631225090188) (lf 7896107278036934131756) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098999269653364884) (lf 8855473108646722584676) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1941725) (lf 999880488116797460) (lf 1941725) (lf 1941725))) (node (node (lf 1812127763) (lf 136352864600136) (lf 1812127763) (lf 1812127763)) (node (lf 12349472928) (lf 954873077803057206) (lf 12349472928) (lf 12349472928)) (node (lf 14832853197) (lf 7305577260705321746440) (lf 14832853197) (lf 14832853197)) (node (lf 3408169) (lf 6272640672762163413028) (lf 3408169) (lf 3408169))) (node (node (lf 121506840682645) (lf 8412526031313100505116) (lf 121506840682645) (lf 121506840682645)) (node (lf 57730333745161) (lf 128649974775866) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407143526599) (lf 74773770567688) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539285) (lf 828755794488393770) (lf 3539285) (lf 3539285))) (node (node (lf 30239724216359) (lf 136347495383080) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027448519) (lf 8855464088253328293964) (lf 14027448519) (lf 14027448519)) (node (lf 13503521126143666995278) (lf 765688909446594572) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 10469212167)))) (node (node (node (node (lf 1204357) (lf 954848891969896476) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 1026937269984591912) (lf 57727112241161) (lf 57727112241161)) (node (lf 101553901350691461164236816) (lf 8634103163766457532500) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584161873) (lf 6125012668180596998164) (lf 7584161873) (lf 7584161873))) (node (node (lf 112710479093893) (lf 125355869110316) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 9150548925446248644652) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 1103472079396962336) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3227913) (lf 999881587628425238) (lf 3227913) (lf 3227913))) (node (node (lf 117110136283283) (lf 128657222615126) (lf 117110136283283) (lf 117110136283283)) (node (lf 97926681115941660810297348) (lf 1080981565829988406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338129) (lf 693629116385280008) (lf 6510338129) (lf 6510338129)) (node (lf 3522871) (lf 936838887815807012) (lf 3522871) (lf 3522871))) (node (node (lf 10805813393) (lf 8634031075386093895708) (lf 10805813393) (lf 10805813393)) (node (lf 129206509478091) (lf 8486457146985404858440) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129454227529) (lf 6124985642184786214924) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391845) (lf 7969930285327948841008) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483134469) (lf 1035947767908483083) (lf 2483134469) (lf 2483134469)) (node (lf 58827831877675) (lf 1035953265466703912) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 8486529212276024311894) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 7674584206371291693076) (lf 811059) (lf 811059))) (node (node (lf 1695879) (lf 475190) (lf 1695879) (lf 1695879)) (node (lf 101716973740197) (lf 1026919677798301748) (lf 101716973740197) (lf 101716973740197)) (node (lf 136903762043093) (lf 134703462531140) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195157) (lf 8191147086930162090010) (lf 3195157) (lf 3195157))) (node (node (lf 10134634630) (lf 131956697071716) (lf 10134634630) (lf 10134634630)) (node (lf 127007486173379) (lf 1117021358502264886) (lf 127007486173379) (lf 127007486173379)) (node (lf 15369789603) (lf 6494001586253917896712) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 792724800862027814) (lf 3162439) (lf 3162439))) (node (node (lf 8338730055520019054755) (lf 94561892663336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495239061920104516) (lf 1026930672914923592) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1630363545428901930) (lf 6051225687487578062860) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539307) (lf 936849884542795832) (lf 3539307) (lf 3539307)))) (node (node (node (lf 581639) (lf 112160655638556) (lf 581639) (lf 581639)) (node (lf 1351106279510409228) (lf 981879282806997036) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933972369429) (lf 9150639022727563657306) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 8191183112428646236180) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940557) (lf 15704342586) (lf 14026940557) (lf 14026940557)) (node (lf 1405154423445291048) (lf 9150566944242804670516) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 122610379350171) (lf 7305541231908302716936) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178785) (lf 7674593220167616217120) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236557) (lf 774704901438930972) (lf 18143888236557) (lf 18143888236557)) (node (lf 57730333745223) (lf 963886874261880890) (lf 57730333745223) (lf 57730333745223)) (node (lf 134155788370084) (lf 7969786148149640167432) (lf 134155788370084) (lf 134155788370084)) (node (lf 3490125) (lf 891803992664358950) (lf 3490125) (lf 3490125))) (node (node (lf 99517413499013) (lf 3892756520) (lf 99517413499013) (lf 99517413499013)) (node (lf 1695823) (lf 8855392030659290234956) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 7453223273088327909388) (lf 15906726061) (lf 15906726061)) (node (lf 3449251) (lf 7969930297422576746566) (lf 3449251) (lf 3449251)))) (node (node (node (lf 109960827576454) (lf 14362001448) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449485359) (lf 8633977040986658373676) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 9150639029324633423974) (lf 52232775720983) (lf 52232775720983)) (node (lf 991345) (lf 6789149499130388987926) (lf 991345) (lf 991345))) (node (node (lf 14161191059) (lf 13690994764) (lf 14161191059) (lf 14161191059)) (node (lf 6644342851) (lf 1026930672914726966) (lf 6644342851) (lf 6644342851)) (node (lf 14832738461) (lf 5682272789415183171592) (lf 14832738461) (lf 14832738461)) (node (lf 3375405) (lf 7674593222366639472676) (lf 3375405) (lf 3375405))) (node (node (lf 990879889489084564) (lf 1080949679992520732) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 119310502125705) (lf 1053967664244621370) (lf 119310502125705) (lf 119310502125705)) (node (lf 130857387704518) (lf 7969885227341442498568) (lf 130857387704518) (lf 130857387704518)) (node (lf 3211609) (lf 93465468239914) (lf 3211609) (lf 3211609))) (node (node (lf 88859811120682653817520134) (lf 981894675969933352) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14966972619) (lf 9150621000632472748108) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090855) (lf 828739301813977100) (lf 132507192090855) (lf 132507192090855)) (lf 12080021511))))) (node (node (node (node (node (lf 155653) (lf 13691314252) (lf 155653) (lf 155653)) (node (lf 15436406918) (lf 1080973869248479272) (lf 15436406918) (lf 15436406918)) (node (lf 1712209) (lf 8855401042256591503444) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 936825693676273676) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 15704342568) (lf 1155085) (lf 1155085)) (node (lf 26941055115281) (lf 918828888426643500) (lf 26941055115281) (lf 26941055115281)) (node (lf 122610110882003) (lf 1103478674856214536) (lf 122610110882003) (lf 122610110882003)) (node (lf 3195139) (lf 909809593067536406) (lf 3195139) (lf 3195139))) (node (node (lf 14161240211) (lf 119860995244116) (lf 14161240211) (lf 14161240211)) (node (lf 14161633475) (lf 1026932871938015286) (lf 14161633475) (lf 14161633475)) (node (lf 105784551419033653416149022) (lf 675614715459846152) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244337) (lf 7674611236765148987428) (lf 3244337) (lf 3244337))) (node (node (lf 2214846487) (lf 7527172387765978988572) (lf 2214846487) (lf 2214846487)) (node (lf 118760746303624) (lf 7822338331533634011208) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129454243941) (lf 7969930263337716285448) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440987) (lf 972870984980430890) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597575) (lf 126452897726504) (lf 1597575) (lf 1597575)) (node (lf 57728185999397) (lf 117654187327528) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724066449) (lf 9150639019429028773972) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507191877809) (lf 7969687075554907602964) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 918828892453732493) (lf 109963242962996) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12148170915) (lf 1035922479141093420) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348809) (lf 1103503965503078436) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 7674566195271317061658) (lf 3195149) (lf 3195149))) (node (node (lf 810733704834072708) (lf 126458467762266) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 98530627489893313900199942) (lf 1117012562409111606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510223393) (lf 7969714090555602108424) (lf 6510223393) (lf 6510223393)) (node (lf 3473723) (lf 7969930278730879074340) (lf 3473723) (lf 3473723))) (node (node (lf 2886000675) (lf 1026906483659112476) (lf 2886000675) (lf 2886000675)) (node (lf 129207314768067) (lf 8412679177889687191624) (lf 129207314768067) (lf 129207314768067)) (node (lf 66528037642313) (lf 7305577262904345001996) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359079) (lf 936849882932084792) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9463472261) (lf 1035953265466703883) (lf 9463472261) (lf 9463472261)) (node (lf 128654404575394) (lf 1117019159478976552) (lf 128654404575394) (lf 128654404575394)) (node (lf 14698586323) (lf 9150666042126304673878) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 6494019607249497178132) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 14630469686) (lf 3288473613) (lf 3288473613)) (node (lf 1098979476296319124) (lf 7896107282434980642868) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136354006221012) (lf 134704133898320) (lf 136354006221012) (lf 136354006221012)) (node (lf 3227927) (lf 936833390257668122) (lf 3227927) (lf 3227927))) (node (node (lf 50031738707987) (lf 131957099724906) (lf 50031738707987) (lf 50031738707987)) (node (lf 8486466154191170060422) (lf 981894675969933370) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772442787) (lf 7674593206973476683784) (lf 15772442787) (lf 15772442787)) (node (lf 3342663) (lf 7969822193439333613606) (lf 3342663) (lf 3342663))) (node (node (lf 29140078370853) (lf 94564442800168) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306155323595) (lf 8486529204579442917448) (lf 130306155323595) (lf 130306155323595)) (node (lf 131407411962027) (lf 7674539165976971395084) (lf 131407411962027) (lf 131407411962027)) (node (lf 3342703) (lf 972886377069330500) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1122313) (lf 126454307012636) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 1116987273641377836) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531270608053633044) (lf 1117018059967332448) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8120901689) (lf 7674737328758622568468) (lf 8120901689) (lf 8120901689))) (node (node (lf 14027071633) (lf 117661166649416) (lf 14027071633) (lf 14027071633)) (node (lf 172627285393434) (lf 9150666023434607001652) (lf 172627285393434) (lf 172627285393434)) (node (lf 120410684874907) (lf 5682263782215928414216) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195173) (lf 891800691847757856) (lf 3195173) (lf 3195173))) (node (node (lf 1279038238836817932) (lf 8412490002516081475612) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535120437257) (lf 1117009263874179130) (lf 44535120437257) (lf 44535120437257)) (node (lf 61029942616103) (lf 7969822176946659196936) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293521) (lf 972868785957175334) (lf 3293521) (lf 3293521))) (node (node (lf 1026919682631049378) (lf 6442893352) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5302214727) (lf 9150566957436944203852) (lf 5302214727) (lf 5302214727)) (node (lf 15906676909) (lf 6494001588452941152268) (lf 15906676909) (lf 15906676909)) (node (lf 3416479) (lf 972888577166475338) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286731) (lf 786439) (lf 286731) (lf 286731)) (node (lf 22542605918217) (lf 1026932871938015272) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843418185) (lf 9150566961834990714964) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911055) (lf 891789699013197836) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017446539126980612) (lf 11543167020) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914795094032) (lf 8043735273822407524396) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441649815) (lf 1103463281961631756) (lf 119311441649815) (lf 119311441649815)) (node (lf 3318163) (lf 7674737329858134196246) (lf 3318163) (lf 3318163))) (node (node (lf 46732801187861) (lf 128657088397396) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734412161093) (lf 981901273039798326) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245099727) (lf 5903651732698609958920) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391797) (lf 7305703376888051138596) (lf 3391797) (lf 3391797))) (node (node (lf 6375596055) (lf 8633977032190565351452) (lf 6375596055) (lf 6375596055)) (node (lf 50033081294923) (lf 8412634141893413404744) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642343) (lf 972852293282758664) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211615) (lf 828759095439196208) (lf 3211615) (lf 3211615)))) (node (node (node (lf 873787397950718084) (lf 1035940071326973963) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727649128457) (lf 1053962166686400552) (lf 57727649128457) (lf 57727649128457)) (node (lf 941365585509941392) (lf 8855419057754612645974) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1085498367919390896) (lf 7305631310497920057364) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 647185) (lf 119858847760436) (lf 647185) (lf 647185)) (node (lf 29140480991253) (lf 9150611975841031946284) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769429) (lf 1103490772168654896) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 6789149501329412243482) (lf 3162383) (lf 3162383))) (node (node (lf 7822230220957683957892) (lf 15301640288) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 98531217821735768159698950) (lf 131948912312374) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7181475939) (lf 6493992579054663139336) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 999889284209819684) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 8855464061865049227292) (lf 12013838499) (lf 12013838499)) (node (lf 1053962173263995074) (lf 9150548940839411433544) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 108807456308923179341512744) (lf 8191020978444014092300) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3309929) (lf 7674737348549831868472) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074117765) (lf 1117019159478976523) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 810742494819418156) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 1080983764853325914) (lf 14430134467) (lf 14430134467)) (node (lf 134155586912434) (lf 7674638249566820237332) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 5435957257) (lf 16643981366) (lf 5435957257) (lf 5435957257)) (node (lf 11437512781245968695334) (lf 8486403092794760036404) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1794139) (lf 5903588682303826657288) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 7969930273233320935450) (lf 3162395) (lf 3162395))) (node (node (lf 10470252690) (lf 810733698323644444) (lf 10470252690) (lf 10470252690)) (node (lf 44535120453701) (lf 1053952271081603130) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731139018789) (lf 8781397851398063046664) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195211) (lf 891803990382641190) (lf 3195211) (lf 3195211))) (node (node (lf 55528894341157) (lf 1116987273641295912) (lf 55528894341157) (lf 55528894341157)) (node (lf 121510062301325) (lf 8634112164368642523208) (lf 121510062301325) (lf 121510062301325)) (node (lf 1071986469458690218) (lf 720652910756888588) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3424627) (lf 111057654333508) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9740205152082650513412) (lf 11543085096) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 792728653582860428) (lf 1026915279751823404) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1098999269854716114) (lf 1080992560946430048) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905573990584) (lf 7969930269934786052116) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1543675923) (lf 126457259802696) (lf 1543675923) (lf 1543675923)) (node (lf 1515681) (lf 131948912001078) (lf 1515681) (lf 1515681)) (node (lf 990912328639266970) (lf 6493920521460625080328) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260711) (lf 7969930276531855818784) (lf 3260711) (lf 3260711))) (node (node (lf 121506840682651) (lf 9150359765465805717532) (lf 121506840682651) (lf 121506840682651)) (node (lf 57730333810761) (lf 1117012562409111610) (lf 57730333810761) (lf 57730333810761)) (node (lf 108203214782563847118798886) (lf 936823494653018120) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424597) (lf 7453277332776530870314) (lf 3424597) (lf 3424597))) (node (node (lf 1026919682631049348) (lf 109955995090984) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7449731143) (lf 1080976068271931468) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929895) (lf 7305676342096147333132) (lf 62129856929895) (lf 62129856929895)) (node (lf 9060024331) (lf 999917871512141912) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 548899) (lf 15704580202) (lf 548899) (lf 548899)) (node (lf 57727649128487) (lf 963886874261880872) (lf 57727649128487) (lf 57727649128487)) (node (lf 101553901283135817486237712) (lf 1080980466318442580) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856913457) (lf 6789077440436839301140) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95118293082253) (lf 116559775957036) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030833297) (lf 8855392013067104190508) (lf 132503030833297) (lf 132503030833297)) (node (lf 999917878962176150) (lf 1103490770423824406) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3383707) (lf 7969930271034297679894) (lf 3383707) (lf 3383707))) (node (node (lf 10182981059645083369476) (lf 14362083414) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 55531042021381) (lf 117654187327542) (lf 55531042021381) (lf 55531042021381)) (node (lf 122610177982670) (lf 7305604282303086018568) (lf 122610177982670) (lf 122610177982670)) (node (lf 3522869) (lf 792723701350400036) (lf 3522869) (lf 3522869))) (node (node (lf 10625756950164884652048) (lf 9150503880653881835548) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99740291233317385788735498) (lf 8043735289215570313288) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500754985) (lf 5682263784414951669772) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408225) (lf 96764003123248) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483101701) (lf 117656804655190) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 128649974775848) (lf 1400875) (lf 1400875)) (node (lf 1080978823225868432) (lf 1053959967663194198) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 974931) (lf 6272631656766815633428) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590002182) (lf 128654940913716) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11363446580124630417428) (lf 9150666019036560490540) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 12691900403601495457864) (lf 1103512762401538096) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3293455) (lf 747682207518474266) (lf 3293455) (lf 3293455))) (node (node (lf 10256777031044682629126) (lf 16643981408) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 127007486189767) (lf 1080989262411497526) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504023779) (lf 7969732104954111623176) (lf 15504023779) (lf 15504023779)) (node (lf 3260741) (lf 6789194543922755797030) (lf 3260741) (lf 3260741))) (node (node (lf 15235080355) (lf 9150666010240467468316) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 8634058121173113978952) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076604459) (lf 7453160222693544607756) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441003) (lf 7674755362948341383224) (lf 3441003) (lf 3441003)))) (node (node (node (lf 73735) (lf 10469425180) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 810742497369554988) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 9150612001129799385178) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007221) (lf 7453313349478921994260) (lf 2007221) (lf 2007221))) (node (node (lf 9731940489) (lf 786490) (lf 9731940489) (lf 9731940489)) (node (lf 66524279136309) (lf 8412670159695316156468) (lf 66524279136309) (lf 66524279136309)) (node (lf 1558297154224209946) (lf 6493884492663606050824) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3440925) (lf 738678306798600224) (lf 3440925) (lf 3440925))) (node (node (lf 14631002258) (lf 1053928081825529884) (lf 14631002258) (lf 14631002258)) (node (lf 48933703852103) (lf 1053954470104891450) (lf 48933703852103) (lf 48933703852103)) (node (lf 1603336999258325028) (lf 6789194527430081380360) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375437) (lf 91266444984358) (lf 3375437) (lf 3375437))) (node (node (lf 99517413499043) (lf 98962489376808) (lf 99517413499043) (lf 99517413499043)) (node (lf 1062963875027697804) (lf 9150639012831959007304) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175177963) (lf 6125057699778824273932) (lf 16175177963) (lf 16175177963)) (node (lf 3252619) (lf 118754235842628) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900799099506311300) (lf 13422362664) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693858444) (lf 8043681230626878980140) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1098999269854716052) (lf 9150621013826612281444) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 16376496348) (lf 6493947550754970746902) (lf 16376496348) (lf 16376496348))) (node (node (lf 10134659219) (lf 116561923440716) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 963880277192015926) (lf 1597507) (lf 1597507)) (node (lf 14832853149) (lf 7674512142180183867400) (lf 14832853149) (lf 14832853149)) (node (lf 3457321) (lf 6494001601647080685604) (lf 3457321) (lf 3457321))) (node (node (lf 121506840682637) (lf 900805692213346332) (lf 121506840682637) (lf 121506840682637)) (node (lf 99135754527527676485877828) (lf 131948912312378) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407143526567) (lf 1071931485487398920) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359063) (lf 7674674290458467172394) (lf 3359063) (lf 3359063))) (node (node (lf 56628540153895) (lf 918844280247222312) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966989007) (lf 9150611993433217990732) (lf 14966989007) (lf 14966989007)) (node (lf 110620845065368920025317422) (lf 7305703363693911605260) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 10470088732)))) (node (node (node (node (lf 1335429) (lf 1026906486007955484) (lf 1335429) (lf 1335429)) (node (lf 31339370061861) (lf 1035944469373550632) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912858317001) (lf 8855464092651374805076) (lf 114912858317001) (lf 114912858317001)) (node (lf 7584161841) (lf 6789095454835348815892) (lf 7584161841) (lf 7584161841))) (node (node (lf 112711552966797) (lf 131952938975276) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691421747) (lf 981879283209945132) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1103475378200330276) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 6051252716781923729434) (lf 3260681) (lf 3260681))) (node (node (lf 99516339626117) (lf 131955757547606) (lf 99516339626117) (lf 99516339626117)) (node (lf 97926681115943860034904068) (lf 1117010363385823286) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332689952801) (lf 6125039683181291503624) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277113) (lf 972867685371641892) (lf 3277113) (lf 3277113))) (node (node (lf 10805805200) (lf 9150539909450900865052) (lf 10805805200) (lf 10805805200)) (node (lf 120410282221763) (lf 8855392028460266979400) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454227497) (lf 6272559594774731063308) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424613) (lf 936845486496284720) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630618117) (lf 126450683084811) (lf 4630618117) (lf 4630618117)) (node (lf 32438747488291) (lf 1053967664244621352) (lf 32438747488291) (lf 32438747488291)) (node (lf 6107619411) (lf 9150611998930776129622) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 738671709728833556) (lf 679987) (lf 679987))) (node (node (lf 13825605766) (lf 13422362678) (lf 13825605766) (lf 13825605766)) (node (lf 101716973740181) (lf 900818886352912436) (lf 101716973740181) (lf 101716973740181)) (node (lf 136903762043081) (lf 16442523716) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227925) (lf 792718203792261146) (lf 3227925) (lf 3227925))) (node (node (lf 117657878806662) (lf 136354743648356) (lf 117657878806662) (lf 117657878806662)) (node (lf 127008023044291) (lf 1117024657037197366) (lf 127008023044291) (lf 127008023044291)) (node (lf 15772475619) (lf 6789149491433807593480) (lf 15772475619) (lf 15772475619)) (node (lf 3211591) (lf 828753595465138214) (lf 3211591) (lf 3211591))) (node (node (lf 1351717) (lf 918828887084204072) (lf 1351717) (lf 1351717)) (node (lf 1495239061920104460) (lf 1035937872303882312) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1630361895557480490) (lf 6125012663782550487052) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3162479) (lf 972878681561825336) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1122439) (lf 116558702215196) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 94564442882092) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734814781461) (lf 9150666044325327929434) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798679) (lf 828743702276407316) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715081) (lf 16107044922) (lf 10805715081) (lf 10805715081)) (node (lf 16711622837) (lf 1026919677798645812) (lf 16711622837) (lf 16711622837)) (node (lf 121510733373595) (lf 7453115184498247565320) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211553) (lf 747685506053357600) (lf 3211553) (lf 3211553))) (node (node (lf 15944730714125) (lf 7379472334386467536924) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166964745) (lf 116554675683386) (lf 48933166964745) (lf 48933166964745)) (node (lf 1099008066820260004) (lf 792708308187611144) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178833) (lf 909818391173873702) (lf 3178833) (lf 3178833))) (node (node (lf 125906229502117) (lf 109955995058216) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465227) (lf 9150539935839179931724) (lf 5436465227) (lf 5436465227)) (node (lf 16175177957) (lf 7674584201973245181964) (lf 16175177957) (lf 16175177957)) (node (lf 3473785) (lf 936857581124190278) (lf 3473785) (lf 3473785)))) (node (node (node (lf 106507) (lf 14630469672) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 8855337969871575646252) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 9150666050922397696102) (lf 48934106488855) (lf 48934106488855)) (node (lf 991329) (lf 7305658333195195957270) (lf 991329) (lf 991329))) (node (node (lf 10403111059) (lf 128656551526476) (lf 10403111059) (lf 10403111059)) (node (lf 5033746499) (lf 1053952271081603126) (lf 5033746499) (lf 5033746499)) (node (lf 995415378645057692) (lf 5903633718300100444168) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3457325) (lf 7969741127546529169444) (lf 3457325) (lf 3457325))) (node (node (lf 990879889489084556) (lf 1116978477548355612) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 119311039013001) (lf 1117018059967332410) (lf 119311039013001) (lf 119311039013001)) (node (lf 130857387704486) (lf 891787499989942280) (lf 130857387704486) (lf 130857387704486)) (node (lf 3227993) (lf 7674755355251759988778) (lf 3227993) (lf 3227993))) (node (node (lf 88859811120685952419553286) (lf 109957605818408) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040714443) (lf 9150639015030982262860) (lf 16040714443) (lf 16040714443)) (node (lf 16175194347) (lf 7453313345080875483148) (lf 16175194347) (lf 16175194347)) (lf 12080701492))))) (node (node (node (node (node (lf 286725) (lf 14228185172) (lf 286725) (lf 286725)) (node (lf 126455045701766) (lf 1117002666804314152) (lf 126455045701766) (lf 126455045701766)) (node (lf 53331750412361) (lf 9150548947436481200212) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943847) (lf 972854491232108556) (lf 16040943847) (lf 16040943847))) (node (node (lf 42334217805837) (lf 16107044904) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695672361) (lf 8855355984270085161004) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748167) (lf 1103483072902791176) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227907) (lf 936831191234412566) (lf 3227907) (lf 3227907))) (node (node (lf 7748434236364146507923) (lf 14227865684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15235375299) (lf 1080976068271767606) (lf 15235375299) (lf 15235375299)) (node (lf 12913153249393756454942) (lf 7305586267904576503816) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309873) (lf 7969759141945038684196) (lf 3309873) (lf 3309873))) (node (node (lf 6375612447) (lf 8043681221830785957916) (lf 6375612447) (lf 6375612447)) (node (lf 972891882211819656) (lf 7896125307828606435400) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66527500755045) (lf 8191291192222633558024) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473755) (lf 828759093023277104) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335443) (lf 131948911853575) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 1117010363385823272) (lf 57727112224777) (lf 57727112224777)) (node (lf 132505178579089) (lf 9150666041026793046100) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057660081) (lf 6051252713483388846100) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 918828892453707908) (lf 112162266251316) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12148170899) (lf 1053936877919010860) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 134701181108260) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 7969714100451206758426) (lf 3244301) (lf 3244301))) (node (node (lf 954848892909928580) (lf 128657491050586) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 98531217785703672605851654) (lf 125351037239350) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12986944728738332016672) (lf 720650714149552136) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3506491) (lf 936838889426518052) (lf 3506491) (lf 3506491))) (node (node (lf 6644129827) (lf 1035913683048071196) (lf 6644129827) (lf 6644129827)) (node (lf 981897982156300482) (lf 8486466154184659615816) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 66528037642281) (lf 7453151215494289850380) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408231) (lf 972878680487919672) (lf 3408231) (lf 3408231)))) (node (node (node (lf 10000343173) (lf 1053968763756265483) (lf 10000343173) (lf 10000343173)) (node (lf 15704883371) (lf 1117021358502264872) (lf 15704883371) (lf 15704883371)) (node (lf 14295916739) (lf 1026940568519573594) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 765693305077186580) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 786486) (lf 5435957261) (lf 5435957261)) (node (lf 1098977826827436180) (lf 8043681235024925491252) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117012018962530504) (lf 134705073422430) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3277079) (lf 972862187813503002) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 136355146301546) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8486466157489772093574) (lf 109957605818426) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8634112179769926238370) (lf 7969741112153366380552) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408201) (lf 8191183122324250886182) (lf 3408201) (lf 3408201))) (node (node (lf 55528357437477) (lf 1026915279751708712) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724082829) (lf 8634103157169387765832) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411765419) (lf 7969687071156861091852) (lf 131407411765419) (lf 131407411765419)) (node (lf 3482023) (lf 108858631045188) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740061023700435124228) (lf 128653330300956) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304007577765) (lf 954857684640153644) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531272257522401300) (lf 1053968763756265568) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 13872496543862660726840) (lf 7969885233938512265236) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 14027202705) (lf 119860189937736) (lf 14027202705) (lf 14027202705)) (node (lf 172627285327898) (lf 109955995090998) (lf 172627285327898) (lf 172627285327898)) (node (lf 999920078253867210) (lf 5903624711100845686792) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162407) (lf 972865486348386336) (lf 3162407) (lf 3162407))) (node (node (lf 1279039888305586188) (lf 8486276978811053899804) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 57730333745221) (lf 981902372551442490) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731273252903) (lf 828737105206640648) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342673) (lf 999890383721447462) (lf 3342673) (lf 3342673))) (node (node (lf 1026915284114751620) (lf 125351036895272) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 1026932871938179148) (lf 6375989323) (lf 6375989323)) (node (lf 15906480301) (lf 6789149493632830849036) (lf 15906480301) (lf 15906480301)) (node (lf 3383707) (lf 972891875701358672) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548875) (lf 1106016) (lf 548875) (lf 548875)) (node (lf 57727112241189) (lf 1053954470104891432) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192781) (lf 1026937269984690260) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796814) (lf 909804097522712588) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 81000834017453136196747268) (lf 11543199788) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11216124826914660876304) (lf 954857685445673004) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122609976631495) (lf 1103490769752735756) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326211) (lf 891795196571336726) (lf 3326211) (lf 3326211))) (node (node (lf 46732801122309) (lf 131955623329876) (lf 46732801122309) (lf 46732801122309)) (node (lf 55530505183301) (lf 116554675683382) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070935) (lf 6125012661583527231496) (lf 14967070935) (lf 14967070935)) (node (lf 3424565) (lf 7453277329477995986980) (lf 3424565) (lf 3424565))) (node (node (lf 1318945) (lf 9150485866255372320796) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 8486421118188385828936) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243913) (lf 999873891047030792) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277151) (lf 891809487940780080) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1089541) (lf 1026937272333533268) (lf 1089541) (lf 1089541)) (node (lf 57728185999369) (lf 1117012562409111592) (lf 57728185999369) (lf 57728185999369)) (node (lf 8855378520966094717072) (lf 9150566962934502342742) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507124760752) (lf 7674566191972782178324) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 385055) (lf 12080382004) (lf 385055) (lf 385055)) (node (lf 31339638464533) (lf 8634112148975479734316) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426865737) (lf 1103492971191943216) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211535) (lf 7453232287984164061210) (lf 3211535) (lf 3211535))) (node (node (lf 954862087519248516) (lf 15435874400) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 118210990497987) (lf 136347495694390) (lf 118210990497987) (lf 118210990497987)) (node (lf 7181492323) (lf 6789140484234552836104) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 6789167522324991524902) (lf 3178821) (lf 3178821))) (node (node (lf 15235063971) (lf 9150611967044938924060) (lf 15235063971) (lf 15235063971)) (node (lf 1053962173398212802) (lf 981894676372734024) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 108807751456828358694338600) (lf 666609717644263436) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342697) (lf 7969885253729721565240) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11074183301) (lf 10469310492) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 7822230229749414133804) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 1117012562409160794) (lf 14430134419) (lf 14430134419)) (node (lf 2040053) (lf 792714905257377812) (lf 2040053) (lf 2040053))) (node (node (lf 3288604689) (lf 13422362682) (lf 3288604689) (lf 3288604689)) (node (lf 93696104703966975552176150) (lf 9150485879449511854132) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232909840411) (lf 6051162634893771505672) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 936833391868379162) (lf 3195163) (lf 3195163))) (node (node (lf 119857237680274) (lf 963856087935942684) (lf 119857237680274) (lf 119857237680274)) (node (lf 48933166964805) (lf 1080973869248479290) (lf 48933166964805) (lf 48933166964805)) (node (lf 1603338648727339076) (lf 6494019600652427411464) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244363) (lf 936839987327434790) (lf 3244363) (lf 3244363))) (node (node (lf 88253503491431971867082756) (lf 98959670804520) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130306155323533) (lf 8855473093253559795784) (lf 130306155323533) (lf 130306155323533)) (node (lf 1071986469458493610) (lf 7305631306099873546252) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3473779) (lf 972891874627551300) (lf 3473779) (lf 3473779)))) (node (node (node (lf 9740205152083120300038) (lf 12080021544) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062946280693907620) (lf 1053936877918699564) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002018649834406036) (lf 1117021358502264928) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007277) (lf 936830093333495828) (lf 2007277) (lf 2007277))) (node (node (lf 1812111379) (lf 128656283091016) (lf 1812111379) (lf 1812111379)) (node (lf 1450145) (lf 136347495383094) (lf 1450145) (lf 1450145)) (node (lf 999919527894007962) (lf 6789068426640514777096) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309863) (lf 936836690403262496) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 7379508363183486566428) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933703852041) (lf 125351037239354) (lf 48933703852041) (lf 48933703852041)) (node (lf 108203214755541699262988326) (lf 972852292208853000) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3473749) (lf 7969786166841337839658) (lf 3473749) (lf 3473749))) (node (node (lf 1368103) (lf 6442926120) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 1117004865827766348) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897071) (lf 7453250294686092181516) (lf 62129856897071) (lf 62129856897071)) (lf 9060483083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16107233392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 981901273039798312) (lf 31338833174537) (lf 31338833174537)) (node (lf 101553901350691461298487312) (lf 1117009263874277460) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7584211025) (lf 675621314945531924) (lf 7584211025) (lf 7584211025))) (node (node (lf 112710479126669) (lf 117659287601196) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686353) (lf 9150539918246993887276) (lf 16174686353) (lf 16174686353)) (node (lf 972895731106496662) (lf 1103472078994309146) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3178761) (lf 936831192845123606) (lf 3178761) (lf 3178761))) (node (node (lf 99516339626131) (lf 125358687682646) (lf 99516339626131) (lf 99516339626131)) (node (lf 97926090784102505085681668) (lf 1026938369496236086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018385) (lf 7674539163777948139528) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359031) (lf 828752498369429540) (lf 3359031) (lf 3359031))) (node (node (lf 1297089471455674384) (lf 954848889352650780) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 113813212455107) (lf 954873078608461896) (lf 113813212455107) (lf 113813212455107)) (node (lf 57731273269289) (lf 5903624713299868942348) (lf 57731273269289) (lf 57731273269289)) (node (lf 3514795) (lf 7674737344151785357360) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 1035945571099918422) (lf 4630585349) (lf 4630585349)) (node (lf 32438613270563) (lf 131948912312360) (lf 32438613270563) (lf 32438613270563)) (node (lf 1728595) (lf 1080981565830070358) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 6493992585651732906004) (lf 974899) (lf 974899))) (node (node (lf 1187975) (lf 131953475846196) (lf 1187975) (lf 1187975)) (node (lf 1387137825643986964) (lf 900818886352879668) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12691900407449987481672) (lf 1103496270263746616) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3326223) (lf 7453250302382673575962) (lf 3326223) (lf 3326223))) (node (node (lf 10256777044238822162438) (lf 126459138850916) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 127008023060679) (lf 1117018059967332406) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772459235) (lf 738665112659066888) (lf 15772459235) (lf 15772459235)) (node (lf 3293509) (lf 7305703377987562766374) (lf 3293509) (lf 3293509))) (node (node (lf 12013887651) (lf 810742494416699432) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 8855419050058031251528) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630363545429098570) (lf 7674521151578461880332) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457387) (lf 909828286778523704) (lf 3457387) (lf 3457387)))) (node (node (node (lf 188423) (lf 10469457948) (lf 188423) (lf 188423)) (node (lf 1351106279510458404) (lf 8486313016404165951532) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1744981) (lf 8634112174264247173210) (lf 1744981) (lf 1744981)) (node (lf 8121147495) (lf 7674674278363839266836) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 15301640250) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136297) (lf 963869282746941492) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558295504352788506) (lf 6789032397843495747592) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490077) (lf 6494001599448057430048) (lf 3490077) (lf 3490077))) (node (node (lf 1286173) (lf 1116978477548240924) (lf 1286173) (lf 1286173)) (node (lf 57729796874311) (lf 1080976068271767610) (lf 57729796874311) (lf 57729796874311)) (node (lf 1603338648727093284) (lf 792708305771692040) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3440973) (lf 7674737338654227218470) (lf 3440973) (lf 3440973))) (node (node (lf 125905692565667) (lf 1026919677798285352) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062970472097464460) (lf 9150666034429723279432) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906726117) (lf 738667309266403340) (lf 15906726117) (lf 15906726117)) (node (lf 3375481) (lf 122052770775108) (lf 3375481) (lf 3375481)))) (node (node (node (lf 900799099506311300) (lf 13690830888) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719403) (lf 900814489917128748) (lf 3288719403) (lf 3288719403)) (node (lf 1761367) (lf 9150639028225121796196) (lf 1761367) (lf 1761367)) (node (lf 1958111) (lf 693636812966674454) (lf 1958111) (lf 1958111))) (node (node (lf 10403094675) (lf 117661435084876) (lf 10403094675) (lf 10403094675)) (node (lf 4765294659) (lf 981894675969933366) (lf 4765294659) (lf 4765294659)) (node (lf 14832804045) (lf 7969660047360073564168) (lf 14832804045) (lf 14832804045)) (node (lf 3195179) (lf 6789149506826970382372) (lf 3195179) (lf 3195179))) (node (node (lf 121506572181645) (lf 85768349859868) (lf 121506572181645) (lf 121506572181645)) (node (lf 119311039013063) (lf 136347495694394) (lf 119311039013063) (lf 119311039013063)) (node (lf 127008828350631) (lf 7453376393276635529224) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490135) (lf 828755796904312874) (lf 3490135) (lf 3490135))) (node (node (lf 88858040197222780681601030) (lf 954873077803057192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040730831) (lf 8634112166567665778764) (lf 16040730831) (lf 16040730831)) (node (lf 13503521126143398363182) (lf 7969786150348663422988) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1105960)))) (node (node (node (node (lf 1597573) (lf 1035913683047514123) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 1080980466318344232) (lf 26940786647049) (lf 26940786647049)) (node (lf 132505178595533) (lf 9150611997831264501844) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129454063665) (lf 693635711039127572) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 774704907479523460) (lf 136350985551916) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3959857203) (lf 8486484153190006341676) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 1103483074781839396) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293449) (lf 6125039693076896153626) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670533) (lf 136353804124246) (lf 117108525670533) (lf 117108525670533)) (node (lf 1630279) (lf 119853210615862) (lf 1630279) (lf 1630279)) (node (lf 6510288977) (lf 6493974564656153624584) (lf 6510288977) (lf 6510288977)) (node (lf 3359035) (lf 90166933356580) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 8043744272225569259548) (lf 1335331) (lf 1335331)) (node (lf 129206375243971) (lf 9150539933640156676168) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500738633) (lf 6493920523659648335884) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457381) (lf 972874283515314224) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483200005) (lf 131948912312327) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 1080989262411497512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107586627) (lf 8855473100950141190230) (lf 6107586627) (lf 6107586627)) (node (lf 1666396739890462770) (lf 6494001592850987663380) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187857) (lf 13690830902) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 98962489425972) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903762026697) (lf 1103496271203270726) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277077) (lf 7674674281662374150170) (lf 3277077) (lf 3277077))) (node (node (lf 14362534022) (lf 128658296356966) (lf 14362534022) (lf 14362534022)) (node (lf 127008023109831) (lf 918844280247222330) (lf 127008023109831) (lf 127008023109831)) (node (lf 15504007363) (lf 747672309497905160) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 7305739406784581795878) (lf 3227975) (lf 3227975))) (node (node (lf 29139809902627) (lf 954857684640038952) (lf 29139809902627) (lf 29139809902627)) (node (lf 1495237412451287052) (lf 1053952271081799752) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407546245323) (lf 693631312992616460) (lf 131407546245323) (lf 131407546245323)) (node (lf 3244399) (lf 999900279326097464) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1237127) (lf 117658213859356) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 1026915279751790636) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 1035953265466703968) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 909808493555908628) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456905) (lf 16643981370) (lf 11879456905) (lf 11879456905)) (node (lf 16644513972) (lf 1035926877187604532) (lf 16644513972) (lf 16644513972)) (node (lf 122610245066955) (lf 7674476113383164837896) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244321) (lf 792721502327144480) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 7527046286976412385308) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259986953) (lf 1026937269984591930) (lf 57729259986953) (lf 57729259986953)) (node (lf 134156258156708) (lf 828737102790721544) (lf 134156258156708) (lf 134156258156708)) (node (lf 3211601) (lf 7969930279830390702118) (lf 3211601) (lf 3211601))) (node (node (lf 125905692565637) (lf 112155286749224) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465223) (lf 8855401037858544992332) (lf 5436465223) (lf 5436465223)) (node (lf 16175177933) (lf 7969732107153134878732) (lf 16175177933) (lf 16175177933)) (node (lf 3539321) (lf 972886378143219782) (lf 3539321) (lf 3539321)))) (node (node (node (lf 221195) (lf 786472) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 9150485875051465343020) (lf 7449468971) (lf 7449468971)) (node (lf 47834326425623) (lf 9150666053121420951658) (lf 47834326425623) (lf 47834326425623)) (node (lf 925793) (lf 747680008495218710) (lf 925793) (lf 925793))) (node (node (lf 12013723795) (lf 131955086458956) (lf 12013723795) (lf 12013723795)) (node (lf 13624729795) (lf 1080973869248479286) (lf 13624729795) (lf 13624729795)) (node (lf 1826911) (lf 6124994647185017716744) (lf 1826911) (lf 1826911)) (node (lf 3522861) (lf 747687705076613156) (lf 3522861) (lf 3522861))) (node (node (lf 990878240020267148) (lf 900805692213379100) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 118761216090310) (lf 1117019159478976570) (lf 118761216090310) (lf 118761216090310)) (node (lf 127008761233574) (lf 7674755336560062316552) (lf 127008761233574) (lf 127008761233574)) (node (lf 3277145) (lf 7969903260431649685546) (lf 3277145) (lf 3277145))) (node (node (lf 88859811120685952352403462) (lf 1026930672914726952) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972615) (lf 9150666036628746534988) (lf 14966972615) (lf 14966972615)) (node (lf 132507192090831) (lf 7674674273965792755724) (lf 132507192090831) (lf 132507192090831)) (lf 1105974))))) (node (node (node (node (node (lf 548869) (lf 14362402902) (lf 548869) (lf 548869)) (node (lf 26940786663461) (lf 954875276826345512) (lf 26940786663461) (lf 26940786663461)) (node (lf 62127843434569) (lf 8412697198885266473044) (lf 62127843434569) (lf 62127843434569)) (node (lf 131407411994831) (lf 76972793823244) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 80999653353768227677749252) (lf 16643981352) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215841098488869093392) (lf 9150503889449974857772) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881991) (lf 1103490769484300296) (lf 122610110881991) (lf 122610110881991)) (node (lf 3252619) (lf 972859988790247446) (lf 3252619) (lf 3252619))) (node (node (lf 1220629) (lf 125358553464916) (lf 1220629) (lf 1220629)) (node (lf 1017928978064261315) (lf 1117004865827602486) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 12913153249393488019486) (lf 7969669054559328321544) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326257) (lf 765702103586127908) (lf 3326257) (lf 3326257))) (node (node (lf 2080595991) (lf 900805693824106524) (lf 2080595991) (lf 2080595991)) (node (lf 118761216090248) (lf 8043699260418551283784) (lf 118761216090248) (lf 118761216090248)) (node (lf 57731273498697) (lf 936823496263729160) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490139) (lf 7674674293757002055728) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1597587) (lf 126450682773515) (lf 1597587) (lf 1597587)) (node (lf 31339370061833) (lf 119853210615848) (lf 31339370061833) (lf 31339370061833)) (node (lf 132505178546321) (lf 8412697199984778100822) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507124990160) (lf 6125039689778361270292) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 253969) (lf 116560312827956) (lf 253969) (lf 253969)) (node (lf 98968060313746) (lf 1080958476085887020) (lf 98968060313746) (lf 98968060313746)) (node (lf 66526426882121) (lf 1103483074916057126) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260685) (lf 738675008263716890) (lf 3260685) (lf 3260685))) (node (node (lf 954862087519248530) (lf 131956025983066) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 98531217821732469624815622) (lf 126450683084854) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859683) (lf 6125057697579801018376) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 8191327236412815376420) (lf 3522875) (lf 3522875))) (node (node (lf 11208532131) (lf 1053928081825988636) (lf 11208532131) (lf 11208532131)) (node (lf 1053955576194228418) (lf 8634040106774604464200) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 62129453998121) (lf 7674512144379207122956) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457383) (lf 101162049634360) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074084997) (lf 1080990361923141643) (lf 11074084997) (lf 11074084997)) (node (lf 128654404575394) (lf 1117024657037197352) (lf 128654404575394) (lf 128654404575394)) (node (lf 14295916691) (lf 1035947767908532314) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 7674611227969055965204) (lf 1859763) (lf 1859763))) (node (node (lf 2214731785) (lf 15301640246) (lf 2214731785) (lf 2214731785)) (node (lf 1098979476296204436) (lf 900818887963639860) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136354006221000) (lf 5460866824533992112136) (lf 136354006221000) (lf 136354006221000)) (node (lf 3293463) (lf 84669375217690) (lf 3293463) (lf 3293463))) (node (node (lf 85232590831888008332066826) (lf 136355548954736) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8486466157489704943750) (lf 1026930672914726970) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 8191102041038283653128) (lf 1876069) (lf 1876069)) (node (lf 3490121) (lf 828753597881057318) (lf 3490121) (lf 3490121))) (node (node (lf 55528894308389) (lf 1035922479140667432) (lf 55528894308389) (lf 55528894308389)) (node (lf 121509793849485) (lf 8855464086054305038408) (lf 121509793849485) (lf 121509793849485)) (node (lf 129207851638955) (lf 6051252709085342334988) (lf 129207851638955) (lf 129207851638955)) (node (lf 3359091) (lf 936859778536783940) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9740205138888510980100) (lf 131951865233436) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 981879282807029804) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307530389) (lf 1080990361923141728) (lf 119311307530389) (lf 119311307530389)) (node (lf 16712106200) (lf 891794097059708948) (lf 16712106200) (lf 16712106200))) (node (node (lf 7674638256168252833928) (lf 13422559304) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1414162721943142426) (lf 119852807700534) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999920078253867162) (lf 6051198663690790535176) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211559) (lf 87967910101024) (lf 3211559) (lf 3211559))) (node (node (lf 88521223397525) (lf 8633850931400998748188) (lf 88521223397525) (lf 88521223397525)) (node (lf 48933166948361) (lf 1117010363385823290) (lf 48933166948361) (lf 48933166948361)) (node (lf 65428391780423) (lf 891787497708224520) (lf 65428391780423) (lf 65428391780423)) (node (lf 3375445) (lf 1071947978162110502) (lf 3375445) (lf 3375445))) (node (node (lf 1026919682161262724) (lf 128649974431784) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7449731147) (lf 1035940071327137868) (lf 7449731147) (lf 7449731147)) (node (lf 8855504637150434525356) (lf 7453232280287582666764) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 1105931) (lf 999913473465630800) (lf 1105931) (lf 1105931))))) (node (node (node (node (lf 286739) (lf 15301927012) (lf 286739) (lf 286739)) (node (lf 31339370061863) (lf 1080976068271767592) (lf 31339370061863) (lf 31339370061863)) (node (lf 62128917192777) (lf 1035944469373648980) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 936825695286984716) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720901) (lf 109962706092076) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879686289) (lf 8412670155297269645356) (lf 11879686289) (lf 11879686289)) (node (lf 122609976533143) (lf 1103500665894404116) (lf 122609976533143) (lf 122609976533143)) (node (lf 3350935) (lf 7674755344256643710998) (lf 3350935) (lf 3350935))) (node (node (lf 10182836931262867980292) (lf 136353669906516) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 55531042054213) (lf 1117009263874179126) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967070927) (lf 6789095448238279049224) (lf 14967070927) (lf 14967070927)) (node (lf 3473717) (lf 7674638258362913259556) (lf 3473717) (lf 3473717))) (node (node (lf 1297054836638056464) (lf 918820092333621276) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 99739700883462732043010058) (lf 8855355999663247949896) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454243881) (lf 1071931485487693832) (lf 62129454243881) (lf 62129454243881)) (node (lf 3318163) (lf 936845484885573680) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 1035944469373550603) (lf 872488965) (lf 872488965)) (node (lf 89464347826477860678582308) (lf 125351037239336) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1080978823360118928) (lf 1026938369496318038) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132506990543024) (lf 7969714097152671875092) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 647199) (lf 125356405981236) (lf 647199) (lf 647199)) (node (lf 1387139475112869924) (lf 9150620983040286703660) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 66526963769417) (lf 1103496269726875696) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 7674593216869081333786) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 15704342624) (lf 1237015) (lf 1237015)) (node (lf 127007083520195) (lf 1035953265466703926) (lf 127007083520195) (lf 127007083520195)) (node (lf 6913024067) (lf 7305649318299359805448) (lf 6913024067) (lf 6913024067)) (node (lf 3195205) (lf 7453250308979743342630) (lf 3195205) (lf 3195205))) (node (node (lf 11476983971) (lf 9150620974244193681436) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 8412697192288196706376) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487591464) (lf 8781316788803793485836) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359083) (lf 891813888269008952) (lf 3359083) (lf 3359083)))) (node (node (node (lf 738671712145571973) (lf 94568469331996) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 26941055131661) (lf 7896017206044386557996) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 8486529214475047567450) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 828743699860488212) (lf 2007269) (lf 2007269))) (node (node (lf 5436088337) (lf 13690830906) (lf 5436088337) (lf 5436088337)) (node (lf 1515577) (lf 918833286473154612) (lf 1515577) (lf 1515577)) (node (lf 1558297154224275530) (lf 6124949611188743929864) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244315) (lf 972862188887408666) (lf 3244315) (lf 3244315))) (node (node (lf 14631010459) (lf 85768349745180) (lf 14631010459) (lf 14631010459)) (node (lf 57729259987013) (lf 1117002666804314170) (lf 57729259987013) (lf 57729259987013)) (node (lf 1603338648727339044) (lf 7305676339897124077576) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3293515) (lf 972868784883269670) (lf 3293515) (lf 3293515))) (node (node (lf 88255274378863047984037892) (lf 98959939239976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1062970472298815690) (lf 9150620998433449492552) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1062978719843958954) (lf 7674566187574735667212) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3506547) (lf 999913472794427460) (lf 3506547) (lf 3506547)))) (node (node (node (lf 110510650499205) (lf 442408) (lf 110510650499205) (lf 110510650499205)) (node (lf 1062946280693907596) (lf 1116987273641410604) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1098997070630109332) (lf 1117024657037197408) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2007261) (lf 972858890352525332) (lf 2007261) (lf 2007261))) (node (node (lf 3422724115) (lf 131954818023496) (lf 3422724115) (lf 3422724115)) (node (lf 12416589985) (lf 918844280247222326) (lf 12416589985) (lf 12416589985)) (node (lf 14832853205) (lf 666607516205088776) (lf 14832853205) (lf 14832853205)) (node (lf 3326247) (lf 972865487422292000) (lf 3326247) (lf 3326247))) (node (node (lf 88521223348365) (lf 810733701276532764) (lf 88521223348365) (lf 88521223348365)) (node (lf 57729796874249) (lf 126450683084858) (lf 57729796874249) (lf 57729796874249)) (node (lf 108203214782563297027211302) (lf 999873890375729160) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3490133) (lf 792726999885283370) (lf 3490133) (lf 3490133))) (node (node (lf 30239321546787) (lf 131948912001064) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027448523) (lf 8486529206778466173004) (lf 14027448523) (lf 14027448523)) (node (lf 61030076833839) (lf 7969759128750899150860) (lf 61030076833839) (lf 61030076833839)) (lf 126452897726475)))) (node (node (node (node (lf 1106053) (lf 16644104312) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 116554675683368) (lf 57728185999399) (lf 57728185999399)) (node (lf 101553901350691461298454544) (lf 8486529211176512684116) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856716849) (lf 6051225691885624573972) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112711552868493) (lf 11543511084) (lf 112711552868493) (lf 112711552868493)) (node (lf 131953275011216) (lf 8855401020266358947884) (lf 131953275011216) (lf 131953275011216)) (node (lf 999917878962077846) (lf 134700510019610) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3211529) (lf 972859989864153110) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670547) (lf 126458199326806) (lf 117108525670547) (lf 117108525670547)) (node (lf 97926681079912863791333380) (lf 1035945568885194806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018337) (lf 7969687068957837836296) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408183) (lf 891802890871013412) (lf 3408183) (lf 3408183))) (node (node (lf 1297089471455658000) (lf 8412670146501176623132) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 120410416455883) (lf 8412670170690432434248) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642341) (lf 6051198665889813790732) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375461) (lf 891809490222497840) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1409392645) (lf 1026940568519524363) (lf 1409392645) (lf 1409392645)) (node (lf 58826892337187) (lf 136347495694376) (lf 58826892337187) (lf 58826892337187)) (node (lf 5839167571) (lf 1117010363385905238) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 738671707312914452) (lf 811091) (lf 811091))) (node (node (lf 1695889) (lf 136351522422836) (lf 1695889) (lf 1695889)) (node (lf 1387139475112755220) (lf 98962489393204) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311441764553) (lf 134702523285560) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178773) (lf 7305703371390492999706) (lf 3178773) (lf 3178773))) (node (node (lf 84023517546408279781031942) (lf 128658162139236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 118211393151171) (lf 1117019159478976566) (lf 118211393151171) (lf 118211393151171)) (node (lf 15369789635) (lf 6272640657369000624136) (lf 15369789635) (lf 15369789635)) (node (lf 3342661) (lf 7969786164642314584102) (lf 3342661) (lf 3342661))) (node (node (lf 15235113123) (lf 94561624227880) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 9150566955237920948296) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545429098538) (lf 675616916899020812) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506539) (lf 7969930289725995352120) (lf 3506539) (lf 3506539)))) (node (node (node (lf 319495) (lf 109961632350236) (lf 319495) (lf 319495)) (node (lf 1351104630041640972) (lf 900814488306368556) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933972369477) (lf 9150621008329054142554) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147479) (lf 7969822183543728963604) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 15435874362) (lf 11879456909) (lf 11879456909)) (node (lf 66524279119913) (lf 981883681256456244) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610379350219) (lf 630578719186059272) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522845) (lf 6789149504627947126816) (lf 3522845) (lf 3522845))) (node (node (lf 18143888236565) (lf 6641602571436743295004) (lf 18143888236565) (lf 18143888236565)) (node (lf 44535120453641) (lf 1117004865827602490) (lf 44535120453641) (lf 44535120453641)) (node (lf 134156258156770) (lf 7305703361494888349704) (lf 134156258156770) (lf 134156258156770)) (node (lf 3457357) (lf 7969885243834116915238) (lf 3457357) (lf 3457357))) (node (node (lf 125906229436579) (lf 1116991671687872552) (lf 125906229436579) (lf 125906229436579)) (node (lf 1062970472298815628) (lf 8412670172889455689804) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 15906726093) (lf 7305649320498383061004) (lf 15906726093) (lf 15906726093)) (node (lf 3408249) (lf 130849266532420) (lf 3408249) (lf 3408249)))) (node (node (node (lf 109960357789828) (lf 14227767336) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288719399) (lf 8412616112101741101100) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 9150666049822886068324) (lf 52232775721031) (lf 52232775721031)) (node (lf 1949918) (lf 6272631657866327261206) (lf 1949918) (lf 1949918))) (node (node (lf 12013707411) (lf 119860458373196) (lf 12013707411) (lf 12013707411)) (node (lf 5033730115) (lf 109957605818422) (lf 5033730115) (lf 5033730115)) (node (lf 14832803997) (lf 666607518621007880) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 7453232293481722200100) (lf 3309867) (lf 3309867))) (node (node (lf 720662262378037388) (lf 1026906483658768412) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 114912455614601) (lf 1035953265466703930) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407143297191) (lf 7674737322161552801800) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178841) (lf 909820588183814186) (lf 3178841) (lf 3178841))) (node (node (lf 88859811084653856798556166) (lf 963880277192015912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 8855473095452583051340) (lf 13893198023) (lf 13893198023)) (node (lf 13503516619794991923246) (lf 792710507210866700) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 11543830572)))) (node (node (node (node (lf 1204359) (lf 116557292929064) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 1117009263874179112) (lf 57727649128485) (lf 57727649128485)) (node (lf 132505178595529) (lf 8855473099850629562452) (lf 132505178595529) (lf 132505178595529)) (node (lf 7583965233) (lf 7305604288900155785236) (lf 7583965233) (lf 7583965233))) (node (node (lf 918820095555379332) (lf 12080037940) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3557187619) (lf 9150566939844758159404) (lf 3557187619) (lf 3557187619)) (node (lf 48934106603593) (lf 1103496268921569316) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326217) (lf 720660607338283034) (lf 3326217) (lf 3326217))) (node (node (lf 117110136348821) (lf 14630518874) (lf 117110136348821) (lf 117110136348821)) (node (lf 47834058006599) (lf 1026940568519524406) (lf 47834058006599) (lf 47834058006599)) (node (lf 53332287299617) (lf 720650711733633032) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391803) (lf 7674737337554715590692) (lf 3391803) (lf 3391803))) (node (node (lf 2617548835) (lf 9150548916650155622428) (lf 2617548835) (lf 2617548835)) (node (lf 129207314784459) (lf 8043744296414825070664) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500738601) (lf 6789068428839538032652) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506533) (lf 999895881279586352) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630683653) (lf 131948912312331) (lf 4630683653) (lf 4630683653)) (node (lf 129204227498147) (lf 1117018059967332392) (lf 129204227498147) (lf 129204227498147)) (node (lf 6107586579) (lf 9150621006130030886998) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 6789149498030877360148) (lf 2007267) (lf 2007267))) (node (node (lf 1140957193) (lf 14227767350) (lf 1140957193) (lf 1140957193)) (node (lf 101716973625493) (lf 7527172400960118521908) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117012018962530504) (lf 134703462809670) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3162391) (lf 828747000811290650) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (node (lf 7896134315035445444742) (lf 954873077803057210) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15504007331) (lf 7305658325498614562824) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 7453313359374526644262) (lf 3260743) (lf 3260743))) (node (node (lf 55528088969251) (lf 963864884028997672) (lf 55528088969251) (lf 55528088969251)) (node (lf 1495239061920055308) (lf 1080973869248675912) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 130307900137643) (lf 7305604284502109274124) (lf 130307900137643) (lf 130307900137643)) (node (lf 3285391) (lf 1071957873766760504) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 10469769244) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 1053936877918666796) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522516036) (lf 1053967664244621408) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7986667575) (lf 936830091722784788) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940553) (lf 112163608428616) (lf 14026940553) (lf 14026940553)) (node (lf 32439015923739) (lf 1080962874132398132) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066907) (lf 7969624018563054534664) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277089) (lf 7674674284960909033504) (lf 3277089) (lf 3277089))) (node (node (lf 1279039888305635348) (lf 7822194192156302082076) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 48933703852101) (lf 1053958868151468090) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 7305739390291907379208) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 8191291208715307974694) (lf 3244369) (lf 3244369))) (node (node (lf 125906229436549) (lf 116553870131240) (lf 125906229436549) (lf 125906229436549)) (node (lf 6376005711) (lf 9150548943038434689100) (lf 6376005711) (lf 6376005711)) (node (lf 16175177901) (lf 738667311682322444) (lf 16175177901) (lf 16175177901)) (node (lf 3187075) (lf 999907975907491910) (lf 3187075) (lf 3187075)))) (node (node (node (lf 352267) (lf 15301640232) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 7896125292435443646508) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 1103463281693196296) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 7305703369191469744150) (lf 3162371) (lf 3162371))) (node (node (lf 14161207443) (lf 136353133035596) (lf 14161207443) (lf 14161207443)) (node (lf 14161600707) (lf 1117002666804314166) (lf 14161600707) (lf 14161600707)) (node (lf 53332690034775) (lf 6493929528659879837704) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178801) (lf 7305676355290286866468) (lf 3178801) (lf 3178801))) (node (node (lf 990879889489035404) (lf 85768349892636) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 972891882211819656) (lf 1117021358502264890) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 130857387475110) (lf 7969903241739952013320) (lf 130857387475110) (lf 130857387475110)) (node (lf 3359067) (lf 909820590197129258) (lf 3359067) (lf 3359067))) (node (node (lf 11208507526) (lf 1035937872303685672) (lf 11208507526) (lf 11208507526)) (node (lf 16040714439) (lf 963886874932985940) (lf 16040714439) (lf 16040714439)) (node (lf 16175194343) (lf 828739304229896204) (lf 16175194343) (lf 16175194343)) (lf 1105978))))))
set_option maxRecDepth 524288 in
private def p36601 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f1437d515f8192439a8aec5d30c5d199e25d8666a11f010c847515b8cfa06521a3c061068d1bb606486eca2b3061c8abc2c90dd91d463948750a2ab10841e751538d421b2e3ef86caa2a303ac098514f834e07928a6c05b008e01d2358c3fd0b0102ce35880b2a167010c02d90b2a297011c8105051808e41428a4c0e5228f0fc405d514581ca450e1f980ba80e3008400d8070a18b431404546bd8f7e1af28a0c617082544fe39c8694a27b1f243d2513b8a32105a864d0c90165428613d90a0a273039405d51378e761d2e3f0874a8d57014c05986ab0fbe1a54034800503d544d614980baa26703840cd51318a321412865c0b3219604ca897c05f017544b61b18410a1df43bc0ca512b805e022a893c3db00a60bec893512980a6449e1ab83248d331a643e991258e060a2a343c0c907d2159434346af8d5e02ca891c0d904e51abe35790ed00d11ad635a80b2a243014c09950118a36404288fd0ed0ebd1a1e115835d00a61a1a821c6ab016507ae0f581f68fc7410c14547c98fc61f2431e511d835209ca818c04d2061446e029820b0066019288cd0ed0e05445e063821104ee1bb286ac053006a0da403350b18a36105a376c05321aa1e3c37681f5001e001485850d580a61a7436390d4a19343240fd46f78f1e1bda88ac05d091204ea398c7d30e61444e0d4826e8e871ca43a15087a10e43da862d0c501651ab635680b2a02302cc20b90110d5544460188053018e055c03386b9021d443e877818ea21b198416e510b81e604e2884c053017e021c0339107a1da1a92882c43b09fe134238fc7e30e3d440e02d8045211d43e602d90f8a2031d9439486a8a1c7035c13190e28d171a2c3b250ff8e1e1bce3e286f28f031f8c3c046b38d6602ca3b4c7e30ed143f614e82b0a1f70a7417150f981ba433a87bc29d055d43d6178909781aa425a35cc6b90fc21a5a879c3f501751b9606986e4a1e30504868413980ba04e2868c29d21a11ba63e986e8a1df1b74876c7d30d3143ae0ab818ea1cf015c10890e6a1d3015405990cb026d4346157908305c51c763f2871c8deb1bd48688288a1cf00c403246a38fc21a8a84dd09b051143962a790a58c7a42943cb50e380960272870c7e10de9432686486e8a1b3015c86c50df830205640598089218b1aac3ef86a08dcb010c04e468f808601140be468b81661a3c35a46818dca1bb4340868b0d2a1d04862473d8d5e02ca343c0b30d561abc34086870d2a1cf4862d0c500d143763e9873ca1b71bb43c78740a1b3068c0fb50d785f611fc19550d580ca000c09850d3810e0a1c35190d18fc21c02867c04500e143361f780baa18f431c05946c38fa61b0a865c6c321931f4c35750c78d6240e409847058d161c12862c0070649425e0b790968d7f1f7c35f50c380aa00cc06390c180ca426605990990d2907fe02f81fe8da31efc36850bf81aa0bc285ec155031d42b685686e4a177061c09850b98fbe1b92366c7e10d9942de0d482488e731f7c39c50b58db20642859c0d300e11b1636287bf0dd542c60988065215f1afc856c7df0d2942ae0c7810f21531b6c853c7e10d7142963f287c6a1471a2c37647b18fc61ec20f5c6ed01661a2c35941e383c6006c0f550a1834607d284fc0fb02a54276143909b81661bfc84cc7df0d55425e024809ca12b017c0d381fe80ef016c03b5093803a00a40f0509181ba0a5a847c0db00e11c6632884f508d51a463488718a107420c38e466b8ca212e4335508d836206cc325506189f24182845c64d097a199a844c09507ad421e3eb870b8fc61c2a240c65b06421202842d03500551c563f28714a1071f9438450818872118283fc4f10ce541f614d81f305951f2e3e5863ca0f71094315476b8fb21daa83cc1010c9519a632686688eff038c17846938d261dfc26750778c9a19a483ac2e90c5941ce26882e320e31e1c3ca8724a0df1f943bf506d8c9a199a835c4d120d318f43c187d90f951dce24087670fca1dca833d0630c951b4e369870d8fb21c32832c2950175418e01280270a8941860cc809502f5417e31f9000a0bb13d42f083ce887f10e421f8433862a005439687df0cfd10a621480b70865416e32785570ce211aa82cc43708bd415e70282531f2141560d48242a0a7123c2468104a0a3016c06e8070a09f0af407b8122a01f0bf4807504d87ee0bf41d6504b81e6048a824d0491b060d546bc5049a07a361c1ac8d76a08f048c01281e6a08b0a24821c6e50fbe1bfa820c3fd091e144a81fc0b7033540f61b583531af501ce02d80db00e540ee39f90398f7e1b1281bc0b9005540d60d581ad0c9540ce03083f7067d40c615f8122a05f016c071837b00e540b6313902b880202ea814c0f908a5409e3228492a04b0fcc289502381b6066a810c0db203f016c03847898fbe1e2280ec0f30249406e326866aa0330fcc218501780b6037403a50158822404e39c90118fbe1d6a807c3f70749403602d83f106ee0d02805c3ef07494026225844d0c921904160900783be075c01550058bca400e320900189f219ca7ffc1af04811e663f187989ffb0e3426a4ffb8aee08127fcc10302993fde32281ff0af9300e6018c13094230d2601c4a50956300a7fac445088e00aa102c1af04093fce27f8ff18876133a7f6c4a308123fb27f7c40b081e2fb27f6c32106e5) (ReplayFast.packedGroup 6 0x18aa0b0c67b1096193441481610ce51b5e14e82e682c3210c3db878700fa020436b882f243620e427984f1103a058441548438cf6212c33e88471052487c33482e90c511b5e33e884700fa020403f84ef09ea13dc41c882b103a058490f85bb0cee18dc31c84fd20e6209a0b0c07d010201ec3dc87b70dae1d640b08523077520a6040807b0cfa211c91185dd0bb61edc41588430eb20eec1de8409062220a4417867b2116212a913c08100fe4882912d2250c9a212c33d883aa43f020403f85e90bf6487a912c7b50ce6488e040807f0bb6174c4218845244314ac2dd521f8b72211290ec3fb0c19486e21c84d4a433015c3a090dd2146485e39e800b03ed485604083e70f29484e06a80baa42300640f0520fa0c202ea906c4f109d544f689e856aa4170afc02681e6a4131a8c39d520785f60d74902c325240744fc034520187fa123426f8512a3ff038c8a1503d80aa11fc81e903b026d47f601a80c904560da403451fb8a7617228fcc0c3076a00ec04551f7806a0d4419291f5a27e019a8f9c043013d47c607d81388a17142c8f7c44909c947b607d814aa3d717941ea51e9a34a0a5a8f3c101029547960f181e505460b0a8f1c0c500760edc04551998baa46628f0c14b029e040c27246f5849a068437a51df86f601e28eec6230861459e2a19166a3b7009c07b80f9068e47662b8864aa12f0bbc070909702de01241338263013e46b48ebc4f50ca219ca8eac4f70ce5474e1a38380a3a30c0417f864aa39f42b40fb51cd87e20d0238dc2670e35472e3dd8783099d47263018676a33f06048cf51c786f201d28e2c3fd068d470e1ef8794a38300bc1b183b7237f019c8ded107011146ee2eb85cea373182433b51b7827246d600c901ea16b1afc85a51b38a6a155a2e6c5d30bf617328d8c05d017518963128672a35f177480051ad824a04b407b82c0a35712dc2208718a3530bd419151a788ea04ea8d2c5dd0ce5468e02e90f2a34304ec013833e8db7064404486a30db5467e017815922d542ee16490baa33b07dc0098324a33709dc2b186130be5466629a85cea32f021c08791958d761a928c9c159031d065e36f8196a323121c850c3fd067d0b6616c90a0a31f0a74170518d876e02228c5c3f1067d462628f8190a30f0fc4215417581b205d41e5809ea30b1a640345183a06a0792822c64d0ce51b9e13b85630c2641140fb432783ee1b9c377872f0e861eb418c8327094216b28c0c45d022145fe28f8930a2fb13d4339517ba1da01a286fc0c906da437a8bcc68d0e1145de30b828aa2eb0bd4192517387e20d1a38dc3cd01410b66375871b05b145c61ff80baa2a3108431746f584ea1bd411e51498eb61042896c5e120be155a3bac7750f99443e8878066a257060435386df031d44a60c08157006245aa890c69d0e0a0a1a88bc0e3033544460b9867284d309a4339510983121e5286fc61707c2104a86dc045203d435e13b82072193030c01c82532191434e071842aa19f436c19250c980f6434a862c07b218907ae02b81eaa187015c864443f8182437a21ec43d087d1bb610886ec8d0f09dc343468180b21a02858c1832185411e065912ca0870f7c858503d87ca435a3f2c0ed22211f8603d91088fbf13dc0cd47d9809a411a3e9c18322a11f4603091488f9f060c89047cb8306445a3e2c3dd22511f0e03d912a8f830db481e406980a601a2032c05300c901ae029806a80cf014c033406d80a601b20a2c07d028907d602b81f4811701ec045408d80f6023211ec07f0479051e03e8146864f0164193432580b20c92043c07b010d0e46040839086470164191432b80b20caa194c059065107e602b81f883fb015c0fe41f780ae07da0fdc05703f504de02a813682670154099413580aa04d2098c05502610e3e040838e811301ec044439381020e4a333c64d0ccd1efe02e90ce8f771f643e5479b8fb21e6a342c7d30d091dee3e9877a8d771f4c35d47958fbe410a33fc7df0cfd1d263ef87ba8e571f7c3a447278e561c9a389c72b0e251bf639586fc8daf1cac36b47878f2a1e1a3bac7950ee91dbe3ca876e8eb31e543ac47478f2a1d1a36ac7950da91ed63e287b48f4f1f143d347578f8a1d5a3cec7c50f391a363f2868c8f5f1f943d747a38fca1e8a394c7290f851eb639487ac8f231ca43c847658e521d9239bc7290e6d1e3e3c787c08f571e3c3d5478d8f7e1e323bec7bf0ef91c6e3df871a8dbf1efc36f46838fc21a0a397c7e10e5d1b8e3f086e28c7b1f4431e47cd8f9e18f23e3c7cd0c791a363e3863c802b1a3400a46898d120052342c68500291a0e34180148cff19fc00a516b818e014c8b5516f8bf60922850c057214142ee0788055217545a60c09168a09f0134827516d81c64062162c65305893fee02f8ffa8403017c100420380be080a236c65108d90d060308340827b017409e407980b601e209dc05d0275155e32785568abb193c2ae45598c9e15622adc64f0ab511ce328847288df1944237446b8ca211aa238c65108e101d602d80748587194c16142c78ca60b1a160c65305810d0e0308342868b01841a2433f80c20cfa819c2fd2065405e0239016840b017c10250e78302439a847c05d211d45ae8878064a2d301f407681570289459e2a0802aa1cf03240ab910f21cd45962eb8672a2c7095c8b0c70f0df7)) (q (ReplayFast.packedGroup 6 0x45e4157535d840e082c6ac52eba5d6490a9adc29b038e14a492193538cba42929a4c80d1002128c4034ed58e5e0c520fcc1f920d91b160fe86c5026d34c623486729a3702e405a84310bba10aa409c2071ab50eee030805f0bfe15fa0fcc7f50cd20eec16d805f002e008440087fd03f234c440981e71a364d247b081f3102107e640080b9016a018402f805b086210ac0fc85dd0c5217fc40881f30b2a34767ac8d4906a23d4a68dc06100be0d7410c8f549027018402f805b1aee361c6a185650b4220449a4880e8fff084c69543bb8cd2126c25e87f505b60eea3c9cd1b04263472292c21904563b521ddd3530cce0b3c1748525101a0eec0dd935b0ff50eee3fd88050ffe063400f8017025202e405a829d21ee1c3c38487110eae1c743b782e3027e1e4c0bb8179010649741e584f3085e18a42fd88031012204c1c683ba8f27201c98692408a4b0b3c3ff880d0a4a1e4c38587fb21ee06ec9adc1c3038e1fdc9a5880ea6b313cc33953579c9a33ac10c8e3ca6ab4ae487e535380c2016c1c04ef9802e008414881e09a63017c02d935326aa3be410c8d30a6ab017c02d820d044a350a9a9c05f00b6361c7b0820b1e494d46108820b1e114d3e2f181db244a0b029a6c7fd0fea0b443fd534b8bc615729a4c06100be1dd6299857c8903196c3ba8480a0ff17748be45ad8bca41fa0fcc2e90cd107460cf873b0e821b8c85187ab03a207e416985aca68f006c0ff53458d361cfc1ab8323000e019a9a1c27703d51a0634081f6a683191432481b8a657040407b8178a2a703140c4815b099a46348a9932aa67f13cc0bf533d85ea0d34191533b833e4ce613f81f6a66f10448bdd17b0ebd4c6e021931a8047007401180291fea11ba99ac3db07620e3c18a93338e621d32998d03706814cbe1ff8340a65b3b741088edaa65703b40ad8146a65309e4061873ca64f137c0a95325a11a07fa991c3050c954c8607b801b0546048a98fc4e1201d4c760b6812c8a1713c41cb850aa637034c03a531987f6170418283a6a62f1ed43c253158f5e1c22989c659262319ec987c6791655218645788610216241a986c7f3100a042c3fd506b854205048354bef8a5614b45f7530b8bfe19da984c4410c9545ce1c19173070d4c1e0228076a60b12f438c46358a561532319c6330c6a4af2981c44909ca48d424c5301873e0f5297fc5870a52153497ec3b925f71d643cf52338a5648cc2da52f9854a046416252f78bd614b42da52f58bca026c13752f39a763cec1a88f3ca5e33cb479f85b31e914bbe16a81f31e8d4bb6295854f25d748a43d051cfa39e01a2974c1c50aa93a1632e8db583e644f26d8ce851b6a0ec46d84e8587660ed474252e7852e0bc2972c31125c71f34970c76f08bd4b7e3b787cca5bb176c33952db8a9e4b663ce870ea5af0a6c15852d5820e05f2969ce2502b2365a968c1c5259f14ac2a752b582824ad2966c64705894b2e2cd854ea59314ac11c85b6a58f0e3426752c5871a16e611c85b8a58712e483652c1871a3c0295fc52b04720e342dd52bd88c24aee15892b98e261dc295bc67102f54ad611c92b3871a3ad2754c2391d514ac621d8ffca55f00bc03252ad84720b9c2db92ab8f6a1c8a954c79d0a994a9e0e29242a40f0f8c90352a58892143427652a38ca619ca950c44909d5441e0178067220e1f0a6e1c15d02ae370a6e8c15b1ba14a7e2ed929d8a66155a503ca19140e0c344fa529b8e3a0b8294cc1b5036e192a94bc1a704014a56072842ea527015c0cf867ea52303c4865528f89e248ea946c08107ca1e52945c22b24fa3d1a944c5170a3e3612943c5150a0d4a1607080ba9f4b3e941b18fb69c9f39541b18e4ea5070ffc1a2528184b649fe0d48240a4fb49f46ad82151e7149f6114820f044e352293dc59d0b2e2f3293cc58b0b2216145e3526f80ba49ba93bc52b0aa549d61d983b11b4149ce294852d166147d68fa8322a4e317442eb83a4802b1d4400a526f80c2125a936c3ff0ced49ae07180d51b4d480e1ee835724060ca22b8c487060219dc2b883408deb16cc37a5269899a0e3a743c36d06c63a1a933c04d025149962bb82008da31b443538088a4c7447c2095181807e4602930d04d201e175c2e5525f88ba12c235cc36708ba019c35c8110a4bb0f3405085df085d496e0808152a4b31a0c34b50cb80aa432a92bc28f0bca025c137525587d615841925253816e080400d8074a4a3122c927c0fb02754936243924b87fa0d1291ac3f724694926133924781ae0282922c4f9013605fa921c5290a9d490621b849d08c148fe3d18796a47b1e642a750e58a52439291dc44909cd04b607a814a824f04b400c8126a473110c23552378ba619ca91ac2fd068148ce2a692318f361eca917c5db0c5d48b629c81d50ab548ae06c80a0a4531c4c15752258c8e156a911c4ef088611b290fc7690f32153431b845ea437110c238507383b60b126e0c44108dd212e3228556908f110423648458f5e1be2421d08321f920ee29a85c8907313c41cf84e4905f1ebc3a9482b8e5e1d72414c5390a6e00aa413c44309c9207608f82c482c3058441d47ef8216058a269c6fd04ad0b963ab878482c320a43f7807d010201ec03f867d108e058442285fb0cee13f441382e50e461c94912878709a620e428784d909ae419405d8dc101b2) (q (ReplayFast.packedGroup 6 0x1afc3ca90a70dbe1f3c088819108ea115428081f9097d1a260f7817100c2007c0aa81570d12052c764468982e20554202836306de1a240ae80611c1607bc20280b5002e027c04e85e5003e05342788061197a19ca344c15700c23b02184c1ef00c23eac203880c83df10140b880c700620d2405c80b500c2007c2158d1b075e1a2441088030ce613d427c84f1029a36fc3f4881910360da418481ef0d4a33d470541ef818e00c4030805d00a243b40328e8d0d8603ac3e981ef0d09206e0308e011d8244ac67a4803820e018402e864f0cde324c65c8c8d02fe03ac0ae8803061e206a410c0b9016a0d2468d842b00c20f2c33987ed99720da465f4689880a018402f8f4b06d23d62202c05b00c2017468281711abe20841758d21030603ac09986c30dba1b1c38290390d820d243448d77019e101c0c8815502ba101466c44078a364652202c0cf00b6018402e8d05030603ac09986c70e0a40e402f8d3f016a014400b809d080a353c681825d081e101c6ab87ed04ee02ca202c0cf00b6018402e8d05030603ac09986c30dba017c69f801f00fe09ec86584050322052c0ab8d128d13016c0308d21017202d42158d1b0862183c3448d1f007e359a68fc3af0d46016c030805d1a0a03ac02f8d3f00a233d466c8d67078a340c6ba8d4f05ee347a681c0b5002e0274125805f00c2016c69f8d0304ba34bc6ab820704ee03341444cf582ba33d2681c0b5002e097c04e4689875e429c351805b00c201746828d2101d6017c69f810700a2005c0108155248a340c66c83c51ace35d401f82f7021e347c04086890552353c0cf82431a5e46cc0f44d1f80fe068c3414d03806e33d6060808899e313dc42346cf8d761b3a677c03f22a51b6e0ae86da990f0ed40444c7f806e030440148418aae20d63228470904711e425184a703f22102410c349270a11d4030805b269235e42608c87017202d42158d1b22f905c61a480b9016a018402d9387104233d49c7842b1a3631fc0b88d3119e105c663f83491a3602e405a84310856018402f805d00b60fa49cd8cef1a7a340c6b88171031611fc2b28d1f26863554311937d0afe35cc41a84b910454d0e2b2821304ee033490c832b001a004c9a1539b869231fc05c80b50856346c02d834f1a6233da9ccc4c926c2131a9c8c44108e14e3e67a938580c2016c9c593851acd4e2e7e08d710696361a9c2cd7706c235ea9c0c06100be15f27e0c355270931fe02d801f002e194c328812918fd3996681834f1a1133d69c083491f8239941b48cf51042018473380b9016a10ac9c88d319a624df29c0ce6506d20d8c67a80611fb53f06732836906c633d41a480611a363f6a7dbc25301153eb69c78fc09ccb018467a805f1e963f143fac2190fe905c60b8867299eb4e1c1a8835706ba321423f818b07d233d47e887e700c2017c0288f531b9a3e4c311857f27323f5a67ac35106ae0d7405c80b5069210c47e84c8580ba3a22345c68b08292126030805d0c8a1262419c7710e260ada410d38709fa49bc1a488212692018402d8cf51cca0d447304821904219c41a48833017202d49c0842a906720849c38061109205c49c5883282e302d40b8819a90434e1c64288211f593736064821104ee1e54865869500060192410c4fd24de373402f805d1f6e0d747ce8f6310423a5a7dbc0611f85208623f821110413eb69c384fd24de0d249a4806100b64e32731c35906ca359a6e6c3492691212603088491b9a39941b68e629b9b0d6c1ab8e6a9093018402d884919e132161a480b9016a016c1748fad1b9a321431284309b9b01846e64fad80c24e6c7d6835b06ae3eda7d6cfad06da3eaa9c5c06100b64e7c9ce4fc3a7163f0c1b88fc4a7170d9c9c5528986a20d741ad8fd2997b32f41b18cb890674e2427e926f00c2017402d8d211af24a24682847910654e8e0d181eaa7434b642aa539f86b60d741ab8fe4a1b309ec86c539da092362c030805b20920d4c6c3539b80c2016c6af8d6306a635829ccc56910211c063718700a72f35ec1a68d70a71b4e346bc5395840e4d0a9c9c18303294e4600f80170ca619440944cdd9afa0ed466e538f86de3f129c6cd6d069e362a9c5c3691fb94e269c4836d06de3f729c4cfd906e23f6a9c3d195101933ce332868d0fa9212667a835319e5208e2f4806100be15842bf88490b52208a9c2c34f1ad535ce6c7834f1ae54e0e299855aa70313d49be537f8c8a1252409c8131a914df600f8017025204949bdc653200110fe03e843ea6f31c2c15b536989ea211a750c1831b2137366e6837106b63eba6e6cfad06ba3eea401c15d100536fe6df8ea102b637326dfc15d02ae36fa9b0c441252313d42385205873e17228cac1f9102f19ec40b4ef98bca026c1eb4ce585f60e3a671c1872521332e6648ce5198e05646714cc99992332c0ad8d0a999305740ab8cc8900702248ca81108fef004c002920483f307e4201806100b61fdc1c088008fef19a416d87fb0fea20340fc84030c9a016c00f801726c24da4204862f10063be414887f70ce6070c27a84f902524c34673836f1c754dde2ed8556a6eb00d40339373862e4dc63978696a6df14a42a6536d85220bc29b5c4f125454da64069361081217744015367882219f4209536585b619a29b1c5e30ce54d86406840f102947de17a91f6a6bf) (ReplayFast.packedGroup 6 0x12e423554198afa15eca0bc3ff067d50562f0929ca82740d40f052d581064b52a08c6e50701503e2ef8672a81b0fbc9a1d343074d4eee0e593baa817009c00e8122a81314fc32554078092501606b809ca80705b4238540185a60b5c4f2507f8ca241fa4e0c1cb13814ffe38693fd05694f3e9e79276a7fb041c23853fba5b60ada9fcc3fb0c594fde277844327eb013423847eb8bb61faa9f9cc0d151a355450b53f18bb6189a544c43b15114fbe0e18a18a5c318d4970879ea7630c449d853ed887230b621b8c2ca7d7177c31353e9884a422627c9088a7cf1e3c3a053e583fe16029f1c2d1055d4f86188921ea7bf04e424c52bba57611929eec7ab0e814ec608593b124ed4eb69d6879ea7b714fc0ff53d9893641b29ebc29b27ab197434653d38b1207cc77e53d185360aba9e7d2d9056d4f3625684ab130d4f2e260906ca793108431353c78bd2189a9e2c1c3145d4f0e97d8634a7831c3415793bf859e19a29dec04b01494c8e1819322a777071c4e153b9895630ba3f5c029003a1faa9dbc08504ad134e26992208fd70c143f553b58096027a9d9d2d905694ec63cf87a10e261dbc15a863b08c54ebe06c809ea75b1dbc23253ab860a151297fc3ef25fd41262049048a7530fbc1d353a798c6127461d53a5862241629cfc2fd07ee0e9a9cec439086e309a9cdc4a118654a2e9458248a67302dc99c53958b52164451c538f875a0fbc1eb538ba0e20b9a9c4d3890cfa19e460a5389982619ec612538781be01d29c2c01d03cd4e0621180baa6fb112c0155351a106463a9a4c463268b1dbc3cf5343860a155a945c1b725154ce6124802907594cde25584ad177d4cd63228490a65b03ec0a653298fae1c2c3b482b10c761182993c0e3086132e6226864a8f8332e43e05309a03e0e027d2cfa51ac54c063868782a5ff0fec31552ef96e639fc5b752cb8f761ecc2dd528b8352156a944c1dd0ab54a1e2108380a4f70a3c13952798216217a938c2d305ae21ba92ec83308c9485e0d78248a40712a4255849d175547ce254849d11c5476e2528900a38319ec45b5195895622da8c6c58325d545f60659336a2ef018c9455159842a456236dc0c10db5455e0659344a2a7036c03c5151842a455a895c2f726691496292932ca19301ec99450ad8b264bba824c30d25fd410e0689176a07b0f7c9434fd98196480a7e1c18b20793f061ff91da8dcf084c37346ed84ee1bb265fc403197d3ede0188064807300e47db4fbf842a4d427d6c35d1f813dd69448fc29eab13c49804f4b8ca24c2277cc0d924b93ba62c2927a9dc703148c64ec98bba4542760c0c523813a9606790428fc300bc3f04e8d836208023f9c3db0fe533d601b8cf49d1713e477c4e7f8b06490a38dc0d90e351f0e05f87c29077175441d4175809205d273dd21b0751399629685ba9ba315a43404dc58396095a6bcc57b212a1562269c4d30f7135d60e392ca9ae712dc2354d558b124a9a6a7c0250032079a698c5350baa156a697d2710b953486164821501d600c46908131015a029c0fd90ad00c9348601882150d8e40e4851869b03f602a40324d1f81b2028a3fbc3fb0b8a1832340c7f70d01346e224850d0921344e286923a9a0b3ed47df85b31ee9340e18892768fa71f4c6e88ea499b324e447e8311121933262cc858d0b4631ca65fc357061132f6478858b11d532e665c90488f8332e46c387c11b1532e69cf93889927324c5e485a513f9324e2d385a3147d3236188830f13e53216610831117f125c62c185990b2e2f3a4b1cbc924f22f0a4abc103264d252e1bd931a9293034c8f9484983520792411c44309cd204629f802a8fe70bdc1d8838e8fcf06bc1214689818e0192280c04106c2152c18b44078bae15041ce85c8863f0c7c2038957038e258a203c1c3038a25c218fc94912a2072c4a5419780f201dc05b801d067d02e62b4933880a301440cb80b906a20d74642417189f205fa05cc051032e016c02e8e6480a3065c3f9835106ae0d747e886890692014420386510c9a1322028c1710fe61f9c0cb835d06a21a240758107069202e405a805f00a21404218842b08ea4d8426481f91dce3d4c0c583e9018e0c7c8658f9304fe188c7eb480f82d2027a3f9c689032e05c41a485010fe613240fc880f09fa21223f9c107016a016c00f8017088211c427b84f509de066c3f9814d013e3322407c34900b612e49c59381100a346c4088557101e0c3c2c38d708a03140426348218872117a280c50103f1205e40b880c8db700dc36d481b833e4e5240cc4cb0a25200e270814c8fdb060c06690ca8fd707842ad431f8306031c075915f042209dc34a90ed0d7e42e43e78321063e485a3f4c3511fa11f4e0ae81571b891a260cb938709fa11fc93788068a0311fc4034405831611fc09941ef84ee43220cbc197080a01841a481ef0612101e05c80b51a36066c800842a86133eb41b183691fb507be03087ec832f10140cb80611dd20da4771419782e21014030805f00ba031c0f78689061214040c18e7b1d1639fc203915f032e1a6a280c40502e20d24030805f00ba1f4c7aa8e8b1f2a03ac8af821104ee1a5435f87cf10463f643f585008fa710140b880c700c2017c1b7840703221b7487687d322be3d623e9c0611f2d0c2617483088a03060c07580c70062014434a86970d36)))) (q (q (ReplayFast.packedGroup 6 0x443aac6c4490a1a1262ac5d23f0ad949be14c868ca4b3496403444bb897649baac4c7990f62490cac3d49b2b0b06ec119826cab07177c1488628ab0319443258467058951b6a3681f8a08709e482146ed85921bb2780c5d31e01544e04d9512a91313c4a44515589ea4552abfc5e10ab500e606180389eab175c7aa550989e65422916c5e3245948e62779238a18f03cc09d41d1844607421e9c055218d0f461e9867107a1433e2b490cf017155f60c18ee4aaf70d8c01a80668dd71bac34d91f580ca00140fb5157a2ae0d5c81c87cf0022000c8fa4ce380fa338aabcc047210955de14780baaaeb14f419f5573808a01d2ab8c5db299955be08590fcaadb0a94161556b81c643caab4c6030175559e1cb84e4aacb0fd433b5563849209c2ab0c8a705ae21da93dc09324f5557e2e58fff0b014e367ba938caabb034c05046cd8d9a1a5aaadc3ef08555566221844702a5555e0bf817b01ea499aaaac5392a89554e2258306aaa33ca46c5820b1ec554c60ef9530aa9f08e412a554d809a078298ac2392a5a4c542db53f98bb646ca7b6c7130fba1992786c44508e13c062fc85ca9bb33764786824f1e0137d620e93f89bdf37bc7b68df504a23c426f7d54d049a094c6f7554d9bba093c782554b8a6e155aa84c1492a115526224864a8fd71fac1d6554784720b82aa2c5db0ab53b8e01d8ee2aa87191c2ab5211804a4842aa0ca1703e6303aa9fc13300121e52772c0eb02653b1614882729cc33b947a78d6d1f2239848738ec4aa7b0a44124826caa7716cc11e430386060e927c4c05d01fe4df409d4d639ac63e241088f42aa730ff41a055378472095aa9ad1cd265e18b2a99d45509d530b6a708c2d181554c68039527022a0b0aa8cc03100cd50b63d785b69f7f54646968fbf1de9238e471942caa5f070c117552d838643daa95c0ff0c95357e1aa836f1abd54a608a802aaa4f0a8c152802aaa3b1124a875519aa3a5462a92c3f308555486a90862eaa47238425588e6aa4310ac1fa86289b9b015c6e6551fa5f20b14151802aaa3b08741038d3aaa37047c16351f39aca3e2c1088f46920347cc48055199e663efc6a94b65886e2d9293ed27d045a08a410b8d38aa2f03dc07c864aaa2b541c79982191aa5544e27c91eaaa2332f45018bcd0b262f52a87c4f309c9543614e829b15d1542e049817aaa1311442735507842608ac69d5505812609baa81c64f26b1540633c8c02a9ff024c147826ea9fb224c2508894a9f70f0c33954f9a7420abaa7bc2d1110d53d609c8494a9e714ac2da54f18b0e31eaa77c59d0b3e165c50154ed8fae1992615c439086e30aaa75c437144153a614d9490a9cb0c44a7254e7838e26f282bd0571e3539fe8528e7ea9cb0c3c5c852e9861a168497454e38622538a8bcc43b22f1538e1878b86951310e454454e1887210ec60254dfa62e3ff2a00d401115d53762528914a96b52d415753b383964ecc93b5427a8c6509aa6dd06505e1536632588118a7a20428aac5dd22a9535e3b38460a7fb1c349fe82b6908f12dc42354d587fa144aa69c311275a340aa22d445099d53468808410a99f19f462d54cd8bfe4c2c31491450c4d532e8379442a9931cac35054c78a2219daa62c5850b3e28c29afc29b05a64d7aa61c4270c5953062508912a9471e643b492cf29461182a5fc389244152f695c8462a8bb517438454bb86220c3c5c754b9886e14ac97154b7a0da1e7c24d876f104152d696c9276a967072c0e289d287730c441878b8885cb0b941dc46938d261e5aa58c0b30f1a140aa57c09902e152b618792e2a95710d49ff49c1838e2702a54c29b0cbe1eeaa53c7470f3d529627c949ca947041ca50c1bb0589527e0dd82c0a93b1774822549b8a5616daa4cc257292a4b3aa4bc257292b1bf43d05493838a21b2a48c1cb25d9523e06d817ea91b14b432e85eb291707cc2b554898a1e0e5c274548787f64c8c1d6538188364e02a42d3170b6945c60309170a90700a4229548188c64d1431a5459a8b2510aa3fc58724852ab62948aaca8fb18bc8288380a8f747441a35479862251de41093450aa951d618892e09f930c2c7e68fc90766381295ec29b08724af2a39c17902f601240945471886e4b8a480c90111c1127e24f88e69af314cc6bc546f8bd251b627e8676a8d719e462554698802144aa33c0ff0275519627f891aa8c70fe41d454618896192aa2fd0a70e75517683784d0893f127c489490189462402a2dc11b03be0b12a2cc7830ed620829f1c29b03864f8aa2bc1a70af951561fc83a695af2b5c33d8ad8a8a717a433b54518c06107c313544f8cfe1cb418b544d8a661562a25c3350af151262ed855ca88f19ec47f475788720e34254830b0812117c1dc87570ed9511627e930aa88710e4268544182f205f406a80a0a87f12ac25688e6a87b24cc47884a9121d480e028880097ff3f94777851b1fd5129e253920311c6243a253c4a7287e50f2253cbff182a129c5ca543f894212b45d0543d9782127c61b543b875250e61fc943787f619daa1ac4a3115150ce45684a5115150c6499942f8cf224c2471c4a5095e238aa16c8e7094e244aa15c0b70a2550a605b8296a84f41349ef542592320e3447a538fa71e0f52a11c6570cb22c4aa10c1112152064296ec64f25b9507e16988c4a83b070c157541b8882) (ReplayFast.packedGroup 6 0x14ac1c687b70bd253cc6ba87b28f6f0954495852b123e244c87889310cee13f496387b70f05203635888ad2862110c48f8441122623e4322843504aa24acac0892f0a560e3440685b50bd219dc27e92c70f0635d6a5488c4901b0954495852b21e224c43d987b78f3635d443e46b1a862110c48f84410c8a10d447c90f104aa24ac40686b10242047c7fa885f2b0224bc1c6962b0bd253cc3db87871ffa0504469562b84aa24ac3229581125e14ac42f891f122610d433b84fd118a197c83588d2ab03181433b851307fa0fe42c081af0ba11ac6358867108e51ac622384450886110432486452b021ac430285e703a6076401546b18cee42543588512ac4f18142bc54318ce211ac878825512564ff447c8931097a239c214830d283f16642058fd0a7fb43c4a18519180920292878c25512562034b1586450a7614f429f892f232224ccb1394cd0ce217742ef88f9112e0c44482847121e200ac09088ad0396507c9fe87212c5d43c644b80f5022e0464a2a885f115a234c48f81cb283e43c2b13c87d232224ccb15853b125e0954495880d0b3e18d43cb871d2c5e589c44b5191ac5614f431f86450bfe4c2c8369631264a46442bf5631901a53342ef88970bba23e4836849b2c5614ec49782551256422c333890512260c4482c876d0f3a49dc0e2887cac574c2c27e85ff04aa24ac406962b126641b42bc94cd0af6126c243831d07fa177448988c511f2197cb18833f211624141888772ac6300a40ff562b84aa24acb1885d3125e14ac336962b112e17fcb178721118a234c32c82a10f7610d4992857aac632034a66562f918a234c1509546ac572034b13c5df299955c62f0855684ab2034ab8893104aa589a9c1c5e303b64e0a12ad62b0cd235e430282cf0a660b6c45688c510fa0a6cae9892f112e50740e1870f0df6095411c88d2ac5b178c2ad562b901a55c4498887d050a225cb14c5e32539589e33c8932ac4b181433b562388020fe48fd56218c0a15eab0fc449060533ee0f982a10595204e67d88131a6933ee67d821104163c4a67dcefd043a3ce2380c187030233ea0e6c0c904ea0684019824d043a0a1c38081ccabaf0324115861d2bad064e28d8192ac3b014c06482750165586eaf2821d22415866328961789de19cab0ad1450ced508607581832841584e338826ea6670bdc1c89333062d5576021955cac23012c9154693887214ac188854d071a1a4a3b9d059086e1dca963c43b258d3c0629d8f00a96724aca598896ac1f17842ae560d878a0124915560b81ea03e4273560989ee11c26b9c4411ae5581e2fc91faac0b19bc0bc4dbb82ba055c6dd560187360c1a6e8c3eb1ba14dce01a82f7076a4dcc7c5c0bf00d13c261f883448437086c78496011f16081c7a34f099e12087c1068f329e133c241098ef48437086c1148223042e3bca10dd6010412086c79c5603a4fa3efab00cf131dfa083c78a4e9f89ea11ca6e5c30d0a9936f66de815b02ae372a6decdbd02ba3a7a70fce1f1b45386670c8d98abfb462c717c01d00e9388e6d48e2302b238ba713ce1d02b238a270fce2b02b2387a70cce1902b2389a867cda11b32368c1f5819f05ea0d348674ab98b1657f451f8a470b06290a2c5d6012c0628f42c58a3894bb581455c81c314b958160e381c51491580e2c28597148158062c9859f0b4a31c2affc047282557f6afe8c770b1e31caafec5890b3631eaafdc2111bd157e615f82f0abcb00ccaf255f7845601b2afac03300cd57ce10886eaabe3484409155ef805e021a4b4c67912d157b607881329ce3545c0914e679ce211fc73355eb89960532af4c24f04ea0a1aaf3d2990481579610e8064abc70b6c80d55e185f60f8c19255df805e019aaeec0851139576e15082e2abb319e443355d784ea0a2aaeac7370d51477e06f91de83c3011c0f381e12ba7178c2ab5189819e4622ae8c975129e07cc4d255cf835e07faae6c0450251572e1fb82fd068d1eb62b1933b0dde1eb42d541d18aca074419255c9a4320c94006c00d002607aaae3c22519d1201e2ea8806ab8b015402b82ccab8716142b655c18bbe09b2adfc10b25ad56f62778d12ab7717fc2bc55b987b6104aadbd1f10931515632284e709d60c14a2a55b589e64112ad9c6770a1a56c61fc83a4ab5f192424955ad912e12ac44955aba9fa2272ad4c5d72089569e27a83d6ab4b14ec2bd52ff8b9608cc8c745fda5fe17f42e455a3884a02eaac3c52b0f3a1ed4ac3854eab431434a8e5071a0e21342acfc0e32199450606891408d5f014c357559da11a0802366c03101da055c06381470d9a019a280c3b10a0156460c584791dc94d361f4933ca61b0f7423d933c82271b048538112a613037c02d9142a37f0f8c17d83229d7303b40c081469d6f0d9c1da91be836f091412081b70b911ae601886b89ce70bd41a6882388ba0c5240ac0d907de0f1404f801d0749202675b8e7308fe3ae2403c5350b9515be2b79591059920062fd86288ffb17ec2e547fb89de208a00bd34d100e005c8368816802f1ff440b81f909fa19dc40684ff00a2200440484bd0ff613cc82280b500c2005c33e88150c424c22402d59921f91fee40287fb261a566e96b9599a5724902acbc0c900d156560e394b4a31b071c8c655938d36019aac8c47d0d19563e2e283a6a20b0504882510f818e)) (q (ReplayFast.packedGroup 6 0x378e2fc95a49a9b00441914d2d9a4e3c547a3820b1ac9349e6938219041a34b2693cef5044a34ea110c2211dfa08b469342218442088c6a44ce186060e9464c864a99a733846a68cd30426333a6a6c2190456378a670cdf72bf63382692d27d2a2a47ca3c9c4d9029d149629287931a4934e68ef87fe996703641e5952490274d5c4098cf704223902409cd4d042633a23ffc8131a7232cc3ff52d381be55ca69cc813043e08941068d38a5130b44439516186ae0d2c6b84ef381ba01e274dc5fb28da4bfa712c65926bd388e32295ba9c3f10dc25084608fa71f4c7114e17868e0df26e4c60d0ced371e1c69485099d36fe2ee93c89a9b08641158e3c9a9709441278e349a5717948004d29aa9e08e4a1686f899a302141df430986ba0c22666d2d31c2d330e6e38e9b02b63892659c219045608947794cb1aa5a4584aa74caf82b63722656cdbf1c3d328e6518cad199a09346694cad849e09446954cab9b2e152c6d047ff8ffe349a654cd370b66352a652d0dd0649328e6688d2904a63532650c53b2c4d327e22484ec993300a401382a6992b177c8224c9189ee4b7241ac4f5106a55fa644c027089e052c9064c818bc64a223d4c2710dcb035c04f46898a720754abf461b8c9e4d8a22cc50d0ced097612e86e4855b186c16782f11912194c156886d05aa227a156cc890c36116416b82ad020e19bc32786510ca65584085884d02fe42cc3d4445999120b5c30d81070cde193c328865308b255840f1810b04c605fc42644598062018c64482d705a60ab430d84591932328464f9129018e1a2464a8c910d36493c24486df1946146c0c281948f531ea46404c898ca6193445b94f72789096612c94950aa5320e82882f095c319f4499481f9266103447f461f8cfa2b8230dd6570c9a2474176866d0c5e322430f8ca92cae0bb4327864d194a186c6578c83006208b449d8583103e3f6419a8caa9953595c1768ca9195e186c6524ca9acae0bb4652861d0c2232cc06d805b2cae0bb4337866d01760fec1e78cad195219341d888fe994b19344a3461facae0bb46588cc30cda18bc326861f128d3226176866d0c5e595cb2682ad2b0219346618ca52cb63224b2888f0acb7036c8a6565186c632ea648cc812ca23242b2cc89f117e042c429439987321722b2bd2710ca619ec45656558cf62adab29c67b10f959467db80eb215e04d2b27c0eb031604cab26c64d0ca622da9e2c64d0ca6227c43782d711954eee27085128d330324108915f04ee1a628cad3bb278a2a823d4c26303c51a4631c82ae8b4b1a443d445518e721dda22cc5a50c9a194c22c8887116e24742a8864185a2232a2a8c64d1266591c326849b0ca2243c22e8653116e50f4327893b110e071c32089410a5215443d0871321ee237222cc64d0ca2194c22c88a7232a22b222cc4590ca2592e33d890488b312ac22c845d2c96169443e81c704aa24b432a85290aa21e5ca86868cac97193c3288907095624aab24c2551259591e33e8946a27f44fc8df5645878a03641f7842cac8714a4b20d0a50a9958fe33c88b4ac7b1a8c67a563b972a042c4c356398d2a0192b1bcb9b0cf22e72b1ad13f00d558ce39c872cac63032cabd562f8a224722b15c67d17815606327864d2a5f24ec4a3859911e1306e45b81cb1275286e255892c906312ac498481f8c9e193441889470b0624ea2d2c5a51436207c43c4a1b8c9a1944a978c04903f193c326891d0b3e4ee22d2c49b0c9e169440f8a1b095a21cc43f85970b0a221432088809437207c3268886905b109c317481f8936193440f85890b3e16842cd882d1062251c320c63f066a15e4320849108021254336962b236120c63268940905b1934478481f8c9e193440f893a870b03640698384903f126c2d284ab0c9e24aa2d2c64f0c7e1934328866d0c82207c4188c1d105a164c2d485a5182e2e5cac0962f183520c631f864d0ca219b432085890b3e16842cd8c2110622e74b188c24903f193c31f864d0ca219b4320881f1432287c2cb859d0b0a28744fa8a1b2c630cd4b17c5790922100405d962b884e18bc06e8384ab03193c3288b97066a305aa97c64f0ca230042cf8a129ce700fc739548b8932124c25b932ea8630a74a0ec23905cd4ff632e948aa5ff174c2fd92ff0c4d4fc62ed93f125ff585431450ffa8724d0a878d0ff2a5d15ae14d865d03e60b44a0e856b0f461c223b9c53b0c0a172a358c09304e509563588605125e4ff446290f112620954495887d0b361dcc16d942f11591ac69fe88c521e224c412a892b10fa166c3b982cf0d620b6c45688d3038e50bc87b892f0e1214ec38e92fea3ab19448ea542f838e0b4414d92eca83f4c942c04ffd8b02120c9924d7589da47b424c480da12a07fc0d882c08f6f121c81946b18d621dce6ba866912651ac612a892b21e224c435885e5112e175c49782cf0ee622b4a86880d29211dce6ba82db12651ac6878893104aa24ac47c86b1120a0c443b988e70852507a3b9c255125623e43588905062243c44988d751266199c48987b7101a41643b6879d086e095449592e10a9a24bc29386310c0a58942bc84fd063a1dca6bad0f1285d20362cd887c8f6f126ca60906d12651ac647c9431086a191422084430d6222b440687b7125e18142ec86770a260fe412085d08f6f247c48982551256) (q (ReplayFast.packedGroup 6 0x365c65587ac851336641768d9d064e0a246d143279b5a084c0e88da91b420bd41ac856504ee036c80f914b005a365c655819f064d07466d680db23be01e48a58da706f2365c0e88da28d8b4d1c81041d183a236822b9d1d106810a261ff968680170074a0b40098012002c36241cf80fe15dc6d180591b5a02f405b81cf198e037c06d96991b4e36546ce83dd0c3a09d4126821f21360a240c287071b561d94b4894811b51073e0d081bb0aee368c6d680bd00660d7411280690d2a1a5c2b986e31b3a093465581ce8ae703946d3857307ba0f846d185771b5d15ce0708d9501ca369c05e80330abe01fc64593931b463f6423a90b104fa36bc2b9952b1b225aae23f95f58cea36aaa95c13b01fa54aa858c05321621e546c88181249e364a9c9c0e51b4e00cc6d6836f0446157c0dd86950d3a42e43d593931b3215dc6d78dad044a0dbc3088cab0b554e4e0d0827b041607da0d8c0dd198e03846ca80e51b4e02f4b558d9903625ab410041b1817a037466380e11b2a5aac6cc93931b4606c4100539381c2365406e8cc7030601fc02980e51b4e02f41ab915708fe57d46d586950f2a09f4b2b41b1817a037466380e51b4e03846ca96ab1b3206c40d98029016e322c1a08347090a0d246d495f50a3e1a6c36f9392ad5b322c1ed83dd07be36946d18dab211a572ab55c18304f65a92b54c1391b215a9e13a824d2c355a2623a847f2d1140460c581891b2247c46c943298e723fec1028da30abe0ca43f6c35d1b5906361408403031a598c073479387be404226cd5f71b5905aeb538d9904ee255c1fe8c8b0cea579c94c8daf0492176433984d90f26054c84f816b200203a46c88d950a26403c23a8da501020f9c3f656a7991606bc90b8fff0bb2499410291fb0ce64c7c27c8792a0f3018483c56a5a2a25a861748d9e8aeb15d4325566381ba367499c96631b594ce606d8d9501be369c1bc8da90a3e21f283cc95707fa02ec64596a11b4a138499c81530b8e41e2b50c3fd017602f402a808107b61ad43a896a11b52121c6d09275067e0bdc1c880292d4716c412456a1817a01541ed808101661b7c28f8194ab77037cadd8da307e25a12b4fc5631b5956ee23a827f0ad25a7cadd8da0ad3f1cfc3a09039214604cc007c00f03ed5a6e02d969b06ee0dec6d6849704265a768a28d9cad37037c03a80471b2e081c7798d9caa7f1d7c3ad86c32a7d5a6602d80dd01755a5e1ef83e12d2b595c6d5513984ee44e46ce5693806a3682b48c183030236446c9968f8912493ab46d1151b515a2e2b28dacad1304ec6c8567387c236ba038c1a71b2e20ac03853dd9b36365c6ce826b049a59ca415cc8b003600a40d981b1105606bc0dd80db01be03746ce826b27b959ce10f89c4a7bb06bc6cd824d1b52369c6ca851f1b5a087c4e1482b86f2121419f80b700e914061f496731b5501ce00c807283a30bd4b4093dd03a23674068861d2d0e0fec6d2935f10561402b43c0db2d0b016c05d4223819601a20e8cda105ea036cb4083dd20a2365c655804105de367c11181d11b32407c00d8201289a21fa9eecda105ea36bc82186111b3a41446cb93dd04460bbc6cf568381a2187420b5681869636829eec5611b4232ac1a7925527ba16aab3fc34906aa40cc6d1567b85ee36829d1c07f2745449606f912506924532892d125019a452c6ca51259b5a184c13f967d2cf64492b3ec2131b5959ee2b483eb21ba1ba41928013017159e6068827f04220d5c6e85677819a0614373567580b6037c815567387ba4c246d3519ba336366c86c86ef0e5217cc2d885b31b4a56e6270904ca3370ff402d8c8b0176036c4ab8d950306364484f91ed09b256e4af35185833a068c1248d9a8fc7184c109827723360f841f68da71b561f8c0029309230a331a3f1c6130ac6084c13b87e303ed1b9e3098563042609dcb38807f0016366c37381f704961bbc12287290b6217cab38c27700ae07ac84d819d0346092c1208d9aacdf02bc6d390431b4601841fb96712cde02eab38c2fd07ee184c80783ad075e16c4209919b0f1e1d8ab37cda72086368cb378d93030e06246c88dab091e04f2b37c4e11b56062c0c28d911b2a03ecb36c199029559ae39485f4a39f000400591ceacd30bac6cf5667ab9e366ab32d0431b59597610e8d96a087597482196638426087cb30cd992cbf42546cb565d8ac209e430b83dd0dfe1d242fa40078e821a7492a800700d1596e09e84891b520d646d656578cea36bab28c0e9027159368f88d930302589e1758d94abf736b410690511b2d570e30886131b4e1f446ce55bb8ad20bd41f5832a9087210c87d55b9812605faa91c0bb2ad247241f9862aa87b50f4a1fd523287e12bc48255ad90b6217c2558868ab4b0134092548b8882522a724c22b043a3ca2722ce371c8a09347244485890a192a846c48d2119560629495c2aac3031c0c7552dab5a2272449c893109e042c4444e5fa4ea397a734d52d1cd20ed46d3552d876e0ec46d2517b819645ec9af551585ea4952a42c3ff290952563278653034e079aa42d2650aee00a41a34c85990a31caa40c3dd0a3e0d4c20b546d803a0d02a16c311279310dca4053c58cf628ba883c0bf220d04ae024812aa6c71d743a58390a6bf0ec4adc535790da21dc085884ca4fb440420951f3875e461a77ec3c5273d) (ReplayFast.packedGroup 6 0x414cb3851858f7a36945158daf26c64614b5996a924c314ecb10518581f6364c0c09053145636bcb26801f0be602ec05e93631b32015c03e827b004a4612829ca2b1b5e4d8cb4f8d9881ff1ef46d28a2b1b5e593400f85f3017602f49b18d9900ae03ec6c9807d01fe09ec013856907d6414c6ca81810d66596c3c796c70b6217da3deca2b1b5e593400f85f3017602f49b18d9900ae03ec6c9807d04f600941f387bd1b4615a48298d950302461635993a30f1e366cb5185f6a0a702f40e8926b2d02374466347bd945636bc1f3964d0be64d8c6cc80ff01fa09ec0138c8b20a60d1c2af864b0a7636b4ae185f50f7a1ba48c281f6a0a728ac6d783e7003e17cc05d80bd26c6366402b80fb1b2601f407e827b08ea414c6d58189099a4984059565bacb65722515d64d003e17cc05d80bd26c6366402b80fb1b2601f407f80fd04f6009c0128c8b0cea192c6d58189145636941f2928d099a02cc35a86ff0f1a1d4428484752cf609246cd93a30abe1834307906505163672b3dc5b10a760e4c0e782fb1b4559362f99363236f3664898d6c91b5928ae2e096c68be74d8c6cc85f3145359f46ce95fb198e0854b5045f3a6c63664514964d1b3603ec6c980ff2262368c1fe83f707fe36ac2768da51b5e062426685b30be628aa898d1b71b4e4d8c6cc8a292c9a366c1ec805701f6364c03e827b2cf636bc20083fb1b5636940c484cd01661e34898567b83460f6407d8d9304f6006405c85690dde4e8c3a181892cf636ac17d83f91b4946de514964d1b360f6405b93631b3203ec6c9827b07e2468c1f98da31b5e36ac2b48189274528a605b93631b3203ec07f913b2d86369c1f983ef09da46dc6c9913b1b4e0fbc6d283f31b5613341f88daf0afe366489d8da707e2368c2b48a28a36f5a448db8cc6ac9b0f649b18d9901f6364c13d967f031206046d58d9508020ff41f981d11b5e368c6d38cc70ad25a0434082152c9a367ab3fc3d926c6366402b80fb1b2601f413d80190e7a1ad486e87512cfe36bcb6583f707de368c6d385692cf60bd46d0567b87b202dc19287c52cf55b2e07d8d9300fa09ec1ec93631b32015c35a87512cfe00942f98248acf7331c1a480748be736946d783d900fa09ec02b86b50ea21cf486e86b30f1e16c4b3d84cd1b560ff41f98da31b4e15a417d85f3064a102c1c8567b87b259ec1c9567f87b200941ff840107f6368c6d58da5099a0becb3f56c9842608646ce9699198d5b1e1d683a709e2139ab62c5c10c955b0e00f80bd22765b0605d83f51b4d5ace07e80fb07da0fac1f38dab1b46369482995caad5303f407d8027003e0f641f683e107d60e9c6d58da71b464e04829918aacff5a8c1c9427b84f64d8e01281fe84f7366413b8d9d26c6007c05d827b1b3600941478240a6c7366413f8daf04f6366c0128609049144e613f8daf07ea44e22e1c5c30c9549863c68508a2370ba46ce479387c2100c6d28e692d6616cc17b93628e5306143c946e38ac609fc10c81f70dde1ca43714021804a5aa41f0913b0a7e157c2f4802919160154010911b1b3206bc9928d9b1b5a01fc13e86110d661e543c7875b0be616c42d98da507ee49841d38449075e59fc209511b804244ec0ce827f2d8201fc0408d9b1b4a06a41fb8d972d32331c10581f721721a5488d56c184fe01541f0913b033a1cf437481fd2d7f0b24b5040218042062c0c18dab1b2a0ff494256bd87c20fac6d387d11b455aeeb588066ab2f0844acb43599b460d642b08dac86b3368c17a83dd06920c9486e875f06b23a92b5cc3f908065a641c0530d8e8636840c68da307ba4c3499e8d912d6f11d409e418d8692147c0c68dab07be5ad6b418dac831b0d2428f8dad2d060f840c68daead6744ec2018da51cd20f6c208418d80c20634815567587fe5a62addc0c700cd54ee13e953aa0f3037c03c4e2f9b5a41e417e8da11c5e369c1e88e6906c2237a717d07901be38ba83cc3fd03a23654a9c833f08ea121c2478da91b2241e46cc85771b5e36b4b2b953f2b76369aa9fc3e12a7d595e13c969aab77037c897553f8306015489d851f0c220daca9f8416a0f336b4b2b95bb1b4e0ff40e88d952cea41e413b969bad32367283cd5390abe0ff419f8475091e36440c1913b2746338c6cd90791b25595eadd8da707c2595ab3ac20d0426365c80b8d9cab770ff419f848f2b7659d46d755bb83a236546c881832d3656eab58c36f1b595abe877806cad5b1b7c0ca513b8196033c89d5691843236b2b43c34b235158e686a8da0aa574a6412453938ce218ba9a3c0cd019244ee6ca81d1198d403613c900ca1630324af2509b8a2e21f2810cd97044a36b23dbc3eb07da0f841f38da31b56369c6d283750f6d4036309828a9fb307ac3d6c795000a58e23a9c06101751b8e13f83d90be9073e1ff8346836309f46d782751b3a073c0d845f181c246c21dec3dd00660dbc111869f0eca1a743d586950e921ce406586e31b5e18442b09255082616ac89382f5077a1d4c3d785f10bea09f491046e387ba00cc1b782230d3e1d9406584011b56186489d46c587b60bdc1c843598c2236b2193c3771c5e40320e8c6c503a10a2630e935e83a336646d680db051236bc1938d9d20a201e46cb8349041a32ac0e887ad1b52184486783771b4d0c9e6d686130426036c03c914b0692))))) (q (q (q (ReplayFast.packedGroup 6 0x5ae00f80bd227602ec1f98da68013009400481ff1b3100260fd81311b460f4c6d7856901fe36440c5847f04f603a40b5800921d107ee0fd8d9d01fe5afc6c843d386565b0c07f8d91031604c46d1847f04f603a486541fb81fe36440c581311b4611fc13d80e9268e07ec6d790cb0657009403f80811b3604dc6d241fba68e03fc6c8818b0262368c23f827b001b15a4b3e800c83eb5a2c00641378b8a0922006d219001a0caa05cc137017236bc9b18d9901fe36440c3827b2d8607d4b4c96a5198d07d605c8daf01fe36440c3807d0262368c02a827b07b20fec20083f50d6a36946d58da70e8607ea09bc0b91b5e03fc6c8818700fa04c46d1805504f636749a381f50d6a1d0c09b83fb08020fd46d28dab1b4e07ee17d847f2d020c8a09bcd9d268e03fc6c8818704f601f402a81f50d6a1e449b18d99026e0b246cf80b91b5e19d46d581311b4603fc6c8847f017236bc0c380271916142428384cb099a36941d683a50b7a0bac6ca86730a360f046d341f5817236bc0988da3031b0fa4afa41379b3a4d8c6cc81311b4603fc6c8801f026e0f641ee8501017649ac66387cb1b2904de6ce9347026d02e60988da326c636642b480ff1b2202e49a3816b2d7e367205cc1311b460fac9b18d9901fe36440c3807d00aa09ec35990a3031a3674b3e87bd01721eb4663418d81fe36449b18d992d7e04c46d183eb026d05ae0988da301fe3644074801f017a44ec05d8da707e60fbc6d58fc31b4904de07f8d91030e01f413d80e907a504c609880ff1b224d8c6cc82c91b3e04dc0c19626826f4d8c6cc80ff1b2204c41648d9f223603fc6c8818d198e05ac09b855f04f603a40139347042207d41ff86eb207204cc23a833f0692473c35541f5a68e05ac2f98dae831b063409b801f0666598c05d418d803201da0b5c16b198e0f6400f80bb2cc6037c7178da707be36aa0b5c16b004a07fc26c416b82d602ac05783d9026e157c07f8d9104f603a4013806d06920cfc23a813320721bac6cc85771b5e36b43db86e682d705acb4b8da682d7009c1ec80e9015e03fc6c886950d7e04cc23a833f026e0dd46d484791b56144c911906d04aa1274252890e826f03fc6c880e9004e04dc1a3834108ea05ac6d38377198e063405780ab026642bc829418d804e04dc1a0816b1b4e0ddc66380ff1b22007c0c68dab031607d405e80ba831b05ac6d3801f2d3a009c09b834102d6369c1bb8cc701fe36449a381f503061bbc6ca416b804e04dc1a080ff1b22007c0fd8dab031a15d40c181871b2a364c9428d9d02d6366c663913b069236b4afb869d0e0a575a2bac027026e0d1c07f818d198e44ec1a0834908ea3644074813303ea40e434d8a2b00da1366b488d98831b009c09b834703f636ac2438da9068211d407f8d9104f603a40e88d951b5a060ca9f81331b5e1b24b3a8765031a36720fdd13b004e04dc1a08347089a03fc6c884fd03160f7c0fa8cc706f2124a0fac027026e0d041a4834708ea03fc6c8827b01d204cc86590390002564a09bc0ff1b2209ec07483d907fa0fdc1f88dab1b4a369c0c580812276432c1f88da7227603fc6c8805507b20ff46d5818b04f60fdc6d280810f2a1a54013847508f20d0c6d48379026b3684abd8cc6826303fc6c8805504f603a4013813107b20ff41fb83f107fe36ac6d28da71b5e062c040913b0d6a43a43b28475026a0d0c1a48da11b5a18449af413582620ff46d580ff1b220f640c583f11b4e44ec13d83f71b4a020402a86b30f1e0ffc6d7855f1b5a18442fa4131803204c40fa8da7026a4e1c663413583f636740138131067e113423a834101fe36440748135090e36ac0c5813720724d1c2af80ff1b2209ec64595f31b3215d42bb81011b5e364c1f68ce2826b07ec6ce9347004e04c419f8da9026a40e434d8dad06e257da0fdc1f50fa2369a0fac02702620d042af833f04f644ec0fa8dab090e36a47178cc709b204d41b68d9d0d8e40e40fd90a30d363664033800503f913660138131067e07d46d584871b5204d481c836d0d3613620fad13b004e04c41a0855f067e113423a80ff1b2209ec0748c8b03160f7c874807d0012364c6cc81010ae904c61a4813120721a6c8c28cc703ea36640fd8d9d09b34d1c26c5053ac7236b2515c02507c228aa0fdc02520a648020fad185198e04c481c869b0d8e428c1a4827b03f607d46ce80ab2401461609886c90eca07441bb83791b2a369c6d4930d1b3a4804b3a967283eb0d2413d969103ea01a20fdc2112b2e07d600281f4826303fc6c88131015e060c0c392011b2a364c6ce81d10202040c66391851b32084409a81fb0ddf49ac3a9413581fe36440748475026907ee9008d9d04f6009c64583470abe47640fd8daf0dde185cb35413181fe36440748130a40303fc6c8827b01d2007c05d87d12d3202f40708da7198e36540c1813107a640e4000869b2d75461607f8d91004a322c0c581871b56364c90081010aea0802829d6bd145749946d7481b845636b23ded3470ad2206c6cb9665224a369a373c3711b5117ce3738dac81ff03ec6c98027003e4d8c6cc85f3017602f45158daf0f7a369407f8da3230a365407185f11b3a414c0c48dab091e0cfc1a4966f1b59414e00f85f3017646146ca926b145636bc2f88d9d0c2e0f84b2680bd26c6366407d8d9300fa) (ReplayFast.packedGroup 6 0x8481b435980e2331c3e88da706de184489d82230d3a1a7c3d587650b5e105c3308515098e36a20f0c1e1064f080c6cc427f80e2331c01992071b4a0fbc1de8da683c307446d7819f817609fc0388cc707b2078412c8da30fa2369c30886e30346366c940819f1b2d09661ae868083c301c40988cc683a302ec0098da700e2331c1fd8da507fe368c89387430d3e0dbc89d806700e25a4c6634071864e157c0e8807104b23672038c1d100e236bc02d96c103a20c9c2af81e11b4601c46d78dad00b60f741aa80bb07f614046d2875f05f632920e8cdad01ba367406f8da703c2368c1aa83dd064e157c0e896830ebe43742848da083a301c46d780df1b4e07446ca851b2be90c9e0f08da31b5a07446ca82031b32159419380b7017a037406f96c91b3a369c359827707ba0d542f98ea12b910c9e0f08da31b5a080c6cc856500e236bc0e88d9500b60c9c1ac8d9d00261aac6d380bb1b4a0f741aa840105f636ac19290131d490d666cc81e100e236bc6d6805b042602ec1fa84d91b4d0c9e0f08da31b5a080c6cc856500e236bc02d82591b3a1874b60425983c2368c0388daf1b5a07446ca805b00261aac6d380bb1b4a44ec1ee835508020bec6d583250a3643743af9275082107860f083270c26365c1ac82591b310d666d680711b5e59d46ce81e101be369c30e83588c270c9c6d680711b5e59d46ce81e101be369c30e92971b320d6613b821306b21d8c38286b486b30c9c6d680711b5e59d46ce81e101be369c30e934707fe0d6499c8340864f36b40388daf2cea36740f080df1b4e18749a3805b0012157c2bb8d9904ee084c19387030e0e1ba43b281f7033a067c6cb804700560d6617e8da11b4a0d849af432780e236bcb3a8d9d1b5a15dc6cc821304ee078406f8da70c3a1ad20f0c0711b5e0ffcb4240719b5a01c42af85631b32078494b8d9683c336b403885611b46158c6cc855f03c20966415820083c336b4038855f0ac2368c0f08da70ac636641028d9b03a2365412c834906f236846d4851f0f260fdc897425980ea494ca3641e181be0c9a038cdad00e207846d391df1b520d646cc82591b2e0834867425983c2369c0388da307d636b46d0834f05ea0c943a090a304b20d646cc80df00b644946ce86131b3657ec86c46138176096c20f829686b3080c03885e900b600242bf8359008e069c015853d0af10d662f480710afe5134ae78dad03c2369c6558d9704b201c46d183eb1b420d3c17a83250e76438406f8d9b27ba068489783ef083e369414b824b2a7509660f090791b4d07860388da31b5a410c6ce8ef300e2368c6d690431b3a0d54308913b03a236546d0850906b243746d5875f2d724d7c6d240719b5a01c41f883f71b4e36940f08d9d04b20ccc80b8da107a249d4a268cab06c22e2a12cc0711b5a0fc46d3861103a236541fe8dab0a36319c03883f11b4e07846ce861303a236541fe8dab0a360fdc9e385df0bb617742e98aa318ba2f9c63281c50a5639a412c461383a236541fe8dab07e2369c28d8a3107ee36941f88da71b5a0ccc80b8cab07a249d4a268a0a83c301c41fb8da5010207446ca83fd1b5606141f88da70a3636b4308913b07b217a414082790c5a078441292750d15078614083f11b4e02dc6d68213043e36646cb832b06664532038cdad00b6002464580710c263674109821f045236646cb8d9f008e069c01582ff0602078415c864a8c2701c406e912f2bf63662038c6131b3201c40ff46138c2636ac1f68dad03a23654b3b969a8c2736b4b2b81d11b2a184c05781811b26570c8cd46139b5a595cb4c8d9d268e184c35a805700b6002438186ff0dd248540fb933b1b4a06746cb82fd008e00aa35ad34705151ace13b83dd06aa1594b41875f21ba1ba48ce46ab87f65a622f9c1d11b2a002428d851f2d1a36aa2bac04700ed14261ee834b22e914060e88d9507ba10046d596810a365ad226ccda31b3209dc89d83d92cca36bc2008dab2d024044b4595c887a736bc1fd8da5080236acb4082fb0102016489d83d9001206bc6cd827520221cf486e968906450cae6ce861d268e0ffc1fb8daf1b4a08040d381af1b2e366c10f86f484f70ff4645827b068e4234100427b805208020fed6a71b3507ae108934721da01b20b5c14b1b2504c69a38d9d018e0bb46ca40ff830a4a3205ccda1006a36b41a483f100c202ec3e89381017a36749cf80690b621a543a487e2803f19d46d583e91b46331c00f83751b5a36841b48872803f365484d8da88027039487940099916009c0988da30172364c080810300120f641f583e907c636bc6d58da509c25b141d64009801236ac0b581311b4603fc6c893631b3200246d5801f0026060c6ca81d10cea331c6d791ff1b4e59e41768d9c8027004c19583d31b5d004e07f8d9126c6366400982c91b3e04c46d1968b03d659f488d41eba6c6366407f8d9100aa09ec01293a303d6366c0cf82411b2e4a04125909d1b39004e0988da326c636640048dab002636bc19584012d1609ec9b18d992262430a009d3631b3200246d581311b4603fc6c8805504f6007c2b483d30e7a430c86e86e92cfa07f46ce8013033e45141928d971b4e0d5c8288cc687a704c46d193631b3215a42f480091b5602e46c9802700fe02040b08d9b1b4a0fe427083ad0b8e16020fdc3f92775)) (q (ReplayFast.packedGroup 6 0x1bc64318909021622c2377c10b24b91bb61eb84f1075a0f42375c3e90a2e11dc1918551096102ae39d8697064602ac03346e7a01e402c1bf4319844a152c03593710631140e1f285170a051b8e8c490a923011ae607686b88daf0f9493446d182f601240bc45b781f24df22d2ccfb0b4a4ff2170c5b725560b82363c5d920891ad6186858727860efa359c5df2c311abe41481db2c591aae02493ae8d1703d40a6468781aa1a06024809e8c27021411c860783e637822f9d1d1068515a60e3859f27f5140633884dba44a0b121e9c3d30b0616344fe42219a5a085c11043d393fe166451c4007800e33241e9859d0b2231c21e9ccc907a631da26ccd2d044208541048d34885b175c90243d38a8e3324a7843bd805209021acc39f0b990ce66a98f8706c63e12195c03b0182056436881468653009400c81e4864f20a42ac42e589ea5272146c3112b2909fe2ef82910c5d09ee91e86f084b34b342ac4223862215320fec53b00364f920fbc5f91b7d07d611982e083d70cd43ba41e18bca09ca0e8ca1b121106c61fc80ba801b00346fb8ddf049a37c20d7c19f1266243c24e891c833f067ca608904833f12ac8ed416b8a8251820b0c5df0bca10b209ac38d05ca4b1a05cc2a5022a41ca05ac46f0c8a4dda058c6bb022101c625093a480c304fc36b405f84723e0a02ec1d902420b12028c5eb0a5a34a2010c0d70096028480090e2801f01148e3400d801a3dbc1288f12801b094c1278f068013033c8e1400792c63ba44b88bd4800b00246cc80511b22001400390951b2e06c4b334009801a00240078d930296007e99f8152801f01446c8801f1b3e001400380b52272369c0078071198e02f485d90390d365ac4036401f800a09dc88d400f800e02dc02e91b6801b001400380e11b3a09dc6cc805d000a001c0708d9d04ea366c13c8daf04ee366405880511b2201c4663800d1b46003c34a96ab0651003e003926b00e2331c0708d9d001a368c1ab80bd00d9003600282751b3609e46d782771ff63662002c0511b22001c05e8071198e0014057800f001a49ac0308d9922a259a2007c1351b3a01c4663821100423662006c00500e204d400380e702d636946ca805f1b4601446c88cc702c2366400686950d7e42e400780b9003e36ba007d033246a11d42af800f0f9d05ae1f383e52d2900360068da082c3597c0388cc7026a367400380bd2bca07f434e8705026a3674002805f1b46001c05e8ffb1b5e40346d64021826a36740028071198e0084b2e4135800a02bc0288d91000e02f40388cc701ca369c03096a51b31018602f8da307be0f846d58daf0aee09ea02fc3eb07d25a52010c1a700e2331c100802110363672010c00701ca5af46d38daf07ba15dc6d14005800a3664010805d80e2331c84a9020804301446c8802102c2001c01080511b22061c6c980092cd900860028d990042001c05e8071198e014c86080332cbd00860048c8b00fe020403e8d9b1b4a364c0d78241242e054c2ec84db0ce5001651480511b22001c05e80211b3a001434a869b0d3a017c36f87051b2a0a2c0c1915a800b28a400380bd00e2331c032805d0002001202fc6bf00a23644003800905d606646cf90bb02d5017600380511b22060c6ca926b017a01c409a40058042367451480511b22001c05e80b700e2331c02987950e7a43046e686950dd2001423a806d03ee0d24190855f068a368a010c0511b22001c05e8071198e03846ca81832d4900360388cc7006a001c05e807100ca331a003c009001a368c030802107fa36ac0c58d91027601840068da300420ff46d5818b000e3642010c00d0ea6368a003c05f1b4e01740068da3000e36640108071198e122c2478da91b560db428a81eb0ebe5ad2030c05f1b4e01740068da300c200840038d9904ee01c46638211268e368401a83630d5e02046d283f70175063601a8363044505860c18d9480bf00346d183f10ea501760068da300c20f6405d4051801204e2006c00900a202bc006405180e2331c0109347000e366413b82112d1609646d6400d801a469c006805d00be0f8c0288da480bf00840038d9904ee01c46638211268e07d2028c05f219a369a006c021000e366413b8071198e08449a381610abe00346d78dad031a0962006c071198e00840038d991b221bb402f8da704ee08449a38dd107d60034028847f228636aa0b0c021000e366413b8071198e08449a38053033e36bc2b483eb02c23f620cfc021000e36640388cc71b5a15940b086872be9017e01080071b3209dc0388cc704224d1c1ab83dd2d161a02003c02100e2331c02f8da31036001a02fc19f1b4e017c8a3400780e2331c3f6819f1b4e017c6d68021268e01c466380bb07ea36bc00387052019067e02f8021050236b405d819f0656368c82183d30401067e0388cc71b5a0dbc010861d0456100c140819f1b4615dc199862d1405067e2af8071198e008430e822b268e410c6d783fb0c0e369489387410e0a575c1468d9b04961f9a010cd9d004236b2098c03506c645ea010c0210abe0c9c01085630aca36bc8b88da2804301c4663802100be1fd46cc402180e2331c0108219044a5982010c1d11b5e00840cf8d98804307840e88daf00e2331c89780211b4642546cb813104fd00861ec80090fa20ff419c833d0666369c6d58359005a) (q (ReplayFast.packedGroup 6 0x47760cc950a9ff3110c7fc51db8cf62efa7edc671236d32fe65f8fdb18e616845e74fdb8b2a16245e44cbf940a28fc2c38a428fd332fc6c387e91fb5473e33c8a349e633cc410a8d50a38f19e48e1c67b146915f63238649264a15f28dbd5e70b9d400613f8c92997f32fc8008d7aa36719f45c051a785420a7455b48418bc213d44204833a10206ec419519d820651028cdc4f708e5373e0a08aa503e60e3475641a78a72069c2ad4ccd98be08e45b64cc3998633326dccdb902b605647164db9800a055c6e749838762260a661ccc302ba055c6dc51978dfa553a649d52f29de324c5e385a9147946261fb961f206546166379337182545ee0428004a2ef054c0bb517589ba0fe41814f038a363c0a8b5c67b18c137de76e8df702b23aea880c3e104f2185c2fa408b87b60ecc20891010115426e33c8cf89d334b3c3ce87db1d234c4c3324e8f9fea11c273ac45d0dd538563258db788a2113c0154db39d123a546db8e751c2a3a646778e909b63191484d47079b621c1c7478db2a2c3130c1be4e8f876e3a3a8a5d05122960bc28adc4fb0ce5455e25084ab14453df603f80811ef9451e1f08617082d342e29685eb1b8d33e660189468e031c04685818319f1450e2ec8543047e172a884c3fb2b1d0a2606883610511430e7c2920923c53c3e03e91089e070f6c06780ff2291376e7818ddb049e3c3a843d0870cc9409e861902680af015402b8e7ca28311242494f87801a3dce4e1867b13953a06433810b1169352e6a580049cab11ec79e40218042030e16182a50271008672a802122823e1c16391430496097c7b990b31ac2032413a90951e82457c108912080430b1c72a8dfd006e3a0407580210552451c12582c3054a052c75e815b22823e1c0619196a2830bb48a05147a282451c1768f86a28f49fc6fe8e5500420aa47b9914702b63af40a581010585451e12780c31caa00dc74080eb232d450e010804b22ae02728a0ce551d023b7c01082a9058e0b0c8a08dfd21c63e1c8f38ebd02ae42cc6b0884d0422450a8a0c18301d600dc0ae80c1215532d68a081768043451c16182a5058e008400fc01f02ed008665a91570042451c17840218096098c8f280a10bc200828abc0d7217d454681d8da4a2630d44898514785860a9409c8e81058e451c8a58d60a28f395407582c702aa0aa4018810f0d7a1a6c1768f8722be450e84a8f40a2834cfc84f513b80fe09d439e513981ca10c289bc8e311e1277e4f189e90956277a898d1a9006a58d2897cce5226e46fa85dc5e32175449e18893ad04454496323857a8b6b10ec0a085b4a237071c2cd87ac9b97161c2948dcaa1e716249764481894610ec27f848097b316245ec478782821b4cab7851729961c22392c8a3115a12a4453415f8e421c943b586d50f0e42040af8517288543a67b690fca1c318148fd50d98a5a4ff2867c3fb0749432e10886f4a17742ec2ab50c3aa724dfa369c1412ade1b4c0af50bb905207742ae5071a0e2576a85cc0bf255d42a69aa9080a1470304862509d921e21a408588b6a1370414408508da3ce419c0a550858892143468991ed092541e62248d1323ce192a839d303091247b491d50598892143422c95bd104e47b424c93030c0a4e7a829c5fb08b1410e32186492a554086288926ca02f19ec33c8c34a02703f409d5011829613aa0a8c10102a1403633e8bfc826b13fc2048134941714ec50546cd83021b32805c0cf290140061aa916099130e6c6444fff818657a27fdc6552b013fb60c195609fb301fcb0e4fc3819257da7c5c3e1228117f62e985fc9b7f08446df4ce587c633926d4c3751b511b161d886c48be718fc2f94a2b81ca28aa7c2c3dd2d0d3dbe2f2936a9e0f02fcaef4ee985225702762c02f1f153ae623b934c9d43055c75c47fd8ba61ff2741c4b71b8138be2ef8ec4904f13bc413468782de1a1a6f8c37b25a537860b3868a9bbf17548d94dd18ba6581a0f7c21103dd016e02d95789b9b177ca9e43bb877653326dfc28122ed08a611495069b5f0b4ca7b4dad8b3a4e526d5c2ff08e136a61f890d2901f03544074da7809a42126d2c1872bd9368e12795ee9b43171482a4d9f86ea461a6cec5051b371e2436c4d99869e54522f9c6470be5322e29485850942322a6cbd4a71fd9365629484d90b064d141114d938bbe47526c8c5a10cbe0c8429481f30ad9354e2948531289d34d60a994729a5b06641784cfb8cba33ea694c295105b176c4164ce3a16e53fa664c50f2391331e27b8d729917322c82c4cab85321f22652c5e50ce5323629493fc99174aa43b64c7188864fdc8c1415f8216057a5ecc54f25b2258a515c3f523b928a605d8a1b8a1e46e2505c60523f617442ec8ffe920319cc6598272893f240424f8904940f32648e84495892a03cca7a49718b1e52324b1c29d056916d61c694df0b6907d60fa85ca92130a843e4482b8a1a112441c4825863a125240dc3dd08251fd601d83152baa0222348c1cb0f321c2c348854e89b312749d24221844213623f6d4bb17360c345ec47e786221eb23f1c3dd22ad1f2e0c181908f7b060c8b547b78c8e4dda3d6c29d29f11e4e30586768eeb161497547639ad60ecc6b447079b623a0a37ac6f50e0e282a3a9d1d1067d1d0600d802502491c1e50386f5061627f237fc11b022a204237acc8d140d) (ReplayFast.packedGroup 6 0x191c1518bb784821ff25dacb9911e12e7600b82910bba17ec3158425083a02ea5ccc67b11cd2e5e29692de97270a440f092f50352092400b8d2b052218fc2ee85fb0bfa568c31548459b8a21149104b878a76557a53cca7911dd2d2e27c95a894f319f447349018cfa2d12267cb93259d040e46f810311c10a36243857e8207133c081890111d22d2c53c8bb315ea0a844fc8669059e0b6c1468ac494f30c442688afb002e280421c82a1170e2f2c83694cd0936177c334882114f20b3c16d8771038a48a44594901802e19342fd85d30cee2bc41e986c70522450c9f584fb23fe0fcc4808cb30b2e482c00f82db1a9d2e4e8cb87a087a706dc1e995e6971f4c942bf4b878a520a8432e93d925c52d2e5a184d116952bc62e692d30ff9133e26787ed972219ec5c447bb802e4c2c2ff85d30a763744b11900f07a60e9405d85812abe507c00e8293292a448c31544cf82062d3c2b38af10bfe4c2c56094630fda133c5c14791a16e09ba267d30b09fa17fc21c87bb17a60e3426787852b061ed43c847bb88720c4498584fd0bfe2e1c2cf9583048a28041c6852b099e3ddc3c1823914ae0a8432c87ba9583174c29d8dd12c46403c56083a495e32bc43f64b8d8cf62eb2578caf10acd2e1e16f867b17792bc65788b83973a19ec5ca4af1862210e45788bcf15fe14a4150865d197e5902578caf113ff167c2c289fe95e310e4578867b17752bc618885290caa590433d82a115ed2b0601493e4957f164c4fe4791a57e29f2349c01725fd185600b96148207040c5c7867d1711165e00b80bb2aee34b22a6c10729ad040e0819362871710dc970410395820e2c081935509a30e34188843920da126c410876d0ece1ed483794f328de133a081c10317a219f45de438ba68e58dc0818c9707162ed45e88c9305bf0e3418882de871733140818c970716165cb15438b86220e2c1c686352466185497e438b8cf22f4a16fc69328de48ca081c2df071615340818b8717062e2c5c68439157d040e3c882df0716153465d936315820c4416f838b0a9a427c09f843920da126c410876720de134427e86770c12054c0138103068212642604ac1978e19f45dc479185be0e2c2a68bb71679153632696250a76255c92d864a87170b7c1c586050a7619dc4ab815324b6009c32595b10cda17221c5d3472c6e0b7c003909f027e325c1888e890a9a0c445da8bcd07164dba2a6d09f06223a245c98311027e1534662838b8f3e1dbc3cb906f08722084268846308f2062cac886c90f2240f42148fd085bf0b7c32283d3071627d63028a0b0af50e2e16f838b086a27d45c58b8d157f27cc33482db15de49d455f49f585be0e2c21a8ca1172e2e644fa866905b62bc493a8ac099430b7c1c5843511d20c446508bcd20da126c22f876d0f3a4dbc2c48a0299430c445db906d0936117c334876d059e0b6c3ce854d13fe446c5654bc9804a520a5dbcb4717922cfa1c5c38b15fb3284930900f14150e2e9a3838b2c6d0f4e181917523710e2e16f8007169e10d464b831107162f545e686550a5259041508afc85bf0b7c3388a7b07a614ec870900f176d0f4e46f8a7b07a62cfc65dcb9b172e2e644fa8669059e0b6c5788ac1054246321e9ca7b11d20c4465d83d3176932ee9ad8a7b11d20c447e54bc986222d0c5a68b49296e153253dc38b23b62f521c5c67d0cf22f0216fc38b14f60b7a5dbc64d0c0a507a1e9cbcd20da126c410876d0f3a4dbc2c483d294f750e41d283050c9a4d9467042dfa68e0e2c8078ca105bd1fb65d6867b176d159e5e4867b17710b7e1c5900f267658dc53d80070872159c5a68bd5179a2f1c3f686550a523b1c7bc82df2c81159e21c8a7b000e325c1888ec71f8a3de45a782df0ace2e4e33c8bce8acf32ec29496410ace19cc2de8fd694f716fcb1b8007192e0c449a6438b97260e2c46f86c714f64d8e5da935b8cfa2eb253dc5f711d229ec9aacb9b0cfa2e5253dc3111f9629ec5e6935520d94d4e11182a126a54d5624d88210eda1e746aa8a029f9741b424d88210eda1e742a6867d17750e2e5c993470bee0e2c99d45f78a7618142e8438b800e325cb1b85b108720c447bc8cc11d8e3f2c1c58b4f05be19d42e88fd70a4e150413e96412a723f142b385f72bc12d3e5a7867b168917de9f385f6a69b32ec3394b93972619b42ec95e6a68f2e4433c8b8ea6772ed4662c679176d33067ea8fcb099a3b1a64bcbc90cf22f1a5c9cc97048206dc0da86750c0a170c3268b92992f1b1c339863f0b9219d43028b93800e330464b8cc5197613345d794e317254ce65ce94e517914c363259167802e459a975c4f122c94b4e2a095b087a70f4c50148018ba62002966c50d09254abe343816f0246049c07c8718a18711fc8614cd7802e046ca9447638ec6335a954c2f5062938361d883b71c194a368379104a4a710dc4845203a4a60b1240ec11f103a1924b0448178bba4a8a0f8c2a103e20b2a25dc1250589005e00b93bf102d07e62949470802f205c33482db03f2005c27e84bb240549d62c4935aa4d7047cb04521b89de486a934c52502ba334a932c3dd0645494e3248470a47b178c8ea5225823e466a0f0c09b03c1029e0538066a43342bc6d25217823e582490ac6490585481e2ef92a2a40b0c446454d538a5e354a900c21d1a89153629485830a99)))) (q (q (ReplayFast.packedGroup 6 0x2ea55ac67922d529de225903c94af03d409249f9887252f487e49db8bba4daa4c1c4c923e2124a474c5dd26f518f6ae7857a85cb2f648fd4103820629e45da82e502062ed453c863d13f223a44398a7713b6078c6648b4f0886194483689830bfe41dc9928d38930713bc22186512b3a42343ff84eb260e39ea474cbb502064b0c0818a79176a0b945da8669176a41b4167863d13b627e453b8a572876040c53c887311d2078c328888f114644d414d88ed296a091417482eb029e260c99282032616535471149838ffe34e498d93071bb2376c661898294ef29e474d8bb494eb0a845004a5795ca295c4b98ab515ea2bcc5778afb053a280611c92e293fb174c8eb49f9a6ca2ed24f9c4ff20d5276e0818a79176a18f44ed85df077623a474d887311d616247d049db8bbe0b94328940f05220b6c80d936d08d21f7c81f90d3058e03549f581d311cb45bc137463d94f2040c3288bb51b264d6c0f1863d08863324b048b4f260e21cc99287fe8c7b040c53c8d93176a52949ad865109ee48dca0d89fd14ea364c27b888f1146276c4f993e305361c3c38987b511da18f45a08b9f257e2e1231ec52b0cbe18f421d88e493e72b9457a8af315de2bec91989eba57e4c5c96349db839627ac4ed89f913ee28044f9829d14ed29d653c8bb5294a040c6c984f72836194491b935b13fa2d1453a8bad17422bdc5de8ac729662e248d38a778cbe4d324feca7713fa2be45d78bb9178a2b245d18b8b27c613fc98092c6a6b70b6c90b43d38bf6174c1e94acb855e1c3c3da8acb2b0541ee14a907aa6ab13fc21d906aa69b08e429592bf071a1ecca5592caa68f14ac39087230f361bec3da85531b8a0ed42dd533b84723ad299cc0d904fd4bfe0e582d30ee94bf611c92ca95e3050421d8af097870a6c3ba4abf957e2f0a971c38d087605049c584d495e3537c95f43d387a62bc296fc14128b94b6645d82d510e54b4e3cb87af29354a16220903ca4672bcc27f8af4a45308e4910521388e2480c223844503b2074c0154b4d8a1a2d32907c511017511b627b922308da111c8cb513583860714564512f853a524272cc3f507a1394e4ab91349ca313348974e1b9ca6396470d8e51099a482e23f912e9f4323a445188bb285e23b26fdca030cfa27ea6fcd20b19bb33741d983b11bf133767d083b71bf51d8e3b18cdb99ba0ec41db8cdaa41737f47d983b51f4547fe1758668a3b700d488751b98a221e4a8cbc15302f9463628891b88b7b56842de8458a28b0b741785135904e054a891ca030cf22812003c0071f75446e64c8752a19b07cc72050bb886e2d22854c74105894226b1780baa0e703948444e8f8cf22ea200bc0171d1d385600b8e149b6f005c6db4db1802e36c26d3c0171b4d419600b90ba9453005c5144327802e0c9a357c0170d5d06c600b81b08b6f005c2db4811802e204281ec01729b11bfe00b86fea05b005c8664013802e004a815c0172a4520a600b8828a013005c9f85007802e55da7fbc0172ad53fd600b959e9faf005cab44fcb802e54c27bbc0172a4d39fe00b951e9c0b005c9c04d2d802e536a670c0172509331600b91349977005c9094cb3802e483a64bc01723fd2f4600b902a9707005c8a24b4f802e419259fc01720592bfe00b9006959b005c80440bb802e02ea015c017005529f600b8ff49437005c7fb49018bbe0eea3e6c7a527f90ee63d887a4873f174c1dd43598bca4a8a081c39f020629e41ac93cb19921934224850d20a64c2c1dc8b4d09da13c42b3d39f074e126401381388773052c228908c873f29e41ac8103294a4f2c2868b3e86b32e0c08183b909e229e41cf8359020629e41dc839f036e13c42ee92a31202159c3e68bab17822f4c4c68acd086e14ac14e810b24821d9c346865f15fd1f3633d8ba1177a2b1c21b86570a560a74b1d87cd130f1dbc70f439f802e29e41dc85dd020633249f480ba86b314349858b4c836f005c2ee85fb143606dc89a907b145106de2ee85fb073e06dc1ac43b9970629e40818bd10772261c224850d26162d34337908d09da4e7c2648d1a930f2d3c1dccbd114f2040c2fd85d320a6129c25f8567192e32841dc867b17224ce453e8cb313190ee65c483b9130e29d4659c0851c09328668f80a301ae18aa64bc5fb2b052f66819858097a329e408184f317a21434985950902724c0a5e8c10314f22eec5a7c901094e159c5e88bab17a62d3c57f84370a561dbc150865f0f992f4633d83b917422ef457b9423086e14ac15092e29777005c27985fb0ba648dc31f8cc90cee172405d84e1052a0664b0291dd02f658343154b4f97222eac26c8bc0969b41cc8424b498a52196c73f4b4784720b8259fc4490cee13cca8495a1208a04e42de939f09312cf68f084e8959717a4a794abb87be10424c2d3e129d924060818b4f12022614278949c930b24045a789eb02062cfc5a38b3d26ca2aec0e389850b1241b45a485ff08b213024c2cb45062227ac2aa87970f3e1e8c3b784d9168214345728677261617a46468b48920324045a647878bca4112081c8e1119a040c53c8bb526ca23a400b94a50bba53343c38985158a27e45d881c7021614a45ec4787a94a22ec4398439192e2f445658bbb05a2042c3c390a8992f25b493a898897a314a4150865d03e61624835946f22792f3e96c8d54978f) (ReplayFast.packedGroup 6 0x46145cd46898d1220d2223c4471ca51a2627a85e11e1a4e3c02580170d12027405b80d9075a4172573d0f715cd560633d8ae8a59b1124966557f8c6e118aa81d24318c9528e278915689b7420408384da995719943eb852b1956528a7c4cf89092d52de2968439296d33162f195028d63331435880baaaf70b544c255799c3e30baa4fc52b0f321f249678299293d55dea5a84faaaeb54a457f960eaadb178c951556b888654cc3fd556983b61abaab0c4570c69557e0268848a9ff53fc161554f838e4f42a9fc5331e9554f619d953b899253d2a98c4c928e5523e03c931b260e523a5bcc11d022e20a25a9cb79130a2d4a740ce81121954bea39832d1eed53de2618fba817302e483251478cf62b6a2d1d57f0b4620d2357d2f90d5e58b4323805c9d6f02fc75b4571a04215c283dc64929ed409e2999026997f177483d49ff93fe32fa068c0d1228d368e05f8da28327033c0c947e3818e1f8aa94c5372ae1549e22292908b4b19742d250c180a6430292cc05324b10c6601983188ad30b5c2b44eb780763ada638c65118e1140e0c285028013061400455238192586a0c9c18503253f2e7e5946ea9b33e9c7d7834b1f7149be863956d027533c608f8cf09fbf14ac21b926f29452d665ac84a111a1260e27884490a1a53644c18d129fab3f547ef83511b19542632395091eed547e32482bb252136b673d83a7025a36b2a8ac335088212dca7a4c978bfe4c2c64b862caa17026402751858cc246126ecc437054233ca408c8111bb1542619d8580aa0f02540b854ff8c924a42a7cc43b121153de1518ac9252153c6257825485b33e0c7dd82d91ec5536619a844929b153be19a8441092a37028cec6710c96545c8ce54eda102309aa6ed4dd12550cbe29e832f089e5802a72c1d721515076150941ca9c719ec59553c3823e2074b0481df2785491e46482d51109098e1319246a9bf19ec49842ff80520bfc50d457d8ca615f2a6dc1df289915f62be832f1eed472e1c691ca9d3b231425588be96132c2474e8b0c961312ac2528b08a9b31434adb923a9097178442551c38cf22e2c2ce8af50b26470aa6bc3f32ac9533614d93168caf195c32c8b14a997195c32c8b18a98348b4a5ec1ff03d52bae14d8aeaa977047c90952e38c924c948924e19884e107c70c52ad8cb219545974e9d89422c4a70cc5df198a40aa321c6430af936ee66692e2922b107c301862c8b0b161448a4caf8a5a4ab2506d62f21120664696495392a627240428a0c8c0338646dd8caf1d3916762ce8601282334a47eb9410a96f0e3497e54b58bb61084b0793771d92438c29b86eca9572d3c31654a7981e16a46184abf835242a2300c601157d2c5e32a8b16a823176c3138629083e2d3a1ebc5dd084246ac27a915507ae572ca0844bb8052009c00e81e5097552568f3812d05851806300859ca91b13dca41c335096e110424a8846a4e349c443653df889254249ef54818426553a225c027089653d2a39c649054a53d2a37c2c1058e046c7bb546d99ae0b12a2eccd71eee0b0a300c3bb0bfe19b45d0862d169e0ccc3008e232649515e026802aa89f0b0416183292b49167e2ce859f288717fc5d0862d05d22d3c4068600a1530a8c8545423a8ae286a9fdcb450c5e3fdc17853f18cf625d29f3c3330a25278e5d0862c8b3f4a7c4f1867b1386167c55049e3a7ce278c33d887d0b3e2b6c9f181c30e1e1bec33d8be513460214666825693c719ec4f1859f16494f9e2ee83baa5fb0a8497e4b178cae196458b53e58cf631929eec67b13494d8e9b1826ca62f042c95d459d8b3a4c5a9e5c0d504dd4f1e7d69520a787075c53e52858bca475a2bfd18b0afd3eb606c826e9f571944942430986123eb46b383611aed357e6af8d6106ba3eaa5decbbd0c5d4eee06c93b4977f19ec592459d8cf219ec2ce8bbea77317849b553ad889a2bfa4c3c1270009167694f859c8b5355bc08589870e211676081859d0b524f129d1c4c708dd4e560e791c50ced4e2e40391990c120e9270bd01f01be02dc70b5387aa2e0492981c04b009a05fa8f7c50d09de4c0a5dfcbbf0b5228d28abc50d23dd32f653e846a979b14dc222905a906320c44864a41904221ea2d1c5370a722b222c8c5910cc232f45018593179916462d485a30b222902509d1571425461625791848eff4a543bf842ea70314b42da537f974218ba9bec67b129d2d665ac84a516b54dc60e78626a50f4a1c02595cb07a14d8e9da826ea6b7434c917534d8aea157298bd3170b2616a4475531790e61644440484b90961c62980d36d25bf560c7fb827ea58f48cc31750278a6e409a919c42523f7107405d516ba0c6545a483c907277230027d0c01d039d30e6014801d03c9305e61c8c5d2482305a55fcabf1f42164c9e25135888212627d0c67b18b936b63fd83f91cf52afe33d94c493ff36b44ff8dad157d39ee22184ef1bb7404407a84ea9bb329f43254bd9aa3a47b464f4bc58cf652ca4e8c9c113a12ef606c952097731944221864a975f19ec4f64bad870e01142394ba1883e2e7e21380ba9427284c2528a16971719ec12a4ac982422b225c2c57f0af60ff4aba42718bbe02440ec8270968b19c431446018c022be6199857e95ef0fc43a94af58cf6319a577c931094a246a572d2df21f92b2608c802a920f12844834ac78c16)) (q (ReplayFast.packedGroup 6 0x3c46654800b1e222f365018b8b0242075c5e68d328947128c89b4f118016017cad88bb71406048478881d714fa416a788d14f1ecd017e02f8ca9269e2e2a02fc00b00be0b047888671195219242354f1185823c44821826c9e230b04151828f03fe50626ecc679248d373614885df26da40fc0cd8cbb01c609bc8b7862a80bf017c0ed8bb71717578c4ff810309462e2a5dbc669098d017e02f8bb70015351e81f82f09a673ddcad24bb783a6076453e8bb724364a44a1d481182320af44084ca9a6ca131a2b2c409081e23f202fc00b00be19c40ec81d30ca656c49098a7d057a192a02fc56503a6002c02f8a03176f0af408c81d903a6194c408405f898e017c81f8cbb049209ba2b2c1d903a6076c1488265001619a426390e30ac6159450144a391c6128a2b2c429098e040c2b287c09407485423745658ca6046415e8ca88ac713d41ea45619a8e0d8c7a844c59ada337c1db8d8286870d0c2b185651f610d0e79e85611e91002e0058343263613142ba9307215238bc1628647176d13161a1931b001615d4aea9307032e01e485482db058a34c406d80dd01be13142538103192607fc8f38f29140638447ce87d321ad280e7ab8f4f06963d721a1c00b140620045018d3305d24d9425384c5001634c41638103235a0e7c9c6801d068534ce0058653140648dc2e98dcd1a660b6c17784c5094e2d1431785f91e12377c96f4d339b9a002c50185d31a66445c3174dcd8016194c50192370ba6373402f8b450c5e131425385f9212a3c246ef938d13fe21cc6c5941f1ec537361748d339406002c2fd8a030522002c2e99281100e172c323944e937f040c7e98877061e21fa4ded1c7110d25a6184810280bf0b6c178400b92d2017c005931b1c5e42a4aea930700f20b6c162829501b6131425391e7048e1f4c6f7884e801725a402f90a903fe4d9425384c51b9a26fc0818865001626f431785dd0dea271a4dec96900be4d9426284a7215207fc6e689bf02064e344de85ff1e11002e02f936512d20a5400549bf80be51244b4400b894e13140818865137e1f0481989c70dea17741e88627001602724e3cfd31f9a0dbc6b649bf8c4626f69c683f1068a44948fd4865aaa216842ce893a8aff15fc9ae8d3304223c422bfcf3724023bea25dc4bb139214b44e344bb939626fc4dc89b7137a2c5c6ec405f8aea25a402f8865098215fc15c82ef233e18b491784bb282e1f0408152dfa71a040a8fdd18b07e20d1494f84ba8aff017c43284c112d2467c8fd85db289e0a8c0f28103003a15fc3e051fba33e017c4b482ed0c5d467e88b805e90cb017c96f89688aff40fc19f405f92d2017c16d82b9098a21948fd857f245e18b425d9417233d15fe02f82db098a129c2bf8f0910a915fe4b4886500be42548fd82b92ab625a495192dd0c4212ec2bf555b92d24ebe33883baa3f709fc0e981d90bbe481c124826f07964eba8cfc7c117692196174805e90ab4e345da406584ee019202fd19f12d24db417882c321c6410c8f38669098a129c3e9886910ca2154427859d00bd467e4b482bf009a57e49b682bd289e049401380f501f2130433492dd212a467c1a191fb0f8221cc47588f1215a22ea8fdc2951706556c27691fb09f5467e4b482bf057a4db494f944e8b3f44942f4859f147e28944aa8a4513e228445168ee78a5616d2763cee71d8e381c8cf8d70ab2f27fc5c58102aab70f04aad422d845a34126b1cd631a8951e633d89c293f727ec33d8a04a233013481a864b1b4e14dc0f24d639e9e0d8c7ae428b9ac60a2c10782151ab10a2e6a282271e6d01960648211051644640325423928a398633c867b18d523ee4858937124a51e447d496994064c6cacb8661094e1314983857500ee01e4854801901b60374124814b0fa609ac6f7896897173f4c6c5938d06c63c247f24a0397165394acb8661094e13148e18e610ab2513410085f32aa24e3433c8a029cc3565c33084a7238613147308b98a83f08447ce4b8bab2e470c0818661094e13146c58fd3271a0d8c7f28b8b1e1147d60818e619b16194c7e9938d06c63f941f8959305721d4a42dc027003a049242cc36323163f9242bc7d31cc2215c42d830b10b10b6616c8fba8e0755d421446e9819209dc143870321da1ba48fa42d99d2e3d8c16482d8a8332b1c8925405948e40de33e8a3684b7096c82a4f6783ca00a40d694189e632acc33e8aa89aa32b844a34ca9a3a240dc3a9422d845a354410b8ca8845b08b410a8f311ece16cc7ad5397958e19dc1fe941e9b1f00c40178004995332a46a047e9818e0652184c3090fd135466c08d510b66363a7d3cf75272d359632294229ac3179ca0283d09abb35846b2836f06c235726b2cd6506c63e9a251c93309462472aead3070aea0b1aae4c5e123ad570e98385752b6f0b14324846ea5cf02dc81f92e6a64342540ff82c126420b1aad8c6470a7a14fcad2cac90585492e92592830ced568e508838d1459567e2c68a42ab2f565c16d894705b62b82acbc4c12b2e406c5705597a036251aacac2391529564ea6b94d8ab1f10245fe54ad8a5652b2a6cd139264e0bc29c7c6530b02507c84a864905812e5e1508b96a66f17ac2d2501d809a40728c2d365224f31f47d1c67d18d9394e81f93269abf357ca6c4d619f7235841b48fa2973714a48934835a66e) (q (ReplayFast.packedGroup 6 0x3e6c0e68f808d6b0cac35a836706be361a35acd7106da3f42027cd711e3a3e4c0e68f788047008cb07804e8a03191c813910b0589013e16d8023009e0b14a8f84c9287a0a8c0ff857f02061404649832b1cde362c7298eef23ce44a4767450185b6008c02782c52a3e0a9400585dd2546132409c95af0cea2d12027c2db009e1324a1e90a903fe15fc2808c93137d140601183598bba4b1a027c02309ea048497c800b08820aec16d865320fe324c8eb903d06b25674081804f0bae09143ff84410e3206e428086ab8ae20c22280c3cd1f0d013e329844102424be415d903d2b3a1ffc5648855079a4744184402385d60b6c01186ab0992013c207c5012405013e01182c5054607fc3ff82db0d56132401182c50c9211c4338810323ce0a9409c82a303fe002c3de86b5005a013c5de84291926102c6c38eed1d2a39b42078ecc8d6b0b1415281390d6a39fa3dec10313fe2164214840b1b0e3f447768e951cda3b3401a840f82ae1ef2205c40b0812103c507440b946a102c504485993fe19c4317952101b209cc4008245001a21aa35ad50906761abe33a91348d57194c16d8023058a1aaca1e8649264a15fc2f946abab6e008e17580228ae720a4325402385760b6c00586530046132422092f902421ad43558681014a02dc357903d020615cc18446b585b6008c264812125f211a400584410576194c81e959d1e221ad42148103061215c424246b5a46e040c71786b501ce422235ac7ff0806213443f8883110221d443580850d69215616d82411f0d008e88582db0016008ca1e90a903fe15fc42c8049014a092c42a86f5204e58b242acd6d1e9e21547c8485985b650f42bf910b0016216437a90270ab121666b68f4f1f22415c42acf1b04ee548a011c2bb0016194c22092f90242008c05286ab0d0202dc81e934b02061f041a083010c95008e09092f90016110488582bb05b6194c81e8023204e192a011c4412b3a1ffc4ff810308d613bc345887f10ea0c34763400b8046002c983807700f24c6c00c8199003d008e9b284c72bc6008a35ece931d0e341a2f9d653110d129e442867d10f900ce1728d831d263c8c735803301d6043c35d86bd0dba1a6c7f690b11dd60bbc7cc4023801617cc91284a710aa008c53d42598ab2096429c853719ad0c9e08d82bf064d2156011832b271a462c01387028be7002c91284a7093e215400585f3244a129c27c83590046324c61c88590205215601185f300164894253937b079a13e41ac8103271a0fc489c8c931c9117ce0059225094e008c251c429093f040c195c9c706560d841b18d8a8657360c1b48fe4842f2f545c8840d1781008e65485f30946008c00595e30656485c25392a30bba4c0432992dd0206127c4e38d5d212a30e437a8d63042e216224fc49f15ed17ce005832b0046578c90b84a725ba4b7a251c0230016578c1959217094e4a8c2ee865325ba0b0408182a3271a127c4e386f503fe0882195c00b0046578c96e832b057e466c25392071872040c9c6918b05d2345a195c00b0046578c96e8653103a129c95185dd02064e3419582c50546127c25389c70dea07fc432449f9e121884971432b8016578c40e865300464b7495181030576129c9c685dd15ee271c37a9075290a2192011c00b09ee130400584f700464a7caf19377094e17cc42a40f18752518c8e4405f8ce255542ad86470a6e51b2011d5e3001613dc24f86710776565a005c00b00be0b6c01184c72b85008e02f80f1057e0cac16d800b098e008c23784730c8a19c49bb8bcd1aca2e2a078c05f05b6128c02f82db098e017c0058d7f24060aec090832b0ca648dc97c813b176e48e4235907f240e111405283ab020611149c688590ea6462c1fe903f138e3fe41b480f09aff002c02f832b176e0b6c33884c707762e2a5e6d18b282e189a31ec5f90c7a3c025dbd5550bb6156c323853717990cae195805f05b62ed2195c05f05b60cac6bf81d7192600a45db4e499c223e747948d8b04a639244354d7f865600a4012801b00be0b6c1938c93176f2edc25188599fa64e3442c8d8a898b23bc46f840d11cd0cae005832b25f23c44081805f05b6002c1958d7f1d12017c16d800b06564be42628f1184b204841934e89898e1c62262cd7f098e13126c4ce9506c63a22262c00b08de11ac33884c49aff19242228bcd95920b12501c9e5061a2772262c05f05b6280c25184290989280e005846925450cae02f82db00160afc50181df19262edc74f842909460cac0814bb780be0b6c2634a0394fa4e8a02fd5d500bd1c0659685658cfa2cea172c5651262102c47c405f80be002c3298a0305820b1c32486470e0248dc6bf84691a622e2c2e985f905c91c063808a03976e002c02f8ddf0cd2131c5e68a030bf23c04090958310912ede02f8ddf0cd2324c6ef8bb7094647d2404c285028220225e6c4c7179935fe32993249a474b644784d178612505c31645618ac23d7a66fc2c91ec1167e87190f480bf3c44160800b19be41fc02f82a3048e191c324926f055232a4af1923908d6128c338855b02064e3468b862703fe4a0c110859f05b1345e1f891171a59337e78887018582191c324800b1952578c38c846b094610a4338855b02061316649832b938e362c1b18fe481e3345c6838d7f19be35b46c484c50e02348c26680f10655) (ReplayFast.packedGroup 6 0x448a113c00b009e008432984c9287a128c2999387009a14020f7c675027244d2027c0231a8e008421480230016013c16382c3054607bc12581db200207640818d3300be4a5c692840b1f363d846c38e6d04ee03248908fb683df008c16182a5058e07bc1078c3906822162107caff2a9619c478641ef80460b0c15282c7001610a4321833b15fe37046498103212a122c6ae8d25131a21bc2058cde809f013c15e82a302320084214802300162b2402f82010442044c91a8e7b1e221a2c64981031aba102c1958f9b1ec2361c766848b04ee03248ac898c82270464788885880bf0cec321404f8042008c32982c1009e076c0e98ac923a22162027c0230582046400584410ca64462010c021004619a2019d10b0992125a010c021052a42240054021804620340058023292a00cc26482f12b7a017c2208455207e434c65d84750ca60aa40f78487201e15c433b930b0c9617ec15190431b9a013c15e85f30226348c0108cdd0fd9044e1078d8f05de0ce42b0818b0226393c1138e3c8673084410a833885df1c1c145d44711f1083e3b1820f05de0a2c46583278cf62c02177c5611a8633a46868d41199e33bc69e428b859207cc66a8d0f19da056c4c8420f9a0233fc1078cfc809f008c1548bb7020627fc692804f001a1ef466d89ba83df11040e6c499018719d431640338016008c178805f207e434c061943d101a00ca061c44108d6124c33886750c5500ce145803280bf442c061403390e621bc35e8d6305923e92011c033004644b4019802309f2205c16d800b0ca6017c6958103285244e40bbc49f022b1324195405f85b600cc01184f9102e324c00582a9093e1324a1e8f9d00be0afc9bd8103065627ec1e683f1264e05c202fcc931b16055479481cd02063e0c19589fb2b9e0fc47b1843103de0254708403380160b6c011805f05de05dc374811508524f0ca1e84c902aa0aa4193867102fe05e492491f1260600cc53d4327864e191c15c855a864f0b14a2d8263196a409c2ab417785b6002c011849f099250f4251800b0046127c16d84c900be0a54081832b230e27ea02fc02302ee017c9e182db099210a41958a7a822b0454193405fa7860b6c00592dd00be422426482b9057e076c0cc86b5204e48bcb088cb48d3317648ea463d8cf62a920bbc02305b6002c0bb84c9093f1104935417780460b6c0058cf102ee50f424f41778852002c0118cf105b650f4175863d0d5e461c06c8177057e42540bf93af0d3105de0118b89058a4cfc92d81769713002c0118653022a0aecad0815323a24adc1dd95348c7b10a41f786af05fa0d049cf8f010b8e18f21d5d427004e0eaa502d42922710f2e1e5867280470ba401145018a021562374c29521111abe4fd8102890b568c522437184223e4a011c2eb090a008c15f82b905b6002c32986e903be075c2f093610d5e1324a1e9297258e28142c88b892a220dbc5c58b9123e20dc25c8d0272ae12e2ea9491cd13f654425c4cd591a8a084c4434a059b163e747b182110be526fe2668d808dd3008c24282bf05b64e640119095090a0afc16d800b26d250f44df80270652092c2f292c71926040c6c58f9d1ec60cac4fd8211239a157c37449bf85b612140058023057e4da4a1e909508ea04e45028c931b163e747378f631dde3a5c8af8183137d28162ee862f084a422235ac6530c9651849d643719cd63bac7ae8f9921ce3b2a195c6b506560dc41b2836b1ad527ee9c68f751cc63e9a4dfd0af1dc926366c48d0891cb567c52348658a7629da2a2d2691025121617582db090a1324a1e886500460afc0058545252e1a644728429065629ea472c5db245e4b7431483f509f619d49a18c9f23da4b3234cc9ff0946362c7378f9d1ec6183c34c454580460ae400586530a8a077c42bc1d70d5f14cc53b454585b61214264943d00460afc2518901277a0ca4a1e84c9212a052c42b448585d6008c24281db03be0294357842901ce002c15c953f252e110415f82db059e0aa46e0921b08e219c4aa5855715fe149c07485710176053c184851113f619dc66985250bd203042a246af8046002c15c848503b6077c052953f252e110415f82db059e194c15485db2a4218a4aa580bd0cea17a457f95350d5e192c07491f10a4e15162a291c3140a204c669852502ba26342ca89ae8a8b15144fd881319a614940ae898912e616944be45459faa271c2a2881319a6149401b8185215515169be8a04890b219401182bf0572002c32989bf1712074c2208dc108e219c44728859090a47442a248e5aa4218bc31480d911c92e26220832918724e446e0867102721abc42c8485206a1512357c6292a6a1aba4dfc023057e0ae400584411e9611bc5c489be8d571aac0814b89a75e11c2502ca05138e255257bc1f310c5271e6568ccb06a236f400289c702b23872432c2db10ca1324a1e8af7207e434c6ef849e95ef0b6c432943d0992008c15c800b0ca6377c57b929713fe3d8c6c58f9d21963f4a57bc53b0c9618f46b28c93085212348c48fe31fa62ffc7f2832b07622e2253bccb914ee00aa432c0230572002c329844110ca14d4325411381d6044c7724a0f9cd2397c72e49c79c520d4471548658046002c15f88651b8220044dfc57110b12196005802305721104329864a90b310a44b448558a763d2a3dec3631e4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2152251c67915dd127e8f88178892713d48b2440f824232f2205cb7b04722aaa203d01b035d0f3e611959516c50ef606f842e83b315041de81d8873b10dcb2143958f5209b219ec24123750cee7ed9010842f3fbc10b422d9eee0ef41164339928a21a448e892911ba24ec47f8af111390c1e33c8cd9060d0cde05d94d7072a0f42195c67929bd0c1e48d893f121a322c49c4305928e09ae33e8c3716ea2cb46318c4d18d20a8413542ef874639ea164c34706fd09ae21d8b4884cb194c28684591b6e327c1d185c11eee192a116c64703b23dda113d527252a0e020ecc39d237507361888c2480bf19f462640238c8e182433b83f90ba1008616082c7001654bc25b91ac80170084005865300460b6c2ba807926364c1c03b80db01ba037c162801b003200740ff81390c92191c00f91e702ee090402f9545016e040c0ec8341039907662ff930b0b0232fcad9848708de50f46f787d303b2257202fc023004215d49838077003601e4329931b01ba0b1432481770482036c00c801f23ce007406f80b705b6017c2078d312c1e50f426483a71bde1f4c4ae895b03b33f244af417784d609cc2ec952a80bf0b6c0108575260e040c6498079058a4c6c06e80db00ee006400f91e70c8e192409c801b03fe00b400e80df017a02dc0058241001a017c1a0953b0932547c90d86751a5e0eb420582e5004d017e649857b24c219d424996c71b66132422a8f73004e013c0bb82071da6330c71d805f1e5505de76d86011c823d9402fc51b2841013e6fb8edd1f3e146c4b040279f363d841038f2480475754010c0210046002c0138a0d269e008c33480230042009c0ec804f02ee017a0ecd46f03a60764a2e41778042040c013800b005205dc97a8e8b1fee101c1244177885205da02fc02305e1013e01380210046194c69582272a3609948ea40278042008c0058a0d004619a4013403398ca28cc0f98b28804f008401180331f96002c56680270e0600840119217001650f4264804f06560ce2027c0272a7900ce0108023001628340108023009e0b0c08f805f001619a4264810306560bc4993916d07e200ca027c2a50c920084011800b009e19a4a9d8103059205da08ac5eb195d017e01080230016013c02f82950cd21324081865302ee27ec8c384f90c49017e02780210046002c5028669192650f4264817705dd013e0108023242d008601186690042013c2ee805f00464fec40b4113884a03541e8405f809e08b401080230522045491a805f058e438c18283d080bf04540278291004208b4a03805f02260c168e695291871044e91a83d080bf0454116800b0226008c02f4115809e08b4005833d169d013e11681130042008c0058115246a0b2402782c70586191c1e8804b1eee0cdcab891e5012e02ea164c3f129b1013e182923500460f4402781db0b3d045611681130046002c19d82c9058e0b0c1528aff0206564c08a42c9801608b419e81130042008c164804d057a0c1ca6c804e860f194c42b42c98046564c16443058046002c02fc2c10c92017a164d60f009d08b6005811300460b2416182c1009a1d0411642c9aa62002a116c5b709921252089c0210046002c27a8817022608b491a830526c2002c116923509ea205c09081192aea0b241a0933103a64b9a164c4f518720cdc16491eb012e10c2182c4f500160b1c16085a3024241ec19b94d905930f3c1e885e50bae358487a422d867656c483d8f4a8227008401194ff00420464aba802109ea205c0898103057a04640058653061204e422091190c96369c89a85e5060a406404b85628227002c2208023058e0b042d192f90206048432382a300560c24183839529b1008601186690041017e26491ad003a54e48858492809f04540814021809e0084011800b00be0b241018113058e0b0c9408647054a127c91a822703b64664a14860d045a10a419584870ced127e42c81db09462bfa116d5111bf608b45e58bd3215a2bea205c4290816156c7078f811fc2127c7f444a3a852377caa98557075219c45a64113809e0b24010805f0046044c02684a3024a089c9a7802728520d02251c429099250f43e08339aa220bbe6918fba8227008c16081130c8e156419c42c980be008401182c9058e0bbc16142c98016194c16485330946013415e81d714ed128ea2682c8893f16cc4a942c980be0084113c4c9287a128a089c2c104420a8c0ff405f809e0084011800b00be044c16382c3054a083c113849f051e07647bb83370175089e0118113058e008416182a5041e2162089c0230016048408c81131052089c15e8f10844f1ad416041138042008c99084290016324c11382bd02060884089840b065635747b08d871fa2122c6c482c91405089e010804f0242046402f80230ca60b04113849f03a64744998449fa85230e41a042278042216202fc02326420084005855f00be0b1c16182a50c86083c2148c93020637046ae848b131a0b947368f611a42361a02fc00b0242046402f82bd1f55017e011800b05820a8c02f8ac8809f013c0108023044e0b1c24f92971a4a14022adc59111c9140621484c90656448a24fc023044e0b0c1638021009e0bbe15282a30c92002c264943d29ea128c19d81df0055089e010804f044e008c17743398852324c37a810308163f42177c42909921d0419582011a4a) (ReplayFast.packedGroup 6 0x13e2e9961910b6130c0278519883e109c1a390db0705009e00582bf059e041c013907f0bba108426181af009e18ac44e88871276071479189330a32148c7938ed1207e144a315c1af162e470c33287d70f321da4315870311ca19ec54d9081151923960e28d55259e24f2381cc170d5e19ec9f9462b962e470c33287d70ed219ec50b8e1f1445013e2fd82e90c55009e10182bf059e194c01384c3035e0f4c38188e4804f002c15f865325f204840138339246e11a402748e5913a239453a81c512bd009e09082bf25f2080c00582cf162e009c02783070e0633562ce94dd038a225644b84a511291c0e1678b17060e470c1034307860e17f643e84a510f1013e2e985fb22ce17242e5824100520e9437390f90bf9009e58b91910d16080c00582bf218e0b3c329849b08d248dc4af91c30cca1f5c3c08307060a07141748d39004e1ffc48a910306f2013a182c67b06090c1e8e186650fae1ec47b993c50cf628cc50489ed257e289a08ac10517820afc1018ab9022a130c0d789bd040f3d8c7949551040e43e47ce4115860e04145e082bf022a322432992eb025a52241a3936b1572080c00582cf0b662b241e183c9070243e4122800d0372149c7b9832b156646145318aaf266e29ba08acab9057e045426181af1e520cac49d889d038a221a08ac65309260cac4a381152309013e289804e860f2f0408282bf0406002c183870310b6130c8b980451c2d1c0e97c81210b6658642f382ef22ce1c0a183cbc119aa06bc18387ec99ab04145e08ab9057e1a2c66a888719b2227266accdb020a1a2c0908bc123222ae415f91c7156a128c7948cd51c223b3c0e29103203e3bbc05b80df0a2605645ff896099b704143458bc1057e464455c846908ce4a8c2f38ce9110e251c44e828519b6440c87c8df1001a3e6c7c98df70b7e38344c94cdb910e0ba466d4ce989360b3c5c4404f809e081c73e8de91ea63d648618f6497132ae45c44cdb8ca656743ff47c1838a336c3e04a81950226145454cdf934202145f14cdda4624afa66dcd5519090c1e5e0830699b324ec43488dd125207140a08ea699ab080caa84bc1801650445e04ccf8cfa31a24aec70712ba14b42f582c90cfa26a461b8b750b6a3132665c49d165929d653a89ca997b0804ae781b30ff9284e5098a37144a127450f4cb58cf632a65178a09142e53144c24c8b81ca10aa61ec82926ed30ee38a8cfa983f14a44f94bd38bb65144a5a4a75945a29144aa8a2513d227c453a8a10933f12744cf4105820a0b145e0921b0016130c5e58c3922e641440238915203e0d1c213837c979b19ec4d14bcba822002a5e0c32b1aa10ef61be838307de0ef2028c67d00a22aa254ec1d70ca614d470a48099366114e33e89a8859340345f641058ca60b0c16282cf001604144048a9d065230e4229927f098606bc1648bbd8376194c1e9895e8b9b31e42c48a448593177421085cd05921bb41e882e91be90b26859804b059202722e6c4210b9a572c02d837e953b002c2ed92dd28a22becabb4a5994b207cc54e4809858a06ec195894704d60b140dd810524fe0cac5c5889d10122ef25c5c94717162272404c5e12546002c16289470986466440395cb07820dfc828813d0cea053c4044bbd913a251c0dd865309f619cc2ea8b8ba30a19f402847ed8fda24ea08ac869128223744658929022a2272107ce61124e0e3447e410585860b140dd82cf1716041483f820f12be167419c4bb782823ab22cec59d29ba2e4633d892f259e1e5c3d788d3112e23e495f891e92bf0ce458b859d0cca1f5c33d87990f020c149679502860b2f946178c5f188a2db45c889a2841f075c0ef8a7d12be083a082c2c3058a06ec167810515720c142518b88820b04f4162814f03ae077c53e8105041d014651b8c6916ea0a140284b9182824ac25c5c65309260f4c16282c30376377c5c584a306092e2e55c82cf060a2e2658b86790cca1f5c33d8799146a31846338d55154d202633e8a37186e2dd4626880913512bee29a8afa9693075c0ef801695f749fc3fe4af1982a0c445f64acda5f2545253dc1cd054229de32f94b8940b194c221921b28122b22501cc69217630da4ffc941128e2d2448e4991935e30fc62b910518d126364cd899f248226a208ac2a1028204524afc13d029e04124aecb7d135e30fc62b8b3717f229d45574953987e30845fc84d918d107360e68bfc8817102c63a48e597e631d45bd89ad166a314c5558a751875216693f85ce90af36b49918e7a90ab4e7c9ef444d889a419a40bcdbd1c4e00123f6c7ed119520365768b3514c62c8c95f8b388fdb237415087bc8f83154c93b852918f11ef646588ff12822474487865d0f5314a421b92e48ec7251c47f8941123a24a44998945087613fc685470798fa2ff459d8c43156626cc62d8a7517011c0e2df81b8859302dc16446e9870e0cc421744c585ca131235ecd4b1c65135e26b86768d5f387ca7642ef85de2b22038cbf7187a01c460f46438a263722312d1670c4a192c01490288c4b459c01593230482173a300c4390622590a2e8cb1f0b6f441458a45b3888613bc08f8dda8b47110432982bb02320484986459189de421425b8b4c87a717ec1e986768ae314a448445638bae475a2b0c5dd0842569a2adc3112692088a2a0c33528e5140625b833528e6)) (q (ReplayFast.packedGroup 6 0x1e6438f82470542217c0a0867905ce319c119924303760e52123cb6f25de07cc0dd8f6308d20b1208ac0232ad2002c55a81058bf6009e5d093ea8047009c32482a5020a002c011811505720bbc14c8246860f0c1c58d865b166d0c1e32e865f187d091e15182470ca61924ace82a5098606bc49d8945110e22740e283071872016c8b943079df63c1411c8b7d03e62bb2177c00b09e24dac80895cb0786458214cc027020a002c0118115162e0ae432986492b3a0a6426181af05de594c19d880d10ae470c58b8f430cca29643eb8a890f92527c55642ef835e470c58b82cf0cca1f5c3cc965311ca0cea15cd07f20f6547c6448642822b0a8c3238653067a459424995cb07824582011c105022a008c113c1af0fd9008e01382a300460bbc1238105022a194c324959d054a31c427790110712221c49d8c17113905963038a9e8047045401181050671008e08a8105004e2f1c22b8027054609040118105178e045400586530c92567411380bb0efe059415e87032809089e0138bc7022a251c082893b00160a8c12080231572191c324865305760ae42388671110e22748db8285038a572c1d28f13052e03741134115804e194c324959d020a2c5c08a82ef060e06bc2078b17196a29d419dc67b12550c1e152864918e213bcb0c92032022179c91c82bb1b5a0e241d0849b01760a546969103060e103c7df4307881e18aa177c00b020a009c15286470c92194c5e3833b2b9608b426183bc845b0a8c63884ef05de480a08ac105004e0a6408a85fd162e06bc183840f045917f608a81050f6e190c3de8cd50bf9215e16a888a8f7b041408a8307004e0a643de895f162e2036207885a8f7b19ec5f28c2f13462a846228b6d1b76317a183cb17081e0c1a321d2e70c851ede01381152386041458b8649059e0aec183846f093619943eb878114ea0c1208ac027054609040118105178e002c32986492b3a471c08a877f0176059415e87038442037410d4115804e2f1c08282cf02291a265498fdf152d181e54a8a87155e2ac42cfc58905bd115e14c8929127653843de95ab110e07144ff422da38619943eb87d50f3208b422b8a8115121a342958aac88af071496788fa845b0cdc1168a8e866f248421c868d126e14b449a422d980e2f5c4cb8c0116ba280460c4165854a192432982c71872016c8e94105804e0a943db810503be2bfc0b293b9045a190c05b809d066d05960b28ddf020a009c15e87b708ae377c082802705720a9400587b70c92130c973860d0efe19dc28995430ce240442ced5cb06f9115e90d895c82cb009c3db832a820b009c3238558809f486c3444027804e002c160804f020a41fc0b2944e83cb28dc52189e913e2289450f8955148a28b4296843713e5059657d8bd2820b013c01381050582167c02681bb212a041c2ce8bcb109207940d687fd08ae1c0c509860702ca16244a0416597824b3c3cf87a10daa1dbc37e898d079e2034290924102ca2a640428bde901b30dca168bec8e071c0c303880d0b9a162461094d317f1203640692cf0f3e1e843b786fd131a0f3ca698461086e2f7a1e7ca95079e4edc5ed460788162fcc4d68c73166a2aac0428606901b308c63c8b9b17f51c0e5088a3f143e534c5224457962e470c3818a13120e2c24a7e8b5905aa0a8433d87410a564b3c11c87971e5a3dc434684572a811c0e58b867b101a1c0c16a832716522c34a698b248e0719ec8e186650fae1e643b4870310b64b3c552480d941228cc50b94d3145d1d069cd8c108b3b013c01381050582013408c927f187a30e40f281ad0ffa36b42ce83388c2720349188d548b3b009c1608105009a013c08c8c3d187249fc0f281ad0ffa36b40dd859d004e0b0493f804f020a013408c8c3d03ca06b43fe8c391b5a2ef4207c67b00a321f416a88c4809f009c207944f0c26103c0828027058206ec08393b9009e1d0442b8cf900a22f0242bd389224e4fb4028846118b631bc5c08c4313664a343b34741962e19ec33c8e6127124c4442b8b7318ce30ac5cb404fa7720b0402686530a6a545c0274613881e009ca27840f004e0414160859f009a06ec84a8a9d17121d0482a861328092f066208c6d093a308a309c2c9224e01445598b8118f62cec30989b2971313ec95185d512bb1c1c4ae8fa2953b103c0828107162e376484d91c30cca1f5c3b48857a02e387c9c44741953a0b02207c0270582002c08292e70c4a1d04ae48c39081e0d1c21183808e83041401382c10c4a4b9c005877f0e8230e48e94741804e04141608119009a194c0eb8a7d223118968818c82881f4b9c05d411589462e22027c5e10ca61892013c1051782002c08a802713b6013c2078741093648e40d74741857e041c42b87410986091c443893b19b22a545438aaf15322ac41888589279133660e288dd1e0a08e44a248578ca6215a60bc1c5128a14ac46e82390b763bc43d987b90f361bf4a4092ce881f009c4ed800b009e0b3c0838b172386103c0d786650fae1e643b48cb50e062396472895e8e07305c33d957927e5103e005802713b6013c8e18b17059e13bc2d98dad071200a4207849b0cca1f5c3d8862b0e0629d642d895f8cf6225a42dd1c30cca1f5c3cc81c51aaa4b3c9f247038cf631745508ccd1cca317a315d1c30cca1f5c3d88f73278a19ec519922913d9) (q (ReplayFast.packedGroup 6 0x1e6438a83a105420b2c0f685810a4e191c29f853d0a9e2b24a5041e5a622128c32c8ab523860b9c3eb87b1074219ec33c8e6125922a9a0e6d619243616cc2f3812107363ddc50241098ca6536c94e944d0ce22d240eb881080e3008c29d860500e2002c33b81090a26045619983f914161602084c22d177101c62ea929c8047008c08a8247001601c42ef82910afe17f42f48109035e07940e6893b1d920c1c0fc8b0f16362cdc59c8b07062210dc2c492e083f30a840fc852b04d6162461f8c21190a51c2135d5870e6a1db44a941f99846310463c85cd086e07e20f2c307147e07944f489f11ede0a8430341f983e614a489e41cd8e062dea084c02300e20a442fe85e90afe177c0058349048e045458b91c304d606bc0e682e70fae1f6c3c081f913b604241639587163e2c942db8976821307e41d78b1723860b9c3ea87db0f4e1f5c3c0824b05420424ac383370779042616a91c30212323449e41f9962e470c17387db03f20b1cac38bbe85cf103c33242c78cf62ca20fcd1c3162e0b5433287db0f4e07e4ac390d9126907e658b91c305aa19943ed87a712160e7449b41cda3862c5c14885fd0bd215fc2ef82c703f207344ed82ef067232ac16a88b8839b0734ac042c78cf62dc2135c11523862c5c01180710afe0a442ef800b048e1bdc1638baf05ce115c4ed84210b6a4fac2f4826b054221ba22bc45727891bde33d8a328aff177c0ed855c873b32344c28bf4858f14ac2968a3884d71f1cac3887e839b470c16a86650fb61e9c0e6958721b22dda0e6d1c316a62d7a038c247004601c42bf81cd161e2c6c59b8b2d16760b1c59a8d9504d63dbc58341cd8046091c038857f05f204548938ab9060e26f415081cd0bca4dac616893b04d633e429589410bd636d20e6cab9060e124c1ce81cc87734bdc1dc8970834b0a840f9852d227a17ac4a34071848e54049888247137a04548e1857f00460e849c48b1705aa0a8403886650bca4dac3ea81a5066d15fe4de8247022a008c2f181db269e130c0d7820329ca558c85982e90afd16d621c94ea893b14b448486790fae300c7484305886e1274a3a4247822a008cab483050dee481c2ef907f09de0a442fe893b0bd2091c38187a50f0a2c6c59b897b16722c1c59192730b691e962e685890a5626bc61f8bf90b6a315a3c2c703128a1cd4ac3878513211c0e5be8aed16fe162439a4247946e091c4f846f7860a3542357cc690cfa31ea182c0232ad2045458b92850d5e177c35982910bfa17a431586f7060a1c0c33d8b1d16522c4c4ba8ee716011c0e150867b23861c0c497852b0f8e1cd4623843b18611cd629595890f991c0e3d39587191a3192182cb17060a2cc458f8b0312ee2cbc9c08b14860b53748e182d50cca1f5c3c083048def21fc33d8a271466253c5048ee714451abe011956909464c4458b862b156a471c101813d0cf61abc33c8c668d5f470c16a86650fb61e9c3eb852903e624247fd8e7d08fa405a321c9ed0cfa27ba315c67b11a5045601181150bf617f2303ca43144a287c50987a9142117f6013800a8a9b19ec58645498cf62f9a22bc67b1412288c9028a3085cf19ec50b423d93da55ec5a841f98cf62d6a08ac02305ce04540a88ab9047a0c1c22b81f90a9215341638b0e8a9b3dbc1cec2a119f24e2433e82c918d230dc188839c8a934e9c60e41f988ae08f4183802305ce04540a887011ede073615093890926152463d8c43039a07e22a4c67d059231a43d48c368927318c33e8c7688af0be411ec1152a024c4411e83a1162e008c08a82e702a22ae49c48f6f00e319943eb87690cf22ad49f0807117ba14a492942e7822a008c349815115720b9c17c893b08ae09ac5098493133e26a2249c457058e33e41838c2d09261e942e8867d18d230dc29481f320d611dc2b642c799962c6a135c2f908ae30b42a482cf10121c0418382a104d631bc6348a030a5206ec346854d058d152640484930e2e1e943808307157217442fe826b84d619f4621426b860e17440a084ff20d65164294854904d631ea2fec2a1146e31a461b81f30a5215b4166847f20d51746a678c4c89270c1c3c089910a52242458d8b23220a2cb222bc307185a308460a899b161e301460f8c0a85f346cc5ba42e78d260454a808023022a1a4c0a88ab907422ad46ec81a4847b0b548e341a5962e19943eb9389034a4f74294823d12124fc211ec439086e26720d2cb170cca1f5c3c08679185606944848b2b1642441458c41a58a522bd2084c907162e19949e287d70faa1da43c08715077a1abc5e68769273a117c01f8781021206942e88b24834b0a840f895c505421da438f845f12120be418b87350dee115c0a082e7034a08f222bcc4f106e354a1decc0d180e265c8828c00874319e433d8b72867b19ec4bf433988722d92177c67b16d90ae633286790fae2d849f08b5482a3076c69841158046002c0828d51022a008c32986492b3a55a400585d92c32041455c81510cf6473c987946b11a60ae40a0885e85733acc0f9892c848f0c1c4f482471459045601185d92c32045202ec05d0582074c69941158046045400581051aa10a9633e8b74848f290c51289550a524d5208ac0232ad2194c2ec8115001619cc082820315724c44942867b048d0a6625288d0848f473ca3584a300a22c5c02e86650fae) (ReplayFast.packedGroup 6 0x1ebc37e81ed03de264c95f89b083df0f3c465843905424f520f6cc5919be54da090c021004642240058d290066470c09095ad0cf601444ca898f134a268c32a8984824319ec01180210406002c8448d29052a109c8ae962f075200cc09084fb240e074c1cd831d029e014419e8271077a196415081ed09360744a9684530a52355421a90a483db470c42d8a8115062a9416f8a8c83a707b433d81fd12fd048655f82488067008401180330a1a4c2c2c840338042008cb1780330bfe002c5a78b45290500ce0108023029e1104329959d0016422419991ab096e109c09083ab2a56074c229831d006607b40f78955135e25ec4d8896b135a14b424a41ef83de0cdc1c28b37160e2cd43098a62870b07bc2058485150e2ac45578385153d1216242852b047212545fc8c5702824aca24ac65d03e61624ac58d54890b31e462c81f302823ac428e8eae88172fcc6398c5318ea102c0f9838d1e5d0cde5968c6917da31346368aa903e60e3411c8f2e83df12145168a4503de272a0f6cb5716fa27c4576898116d62dfc5bd81ed14dd00ce22083ab066e0e6c33d894f12c2268c4ba82a100650e6e0a7867b04e20cf41cd83bc88a7194ca39844d29e90ef65808b1d16524ad452d439b854200cc5518a831b9e2a6a1c2c1f3071a2eda019d1c3038a00cc11c92cf25361e5a019c03318ca3fec91f8d54867b2f946228aa118be0e340a08ccd1d6909c65048a2714664ad44e141ef82824cea0e9d089001612dc19984410ca617f41388ee92a5e074c325844d00560c040f74337867a0eac33d81fd96de27b45a88b6916da2ba45348b7103db02141c681f3038a379c9de8ef6824304141e94071866e251a010c0230016048419a8021282a46e4329832b128e24ec1c2854100e207f4907918504ca07b21c2c023024200841958947282a24ec8dc8119230a0e140f6c1ed110d07f619a86050bae2e1c0fe914310c909962f2900704c90e162f280bb051e099692b809703b7447412441d994da299c5358a65087232aa090c02102422ae4b0781d90376076c8e18b8a82430994011820300420ce40a78120867320ac19c41218cf223744a08453110e232c0f981211d650996a6f894683bf10e41508e8483b30084011853502a234c40ec81df1eee1ad2010c02104ca251a19bc93b0b3640da132c02115c1083e29d89f48233002c19a86530a7618147fe96248043470c19b80210cf220c4989829880e34cd424b8cb90271008601180212372002c19a8337096e1404a419515159a19c401283290492401c137838526c50086010894700460cdc038820300422ae4005903705f2083c28683390232333c46581f30892450424c8375103e3d82107c14f1282232c150865d03e63acc09089a1133626b4300899280e3008419b8ab90046194c22085912b3a053c1078c7b18b62cec5c089b3148e07cc038420f804616440a780210ca61104ace8337110e0be429e8ccf157207cc75984530243050402f4021866e2ae401180210cf220c49888ab90cb20a6208cd1ed0272009400c8264804311042c8867900424c448e38af50756194cace81f3041e3d6a010c00b096e463401085a31b81008600584b70882194c741877f0242046424a838700420cb402d43378016008c1cd94bd04020ccc19b8339049213ec0a7956d077a115c26b8c7b18fa316c5598b3b170226cc0f981411d51135e26b853d8cfa2cb226bc457099f19f46368c6917da31341dcc38d0771115e52189e913e2291450f8a2d090a272c32e852d08724bf21dec02300160e6ca5e8333066e0ce427d956d0cf20e76a7186590cf639849c48aa718ce2dcc62594b717d50e6e0eb833321510ce6224850d08b2183481083fb1ae90cde32985d50a6a4a8c27d84490c960a8c8f3826503be34c2199c00b0ca6110425b8e8302420464a97857280e305047594023804601c419b85ff0bf90c165b38b7516c62dec1998b7f060a2d5a19bc32b0046157c4a3867d2c910cce4f88b810b362dea165c67929960a6633d91c726224e24630957b17d509ae26b867283f30a6446941e58946470c55a867929960b9c33d8e612622405c3eb8b73189614aca7c4115ab9e4982038c0230016510c038811503ca008c165826b03f107b60f6889c8597079408a82cb05df501449d889d128e07b44a242cb8046053c08a81e5001601c43298533282a536c1238707014a192c17f90290586130c0d782eb0fa6114a0f2c071022a008c0f2826b238639840d786792996491c33d9389202e318421b8caa84d7002c329853329b6091ca728e14848f536c2be422d8c8e36c20f2c1e500465054a6d80a50a66053c8e180710ca6130c0d793871d9e3844737815b2bb1079608a91c300e2079433c94cb248e300c4a186650fae1f543cc8939259e071434441e5822a470c03886792626491c6018943143a28f42da8caa822b002c03880230ca614ec30296250212144c21681150bee45d49929260822b090493f90a88213181429d811480e3008c03885ff00162e8431682e9169e4c84ad883330b0101c60f28071004604240fcc93b128e221c44e918503db166c0e28285099e0a920f2c023001607942ff8ba10c5a0ba45a795b106664e3a0f2c02300e2002c08481cd03ca17a433b851325ce0ccc1679311094619640f285e9156a470c17387d70faa)))) (q (q (ReplayFast.packedGroup 6 0x52ec0d78071240e0b2a084d647023102e601080230ca617649ac40718042008c279956d00a30144011802100e202e4279800b2546179c5d085ff199252aa05cc0510c0a14ec2bd86050cee194c5059175264901c602880210a66008c329800b048e536c70a81d704b10146010802300a202e4084803300e2089a08ccc1518c631b461b8af107150426028802100462eec6a840b980a2008401184f325462f2c9e185d50066501405c89410b1e251a05cd40505f204242b2810927120c1c893867d18f602e46214109860e2cb46348c1518da30dc05cc43703490146010802300a204245dd91c300662c5c08c81af05ce1f5c3cc81210172074416a82c725a2222a05ccb1723860b9c3eb87990cf602e2090c1af162e0cda08cc02100e2008a084c0510042008c27992a31572179c2de8b1700e206bc33c829881732c5c44b892b1aaa0bfa038c11f2435014601093c3004613cc95185d500662f2c1d08679248e19ec58b91c3186a2cac6098c6718d610dc24e4033ab42143442a402380a20084329802311d213e48968d2b22ca0bba011c02300662404010802300a2042405c8033023201c40904143943e30742cd8c24824302e49c482c9092607242e841199b26050a019c02100a2008c08480b9001604840198ab91c3209fa019c1190066177c14881bf03b22fe45838bf302a22fea0ecc9291276072616f8944837f0a442ef8b0f183a308461181518e6a17a40134033823200cc0a88bf9160e2f8c5fe8bdb17f62fbc2f581de82a3124c494815105be449a0a8cb0f184a30841dc8c228243002c08f84f7108e364c3b141098016042402888ff00a2008401185d923aa0544005810515720be408c85d10242124c18886af0bb247549b787970f3e1c543b78821035e46342cb82cf19f6232a090c0510042008c2ec91d50016041460a867d184904664f489f11422287c5168a3f0242290a011c051004206fc08c80230392272c5438a95153e2ac4a968aab08720e34188947508be166c2c4876715662abc83794448393008c08c8021037e0144005865305de083c22b8033128a07245fc8b0717c62f6c5f98bef1aaa19741508439214907264a2823912520e340e48b3518e63074150852d0cba10e496541c999ba1f02011c05117963cc40288bcb128e002c0288021037e04645e580230a6605943298247290e07243058245206e0a14152867d17da3134636838d04723dac30c92951ef507261228f3103b231f45fe8b810392316a0ecc2f90ba219f45f68c6d03930e3411c8f7e80471c0422b8f3105f217442678c7d184a31ec0118bfc8233194c1e98021037e01440058ddf021207243804109823204220e4cab911ba174424982a1271210e4164831112821974b2141bf823e13dc9e1822e80a3008402881bf11d237620dfc02100a223a4988823d0ca6008402884f922ca44b44748d2b075e002c0fe91c703b23984199852b054219648e183491d223a643eb87d5038a07240df87990f62242438a8635244e571421e867b153507668e386591cc20ccc8e181d9038a3a6211ec02100a244b44748ab483fb4dec3298d2b225a13e408f921703fa11c48cb83c9088e0bac0bc420f8bfe05949718ba10dfe18b417482c283df012c13141d1918e0b5443f40518cf60954028411980160cd48dc820f0232112c1d241438016047ca4684f723aa042490985e682135894084851280a3050c01081ef0572470c0288a0d059e074474e8bbf0cf60a0a0e8c67b03a1074e2ef86b083a3008415c8051141a0b3c00581432ca6470c0f7892b047a074429481d319f6169438b85e90f32009c6aa952c83a7074c5ad423d8cb20b9c11e82ff18761f52028c1432ca6470c0f78b17035e0b9c3eb876904e20b5402888c1118e22fc26c88bc84e32c5c8e1867b04e224aa19bc67b00a232a215cc1ef0286471c20782b926210a0e593865505050ae615c83338cf220c215cc6590b160b9c3ea8715156a0ae467d867b05ff303c4c28be6857319642c582b8847b196411e8b5a85072c344c28b0084e324144c288f883df050c010811f09ee47540f785df045f07f48cb81532882012c40e41fd86524be20f7c00b23aa13dc08f884703de17640f241ef8b162c5c33c8aef05ce1f5c3cc91c7113619ec55a92a718cd07b65478a8b15222a242b84143801600843298143270614cc9e18bcb15fa091c8e1864b05fe3f2c16781650bd219e44188e910fae1ec446d81fd0cf639845f592c51895059633b944b27ce15e20a1c0210172050c01093c30cf22f2c1ce414380424f0c005834902a21a4c0b281ed03de19e4418814303fb19ec553414395ea19ec6258b2b107e20f40f982d50872164c32a85d51d221f5c3ed87690f022424379882109b642040fe852f0a6200fc0dd81430d0608bc11886970506019a0fec5d50a6a10e426a84db071221620f7c02127861a4c9c441ed8d260e820e9c4ab11a5059634991c6824314a421c935280672d5c5be8b6316d62dec2cf8b7e804714b421c838d0cba4bf2010c021004658bc329803308921434829930b001642244ed8d29211a159c64f403380460084b1780330bfe002c8448b4f298500ce00580210046422414a8ec90042008c84482950016109c8ae80331a52080cb1783a909f6481c0e9812108ae250449d852902ca1f040e287970f42) (ReplayFast.packedGroup 6 0x98c15481e505da099c0ef9007298e0a62133c4f723aa099c162c2d902f5079611391c302fa098c15482df03be02ec162821b2372079216fc19924f6024c33892b705b305fc07a8152858b198400a85d924f609cc05d867707f2172431f911122890aa613182a9051e19dc28780ba8553470c0be84f304c619dc28780bb24f64774049866d12ae05da10dc661002a077c10191c705ba086a14cd1c305310a0e8e382030506424410d42998cc219e49898c030531098e33082272386005416e826283bf470c0be81df0bbe49ec0fecfd72b05077e0ef91c302fa180c330801505b23f5a0efd1c30cc2005434982a9058a077c17081c71721077e45981fd03bd0b16349822705520914330801505de0b14985946305bd0bbe1138661002a1a4c15482452c5e0ea416fc67b29662a845f28c4518be333496042d9969e06648a24207838e19eca8682d925da2ca4103849b24720b7a0fec1fd0cf64b4455e8797234e08e494d42e185aa51e433d949114650aa68e1817d0cc2005433b850f017606648868d2c841f0b74696417d841e471c107817d05520b840e386790cf64c440fad54f285e2dcca868c6b0e121dd42ec871d18ce181429d81f485c3083c1774247895a08f2107c17d1dd208cc3308015041e091c0ef82d50cf627b4ac185e90bf628cc29582e0848f089c9e2820f8cc200540be8ee92b9e083a0bec24702fa0bbc8e38661038e19e433d95d926222fac5b98aa7040e1eb4868849b062205049c4923918950bbe33080152c7d05f612382ef02fa0b54a3c81cb292219ec3ba8a33073e28c20bec1c70cf654349768775055e1c3c389879d0df61f742a785270c6218dc332849b05fe0c14985817d0a1a48e41cf874082fb4c2c27e87bb18922dc4594817d134d0c161738be7134a1ff404282331b890bfe16c839f15450bbe330801503be198400a824703fa071433d8abd159e25bc55b808505de2b741cf88b304725262177cd5518761e5a173cb291786319216fc741285e2c2216cca5b285e2a9216ac29b053a2762165ca49149629545278a4d058f0a8429482c08587072c5e142a9844e2ad2123c227278a2ad41138661002a091c33d8aa129662f944d182a9199a0b0a123c2270cc200542fd85d3194219ec55094b317ca268c042839f164a32f41238c5c858b4ab48a3867b18be2c9462e8c45185e0aa414d852d22f10b0e04291628583128421b8cf285774db481f8cba857324bc2528918855352cc56d93d116490a9618885548507080c11041b38366172a138cc992645098e5e28f148117031404541b9809206e212cc64516f258220ebc1d72435095671d8e4d043a33da123c1f31ba508f6085863326521992107c2911c5e2524107422f8a5a3892113d4490655085606e8272841f0b747df42098cf6296a103c6591eda4f8a0fec67b14a5077e33d89d283b349c416a82d7113d075ea058dac83a30a9caa441cd89de41620e4c67b0cf24c441698ade837f03f432541b984920e520d2c6791069068e330801482fb05048384151a3b20e0a0a1c3090702040a090d0210611047e27891a48237194c8c14119912a2272084d3bb0a8902e6494838d11fd01fe264943d19263eea02bcf890921014633c8bea8047182c57c4021a5a64b3a00ac02300a20054285882b0a1a008447493df001619dc19a860c802b01440118f6f002a008402888e90046194c05c800b27720cbc0e684c3035e015c194807f1b4e042456386751c0a066412a8bff23860bba03fc00b065e194c03f86490c8e3ddca578199272e02ea03fd3b90652002c1978653058601fc02d8e05070d01fe084860b01760baca8340578042008c00a800b017201449dc88e9039a06bc2618245065e0d241d7865328de015c37f8cd70576192c0dc81090c1615dc03f80bb0232138c8304119827a13cc26584e905d205b46f781192386221c559859b1555046674b8fdd1fc6482c7f541098cee143c03fc4df1965015e00582c51eee52bc04c8e0503320f441cb80ba802b01440118f6f0172008402888e900460aa49dc813d157201fc82a9297002a047c15f84c3035e18947dd8f631b16085416c401591d24ee455c80571872002c1a484f325460ebc26586532436130c0d78e6f02323e0c7b18e971fc63df40d180eb021247147ee8015023600b426f9182823705f41e6837c82133fac33b81cf24163f7203fc6530042008c02888e90172002c9dc8ab9027a13cc95182a900fe047c26181af1e52046412281090c920aecace8fbb1ec6082416c411987861672084c02105820144474802327722ae405c813d00fe047c26181af023609147c181190c8a04246db4119859e3ca408f8653241a56740b682071c22094425d4109840606e203fc8e927722ae427992a3075e132c0aa82c524363a3482184c3035e015c7b18f831e5201fc0d181090a1e04647f183c909c205f208cce6f007a3a5c07582a9002a3f741a382f325261adc087401585f6005467241098c9219dc90e950e81730144011865325d501c630480ba80a3008c0108051017200cc02880b900e2008401184f3297606bc08c9207060a0484084814302a231f463b8b3b14f6310a0a8c59b1275042608c8021004613cc02880b9297606bc0389207021104864f48a11147e289450f8a4505420c4453b411980a2470c010802309e6)) (q (ReplayFast.packedGroup 6 0x2ec020801707a1001e2638006802f045c0138169002d01060d89436802f009c03f8651023a158c08b819901762c5c27c91a503c23a443eb813d05d6475422a83af0cc202640b783c908e211cc00b8435098e06741a480ef0cea0ffc0908e610a563a6402087c905561fe2090ce1b1c2503be013811700fe047427c91d50ca20f242b191a5048a0bac6828e6080833a443eb87b10f3214ac74c8635244e1f2402080ef08660bdc17a8fa8822f009c03f8651023a158c27c91a50a8e07c410391ab020604848dc94f1017632cc74880950fae05c43d88107022e054cad08459071217a4a7988b303a21a4432c8a5e824311048d591d523de04840d58153022e05c2090c4f902f632cc1e6931b024107c608e802700fe158c32881e109f24694330854705ba0bc414b809502e2045c5e2826483c319840fc82b9023244bca1941ab89f2500a0afd559252101fe013811d00fe06ac2f2905f03c206640af41e189f2179482f9005013649140bd80f502a610b433a88388357078417681aa83c34bd485b81e0835713e42f2809b248a05ec07a81aa80ff009c08e84f90cc2151c0f182dd00fe19cc5e28c9c80ff1984013807f05ba151c0f1811d0332177419981f1017646e414141f18cc20b74a7b41d191661a448748a6c835b04e407e81f080ff198403f914482a3143c3c9407f804e047427c82e900fe32dc339407f85d2009c08e84f90cc2151c33685d70bba47a404a906101ba03940b880f502a601fc094801b07a20a9c27084e302a2260c9d581d082a319842619501035a054433b4207a216127a0f8d1b90899057e0af80ba835b3a443eb81ad0d2258fa0d6cb170cc212ec10382ca8357555c094801b2ac50476013854703e205f40db81bb1a9e082432884f723aa09a42ec8265093611b408e81e7035a06ac7a584a284cb13dc7488e990fae22cc9bc81072436465a104c66102fa06ec0f8963f0cf219ec02893890fce2dca0fbc029270907c6013854702fa06dc14888010bbe0a44671902a836f078c0be40278346009a0afc5d700e20e6208ac15f05c5009e0ec91c30cc2005401381b70ca213d465281b7022a009c0f8907f0cf219ec98894e9154d07c60db802720fe58fa0dbc115036e07c40fb867b285e285c14d86590a5656fc11e870f0e121e74ab0868c83ef50bc9be41f1836e04549f8854d0a561984085823d0ad2277a0dbc1b7004e045429585b12caa196433d963f15a22af48d382c103ee2b520dbc115036e07c4104942f28f107c6a48867b2a1906de08a852b004e151cb2a86592c7e19ec5298ad1157a08e48d382c115aa422465f85e92966008208ac027022a17948eb8115036e07c40138e610cf630444d38b710b5230cc0fbd0892c5e09920f8c027173a092c1d786610cf219ec98895d927124c4c41e8b73047a042cab78c030e121c44415906f0e2a1b546258a3508721b4c0a089f915ca07c40c284d50fde0c4c1f290a2836f04540db88b283db3d5404b8a28836f58fc5ce8026822b04540db8e610ac6009a0dbc02720fe04560db81ed004e1984730867b2bb24e242eb823d058604543b941edac7e06de01385dd03ee099c0db863d039619ec1dd82e6836f009c2a3826b0cb206dc13d85fb197e42241cf94fd047a199453281ed0fad09ee14d86590bba1a440e5867b0fae1dd433285fb197e42241dd94a716b106de0db802684d7009c2fd8cbf21122c2411e854c84cf009c45996550cb217ec65f9089073e19ec5688abd15aa0b1c56e41f786324fc414d81f712ce072c15241f786324fc414d8659004e19ec4ca896112fe0c140e581f7279a421a0fac72b2291009e2a38661002a009a0b1c6d502c5009e8e1802703ea014633d805083eb07d401382ef0376099c14d82d30eea1524135867b25da2fa2135c5f92b06078a133c027064d07d6013867b159d009e8e181d904d60bbc0dd80270cf619e40f18267262207d48e3426783c606ec33d827b0d660cac133829b27a24bb4387879d0aaa0c3408189010651099e593930b04ce54349768b28865754343ba427b8bbe19ec13d832b27a21c3c3ce855506222404607432b87762c9a194c32b18c909ee33d85290eea18ec14d8b0d0216156a118c29d15d5009e17781bb0cf62adcb1f81e313a6009c4808adc804f1964294924303e609ec3cb879d04621e8c3ed93fd0ada19942f4835b004e040a135d1c306320ca418c82ef03764fc414d826b054b4bb433d89a684d70bbc0dd8319054a4fc414d87750ca209aa195c10503c509ae33d95d9134a174c2fd930b1ba209ac13342a5854a0ca61698852854b0bbc0dd832927e20a6c9e892ed0e1e26643ce82a486530bbc0dd93f105361dd433d95d9073e269218cc67b12dd06e60dc9562860f0c4423142c38cc619e49888aa70586319a182c975134a4bfc4b042ff839602146ea42ef881e05f2170c58919190b7e277956a85b30b44aa74299888a1c62133c5f91581098e06787288437072c9a341e580924aba0afc10b02bd077e1b4831882fb089c8e1817d04c6086c17681df03ca0b6413382e90cea05547de8ee1200e004c0c283d91f720a6428d819308ea366c28342d985d20a3c33a8155099602ec00983d91f7a3b847dc81850a3636740c9421b83ca098c8e1817d0cc2005410d860b05ba165a154c01505b9079611391c302fa) (q (ReplayFast.packedGroup 6 0x1a473c805503161e542514069810e3d047a283df093202f405b84911dae036c2f88d3b1e6600bc23680690d3e1d94255d6831e8d11b62368d3a811734ec0178f33010e3d041ef84990766022c8be824b049e580c93f8f2c89235adc24844a38eb61286208849f876e3cea248cf45030a01ec0438f4107be126405e880b0f2a52c43ad84cb08220ebc1d9849086d70dac7a3449d9c7e125c79f4499810e3d047a383611e7512468078f3e8847057485a957c87d73d0479e834b1e75021e07280d901be3ccc6f28d3b010e36fc85c408781be34ec1f5808687db0d747a343eb9e760a161b48f46810f021c7a480e31dae0f9c34d86df01c63b5c06c8de5017a0a141f58e3e850b0a1406f83ed08460e0c248449782aa056475580f51005124607280df092112566d08f2c8847037c072849105fa1a7438280871e92037c06c8de501ca3ccc2118d2522123ffc79643ed8d2e1a8c06f8d3b01b237940728f331e7e349479d83b523f24dcc01c824b049e151c77a955f1e590a1605e80e501b237940718ed701be021c7a483e707da38fc14283750923349443943ed8d361b7c1f5c15d031d0f9e0c286751e890a1679e869b0dbe1a5435f80871e92038c76b80d91bca02f414283e305063cfc1f38475091239e46d281331d5603a485e880287cf07ec8c98eaa850b1a5439c828508ea19d47a28313050f431c73c4285a3523cea043c0df1a7603646f2802f017a021c9798067010e3cf41f582871e8a0394799827901be34ec02980d91bca01ec0718ed7017a1a54248879503023aaa043c0871e860a1c7a28f3b01ca3ccc13c80df1a76014c06c8de5005e038c76b80b7090e0dd4926833f204a40cc2af82f309963cfc1f383b5087e0e3c755874f0ea212443c786a9217217d414291f8850f3cec0728f3301be34ec02980d91bca038c76b83ed030a432487691fd1e8d021e79d80e51e6609e406f8d3b00a603646f2802f00f6038c76b80bd06ce56ec34a80871e8a0fb40c28794810f02f407280df01b237940718ed71e7634ec01783672b760a1c34b86a31e66124475581591d6e368c04386b91e7e3cb41258e3f20aa01342e385bf0aae2122248c6970d461a5479d80e51e6609e406f8d3b00a603646f2802f00f6038c76b80bd09221e540c18e7901f6124c1da8f3f09c2427a249c08902aa052a248c3eb07ce3cf479f931f2b72108c9309234850f1a743828f3304f23bd41299603050d1216755968f1cf111ce2448e7888db36fc7994007800e5002231d0890981082e71d8cf70416390222fd3411b6d01c6038860c88af13e43278ca488a7154c3b7957e889b078c64d444b85d2278a21ec2f7076a1b5ca64808888670fcc05d421b8876086a0fcc1f90d79104e3088412885b0a7415089cc88174a2445d43c1a6a243f21dec4f728350ee61dc800b15850ee657983c31746102c5d485db085a29c45a083c1077a2e9480485e90bf6080c94589f7174e07cc296823907724d342b5822b1a6d102e2168a7107820ef42058ba4885b0f0c5d1842d087a2ea4148900908663f5a21ec3bd174a10b45d3852d16820f042f589f70b1e1692219c5e30c5e4a2c7d6442d87862e8c2f18b4105360f041de8ba513ee33ec38b870b0e3e0abc8c781bb0466201c136828f00e1102e4fb83e98b1e0a140f990f127c50f0e2a38102877b040cb148a7113ee0f0c5d483e91756002c5618669059e0a141de8605174e0ee45a043e987863a3a1e7c53b1ba240cc2bc43c1878227da1e1d29f02050f061688af2877b35e408143b9838632c21d0cd8f00cd084e1d083a91af6084c69f43a9845608447ac43a19f2e355c10c8f34873b002c16e406d818e01b21cdc39b26ee14dc29a93a907010e6e9fc939e8733016404083e30e7905fe0bf817b01ea57321caca8f27de2b4a1c2d37107010d1e1888d03037609fcac18ee91c5e100c2f482330106526c41783be867b446c19f433783960a7409f955928624ffc3904335913a08e446e432f80964eec77c935886570edc80a850886530f6c1d89046864f0d2c40d43198e561fca189c6bf0e7211fc1f48d4d08090c1601a80672c62031c76c42e7878253ea165d5cf0ffd0b1e3118614858707cc4b242c195ee214a15cc4c113f50a4e2ef90b300f20a4c13942ab8fbe0bc2152cc1b11390a0e79e83e91e8909ee40f894684d7205c656834b1b723a8c6dc8dc31c4109a6841896284cf0bb412842658c8a320453e4251a7964d8a116c4f10f0d086e27f8dc68147227447f8127213a028c8bd8868842f176c210960f225a51f46ef83312969016e3278421282a583c9bb952924221914414805b250d08261288f6883d34fd40f442078c3e2b8a0e2c9d11382071452841f9800a352c1298e4283e319f474041e190ea0c4443b4121824221ac0e3888883a3502c6d541ad861a365c6e541ab842e31bcac78bd482bf4a641ca41218396524a08ec1e305dd045e11c821b286103beb1992a880ff198400a8007a386076400340418a1e559a003c027023a13e403f8651194a001a00bc4f902be05e2003c027022e066403f8651023a158c2a380bb000e483c81081ad2269001e01381170332047405d813d000e2b1ca6b80410cee0ff41e88027013205bc0b4822d0af1001e0138117023a01fc32885470cc213e48d282eb0ac607840038e050332) (ReplayFast.packedGroup 6 0x1346d3918305e6151c9ba41f5816e32ec6f280871e820edc6708f3301b634ec00180d10f861a84395942b03f604de265813681a30004036c649194e092c127806c8007021c7a084751e76034469d96310d2a1ce435f8f851e7a121c2478f43000639e209bc7f31e7d034679d84750002021c7a080bd01a6036c0688de51dae3cf4243848f1e8639e428f8183084638fc09b86a50d4e1b0c36f8da50f963aac0aa91e6826f021c7a08ee302aa05640968eaa81a33cec0698de50076021c7a083b708ea3e1439d874b0d4604da036d5e71e59002669d84991e0e01b46f280d71a49000e0688ed7030611d424c80871e8202f43e780030011034623a8001093202dc65d8de51e0e1a5435f80d11cf23694755819923cd0346000806981fa04e2010c48701a23cf2004c51f21de56ea000cf3b00123d0c0348d3b0002379406a8ed7010e3d0428f80d71e661264182869b0d3e1b7c3b2846d015e1fa2000c0fb016e000476b8ce11e6601a469d80091e8612640438f411e0e441c34f824b04a6093c3b28ef51e5a437c82a8f490b8a00841ed8f3e805f329c33940019e7601a469d80091e8600bc24c95bb0d3e1d9434b86a3010e3d0428f8001076e3b8c1948cf50939063624b8e3e80d300247a180010932021c7a080bd01a6036c6f28ed70a3e3cec1db806902aa05740ac8e3f1d56125c3458f3f09960f6c0fa87f280d3034c6f280871e823cec1db80091e86036c76b851f01ba3ccc24c80bd1dc61aa43b28069083104de0698de501b63b5c67a8e3f017a02240c6815502b2132c098c68b1d55002600080871e8202f40048f3d0262379409b80dd1e663cec1db8f470c3a0c9c3af90dd0a1219d41a141378262002409b8f3c843b11d47c241379bca34ec0438f41093202f40c5875f026e3cea0c6c0bd19ea0224672849c826f0f741db93668263126406980d71a763ccc24880871e82000400480d71e661a543a48f470cea3d241a1910081a311d424487e31cf100e606980d71e66021c7a084991e8e0e0430e80c311dd00260008499010e3d042438f3b1e8e00246f280d301ae34ec6928f3323fa187434e81310f563cfcae5855f0b5601fc2d740099e8e3cec24c80871e8202f41db80091e66037469d80d1011600e47a4408b87c2104a01cc675000100260008f3b010e3d041db8ca7016e3d1c24382810c3a1d4c1bc8d3b1a4a0084289813107c23cfc7a495cb09ba4762000c0871e8202dc7a283df0002146c76b80db1976038469d8de51e660024010c499010e3d0405e8f47095a18749314009800202dc0438f411e8a146c76b8cbb093e3792000cf4500123cf40008de500723b5c06d80e10042022c79f402181b634ec01780e11e6600840438f4107be126405e80fb082245f43ae96030d461f0c125824f092903ee043849f1e8100e603d8059010e3d041ef8499017a061401c82630e7a062c69d80dd00d23cca01cc021010e3d041ef849901f634ec06e8f3304ea3cb4236875f0eba43743a586a300723cfc17d83b3237e1b5c1c7847f1d56132c84f8e788073021c7a0849f00723bd40d4813681f7021c7a083df093202f40c5875f094103460c5875e80433d240108f3301ba34ec0708ed700b212640438f4101a2063475280fb0ebd06360438f4107be126405e85ed06563cea0c5c49901f743b478340d19dae3d2403d80871e82126413180ad8c223d1a010c07b00b2021c7a083df093202f413c861701a2098c3ae875b1dae1a8c3ca8f0f01b6062c7558d3b1cf200bc07d849f092500060048f3d00b23d1424c80871e82035c06a8f331dae000479f808100423d2413c861704c5008679f82fb01aa3b5c06b8f3301a634ec02c80871e823d1424c85e91e760f7c01a8329076245f43af875d1e0608a410e87310e9609d418b80210d8901a630e8f468003035476b818501ae3ccc02c80871e820f7c24c80bd00021a5434f90ed0e721d9489d80690822034479682f3075e44247a4400181ae3ccc0438f4107be126400084aa80d312640438f4101ae3ccc0688f4907be02f420883af2632105c30780d51dae06140698d3b016e329c3e2855f0fee3cb47ec878d0a0a132c181864a8003035476b80d31a76021c7a08499017a000406b8f33016e329c13c82751e923cb42e2806926460e9a034c0d71e6609d479682791e92034c69d8087031a3d02004c0871e823d141ef800900d23cfc17e80ad1bca034c06b8d3b1e6609e413a846d1e923cb43af910921da063604b8da11e76580c0c640ad9e8a021c7a083df093202b435286a921da1d942368f3301ba12ea056cf45001201a479f82fd015a34ec06e80db1e663b5c13c82751e923cb488485c5075e413401c8cf509e23bd471f960b0352515a056c0691e7e02b40438f4107be126405e84a30d2a1a7c3c4876508220ebc80784cb0a09128e24c8f0680d3021c7a083df093201a43af875d21da1d2c35184a31e66035c06e8de509773c1c69d44a3810e3d042518de51e761fcc77184cb099a05540a78eaa895b36fc76244a38932034c69d84919f863d1a034c499010e3d0405e84110766379406b84ab1e6500260438f411e8a0f7c24c80691bca034c06b80d51e6612ac69d8ed7010e3d0424c80bd0003014c3af875b21da0024000806688db126404384ab1e8101a60438f411e8a0f7c24c80bd00f6))))) (q (q (q (ReplayFast.packedGroup 6 0x48c28f8ed701c237940778f3a83eb0464220800f104907a66d28de11d55048e0078f4301f63d041a980a111cd04660078f4301f63d041a980a102320ee207cc51529aa3d12077cf8500760edc07740a1801e03ec05080f8823311ec14340f99e863d0479d838724720df48078f3f076223e428f85151dae3d141fe8513198e408a050cf47001e3d0c07d8f41194e13d438c91ab10962eb453e8f3b070e406c00a80f91d1604640508ef520a206a47998f2d0c3a093c6f281e51dae46948bf40a18a965374152400f81f63d0422a800108ce3cec05084b702460ebc0078193a1b634ea007c00f194e032c01a96310d2e1a7c397876525520c5418d8f3d05e63d1c045854b1e923bd47e08da6814303ec7a08193075e028426241b5a0663cfa0c9c0fb1e823cec0078455000255cc69d80352c621a5c39783c30635003e000834b06c63cf40078d3a81433cec00083b701423792091c1231e7603ec7a08001096e23d448983b7081a379448d80a18d0e01249b680a0824703ec7a08475024612f41458f3b00020edc6f2868700921a0476b815502da3aac0c9901f1a75064e0c080cf2c621a6c36f85230321048e79d80fb1e82115400081231e7a003c8198d3b1e7e0d8c01a818dac620ec417b818c82473cec23480fb1e820d2c091418d9daa1a5a091c00111be131c26283b71bca012464a80a081f7000407d812308565494ab24123831a3cfc0da819324723d0c79d80fb0246406c0f481f51bca0ed447c84a511fd07d607d818d1e7e064c91c81b5024607a47a18001009205d4340922b08d6364c217946707e2395473c41e9a84a24420dac3491e760bdc22a84751ae605d46f2803b076a0c5439687370e721a7c8df8f071e7a0ddc69d41239e86406c0008f471bbe1a4c930842f02460fcc1f88f4508ee3cf20c9cf3b031a3cfc17b80fb08aa37c425e8d3b1e8e077c77a81b51bbe064a0dacf3f194e470c47f8945076a0e346f28929104e143c19741939e8e1a4c9308ab8831b03ec00083ef085e063434993a8831b06347a18df11a76115479d80fb00020fbc2158f4706ea3cf417a81df1dea10bc1cd84bd08d2119c01480152816364c0f4418d81f600041f7842b08aa126c91c83a5201e0bcc79e849b06920e0c8818ed70dd64c247a2418b8aa212ca07dc0fb1e7a04ae1f88101800202ea07dc0fb05323d0c22a81011dae3cec38c9239069a0bd422086eb02563d1420d8512826f3694755410181f60402098d13f1e0d04067a18f3b0e3248e422090251bc2431c7a28eab1cf211e48a88eb881f70ebc22a8df11a763cec01a810101f63cf497992a90e6e1a7c78380671bca032484b8f3281f70dd41f880fa82033cec6f88d3b1dae0a14080412ba3163cf41a683b908ee40947a24123922e161448e4101818e040401a80670d2a1a5c35f872f25520c5479e82f300220fc419f847509161f3c73c4101806a0d241ba80671e7a1a5c39792a881f741fc99340f9824e048c07c846a81ef010c03640e1809205bc005904a81b70ecc72840d3818a49f404440d182aa408a043c13b1cf101b6000901e80d30edc3fa4009800246d479d8eab1c7e44547a2800306f60de47a08f3d0276055c23a8f850e7e1b7c0c9400380f200060048de501a634ec06b8f3300063d140348ed7030a021c7a0851b093202f40368f2d0002097cb0196ae80db061428d83df2d5a3f62000c0d1000100260018f4500d23b5c0438f410a360f7c24c80bd01f610443b086df032601b471f80691dae00240aa8159026101b60438f4100063d140348ed70a360f7c24c80bd02ba0402034c001016e32ec0708de51e6601b403440d1836a0902034c0690d4a02dc65d8de5010e3d048f18f3a80d302dc65d8de501b6062c69d40098006000432480871e82132c00480691d56139c33884f101a237940ac815b1dae38fc06d80e11e6603dc02696031dea09cc79d8253076e26ea07bc001099600240348eab01a237940ad8e3f00061fec0aa8647194e4e1a068c00300021924265806909ce13c433887fb09da3aac004815501aa3b5c0ab8e3f01ee01248c8812b057a3ddc15183a3037101a6004815523ce0002004c0091bca01a476b80e11e66036c69d849901a21f82080cf3b076e5344771406980063d140438f410326000c7a28185010e3d0428d83df1b3900e63c485048013000403480871e82000c7a280d51dae146c06980bd1cf21f2c36e90ed0011000e0008499000607d476b82631e760c0c69d8035221e000ca15818d1bca07d476b81011d56055c71f8049000203dc79d8303007212640438d3b060a1a5439582811e82132c3f98f3f05fa3ddc09141019e76126404381f5060634ec18286950e560a040008f41020205344018136831b3cec24c808703ea0c0c69d83050d2a1cac1408ed700023d040ac818d1d563cfc080814d0657132c3f94303850207d476b800101a63794181815923ce3aaa181cf3b010e3d040698de5076e0374799849906050a0679d8499010e3d040aa828101ba034c7998de5076e0c0e77186a90eca3e2c33a8f488503055479d8001000607d476b8263093209d68ed8d3a84c7060c8098e78831b05740c642298cd2130a0facf3b016e33847998cbb1bca036c69d80010c9212640438f41017a329c1db81f51d563b04883815b0496094c71f8ef501ee) (ReplayFast.packedGroup 6 0x7bc79e835b08ee003c71f82ef1e7611740c58eb883d339e40e0d08f1dad00be1e483c7005d06c60e594e6809300040d84045800205bc0228f41026e37947a181c103d205a476b8f3b019e14540c281910dc21d941c4800106be3a9402480ba83d3070409b8de5071201147a081b51e8614540078e3f12923cec74f845d1329070609b8de5071201147a081b51e8614541ef800f1c7e05544a483af1e7600fc22e835f038210443af87310ef60c6c01384b4838301147a08155071206d406790231dad06d669d80cb015904de09b81679dae003c71f815d008a004209bc389036a059c7a280011a763d0c09b8eab241e07ea09bc0bf001e38fc0ad813680070ddc00141b59e86003c71f8f3b1e8e1174811901b2336470c48741679a7602fc05640d39e86003c71f8001078a3bf4807922301a60ddc79d8f471bbe34ec22e80c91e6607bc77a8d270a962862069c3c507ee10aa062cde32c8902c61fb800106ea40cc0c786c10d463fd476b8167085502b67a18f3f001e38fc69d803101623d041b6851500ce1a5439c8f3b08ba3ae40568f3c80933cfc1fd804881633d0c0078e3f1a7600c400083ef016210ac1a480670d2a1afcac88e7907de00048d840b1994e0b9a044c36700f711744704069a27e019a008c0891e82020c79d801106920d2c1af8f3d1e8606d481983d105c900467a08f3b1dc61a9435d90dd1d8234ec0078e3f006e02c47a1801108aa116c034810f00f63cf41bc81b5098101ee77186a50e62437435083b700f6016406982f51f0a142418b867f0cb607042c1829f21c901a60078e3f01d603b473c8eab24a2493c10e8f3c80233b8c35286bb018a00dc0348011022102c677186a50d76031422e9181002201a2044cf41018a003c71f803701123d0c79d835f08ba3b8c03486a5002202c2044c60f1e82003c71f8037011206d40f48f3c81a70f7406941b5890e3d140c786c10d463b8c79d4089836a183c7a080c5001e38fc01b808303ea3cf41bc90331e7e0ecc1ed80890d421aa43958765082a0de48198f3f1e823cec1e887f3099653547a284ff11e907d63078f41001e38fc01b81e987ba3cec069c3b70696034a0dacf411a763b0479d418f801e38fc23a848b2c9e39e20bac3431e8d05160078e3f1d56056c69d80bf0062014c076807d00023cec76086b91e823d0c6cf8f3d25e60bd43f08f070d2a1b2c33f819d02ea051411a82411e5905d6000818902df06c47a2416d801e38fcabe86c10d4633d41da8f3a819b0fbc00080cd02da34ea066c16f1e7a003c71f806302ea1a5434d87390dbe03340aa815d1bca205427092f31e8a0c4c8f68e78819b0fbc0008f3b085e3d1c6cc8f490c460f9c0664175818e003c71f80311e7a0fb4033416f801e38fc0b78d3b0062031c0ba86dd21da4bcc033417582de34ec063800f1c7e3aac0c090ea82df0fbc000816d86f610aa0b3c00f1c7e0ebc1e28cf51bc903360668f32826f1ae479d40cd819a063a099ceb928be4602092c47508fe493c73c412386f201e208cc379234103ceb18911f065102b61c3812281430d947a34035806a56ea024c0ad1e91008678380bf2379003e010800f008b0fbc080400f9e7602841a4800f00023cfc02280f30f7e34ec7a38119024a012402681331bc9046679d8001008a1efc69d80351e7e02841a481550232379478380bf076a46f208cc04502323d0c07991151e8a3cfc01080a106ea3cf41f18f4700021efc69d8f3b02ea05bc0b68ed71d5613a406384cd23ee21ec1a1858f1a4a188c49341198002008402287bf093602841c183f1023237940248ef902ea00ba08ccf470002003c02287bf014234ec79d8f3f05ee0d2475b80bf076a05549ba854b203a3bd2022ce791e7e3cec05083491e8e04647a18137009201140268de51a7604ce77a82210a964dca08ccf3b004202841a48df106ea34ec79e83e3023204c48df91311bca1cfc6928221207204cc8714119801e046209bc13708ea126c0078406826f39e479f8f3b004202841a4813706ee3cf48df873b0e7e1a8c81c8da51d5606d40aa816702da3b5c6f2803b0182321a0dac0a1069200841bb8f3d237e1cfc81c8da51d56003c52b41379cf23cfc79d80a10692003c69d8035026e064c34a86bf1b4a295c75541939a7601ac7838d250442438c6f241379e7600d4050834902aa3adc6f2816f02da3b5c75592192b7504ce0b6813680db1ce435f8323002204ca010c0211a760114036402180420284031838681f70ff40fd8f3f0656144a010cf41000203ec0c98f3b1dae033c05083492c621a7c3b281b503ea00847a2851b1575008601081e9050d07d600083af076e1a046f241e983063cecb18869b0dbe148c3f441b59e76018c76b80a1069205547608de502da3aac0c08274823311d411440fb9e823cec07d91031a7503ee000819b02aa05bc07d40a18cd2028207dcec11bc903be87680e1a1aa3d1a050c0a1001e1322050cf43001e406ca1e400f823234ec07d8f41001e3d0c05080e11e7a03bc73c836b08aa3cec91c96310d2a1afc091851f01f23b5c23a81e8824758c434f87650d361df4258832908ea06d208cc0a1000255ca077c00f1e8603ec7a0836b001e3d0c07d8f410142038479e80ef1e8a145447340efa4724102070c0a1001e3d0c07d8f4108aa0d4c08c847503ea)) (q (ReplayFast.packedGroup 6 0x1c63678ea080d300bc000806908ea01c469d80a9001257f479e4009805e003c23b812508fe00247a140a986ee0dec79e84771e8501c6054800f1c7e3cec01f80211e7e00bc1f280710692019c34a812b1e7a47dc1898e79019a3d1c7998013068501c679d828500c603840348475001e3cec017800100e23cf41f8918b0856549c2604071801e38fc01f80a900ce1a540108f3f07ca000418e91f70626157c73c80cd1e6605d41fa862300e101a6054800f1c7e3cec01f80211e7e031473c80d11a76034c07080e91e7a4bcc03440e989160a141dc40e19a763cec0178f430a2e0d9c47340d3801e38fc79d803f00423cfc01783e50692019c34a869b0e721df48d48f3d06ea3d0c28b925e81a3008479f8f3b05ee00bc0078e3f01a20d241bb837b1e7a39d47a140d1818a39e401784fd0042003c71f80d101d203b4755909f23da547409d40d1818a39e40668f3301a23cb413e8a2b1e9103460628e79019a3ccc79d802f00423cfc0078e3f14563d243e88f3d01a204cc7a1894b1bca0ed47a38cf524123662068c00f1c7e05540ae825d1bc90336000827923463d22062c0211e7e3cec0078e3f005e55f40628d3b02da379498d800f1c7e03ac0108f3f07ca0d241bb80491e79031681c869b0152038479d40bf80423cfc01783e5030a003c71f800100a600c406380670d2a1a6c39c872b01fe1b7c0c880bb07ea0fc47a48f3d05f646fcaf084ff0bde0e4a058c00f1c7e3d0c22e80211e7e39e4075931b1bca0ed463f40afac7a1ab201ac05306ce031c84c8034807303b4755402f9e8a0004219802f1e86008479f8f410a3e00e469d80f31e7500e60178f431e8200047a280ad1bca2f447a48039015e3cf40108f3f05f63d1c308925521ba1d7c80540af80020ff405d403986924c6a017c0391e8a00bc79e81371e7500e601c8f44815b003c71f815d0021021e06080c71bca01f698d8d3a807300e41f981008073008479f802f1e7a0f8c17d80391e7601f43ae8087064a01640408f41019e0ec49af80ad0d5a06040c18484815b183c2af800f1c7e00fc0108f3f0bda3d24200860d0b62040c2a39332813f4c6c6f240878072008479f802f1e7a0bec39d807d8e5e003c71f803f00423cfc000807d1e820fcc21583af008901f639783b1008b0f0c18b4039805e3cf40108f3f001e38fc1a4803908ea12248df80af1cf100e60008433005e3cec0108f3f1e820ec40678f3d1e8e00e4193875f0eba43743a585090fe60d0c2659468807300043088bd11e9100be0108f3f0102003c71f8001090e3cec01f82f7005e3d0406783db076200e41a483791a763d1cb1893750d2a1a7c2a586cb0e561d9477a839101f64d7c14485b11d56166c799825b01da06048b490c124b208ec79640398cd2121c263402f890e0ff41ba842b067e53542788dab0cd212fa010c02f1bca00840b3402f805e008476b8f3b001e38fc00080871e82033c02283d907f23d1405681850a3606440aa81571292027c7558d3b003258c40a68695099600e2022c0871e82008476b8f3b008a003c71f80b100fa11d424384891e7a39e41ee834b235202be81d957c80fb02c40438f4100423b5c022800f1c7e02bc03e8f3d201e40cc98f84cb06f23aac3668d3a80fb01f469d89490162008400781fb02f213cc289407d810e3d041ee8f3b05ea016405780b109fa008476b80cf001e38fc01f83892c6247dc34a87390d963e1432d81fb1d5601f4076818102ae1f940a391690cfe3fc421d829d0a6241a2058c0211dae021c7a080cf1e8a061428d8195015b3cec02286dd0db243b405696311a7602c479e8379206502c636c80ad015e3cec36e90ed2c6234ec86e8f4500423b5c022800f1f0a04941898009801239e2057cf3b06920d2c8198f3c810f008476b8045019a3bf41ba80c5246900867fa80011e82034c0578021027a39e2010c0af010e3cec0108d3b2c621a5435f8001080a05ba043c00f1c7e03a40758086815f3cec05686952c62008469d40ad88ea3cec02287390d7e3e1479e8487031e3d12010c02101ee3792010c0450042477c0688010804300840418f3b008a34ec05f80ad090e3d140c790390d360382056cd3b08ea3cec022800f1c7e3cf497983a10d2a1ce435f91a9015e0a0c7728472804301140078e3f015a3aac0ad801123be00841a4903325e5008600780451c7e02b4755815b0022477c69d8f3b007e00843f083af04960512056cf3b001e38fc9278e7901d607ec7a280ad01623cf4141840508fe1b243a191a9026f0d3c7a340b181620112056d24f1cf207ec7a2800f1c7e03ac79d80011e8202b4069cf3d07ee02ea056c34b07ba0126202847f0d921d0c8d440459e76062c0aa80d305fa0fdc05680451d5601247a28189001e38fc07681371bca3d0c8c086b70d7e1b2cac881471cf2132c1d283c51e821b8c0e0418b826e3794056804300923d140228eab1e86003c71f8001013e0f1474f8f411e760d7c28a845d031612d433095ad2046055c76b418b801e38fc07687790eee429c35f91812b22055c0f440d3826e3794056804300923d147a1800f1c7e000479e847701a6027c1d783c51e823cec7c296331ce5034e0248f451e863cf40078e3f008a3aac076815502663cea056c0491e8a04dc6f28f43071234ec05681b501923d0479983c501a6) (q (ReplayFast.packedGroup 6 0x34ec018801100123b5c6538037031e40e434d96311e0e3d046f28da9079a00f201bc02f1e76003c71f8f431b8201ea01ac02f1e76000c69d8011001e38fc243848d1e8611bc044402f805e3cec00182851a7500be01a8f41002200bc19f801d001e38fc0018d3b0062002476b8001194e00dc7838de5015200f68888192806f008479f80371e760bdc0078e3f000634ec01886970e5e011201bc0351e82004400091f2806b008479f8f3b05ee000c69d80cb06c60ec41e19374805f3cec0018d3b0022008479f83f107fa3d047a283632c6203cc1dc869509fe0c62001c02f1e86000c7a0801100423cfc0078e3f1e7600fc17b835f0762117418a912b0e66132c3be8f47238612d4259847501f100be00880010245000e001801180423cfc0078e3f1e7a0f8c0178035006e0554008803d1e76477c7a1933d0e76429cb289180807b3cf469d83ed001e38fc0188011006e055401a80211e7e3cf417d805900123b5c0408ca7026246fc0558de50e86429c0b4869f1d5601aca8c80ed01921a0c0878f33037a444477a804b0e3500461f5803700123b5c0aa80111bca3d040178043019600f2021c0211e7e00d479e91bf0e861a7c01b80091dae05540088de5005e003c71f9519007b423c69d403780123b5c000819a806b11d409e802f9e7a002476b80011cf200d4017847b1e86066c0aa90b31bca477c008402f806a00bc0078e3f1cf203ac0108f3f1e7a0bec1f1805900123b5c0408049237e010c360874b0d4633941c884cb0b6200f47a284cd1d56014c0aa81691bca00dc04686830496067411b82431e59014e0048ed7069201cc0a6403d8cea3cf40108f3f05f60f8c73c802f0092010c360874b072216c48df8349006a003c71f80eb00b2020400092f1229a3bd401e8683033a0922021c0211e7e3cf473c802f009246fc1a482fb07c600d40078e3f01d601640048ed70102000465384051b4a3d14755914d1dea00f402183910e9a1a140ce81a11e5a255c05d824105da143c0a7817704c24442021c00117a2008465385b1008501260078e3f01d6008479f82fb07c60004653873b0e7e1d2c81c8391080a36942d88f451d562f44021d2f112ae54aa01ac00f1c7e34ec018802f1cf203ac0108f3f1e7a0bec1f18f3b25e601240218f4508ea00d47a09025099633943a690dd21da1cc4af0806b062e16247a3403580423cfc1f1963101961a5434f91f70e561d9436287f326be17ac26594691e9100be0078e3f1cf203ac0108f3f1e7a0f8c0008ca7075e00bc7a08f3b076a379401a8d3b25e601247a283f3085e010c23a85130cd20cbc77a94491e8e08842a591c3147d010e01f91a90e7e1d0c81c869f014e3b9201ac00f1c7e03ac0108f3f07c6002476b80431292203c81781551d563d0c0c3834d08f6460403686b6805f008479f83b11e75002679d8009006a02b46f2802f1e82146c0108f3f01e601f2004c02f006a3d0428d80cf00423cfc1f2800f1c7e0d240048f3d1e7600fc17b83b101e6104469d875f06f21cc44118f4280130d2479d80211e7e0bec01780351e82146c06783e5076203cc2088d3b0ebe002486e9264806b00bc0c280211e7e003c71f8f3b007e01a401a805306920dec1ba8d3b1e7a031c03390ed0731014e01a80691e7600bc0c280211e7e003c71f807100aa379406083b519ea028435286a10d4613fc36180ff013e55f40298f3d1cf234ec1f8818f0231015601a80551e7a021c4a592f280ab00d403480211e7e00bc1f281850102000465380b10916063c73c903900aa02bc059408780d2003c71f8f3b007e00bc0c280211e7e021c1cc90dd21da0332038c071006a01a40108f3f1e760bdc0078e3f007e00bc1f28185017e37940628f3d010e0e6404f90dd21da1d2c1c7830b019b019c8df80091a7503160108f3f07ca000465380b1031e1b043a580d2817f0bdc1da8cf529920e3a058d18b003a0fc405483cb230d02a61e681612455027e03480211e7e00bc1f281850102016404386ac80e3003c71f8f3b007e00bc0108f3f013e3aac0768157099a01c408840a1876a1b6a04fc03500d2008479f8f3b05ee003c71f803f005e0f940c280810002027c2148431075e0fc479e8059010e1cf435687310d460c5467a92f31296379204fc0691e76008479f802f07ca061404080a101523794057809f1a76014c077873c813f02a404f40af818e01f2054c0691e76008479f802f07ca0614040800f1c7e03040ae83b50fe202ba050c00f01520284aac96088153055479d8d3b050a02fa050cf3b00423cfc050841d263637941da88f281430084000842b0bba13e498d83d4806b01a40108f3f1e7600bc1f281850102003c71f8f4308ba00d469d80c51d5602a426580cd01624cb48cd80a1005e3d0c28b8b94819b008479f80811e7600bc1f2818500d200d469d800f1c7e117417b834906ee1bac79e40a980423cfc0408f3b005e0f940c280691e8600d469d800f1c7e117428b80cd0eee03441a480a9096103467a180cd0eee003c71f80211e7e00bc79d80c51d5602041f2818500d200d469d845d0a2e0bdc00080b101a2140c258878b069a1d2c79e80d3a3e60e3a068c475249d03360108f3f01023cec01783e5030a01a401a8d3b05ee000439c872b0f123ae41c785031e7a0ebc0549186818b03b40ab84cd2302) (ReplayFast.packedGroup 6 0x24049428941010f14b4040407b80e6041401bc073007a12f401b8693128900de25e803d00fa00dc152893b00f612dc48e89330a56021c25e803d00fa00dc152893b113a01cc2b0915501060e2419a84d2810f16c4017886900a6020490d8107281601bc16f8711027e058a040c5b11252019c21d8ff30f0652a44654037897a00f403d807d00e612dc2ed937728924a7c9fc954b07ae14e49de802104864ea40eb803680f701cc6c9803d097a01cc648893b00fa12dc48e889d09ee24cc328923711ba2514040807b1251020627b865109fe46944f588fe80fb12f400a407b805e237414e84430a8e227419a82a5066e4ffc27587b3297d01ce01e84bd1aa101be15a829b119500f633d84b70cf224c403f892b28924a7c0108d29083e02ea01cc3fd24d900de4a2805300ce0cd46f6402f807a00bc457806f006e22da017c8ad238200bc45a8e9b00724b0c2ed90090bd222cc94f88b10a5a229445688a9043622ac87f80718cea209a036c5f9079d00e645388b3115a00e44528037115e4a7c80488b10bd214b403688ab0eae086c4518667115101b68369009253e176c01c864d26b22144093886d04063f5c6948295269a18bc69c8ff7021100de2a3886d006e22c42c4806c806f01c4451886d0a8e19a401e88a5006e166c00f88b4807b22b433e803c80e3151c43685a100db00bc036406fa386151c33c806d916a00e44528037915e01c403681bb001e00dc451830d005e22d42ef8e2f077622b404188b108120efc97d8dca806f00dc84588a680db01cc03888af00da00dc453406d915e228c18685550f2e1e8c38a8071114221b4037889f00da22c40178901116901b66c888a90cd60b3c67d403788aa01b401b88b080e701c44578073114e0c442aa879f0cce1dbc45684d9115101ce845807080df01c4037800f1112078c03888af25d21e5c3cf87470eb222b4457830d1142222444f82a10ca21024668867d10a222d427b83bd246e04f445494351166091432f83730a5608e4346847d1ced01c6457807f116d01be83684bd114501b629482230f2e22843d18529113e1974150868d086e10e445488ab08b217a4170886c80d7002c0204069936226841c6899280cf02e44a2405b809a57c202ac52d2629014e47f95dd10d1012652e89cd136e072c4f2400f8242003a022c669110d010e84e89868083076445b8daf119500feaae817e807b22d401cc03d007222dc03f88af253e22c444f886d05ba07cc1018000807300e42ee83bb1d9218bc8368425083a18bc45188b1113e21b410191df03e616548448f391a9222a41a28321075100e644f85dd077622c401e8291052a4224436820303e6000416e906d0072475c457805b098100f69df81d9116d00e644f88b10a8e080c436812103c64f4a01bc8ad006e22bc94f867d116900de33e88b50bfe560c4448037114e092c4588039115210dc32d88a1113e21b409082a10b12439201cc8a1114e116445584390a52227c150865d0f8e1e746aa886c806f229c125886d024200dc333845911461c94455830f0b4251da01bc89f1152197c21b88a1054200bc45a906d073e19a424d88b3089652b4451402f8cfa22b2010d22f20a2176c9bb947d06020e1200fc5ff0895003e44c88af038621fa004c4f9003e400c020800f006a0022007d00309f201045a793e92055002600f936b09f200240079045228a41cc14b401f804200c42288443006e054401781ff003600d400f8095017500d60cc80ba803f04a400f402f806e054427c80210bca175c3368031006a44b40f182450c9219149a0857b1c2a00e4a8587ff002600bc6594039a91e01bc05d403789f200842f285dd0bae19b40188035225a078c12286490c8a080c9a08e15013200dc34786d105da1ffa01bc4df09c619dc72c8dc8806b179489685d7004219b401881e3048a19243228035027e137c27186770bd200f401b80bb158e0fd410183d12682026470a4037833202540b883d1020e039417882cf006d00d68309489017500c69b28014805f4c7427183d08043175c2ee85e50cda44b427c8021033202548308171027e041c9928031005e00d49b2912d0bca17742eb866d0042418409f8199012a05c408384f9264a00c4017803909ca19dc1c485e9007a00fc4e489c5137253cc95590fa807f190c87d87210e461c343da8963039616e451d403d93aa22cc4da89cf0a5610b45a3403982e2041c09f84e107a22e0c17882cf10da00de16a82b10e121c741718870806b00548e389cb148a27c415289d713d209a4a0e403183c64c0c08d402f89f20104017969905d20882017c02120c205240cc809502e213e417887ff291e0aa49b293052b99008627c8041017500460e78c9928f5003e2f295131d1649ec8164009a25a078c04d85e52a2607b41cb90070f21000e907867680033cec01a8f43005e0d240078e3f000634ec018801100123b5c0108f3f194e0bdc22e818d1e820fc47a381df1dea000434b8f07032637940258ef9222100060078e3f006a3d0c22e80031a76008479f82f7005e00c41a48f4703be3bd40048ed700021cbc8538315075e0ed46f293b502aa05a401c9180806b00bc1a480031a7600440108f3f00020dd47a08f471e76032cb1883b10d3e1d9404591711e9100be0018d3b1e760a1401a8f45005e3cec0078e3f0006)))) (q (q (ReplayFast.packedGroup 6 0x1769618003807a4a1403681cd08820174942806d075600c40ec82ef238600f423a86510152178c0ee807705ba053ca95826700d20bc414786e5200e000c90783ff1f7a3ebc7dc8fb51abe37fc06d8ebe81530174018928505de1944220903503ce00f4081805d250a0bbc01884410ca2011c00382dd2a5601a46ae406d80ba48f46c980a880bb01746c984f7006200f4328861b194a10a40d58c9300d60b747dc40698852177c1488fad2111017601e84410ca24a1402e952b00d210a42ef829121120244137406988824a1401e81cd075600c4328952b00d60b7403681ab00ce3eca02ec03d073a4a14018803d08821944a9581cd029e0eac036842900ba44cc0cd902301aa099cb0985e308d611c43558e7080bb06ac21482f100d61b9475e8fb300ba01a46fe406d8bbe0a44128936c80bb10a40d58ede80a3444c139403d9d0600f466380510fb235cc0368cc71d0600f482784b7057e57e402e914b05560cb4071837e815301fc55a4051896e41b40368cc71d0600f46b99239235655a4a0582dd00820bc48a582ab03ca1b9c071882d1bf2014201ec03d00db46ac74184b705220a3c86d86e9070500f66b98671198e46ac1778e83020e02a422084b70ca209b41398233040a252403682cf20da03b4082803d07820be2014c0290bb2150c11f80ea81df00c40f340ed8372006c0af406982b201a2075c5cb219e173a03ad31b042a01d2074c50d17b25632072c1532b42052a070cb4f245d034e157802e81a317fc4f140cfa31a02ea066c4490a1a4b3422c8d1b23e20cb41988bd924764a3c09c83a70b8219bc0df40cb82e60bc2064c20d2b8d031e2c486f0814f029c46940c5838e0c44159870f0e221e7422940c18536197438a87a327ae0b342b68435025e2092000c1f305a2000205fc10b10b902d60e8833e804301fc0cf849b11c65374113867915de4ddc05a929f0a6e146401040b9a1fa234a059c7ff008901f6a1c83a6806f00dc263401f8172011403e88d526ca00bc06088d7003e02ac05980be803f19a4469867d003e236a060c07d11aa162401781c724861e8438982d9117101f631588dd00fa236c94f90091d36235c9b285e9008a2364017852d282222e446b80ab013e16542b5888c817f01f446d40b98c562372059c3bb0bba22e403d88ce816314a416c81c70b124b6a055ca79173223c40558e9b11d902ae53c80ab0bd2402408140ab820602ac447809fa45a176c04f807281572ed494f88eb0a5a19a41678045001600bc98a88cc80db580c022c5f327b217cc02280b300da4d5c96180ab10f101b62f9806d094e1934058887f017221d405588790cce21cc1de887d061a102443b921f0e8a0dcc18e80bf110217fc7118b8e817f02c443f830d1b9641243cf83890ede568452040ab88ea01b425385f3017221d4058887f1d3602ac441887703c20e2a036c4a70be6011405c8875016602c443f806d10f23a6c44180ab10ee4d5c9d284d10eda21ec3ce84f31a06325400740ab9d36220c43c864d016221fc845887d10e60c340558135017d01b62f984a7016221fc33388730b0e220433482cf016600bc4808e9b10d6220c0468870808b02c443f80b9016600bc022887703c211943b887130182010403640c1a77e02e4058887f008a078443b84650ee21c4c059802f00db4b5c4374045808a21e443e867b2586221a022c0b110fe011403f8886808b011416780b910ea21f423a80b3005e02c443f867d110a422c439830d015622041dd806d0bbe220c00793ce817f220443d85ff2616110c9928b84808b02fc3308044817f02fc05988870082470c72d40bf816202cc05f82cf000e011205fc0bf110e02e405980c1024e0314836864d08d221f433e940f11090316059812701621f644268875005e21fc435800f232202146ee803710e60c3417f40c1817e221c05c80b3005e02c4060800f056e1c2438e886b0c9a02cc017886f053621f433e888510e2551c4418bbb07a5030605f8887017202cc01780b110fe030443b81e105aa4aea060c4f7192a129a05fc0b1017202cc33c888502fa078c6a792671b261f6205cc0b3005e02e44269653110e02fc435822d250a21bc43d887710fa0a6c059802f10e2050408a40bf90e202cc01780b110fe072cb298887053a21f433e888527821c84aa38e9b110502e627c887d0cf619f4443949d110902ce9b281a3110d02c643e867d0be6221474d8883017221f405980b110f2199c33482cf10e6176c24d887726ca4224017886f052a0a6c917842510ea43fc1858757262e21ecad0884c817317cc43e80b3097221e433e80b0816741b42f940b1910a02be80480af1a523f5a057c47509824a7c440800b0cd2176c8ea80b1015e00ba058d60f1082027c9089030815f3a6c2ed864d015e27744f3852d201217a410d961713c102be14d8e9b0bb621cc32688830a5a1204b0b887a815b0b441f440ab8b0e06b2028c051059102a625b94ee814f042c0a08842814348b414885e3013e01cc41681fc813f0a442f192c680e7560c8b780728137091c48240998aea0a4a04ac535003a32049c5927f1a6102360e5823926a243da045c6512916022664c816a80fb19f4469407b861a16840e393a105b101ce14893c704fd00f600a8206806f12dc25e803d12662474039807d005e00dc03d89450d66) (q (ReplayFast.packedGroup 6 0x2ec00880bd1a52025404b8d1f1fee037c2ae8557252e191429c954d08de0224016808b0156271c04f80a31faa3d4c7ad8eb3087a37a204fd29f138e02a404f894e8153165443140a3aba20b0404fc0af1299022e04380970c0602ec694808a812f021c30180e0812b48cc82e4091861202aa045d2330062434c10740898062504a043c5db010e58bc5a78628810f19dc2ed942b08662cfa042c311038e020406286390c76154c9a283068103017416b93bf0c8101ce83685ff26160a3498585ff170901bea958bc904910146028866880db10aca9291c880d30d2415c405180ce011c1a482e906b201a42ef81fd04fe01cc06c805080d3019c17483591d360b3c0238031038a01a4036806f261617fc812907680df51fc037830d17c101b63d0871300da00ba037d27728fe3152034c04700624b0c481830f038a151c0f18f1d0b4221ea009c0130c29019e0338926808f019c493806700d2011c03781031d36314c0188e9b15b228b40e380250ba60eec4a08105153e2f3c036404780ce01a4037810300022494018802f211619a4167866701020ba40234081a8564c2c040408380de040ca288b4f26fd02060418085180e302458580811429021621b89231242230c93a887a81072c446138a211852020614d81c721e501bea08806e80eb13ec96e406f80622b14205929f20122ec443985e90bf6027c5d98a7300aa2d0a034c0691719014e33d87d70e16014a034c06f282201fc034406f8cf6312a036d3d115cd01a633d8c4480cf19f448f4061849e094c77f4053805e543406940438a1e2d3a020c67915e900f662e8a2f03e62c9201bd599056d00965168b2305a22b6200ac031059e19a402040038bbe56d49b140019266591c0128001000600dc91c4003804a000427791570712000a000c001128a010c49d852b126600f400a802f00ce020448e800380020094001908900c22274021893b0002251401e8025002a00bc041805309ee066400f833702f5018600a804300020094001889d128a24ec01783351089010e499803d000225140128015005e324402186b3253e000c4a080871239010e0008945066a00540178025007a22740008053008a070c03a81d700cd00f6499964720fe009600a802f007a4274030889d004a1dc4389806d00dd0096499867d128e010c00a803d024e42740128389121e490448e9089084a528c49490810a4214740898e2c80c324cc00a803d213a243c0178069037601bc388876f248224740218025071219f44a39089012e10941e8404380c2010c44e8069802a00f4499867d128e38bc16e82ba80c301843378043113a00044a288ff004a019c00a802f007a21a484e890f126606ec9d8806f12761c440ee81d50ede36dc920891d2a560252030c043113a00044a288ff002a00bc01e8869121e01a40dd93b100c101a6021889d126601a40448085010638bcb234089880609fc13d408580862274000894511fe243c49983bf0cfa1d5430d89470f360d1c49d40698086227447f890f0622018630d893a808723fc00a803d024e427443480250002092c04280a30086035c68f93bd014a006c1218e45076238e4725824d1c8d00f6012890f0002251400a802f007a227400f829d15c2251c03088ff00ce13cc96e893b054a0c4408b8069276604fc96a406195c2251c01e8001128a0cd400a84f9048a469496e82a5089900f60128001007a115c6628066807b24ccb23893b004a243c4998001002a00bc2ef8291007a1e7c3d087590ede1c4c030823325ea570413788ff00ce06ec041831109b24d641df801f0806258c15690f680c324ec01e879f0ede1e5c38e80250712243c4998001002a00bca8988ff00ce1364279891d2542018400f403d804a0e244878001128a0d1ca8988fe804b243c4998001128a022404582330cfa251c01e802512762e4c91088ff0f661e6c1a3403d926619f44a3808b046600044a28015213a024449d929f0082250429685bb0f661c3401e4091926619f44a3808b046602244878001128a005401792210f661c343cd876b00de0d1c92081bb11fe24747178097211100960009065004a0922045c0891266022c0dd8ee92c8d022e044890f12660054017808b0122427403787110ede490448e80958bc624cc00a867d128e0a44844826f05ba42fa048c5e31266005433e894705224b7413782dd0195022e044893b126600044a28015005e19f44a3804115960a7400f40898002251419a8015005e00044a2801f011624ec044922081170054017801f00022514499867d128e4a7c4a0852d0b7602263dc8727231d01d600089451266095c37c87af0b7619f42968947253e2502036c1c3110d00066a885d300020eec4a040018abe174c00a85fb119600bc02282dd000208140d9820080d7126c0d792cd23e2344a034c89d066a525c681405d806200ba023c915017500f601790fd003d00ae05c802e805300a434c805c8053017496185d9006200f42b19619019e0a3c0148091012a09cc081804705ba01ac17891171ab900a6328805d0056463401e85d92c32158c1d290e10682033c147802900d209bc9c5894912d100ae01880888053017432885d9019e158cb0c8029231a00f422083a5005643841a0806d0062110432886750b8603f4045406d8bb20a3c41d810301de05dc03a80d90611) (ReplayFast.packedGroup 6 0x34e40f186b30a2501ce04380c31de6050a033d4d70c0641d202ad06d00e64c2c2ff804f00ce120c71183fd00a902be18580aa8107020cae640a989f2012a051c2910079026e054809b06c20d2c7058f2104a63e5a04dc09b01460d5470382531e3902a605480af069e3e3c78c82531c0502be7cd8f2504a6383a054ce091f2a094c78f40a7902608ac10f909519cd028e78b82531c0102861618958813f34442668d6881373e4c1aa8f8c806719c41394001800200ca044c001011102560008270811700042d6406f800201ba041c00122d501fe0008a0680f70004173407580020cf2035c00107a5019e00092e280bf00048ce405b8002423202bc00119490156000875280a7000469540518002503a027c001264901360008672809700048d2402f83620e52012c4f1000f00940038044804b004458e80510cfa0092003c04d000e012c055800b005e01ec490400780ce001c47b40478b1a02aa003c001235e001a013c30f0155009658f80871641001e003804f00be19e4003c04f00ae001c62d802718a1001e02b80530062013c012800713422c8c6298c0b053631340238075061e0152012c00700ae014c0278b2318a600942ef8c53145a016c62c856317c601ec023405ba85e16840414025809e2a7c59181cb0062009451693d10e1e1e7402385a100f64b445f189fd18b1015e0278007010e316a02ac025262d014e0188ad7009f0144490804d810e019a025c349008d0006003864d00010106017918f11a500f62ef9505205500d632491e7193254ca014c031005100b633480108053078c05940218cfa52ca00ad1ff00230004003c035000e004400a81d503ba00a424d8021051e401c907803900ad00a601a8007081e028400a81bb009500561138034802300d411380310cc245148e18007006a06ec05080110062022a008c035000e075432780310936004429a8015033e099432582a72a2e11ba00ac035000e028401483328023126c003803503ba07542f18021049209bc65d80390a22015a003c035005a00c401a8011225a00f400a800700990056027805b044d001e01a80110082001c89683492356011c00a80310cc219ecaec9389014e58fa026c0312386014a020c035044e06ec8e18035005a01aa01ec011006a14d4ab84011806a00b40038011006a089c93f803121264e2c8e181bb00d637640208349008e013401e84392c95013684a81ea802300d411380310376193c008804d0392012a026c49b00421104026846e80830694025403d844e06ec330963f28464c441178040806b01fc19d4033806209c41d64007807a14340108095007a001c8e1850d006601fc32b86b3006219eca598034800f00cc00382ef006206ec8e1803d0a1a01fc32b89070cf600d602a802e800f025401e8007006214340108661023e049c261809f191d001e01e850f0cc2001c8038035001300c48a240078062001c0198009036d001e0198006807b01fc019809b0079001e018800681372ad42fd8676807b01fc01980312386026c33d8ab5005e2c9462f88d30d664c2c169890518ba14b405189a32b7e16a411e8709185e126c01e80c08147177c66481fd19c6074a04dc0a3013613cc273867709d2113c1fd8cb3074d028e01880330146047202acb2500aa234a051c4f10146026ea29809a814700c403f803323861fec68980210cf600bc4d18b25120a0b4c11e409b812a4c2c03f8033006204fc33d8c5d1542317c46991a7195d025603f8033156901ae01880210115014e988867b0cf258fcaec82d3013623ba025d1c300a500ce32780a326b2470c04a866109e601ac89685d50066130c018866103b2012a051c227012a193c33080a30986132405490790ce2155a054c5330152085c19c40a9815211640189319254a484407240a988b2193c05085e30b5a53042ab85352632183419880e8814700c404a81270cc202a405181d905ba395a051c095014502a6330943f019a06ba051c031013f19ec04bc02f24f2241204ac22708864fdc277861b0c9e0222045c1c900a700c40298e90810f02840164075895e12a46054069810241f2025c2dd1f7500b604a929f00224fe42ed80310c9e15748498087005a01d4034804b06920d041848425281a03a48ad405585a6421a025c5db006215742ab806900ea4844414804b0c9e19140268087012a022c94f93f9169e34a4314862f06b221cc2f490d3010215144c4898b12fa25b402a895a80eb176c2ae80310aae4844414804b0c9e1914026806926b206648bb402d8bb615740188557242220a4025808721264fe401686ed084a01a604380ba805b01a42ed855d0062155c90888290096193c322804d005a45dc034801100e901a694f80310bb615748498557272a4844414804b0c9e191402680870a4e06ec04a808b0022027c9ac8069173e322c86983b910e618a42a285e912e6262404b896c813f176c04380e0812f02040f9865b05364f4438787090f4e1c542b740958bb600c4327855d0aae1914aff408b8bb6069c94f8200810f180ca6b8626805b0bb43148ff70c5d00462ed864f2c2e176c018864f00221104016855d206a5532026c04d011100b601893f9010e180c3f5801121120254694829526b600446e084b9211234a414a839d05e1004601893f9010e180c3f585db23aa053c94f864f0cea))) (q (ReplayFast.packedGroup 6 0x16c3338ddf2ba6002c4a18527239500ce022805d0e2a00fa001c0450852000c03480b91fa100be00e800111f900a602e8031000e00ba010c0250099007633e802d059e01740188021008a2314b2480b11256178c00e88d2804319f402e8897008a2314056964880372214040805d2b3600dc0e38b3280332c140428b32802f018c12a80a7044a38d200ac20b019200d2009c011000e0b6c04b800103e1003602a80691d02021c430400ba8ca24c2003c011002641b425e800b0126001c98d930700ee477c03c9153032e15d404d801b003202dc40c95eb002a11c43228a1b0ab2000400686c700510056008906d097a001c03b8013260e026c00c95eb0aea024c0cb91531de6477c98d800b0ce200cc2ae862f001b00544428021198600340288950802b003c661800d00aa01a44d5400d9e3a3c940458f20800f0044836800709ea12f4006801120da12f40488011002a024c83684bd001601d200ac01120da12f401c8090801b00042144007800e535c008906d0026001c25e8093001a11c4096809120660ff40398058801b004483680130cd2024c25e844501663fe401e90a10802050c00b804505d20034ae48015007500f6a1c8072800f00448368093097a002c003803c801b080c02786450af1001e008906d097a024c009800b208a000421495a90bc2015c03d824503c6003c006808f0166026c00380f500810036008906d097a000421480572272004c049800b016a02ec06c91e100b200340378cc100fe3c82006c00d00d500f603a8090802b005402f80611aed005e00b807100ce020c6b34017808635c40458d7a802b35ac0228219044a3d3484a8f188027004400a906d097a002c000803d00fa004c2148053002e078c233804f00d901f6008803d20da12f427b948f0016024c0a1803900e900f600891d520da13dc2f1912d0baa09642ac803d26060224233844702f101ce039807d0132027c02f80951a29027e7e384cd1d8502660388067013d01f603e807100ce35ba03ecd8500be3f3a039c06f198201cc04c404380e601f47e240418086010202cc0b300b100ae23092b90055027629395d28083052c003401d85d2007438b870b0e3e43dcac2804080b702bc02d882081333b347f384cd1fc102566be84cd1b09024e961801080df36344df8d1880d7226c0288898801b328c037800c80b3010c02c4047808e01ac442408f87e62062045c34b0155020e1aa80aa80ff0d44055407d86ae02aa039c363015501c61b780aa80df0d74055406b8b2a02aa034c5a10155019e1b080aa80c30d3c055405f86d202aa02dc4a9015501562d380aa80a31664055400789d6001a025c4f3000d010e2778006807f197403440298002372200ec08119f50036021800d1bd609346f9400d80c20822004d1df20d9000e18680aa80030044004906d0002422c055866900e60112000c00d002241b40008421084a118a000c01120da00343348e9b0006019c00080290bba02a4004862f04fe0a5484484c107a2027400e8384806b339c10c8e30805342cc8ef83d0801b0044836800323fe00d401f80292636003416291df272500360088003006a00a404c806b01e20914043803103c64c6c01f80ab23fe0024101906d029e4c1c8ef804b0c5a003405e886b112609ac0508e40805300fc04380350012080c0018031005213ec02881e30ffe1bd49ab8127001e38da014c03f0022016c4008067017600a42ef80a30126076a014c03f010e00241018028807f004401a906d052a118a01ac0110cd2019c0018e9b000241b4333813d00de47fc0038087001200c42898b4f174202ec33b827f0c5e078c33880352166020c1bc803f029e012c0068db31982224c7338e6914fd012e0f1804b26ae031c430404b83f2283c448403581ce00d40528fa1070100d6338808f1a6a418c995805e800700440438009006233243498055000600d401e804b211601c427991ff169e080c0f1803f0176109c31680e70cea023c22f950e80e3012c6648b9f00e2030c6648b4e80e3012c3498035007a332459e8b4f0ce24dfa025c01120da00240018cc9010e00c40258b4f0c5a080c0f1806d9a72011202dd1ff05e1012e0258693006a00f4038404b80121a4c01a803d098200c422c80bd01d100f6018809500f900d6278804a8007022c004803104fe000c01a807f2399000e148827f0022109c02a8002806b09fc01a805519920024055806d1916037c06c803d2c262d3415c40358d26021c00480311b26110c277805b28aa139c01a8bb8817b01fc99740558d26091412481a9199202ec99c8e2e80470a74aa3400980aa008c64b800880ab008c068805480873bfc6eb824f1e15008e05e930b0bfe0a5402180bb02ca4f6c01140bd969e4c2c2ff962f07fa2e14711804e8173102405540b38886001a04dd21b000d01662728006807702cc6ad8d4904ee084c0558d25061235c421483f32a4a434c06c80871d3602f42928cd305b600ec02c87ff03c607dc12593a91b020f8c1da843f218a026c0c1968f1a1102ce10980ab06ba0d441b88d1c81373acc75d82111a3101ce74d83490972492c0438031040601cc033867705d60ba405d8359016609fc31781e30ce21ffca4790b3260e075c007814f1986026c42740b38c4234e406c879103c501ce01880670406492c0438073058e) (q (ReplayFast.packedGroup 5 0xa41189316801706ec00280870016008a004c05d008a001c0e38003003a25e40438976800f004401680030062001cb2c8005059e0174836849b24ba0032002c0010062001c001801d1d020054014800f0032001406e9051052e4d2c00d4005805a000c00e82cf00ba00c4003800d000a0004740801924821dc438980092b7e2322004c00100410016008906d001e477c00490b30062001c001812700ba025c00a8005010e3b2413f919503c638e41db88f8801f003c009800d002200b4001804f086a001c167906d093600c400b80970055005e0038003003a00c40178017005a0b3c02e8805003d005e0128031000e000c0938045212a005c12a80a719d5009600880090cce000c05f805c803300440048667003a246a007c013001d005600e893080270ba4016400f800e00b40188003024e0114009881280130024006c00100510026008800f0062001c0018127008a007402e8015010e09fc0048291001642544098861021a00340138f531f2601946b840158022003c001801d20da00b4167805d093600c40038e810032186c00a960f1066009200ac011005a0064836800f0bc64d340108031000e000c00e8e81024e0114167805d09364a74101801503761bbc0578b0517ee011c86640198022008400e802d059e0174836849b0066006414d9317015e009c5f840198062001c001801d1d02011400c805c8067004402e8031000e000c00e802d1d02003c83682cf09361e1c01292bd11910086001801d10cd003e001801d001e021c010802910ce0044022801d005a0b3c02e906d09364c5c377829b03862982014c007003a2432010c01d001e021c003890d002241b424d8031000e000c00e802d001e021c740805d059e00a415b87110ede4204057801d010e23f42f080208053003c0438045003a017400381bb0386583c54980af1509003e018800f002200a401881e3000e000c093804520da00cc006806700be339c8ef8e38806700c40f180070006049c00e8e3b005f000474040298062078c0118031000e000c09380451c6e003478e40238022000c01682cf00ba41b424d8031009200a4a66831e800700440018053005a529400e8b4b225a0b3c02e8939003e250c046889a80070004001400b80220a4413f8009008a0b2c7744003802200bc022801d005a0b3c02e8007121a24c40058939038e000c333891b09b21dc438990f7003d002e00e805d00161c2438e80331136007c0118ddf128500ce00e88c9000e243402e861b0bc6012c94e8439127e02749eb400b8022017400e88c9053624c4003890d005e01149f1889b0c36178c025929d087224fc32e80330ece) (ReplayFast.packedGroup 1 0x801100ba001c14d80050006007401682cf20da126c014931710cd001e0088005003a00b483682cf00ba126c00380090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36601 : (runProg 6 (evenMask 217) (s36601,get4 s36601 0) p36601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h64 h69 h76 h84 h94 h95 h96 h98 h112 h116 h123 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36601 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4002 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5134 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2023 71),Z5755,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2857,(R Z7009 u98 98),Z2857,Z2857⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1182,Z5260,Z1182,Z1182⟩,⟨Z2210,Z5974,Z2210,Z2210⟩,⟨Z3318,Z7252,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4859 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1701 65),(R (R Z5457 u91 91) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2406,Z6754,Z2406,Z2406⟩,⟨Z3546,Z7506,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z707 7),(R Z4977 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1867 u98 98) u116 116),(R Z5584 u93 93),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R Z2665 u123 123),(R Z6872 u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3735,(R Z7680 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4154 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,(R Z5157 u84 84),Z984,Z984⟩,⟨Z2068,Z5781,Z2068,Z2068⟩,⟨Z2907,Z7063,Z2907,Z2907⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z4785 u12 12) u76 76) u93 93),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u57 Z1248 57),(R Z5292 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z6386,Z2245,Z2245⟩,⟨Z3372,Z7300,Z3372,Z3372⟩⟩,⟨⟨Z486,(R (R Z4877 u12 12) u76 76),Z486,Z486⟩,⟨Z1773,(R Z5485 u91 91),Z1773,Z1773⟩,⟨(R u64 Z2473 64),Z6786,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3593,(R Z7550 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z817 1),Z5034,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1908,(R Z5673 u112 112),Z1908,Z1908⟩,⟨Z2682,(R Z6893 u98 98),Z2682,Z2682⟩,⟨Z3783,(R Z7742 u98 98),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4666 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5184 u84 84),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u121 Z2112 121),Z5812,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2952 121),(R Z7105 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4804 u12 12) u76 76) u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1336 u94 94),Z5353,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z6666 u116 116),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3424,(R Z7370 u98 98),Z3424,Z3424⟩⟩,⟨⟨Z609,(R (R Z4896 u12 12) u76 76),Z609,Z609⟩,⟨Z1814,(R Z5523 u93 93),Z1814,Z1814⟩,⟨(R u121 Z2550 121),Z6812,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3649,Z7592,Z3649,Z3649⟩⟩,⟨⟨Z873,(R Z5065 u84 84),Z873,Z873⟩,⟨Z1952,(R Z5691 u112 112),Z1952,Z1952⟩,⟨Z2757,Z6926,Z2757,Z2757⟩,⟨Z3824,(R Z7798 u98 98),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4745 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1112,(R Z5219 u91 91),Z1112,Z1112⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5840 u112 112),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3071,(R Z7148 u98 98),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4839 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5401 u112 112),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2336,(R Z6729 u116 116),Z2336,Z2336⟩,⟨Z3475,(R Z7451 u116 116),Z3475,Z3475⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4930 u112 112),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1830,(R Z5548 u93 93),Z1830,Z1830⟩,⟨Z2619,Z6843,Z2619,Z2619⟩,⟨Z3692,(R Z7625 u116 116),Z3692,Z3692⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z5094 u84 84) u91 91),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u7 Z1987 7),Z5727,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2815 126),Z6959,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3868,(R Z7835 u116 116),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4018 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z972,(R (R Z5141 u84 84) u112 112),Z972,Z972⟩,⟨Z2041,Z5763,Z2041,Z2041⟩,⟨(R u127 Z2865 127),Z7017,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z269,(R (R Z4768 u12 12) u76 76),Z269,Z269⟩,⟨Z1205,Z5268,Z1205,Z1205⟩,⟨Z2222,(R Z6022 u116 116),Z2222,Z2222⟩,⟨Z3323,(R (R Z7270 u98 98) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z447,(R (R Z4863 u12 12) u76 76),Z447,Z447⟩,⟨Z1714,(R Z5464 u91 91),Z1714,Z1714⟩,⟨(R Z2427 u63 63),(R Z6762 u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3563,Z7512,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z720 7),Z4997,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1871,(R Z5656 u112 112),Z1871,Z1871⟩,⟨Z2670,Z6878,Z2670,Z2670⟩,⟨Z3750,Z7693,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4495,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z988,(R Z5167 u84 84),Z988,Z988⟩,⟨(R Z2077 u112 112),Z5791,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7074 u98 98),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4790 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1288,(R Z5296 u112 112),Z1288,Z1288⟩,⟨Z2253,(R Z6502 u98 98),Z2253,Z2253⟩,⟨Z3380,Z7320,Z3380,Z3380⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4881 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1790,(R (R Z5490 u91 91) u112 112),Z1790,Z1790⟩,⟨(R u57 Z2509 57),Z6794,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R Z7562 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z843 65),(R Z5040 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1921 u69 69),Z5677,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2686,Z6897,Z2686,Z2686⟩,⟨Z3792,Z7748,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4702,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R Z5193 u91 91),(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨(R u121 Z2121 121),(R Z5819 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2963 121),(R Z7120 u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1349,Z5357,Z1349,Z1349⟩,⟨(R (R Z2294 u76 76) u112 112),Z6715,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3430,Z7378,Z3430,Z3430⟩⟩,⟨⟨Z632,(R Z4904 u84 84),Z632,Z632⟩,⟨Z1818,(R Z5527 u93 93),Z1818,Z1818⟩,⟨Z2570,(R Z6816 u116 116),Z2570,Z2570⟩,⟨Z3661,Z7596,Z3661,Z3661⟩⟩,⟨⟨Z880,(R Z5069 u84 84),Z880,Z880⟩,⟨Z1960,Z5696,Z1960,Z1960⟩,⟨(R Z2766 u125 125),Z6933,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3835,(R Z7804 u98 98),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4749 u12 12) u76 76),Z164,Z164⟩,⟨Z1121,(R (R Z5228 u93 93) u112 112),Z1121,Z1121⟩,⟨Z2175,(R Z5845 u112 112),Z2175,Z2175⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),Z7158,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z387,(R (R Z4843 u12 12) u76 76),Z387,Z387⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R (R Z5424 u91 91) u93 93) u112 112),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R Z2345 u125 125),Z6735,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3501,(R Z7472 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z680,Z4934,Z680,Z680⟩,⟨Z1834,(R (R Z5559 u93 93) u112 112),Z1834,Z1834⟩,⟨Z2632,(R Z6857 u98 98),Z2632,Z2632⟩,⟨Z3708,Z7636,Z3708,Z3708⟩⟩,⟨⟨Z915,(R (R Z5100 u84 84) u91 91),Z915,Z915⟩,⟨(R u7 Z1995 7),(R Z5734 u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,(R Z6969 u116 116),Z2825,Z2825⟩,⟨Z3899,(R Z7848 u116 116),Z3899,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4030 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z976,(R Z5146 u84 84),Z976,Z976⟩,⟨Z2052,(R Z5770 u112 112),Z2052,Z2052⟩,⟨Z2884,(R Z7032 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z285,(R (R Z4773 u12 12) u76 76),Z285,Z285⟩,⟨(R u96 Z1223 96),Z5272,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2236 u123 123),Z6178,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3339,(R Z7281 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4868 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1729,(R Z5473 u91 91),Z1729,Z1729⟩,⟨(R u127 Z2444 127),(R Z6771 u98 98),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3569,Z7518,Z3569,Z3569⟩⟩,⟨⟨(R Z780 u12 12),Z5007,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1894,Z5661,Z1894,Z1894⟩,⟨Z2674,Z6884,Z2674,Z2674⟩,⟨Z3757,(R Z7708 u98 98),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4582,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z994,(R (R Z5173 u84 84) u112 112),Z994,Z994⟩,⟨(R Z2081 u112 112),(R Z5797 u112 112),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z2939 57),Z7082,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4794 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5308,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2264 u12 12),(R Z6526 u116 116),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3386,Z7328,Z3386,Z3386⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4886 u12 12) u76 76) u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1796,(R Z5495 u91 91),Z1796,Z1796⟩,⟨(R u57 Z2522 57),Z6801,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3635,(R Z7576 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z851 65),Z5052,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z5682,Z1925,Z1925⟩,⟨Z2719,(R Z6909 u98 98),Z2719,Z2719⟩,⟨Z3803,Z7753,Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4735 u12 12) u76 76),Z88,Z88⟩,⟨Z1082,Z5200,Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z5825,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7130,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4817 u12 12) u76 76) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1396,(R Z5375 u112 112),Z1396,Z1396⟩,⟨(R (R Z2318 u46 46) u61 61),Z6719,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3446,Z7407,Z3446,Z3446⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z4915 u84 84),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1822,(R (R Z5535 u93 93) u112 112),Z1822,Z1822⟩,⟨(R Z2584 u58 58),(R Z6827 u116 116),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3670,(R Z7609 u98 98),Z3670,Z3670⟩⟩,⟨⟨Z888,(R Z5080 u84 84),Z888,Z888⟩,⟨(R Z1972 u98 98),Z5702,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2771 u125 125),Z6942,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3841,(R (R Z7810 u98 98) u116 116),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),Z5249,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2187 u98 98),Z5854,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u126 Z3207 126),(R Z7170 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4847 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5444 u91 91),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u126 Z2382 126),Z6741,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3509,Z7489,Z3509,Z3509⟩⟩,⟨⟨Z691,Z4946,Z691,Z691⟩,⟨Z1838,(R (R Z5568 u93 93) u112 112),Z1838,Z1838⟩,⟨Z2651,(R (R Z6861 u98 98) u116 116),Z2651,Z2651⟩,⟨Z3715,(R Z7644 u98 98),Z3715,Z3715⟩⟩,⟨⟨Z922,(R (R Z5113 u84 84) u93 93),Z922,Z922⟩,⟨(R u71 Z2010 71),Z5740,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2846 u63 63),(R Z6980 u116 116),(R Z2846 u63 63),(R Z2846 u63 63)⟩,(R (R Z3973 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4082,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,(R Z5151 u84 84),Z980,Z980⟩,⟨Z2056,Z5775,Z2056,Z2056⟩,⟨(R u64 Z2895 64),Z7055,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z291,(R (R Z4778 u12 12) u76 76),Z291,Z291⟩,⟨Z1235,Z5283,Z1235,Z1235⟩,⟨(R Z2241 u123 123),Z6294,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3353,(R Z7290 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z476,(R (R Z4872 u12 12) u76 76),Z476,Z476⟩,⟨Z1736,(R Z5478 u91 91),Z1736,Z1736⟩,⟨(R u64 Z2462 64),(R Z6777 u116 116),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3579,(R Z7541 u98 98),Z3579,Z3579⟩⟩,⟨⟨(R u96 Z798 96),Z5017,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1900,Z5667,Z1900,Z1900⟩,⟨Z2678,Z6888,Z2678,Z2678⟩,⟨Z3776,Z7723,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4631,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,(R Z5178 u84 84),Z1032,Z1032⟩,⟨(R u57 Z2089 57),Z5802,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2946 57),Z7090,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z4799 u12 12) u76 76) u91 91) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1316,(R Z5321 u91 91),Z1316,Z1316⟩,⟨Z2271,(R Z6602 u98 98),Z2271,Z2271⟩,⟨Z3413,Z7350,Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R (R Z4891 u12 12) u76 76),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1803,(R Z5504 u91 91),Z1803,Z1803⟩,⟨(R u121 Z2542 121),Z6807,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,(R Z7586 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z859,(R (R Z5059 u84 84) u93 93),Z859,Z859⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5687 u112 112),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6918,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3809,(R Z7761 u116 116),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4740 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5214 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2140,Z5833,Z2140,Z2140⟩,⟨(R u57 Z3022 57),Z7134,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4822 u12 12) u76 76) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1415 u12 12) u32 32),Z5395,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2325,Z6724,Z2325,Z2325⟩,⟨Z3469,Z7418,Z3469,Z3469⟩⟩,⟨⟨Z654,(R Z4922 u91 91),Z654,Z654⟩,⟨Z1826,(R Z5542 u93 93),Z1826,Z1826⟩,⟨(R (R Z2610 u98 98) u116 116),Z6835,(R (R Z2610 u98 98) u116 116),(R (R Z2610 u98 98) u116 116)⟩,⟨Z3677,(R Z7616 u116 116),Z3677,Z3677⟩⟩,⟨⟨Z907,(R (R (R Z5088 u84 84) u91 91) u93 93),Z907,Z907⟩,⟨Z1977,Z5714,Z1977,Z1977⟩,⟨(R u126 Z2807 126),Z6953,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3861,Z7823,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4759 u12 12) u76 76) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),Z5254,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,Z5864,Z2196,Z2196⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7217,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4852 u12 12) u76 76) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u1 Z1669 1),(R Z5448 u91 91),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 Z2394 126),Z6748,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3527,Z7496,Z3527,Z3527⟩⟩,⟨⟨(R Z701 u94 94),(R Z4963 u91 91),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1853,(R Z5573 u93 93),Z1853,Z1853⟩,⟨(R (R Z2660 u116 116) u123 123),Z6865,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,⟨Z3726,(R (R Z7665 u98 98) u116 116),Z3726,Z3726⟩⟩,⟨⟨Z941,(R Z5130 u84 84),Z941,Z941⟩,⟨(R u71 Z2018 71),Z5745,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2852,(R Z6993 u98 98),Z2852,Z2852⟩,(R (R Z3985 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4006 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R Z5135 u84 84),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨Z2030,Z5758,Z2030,Z2030⟩,⟨(R u127 Z2859 127),(R Z7011 u98 98),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z247,(R (R (R Z4764 u12 12) u76 76) u84 84),Z247,Z247⟩,⟨Z1194,(R Z5261 u112 112),Z1194,Z1194⟩,⟨Z2216,Z5986,Z2216,Z2216⟩,⟨Z3319,(R Z7266 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4860 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1703 65),(R Z5458 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2423,(R Z6756 u98 98),Z2423,Z2423⟩,⟨Z3547,Z7507,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z710 7),Z4991,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1868 u98 98) u116 116),Z5653,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2667,Z6874,Z2667,Z2667⟩,⟨Z3737,(R Z7683 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4170 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,(R (R Z5158 u84 84) u112 112),Z985,Z985⟩,⟨Z2069,Z5784,Z2069,Z2069⟩,⟨Z2914,Z7064,Z2914,Z2914⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4787 u12 12) u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u121 Z1270 121),(R Z5293 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2247,Z6390,Z2247,Z2247⟩,⟨Z3373,Z7302,Z3373,Z3373⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4878 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1787,(R Z5486 u91 91),Z1787,Z1787⟩,⟨(R u64 Z2474 64),Z6789,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3594,Z7557,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z823 1),(R Z5036 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1914,Z5674,Z1914,Z1914⟩,⟨Z2683,Z6894,Z2683,Z2683⟩,⟨Z3784,(R Z7743 u98 98),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4675,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5185 u84 84),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u121 Z2115 121),Z5814,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2953 121),Z7107,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4805 u12 12) u76 76) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1337 u94 94),Z5354,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6682 u116 116),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3425,(R Z7372 u98 98),Z3425,Z3425⟩⟩,⟨⟨Z618,(R (R Z4898 u12 12) u76 76),Z618,Z618⟩,⟨Z1815,(R Z5524 u93 93),Z1815,Z1815⟩,⟨(R u121 Z2551 121),Z6813,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3651,Z7593,Z3651,Z3651⟩⟩,⟨⟨Z875,(R (R Z5066 u84 84) u112 112),Z875,Z875⟩,⟨Z1953,Z5693,Z1953,Z1953⟩,⟨Z2758,Z6927,Z2758,Z2758⟩,⟨Z3825,(R Z7799 u98 98),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4746 u12 12) u76 76),Z141,Z141⟩,⟨Z1114,(R Z5220 u91 91),Z1114,Z1114⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5841 u112 112),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 Z3090 64),Z7153,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4840 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5415,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2339,Z6732,Z2339,Z2339⟩,⟨Z3489,(R Z7461 u98 98),Z3489,Z3489⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4931,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1831,(R Z5549 u93 93),Z1831,Z1831⟩,⟨Z2620,Z6844,Z2620,Z2620⟩,⟨Z3694,(R Z7628 u116 116),Z3694,Z3694⟩⟩,⟨⟨(R Z912 u84 84),(R (R (R Z5095 u84 84) u91 91) u112 112),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u7 Z1990 7),Z5730,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2816 126),Z6960,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3875,(R Z7838 u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4021 u12 12) u76 76) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z973,(R Z5142 u84 84),Z973,Z973⟩,⟨Z2042,Z5766,Z2042,Z2042⟩,⟨(R u127 Z2868 127),(R Z7020 u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z270,(R (R (R Z4769 u12 12) u76 76) u91 91),Z270,Z270⟩,⟨(R Z1207 u32 32),Z5269,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2224,Z6030,Z2224,Z2224⟩,⟨Z3326,Z7273,Z3326,Z3326⟩⟩,⟨⟨Z459,(R (R Z4864 u12 12) u76 76),Z459,Z459⟩,⟨Z1723,(R Z5465 u91 91),Z1723,Z1723⟩,⟨Z2438,Z6764,Z2438,Z2438⟩,⟨Z3564,Z7515,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z723 7),Z4998,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1873,Z5657,Z1873,Z1873⟩,⟨Z2671,(R Z6879 u116 116),Z2671,Z2671⟩,⟨Z3752,(R Z7695 u116 116),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4535,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z989,(R Z5168 u84 84),Z989,Z989⟩,⟨(R Z2078 u112 112),Z5793,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R Z2928 u128 128),Z7075,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4791 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1296,Z5301,Z1296,Z1296⟩,⟨Z2254,Z6506,Z2254,Z2254⟩,⟨Z3382,Z7322,Z3382,Z3382⟩⟩,⟨⟨Z491,(R (R (R Z4883 u12 12) u76 76) u112 112),Z491,Z491⟩,⟨Z1791,(R (R Z5491 u91 91) u112 112),Z1791,Z1791⟩,⟨(R u57 Z2512 57),Z6795,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,(R Z7564 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z845 65),Z5044,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1922 u69 69),Z5678,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2689,Z6898,Z2689,Z2689⟩,⟨Z3799,Z7749,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4703,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,(R Z5194 u93 93),Z1076,Z1076⟩,⟨(R u121 Z2123 121),(R Z5820 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7123,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1363 u31 31),Z5358,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2295,Z6716,Z2295,Z2295⟩,⟨Z3441,Z7388,Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R Z4905 u84 84),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1819,(R Z5528 u93 93),Z1819,Z1819⟩,⟨Z2576,Z6817,Z2576,Z2576⟩,⟨Z3663,(R Z7605 u98 98),Z3663,Z3663⟩⟩,⟨⟨Z882,(R Z5071 u84 84),Z882,Z882⟩,⟨Z1965,Z5698,Z1965,Z1965⟩,⟨(R Z2767 u125 125),(R Z6938 u98 98),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3837,(R (R Z7806 u98 98) u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1123 u94 94),(R Z5229 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2183 u98 98),(R Z5847 u112 112),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R Z3120 u123 123) u128 128),Z7163,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4844 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R (R Z5428 u91 91) u93 93),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R Z2346 u125 125),Z6737,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3503,Z7479,Z3503,Z3503⟩⟩,⟨⟨Z682,Z4935,Z682,Z682⟩,⟨Z1835,(R Z5564 u93 93),Z1835,Z1835⟩,⟨Z2635,(R Z6858 u98 98),Z2635,Z2635⟩,⟨Z3710,Z7637,Z3710,Z3710⟩⟩,⟨⟨(R Z916 u84 84),(R (R Z5103 u84 84) u93 93),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u7 Z1996 7),(R Z5735 u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2826,Z6975,Z2826,Z2826⟩,⟨(R Z3903 u84 84),(R Z7849 u116 116),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4034 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z977,(R Z5148 u84 84),Z977,Z977⟩,⟨Z2053,(R Z5771 u112 112),Z2053,Z2053⟩,⟨Z2885,Z7043,Z2885,Z2885⟩⟩,⟨⟨Z287,(R (R Z4774 u12 12) u76 76),Z287,Z287⟩,⟨Z1224,Z5274,Z1224,Z1224⟩,⟨(R Z2238 u123 123),Z6206,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3341,Z7283,Z3341,Z3341⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4869 u12 12) u76 76) u112 112),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1732,(R (R Z5474 u91 91) u112 112),Z1732,Z1732⟩,⟨(R (R Z2449 u79 79) u112 112),Z6772,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3570,(R Z7520 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R Z782 u32 32),Z5010,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1897,Z5664,Z1897,Z1897⟩,⟨Z2675,Z6885,Z2675,Z2675⟩,⟨Z3759,(R (R Z7710 u98 98) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4594 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R (R Z5174 u84 84) u112 112),Z1023,Z1023⟩,⟨(R Z2082 u112 112),(R Z5798 u112 112),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2940 57),Z7083,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4795 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1312 u58 58),Z5310,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2266 u12 12),Z6530,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3388,(R Z7330 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4887 u12 12) u76 76) u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1797,(R Z5496 u91 91),Z1797,Z1797⟩,⟨(R u121 Z2535 121),Z6802,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3637,Z7578,Z3637,Z3637⟩⟩,⟨⟨(R u65 Z853 65),Z5054,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,Z5683,Z1928,Z1928⟩,⟨Z2735,Z6911,Z2735,Z2735⟩,⟨Z3805,Z7754,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4736 u12 12) u76 76) u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R Z5201 u112 112),Z1088,Z1088⟩,⟨Z2131,Z5826,Z2131,Z2131⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7131,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z4819 u12 12) u76 76) u93 93) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1398,Z5376,Z1398,Z1398⟩,⟨(R (R Z2319 u46 46) u61 61),Z6720,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3454,(R Z7409 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R Z4917 u84 84),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z1823,(R Z5538 u93 93),Z1823,Z1823⟩,⟨(R (R Z2585 u54 54) u58 58),Z6829,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3671,(R (R Z7610 u98 98) u116 116),Z3671,Z3671⟩⟩,⟨⟨Z895,(R (R Z5081 u84 84) u112 112),Z895,Z895⟩,⟨(R Z1973 u98 98),Z5703,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u126 Z2800 126),Z6946,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3854,(R (R Z7813 u98 98) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4756 u12 12) u76 76) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1128 u94 94),Z5250,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2188 u98 98),Z5855,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7177,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4849 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1659,(R Z5445 u91 91),Z1659,Z1659⟩,⟨(R u126 Z2384 126),Z6743,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3512,Z7490,Z3512,Z3512⟩⟩,⟨⟨Z693,(R Z4954 u91 91),Z693,Z693⟩,⟨Z1839,(R (R Z5569 u93 93) u112 112),Z1839,Z1839⟩,⟨Z2652,(R Z6862 u98 98),Z2652,Z2652⟩,⟨Z3716,Z7647,Z3716,Z3716⟩⟩,⟨⟨Z926,(R Z5127 u84 84),Z926,Z926⟩,⟨(R u71 Z2012 71),Z5741,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2848,Z6985,Z2848,Z2848⟩,(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4098,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z981,(R Z5152 u84 84),Z981,Z981⟩,⟨Z2057,Z5776,Z2057,Z2057⟩,⟨(R u64 Z2896 64),Z7058,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z293,(R (R Z4781 u12 12) u76 76),Z293,Z293⟩,⟨(R u57 Z1239 57),(R Z5285 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z6354,Z2242,Z2242⟩,⟨Z3355,Z7293,Z3355,Z3355⟩⟩,⟨⟨Z483,(R (R Z4873 u12 12) u76 76),Z483,Z483⟩,⟨Z1738,(R Z5479 u91 91),Z1738,Z1738⟩,⟨Z2463,Z6780,Z2463,Z2463⟩,⟨Z3585,(R Z7542 u98 98),Z3585,Z3585⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z5019,(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1902,Z5669,Z1902,Z1902⟩,⟨Z2679,Z6889,Z2679,Z2679⟩,⟨Z3778,(R Z7725 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4655 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1034,(R Z5179 u84 84),Z1034,Z1034⟩,⟨(R u57 Z2095 57),Z5805,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),(R Z7093 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R (R (R Z4801 u12 12) u76 76) u91 91),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87)⟩,⟨Z1317,(R Z5328 u93 93),Z1317,Z1317⟩,⟨Z2276,(R (R Z6622 u98 98) u116 116),Z2276,Z2276⟩,⟨Z3415,(R Z7351 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4892 u12 12) u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1805,(R Z5506 u91 91),Z1805,Z1805⟩,⟨(R u121 Z2544 121),Z6808,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3644,(R Z7589 u98 98),Z3644,Z3644⟩⟩,⟨⟨Z864,(R Z5062 u84 84),Z864,Z864⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5688 u112 112),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6919,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3818,(R Z7764 u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4741 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R (R Z5215 u91 91) u112 112),Z1103,Z1103⟩,⟨Z2145,Z5835,Z2145,Z2145⟩,⟨(R u57 Z3032 57),(R Z7135 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4823 u12 12) u76 76) u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1433 96),(R Z5397 u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2330,Z6725,Z2330,Z2330⟩,⟨Z3470,(R Z7421 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z657,Z4925,Z657,Z657⟩,⟨Z1827,(R (R Z5544 u93 93) u112 112),Z1827,Z1827⟩,⟨(R Z2611 u98 98),(R Z6837 u116 116),(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3689,(R Z7621 u116 116),Z3689,Z3689⟩⟩,⟨⟨Z908,(R (R Z5090 u84 84) u91 91),Z908,Z908⟩,⟨(R u7 Z1981 7),Z5715,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2809 126),Z6954,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3862,(R Z7825 u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5255,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z5866,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7220,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4855 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1672 1),(R Z5450 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2396 u112 112),Z6749,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3531,Z7497,Z3531,Z3531⟩⟩,⟨⟨(R Z702 u94 94),(R Z4964 u91 91),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1862,(R Z5575 u93 93),Z1862,Z1862⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6867 u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3727,Z7673,Z3727,Z3727⟩⟩,⟨⟨Z942,(R (R Z5131 u84 84) u112 112),Z942,Z942⟩,⟨(R u71 Z2019 71),Z5748,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z2853 127),Z6995,(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R (R Z3986 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4010 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5136 u84 84),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2035,Z5759,Z2035,Z2035⟩,⟨(R u127 Z2862 127),(R Z7012 u98 98),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z267,(R (R (R Z4765 u12 12) u76 76) u84 84),Z267,Z267⟩,⟨Z1195,Z5265,Z1195,Z1195⟩,⟨Z2217,Z5990,Z2217,Z2217⟩,⟨Z3321,(R Z7267 u98 98),Z3321,Z3321⟩⟩,⟨⟨Z436,(R (R (R Z4861 u12 12) u76 76) u112 112),Z436,Z436⟩,⟨(R u65 Z1704 65),(R Z5461 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2425 u63 63),Z6757,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3550,Z7508,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z714 7),Z4994,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1869 u116 116),Z5654,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2668,Z6875,Z2668,Z2668⟩,⟨Z3738,(R Z7689 u98 98),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4177 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,(R Z5163 u84 84),Z986,Z986⟩,⟨Z2072,Z5786,Z2072,Z2072⟩,⟨Z2920,Z7068,Z2920,Z2920⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4788 u12 12) u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1271 121),(R Z5294 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,(R Z6394 u116 116),Z2248,Z2248⟩,⟨Z3375,Z7303,Z3375,Z3375⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4879 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1788,(R (R Z5488 u91 91) u112 112),Z1788,Z1788⟩,⟨(R Z2476 u46 46),(R Z6791 u116 116),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3595,(R Z7559 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z830 1),(R Z5037 u112 112),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1919 u69 69),Z5675,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2684,Z6895,Z2684,Z2684⟩,⟨Z3786,(R Z7744 u98 98),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4695,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R Z5188 u84 84),(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨(R u121 Z2117 121),(R Z5817 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2961 121),(R Z7110 u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z4806 u12 12) u76 76) u91 91) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1339 u94 94),Z5355,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2292 u76 76),(R Z6702 u116 116),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3427,(R Z7373 u98 98),Z3427,Z3427⟩⟩,⟨⟨Z620,(R (R Z4899 u12 12) u76 76),Z620,Z620⟩,⟨Z1816,(R (R Z5525 u93 93) u112 112),Z1816,Z1816⟩,⟨Z2556,Z6814,Z2556,Z2556⟩,⟨Z3653,Z7594,Z3653,Z3653⟩⟩,⟨⟨Z877,(R Z5067 u84 84),Z877,Z877⟩,⟨Z1954,Z5694,Z1954,Z1954⟩,⟨Z2761,Z6928,Z2761,Z2761⟩,⟨Z3830,(R (R Z7801 u98 98) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4747 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1115,(R Z5225 u93 93),Z1115,Z1115⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5843 u112 112),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3095 u58 58),Z7154,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4841 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z5419 u91 91) u93 93),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R Z2342 u125 125),Z6733,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3498,(R Z7464 u98 98),Z3498,Z3498⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4932,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1832,(R Z5551 u93 93),Z1832,Z1832⟩,⟨Z2623,(R Z6846 u116 116),Z2623,Z2623⟩,⟨Z3696,(R Z7630 u116 116),Z3696,Z3696⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5096 u84 84) u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1992 7),(R Z5732 u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2818 126),Z6961,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3881,(R Z7844 u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4022 u12 12) u76 76) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z974,(R Z5144 u84 84),Z974,Z974⟩,⟨Z2044,(R Z5768 u112 112),Z2044,Z2044⟩,⟨(R Z2874 u87 87),(R Z7025 u116 116),(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨Z272,(R (R (R Z4770 u12 12) u76 76) u93 93),Z272,Z272⟩,⟨(R Z1208 u32 32),(R Z5270 u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2226,Z6074,Z2226,Z2226⟩,⟨Z3327,(R Z7276 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z460,(R (R Z4865 u12 12) u76 76),Z460,Z460⟩,⟨Z1724,(R (R Z5466 u91 91) u112 112),Z1724,Z1724⟩,⟨(R u127 Z2439 127),Z6766,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3566,Z7516,Z3566,Z3566⟩⟩,⟨⟨Z758,Z5000,Z758,Z758⟩,⟨Z1879,Z5658,Z1879,Z1879⟩,⟨Z2672,(R Z6881 u116 116),Z2672,Z2672⟩,⟨Z3754,(R Z7705 u98 98),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z35,Z4566,Z35,Z35⟩,⟨Z990,(R Z5170 u84 84),Z990,Z990⟩,⟨Z2079,Z5794,Z2079,Z2079⟩,⟨(R (R Z2929 u116 116) u128 128),Z7077,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4792 u12 12) u76 76) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1302,Z5303,Z1302,Z1302⟩,⟨Z2256,Z6510,Z2256,Z2256⟩,⟨Z3384,Z7326,Z3384,Z3384⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4884 u12 12) u76 76) u112 112),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1793,(R (R Z5492 u91 91) u112 112),Z1793,Z1793⟩,⟨(R u57 Z2518 57),Z6796,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,Z7568,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z847 65),Z5045,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1923 u69 69),(R Z5680 u112 112),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2690,(R Z6899 u116 116),Z2690,Z2690⟩,⟨Z3800,Z7750,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,Z5198,Z1077,Z1077⟩,⟨(R u121 Z2125 121),(R Z5821 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7126 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1365,Z5361,Z1365,Z1365⟩,⟨Z2310,Z6717,Z2310,Z2310⟩,⟨Z3443,(R Z7390 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4912 u84 84),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1820,(R Z5529 u93 93),Z1820,Z1820⟩,⟨(R (R Z2581 u54 54) u58 58),Z6818,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3665,(R Z7607 u98 98),Z3665,Z3665⟩⟩,⟨⟨Z885,(R (R Z5073 u84 84) u91 91),Z885,Z885⟩,⟨Z1966,Z5699,Z1966,Z1966⟩,⟨(R Z2769 u125 125),Z6939,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3839,(R Z7808 u98 98),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4752 u12 12) u76 76) u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1124 u94 94),(R Z5231 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2185,(R Z5848 u112 112),Z2185,Z2185⟩,⟨(R u126 Z3204 126),(R Z7165 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4845 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R Z5429 u91 91) u93 93),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R Z2347 u125 125),Z6738,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3505,(R Z7481 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z683,Z4940,Z683,Z683⟩,⟨Z1836,(R (R Z5566 u93 93) u112 112),Z1836,Z1836⟩,⟨Z2637,(R Z6859 u98 98),Z2637,Z2637⟩,⟨Z3712,Z7639,Z3712,Z3712⟩⟩,⟨⟨Z917,(R (R (R Z5108 u84 84) u93 93) u112 112),Z917,Z917⟩,⟨(R u7 Z1997 7),(R Z5736 u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2832,Z6976,Z2832,Z2832⟩,(R Z3947 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4038 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z978,(R Z5149 u84 84),Z978,Z978⟩,⟨Z2054,(R Z5772 u112 112),Z2054,Z2054⟩,⟨(R u64 Z2886 64),(R Z7051 u116 116),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z288,(R (R Z4775 u12 12) u76 76),Z288,Z288⟩,⟨(R u96 Z1228 96),Z5275,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2239 u123 123),Z6238,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3351,(R Z7285 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z472,(R (R Z4870 u12 12) u76 76),Z472,Z472⟩,⟨Z1734,(R Z5475 u91 91),Z1734,Z1734⟩,⟨Z2459,Z6774,Z2459,Z2459⟩,⟨Z3572,(R Z7529 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5014 u112 112),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1898,(R Z5665 u112 112),Z1898,Z1898⟩,⟨Z2676,Z6886,Z2676,Z2676⟩,⟨Z3763,Z7713,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4602,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1028,(R (R Z5175 u84 84) u112 112),Z1028,Z1028⟩,⟨Z2083,(R Z5799 u112 112),Z2083,Z2083⟩,⟨(R u57 Z2941 57),Z7084,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4796 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5315 u91 91),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2268 u12 12),Z6550,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3390,Z7337,Z3390,Z3390⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4889 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1799,(R Z5497 u91 91),Z1799,Z1799⟩,⟨(R u121 Z2538 121),(R Z6804 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3639,Z7581,Z3639,Z3639⟩⟩,⟨⟨(R u65 Z854 65),(R Z5057 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,Z5684,Z1931,Z1931⟩,⟨(R (R Z2740 u54 54) u61 61),Z6912,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3806,(R Z7757 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4737 u12 12) u76 76) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5203,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2136,Z5828,Z2136,Z2136⟩,⟨(R u57 Z3020 57),Z7132,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1403,(R Z5383 u112 112),Z1403,Z1403⟩,⟨(R (R Z2320 u46 46) u61 61),Z6721,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3456,Z7412,Z3456,Z3456⟩⟩,⟨⟨Z652,(R Z4919 u84 84),Z652,Z652⟩,⟨Z1824,(R Z5539 u93 93),Z1824,Z1824⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6831 u98 98),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3674,Z7613,Z3674,Z3674⟩⟩,⟨⟨Z897,(R Z5082 u84 84),Z897,Z897⟩,⟨(R Z1975 u98 98),Z5705,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u126 Z2803 126),(R Z6951 u98 98),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3858,(R (R Z7815 u98 98) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4757 u12 12) u76 76) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1132 7),(R Z5251 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2189,Z5858,Z2189,Z2189⟩,⟨(R u127 (R u95 Z3257 95) 127),(R Z7186 u116 116),(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4850 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1663 1),(R Z5446 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2391 126),Z6744,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3519,Z7491,Z3519,Z3519⟩⟩,⟨⟨Z696,(R (R Z4959 u91 91) u112 112),Z696,Z696⟩,⟨Z1849,(R (R Z5570 u93 93) u112 112),Z1849,Z1849⟩,⟨Z2655,Z6863,Z2655,Z2655⟩,⟨Z3722,(R Z7650 u116 116),Z3722,Z3722⟩⟩,⟨⟨Z938,(R Z5128 u84 84),Z938,Z938⟩,⟨(R u71 Z2013 71),Z5743,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2850 u63 63),Z6988,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4103,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,(R Z5154 u84 84),Z982,Z982⟩,⟨Z2059,Z5777,Z2059,Z2059⟩,⟨Z2897,(R Z7060 u98 98),Z2897,Z2897⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4782 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u57 Z1242 57),Z5287,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,Z6362,Z2243,Z2243⟩,⟨Z3357,Z7294,Z3357,Z3357⟩⟩,⟨⟨Z484,(R (R Z4874 u12 12) u76 76),Z484,Z484⟩,⟨Z1765,(R (R Z5481 u91 91) u112 112),Z1765,Z1765⟩,⟨(R u64 Z2471 64),Z6782,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3589,(R (R Z7544 u98 98) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z811,Z5021,Z811,Z811⟩,⟨Z1903,Z5670,Z1903,Z1903⟩,⟨Z2680,Z6890,Z2680,Z2680⟩,⟨Z3780,(R Z7728 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4661 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,(R Z5180 u84 84),Z1046,Z1046⟩,⟨(R u57 Z2100 57),Z5808,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7096,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z334,(R (R (R Z4802 u12 12) u76 76) u91 91),Z334,Z334⟩,⟨Z1322,(R (R Z5333 u93 93) u112 112),Z1322,Z1322⟩,⟨Z2282,Z6634,Z2282,Z2282⟩,⟨Z3417,Z7357,Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R (R Z4894 u12 12) u76 76),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨Z1808,(R Z5521 u93 93),Z1808,Z1808⟩,⟨(R u121 Z2547 121),(R Z6810 u98 98),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,Z7590,Z3645,Z3645⟩⟩,⟨⟨Z866,(R Z5063 u84 84),Z866,Z866⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5689 u112 112),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2748,(R Z6924 u98 98),Z2748,Z2748⟩,⟨Z3821,(R Z7766 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4742 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R Z5216 u91 91),Z1105,Z1105⟩,⟨Z2151,(R Z5838 u112 112),Z2151,Z2151⟩,⟨(R u57 Z3033 57),(R Z7146 u98 98),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R Z5398 u112 112),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨Z2332,Z6726,Z2332,Z2332⟩,⟨Z3471,(R Z7442 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z663,Z4926,Z663,Z663⟩,⟨Z1828,(R Z5545 u93 93),Z1828,Z1828⟩,⟨(R (R Z2612 u98 98) u116 116),(R Z6840 u98 98),(R (R Z2612 u98 98) u116 116),(R (R Z2612 u98 98) u116 116)⟩,⟨Z3690,Z7623,Z3690,Z3690⟩⟩,⟨⟨Z909,(R (R Z5091 u84 84) u91 91),Z909,Z909⟩,⟨(R u7 Z1984 7),Z5722,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2812 126),Z6955,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3864,(R Z7828 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z4761 u12 12) u76 76) u84 84) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),Z5256,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2204,Z5869,Z2204,Z2204⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7225 u116 116),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4856 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1698 65),(R Z5451 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2401,Z6751,Z2401,Z2401⟩,⟨Z3534,(R Z7499 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R Z703 u94 94),(R Z4967 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z5579 u93 93),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R (R Z2663 u116 116) u123 123),Z6869,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z3729,Z7674,Z3729,Z3729⟩⟩,⟨⟨Z943,(R Z5132 u84 84),Z943,Z943⟩,⟨(R u71 Z2021 71),Z5750,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2854,Z6996,Z2854,Z2854⟩,(R (R (R Z3990 u12 12) u76 76) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4014 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z971,(R Z5138 u84 84),Z971,Z971⟩,⟨Z2036,Z5762,Z2036,Z2036⟩,⟨Z2863,(R (R Z7014 u98 98) u116 116),Z2863,Z2863⟩⟩,⟨⟨Z268,(R (R (R Z4766 u12 12) u76 76) u84 84),Z268,Z268⟩,⟨(R Z1203 u32 32),Z5266,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2220,Z6002,Z2220,Z2220⟩,⟨Z3322,(R Z7268 u98 98),Z3322,Z3322⟩⟩,⟨⟨Z440,(R (R Z4862 u12 12) u76 76),Z440,Z440⟩,⟨(R Z1706 u98 98),(R Z5462 u91 91),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R Z2426 u63 63),Z6760,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3551,(R Z7510 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z716 7),(R Z4995 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1870 u98 98) u116 116),Z5655,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨Z2669,(R Z6876 u116 116),Z2669,Z2669⟩,⟨Z3739,Z7692,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4403 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z987,(R (R Z5165 u84 84) u112 112),Z987,Z987⟩,⟨Z2075,Z5790,Z2075,Z2075⟩,⟨(R (R Z2925 u116 116) u128 128),Z7069,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4789 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z5295 u112 112),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2250,Z6410,Z2250,Z2250⟩,⟨Z3376,(R Z7318 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4880 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1789,(R (R Z5489 u91 91) u112 112),Z1789,Z1789⟩,⟨Z2507,Z6793,Z2507,Z2507⟩,⟨Z3596,Z7561,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z840 65),(R Z5038 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1920 u69 69),Z5676,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2685,Z6896,Z2685,Z2685⟩,⟨Z3789,(R (R Z7746 u98 98) u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4699,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1074 u69 69) u93 93),(R Z5190 u84 84),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R u121 Z2119 121),(R Z5818 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2962 121),Z7113,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1340 u94 94),(R Z5356 u112 112),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6713,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3428,(R (R Z7375 u98 98) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z621,(R (R Z4901 u12 12) u76 76),Z621,Z621⟩,⟨Z1817,(R Z5526 u93 93),Z1817,Z1817⟩,⟨Z2560,Z6815,Z2560,Z2560⟩,⟨Z3658,(R Z7595 u116 116),Z3658,Z3658⟩⟩,⟨⟨Z879,(R Z5068 u84 84),Z879,Z879⟩,⟨Z1959,Z5695,Z1959,Z1959⟩,⟨Z2764,Z6932,Z2764,Z2764⟩,⟨Z3833,(R Z7803 u98 98),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4748 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1118,(R Z5227 u93 93),Z1118,Z1118⟩,⟨Z2166,(R Z5844 u112 112),Z2166,Z2166⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),(R Z7156 u116 116),(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z386,(R (R (R Z4842 u12 12) u76 76) u112 112),Z386,Z386⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5423 u91 91) u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2344 u125 125),Z6734,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3500,(R (R Z7466 u98 98) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z679,Z4933,Z679,Z679⟩,⟨Z1833,(R Z5557 u93 93),Z1833,Z1833⟩,⟨Z2630,(R Z6856 u98 98),Z2630,Z2630⟩,⟨Z3707,(R Z7632 u116 116),Z3707,Z3707⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z5098 u84 84) u91 91),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5733 u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2821,Z6965,Z2821,Z2821⟩,⟨(R (R Z3895 u12 12) u76 76),(R Z7846 u116 116),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4026 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z975,(R Z5145 u84 84),Z975,Z975⟩,⟨Z2047,(R Z5769 u112 112),Z2047,Z2047⟩,⟨Z2878,(R Z7029 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z284,(R (R Z4772 u12 12) u76 76),Z284,Z284⟩,⟨(R u96 Z1222 96),Z5271,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2233,Z6154,Z2233,Z2233⟩,⟨Z3328,Z7278,Z3328,Z3328⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4866 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1726,(R Z5471 u91 91),Z1726,Z1726⟩,⟨(R u127 Z2441 127),Z6769,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3568,Z7517,Z3568,Z3568⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5005 u112 112),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1893,Z5660,Z1893,Z1893⟩,⟨Z2673,(R Z6883 u116 116),Z2673,Z2673⟩,⟨Z3756,(R Z7707 u98 98),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4571,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z992,(R (R Z5172 u84 84) u112 112),Z992,Z992⟩,⟨(R Z2080 u112 112),(R Z5796 u112 112),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R (R Z2930 u116 116) u128 128),Z7078,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4793 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5305,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2259,Z6514,Z2259,Z2259⟩,⟨Z3385,Z7327,Z3385,Z3385⟩⟩,⟨⟨Z493,(R (R (R Z4885 u12 12) u76 76) u112 112),Z493,Z493⟩,⟨Z1794,(R Z5494 u91 91),Z1794,Z1794⟩,⟨(R u57 Z2521 57),Z6799,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3633,Z7572,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z849 65),Z5049,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z5681,Z1924,Z1924⟩,⟨Z2691,Z6900,Z2691,Z2691⟩,⟨Z3801,(R Z7752 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4734 u12 12) u76 76),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1079,Z5199,Z1079,Z1079⟩,⟨(R u121 Z2126 121),Z5823,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7129 u98 98),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1394,(R Z5366 u112 112),Z1394,Z1394⟩,⟨(R (R Z2316 u46 46) u61 61),Z6718,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3445,(R Z7393 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R (R Z4914 u84 84) u112 112),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1821,(R Z5530 u93 93),Z1821,Z1821⟩,⟨(R (R Z2582 u54 54) u58 58),Z6822,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3668,(R Z7608 u98 98),Z3668,Z3668⟩⟩,⟨⟨Z887,(R (R Z5074 u84 84) u93 93),Z887,Z887⟩,⟨(R Z1971 u98 98),Z5700,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R Z2770 u125 125),Z6941,(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3840,(R Z7809 u98 98),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z180,(R (R (R (R Z4753 u12 12) u76 76) u84 84) u91 91),Z180,Z180⟩,⟨(R Z1126 u94 94),(R Z5233 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2186 u98 98),(R Z5850 u112 112),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u126 Z3205 126),(R Z7168 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4846 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 Z1649 96),(R Z5443 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u126 Z2380 126),(R Z6740 u98 98),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3506,(R Z7484 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z689,(R Z4945 u112 112),Z689,Z689⟩,⟨Z1837,(R (R Z5567 u93 93) u112 112),Z1837,Z1837⟩,⟨Z2639,(R Z6860 u98 98),Z2639,Z2639⟩,⟨Z3713,(R Z7641 u116 116),Z3713,Z3713⟩⟩,⟨⟨Z919,(R (R Z5112 u84 84) u93 93),Z919,Z919⟩,⟨(R u71 Z2007 71),Z5738,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2838,Z6978,Z2838,Z2838⟩,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4042 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,(R (R Z5150 u84 84) u112 112),Z979,Z979⟩,⟨Z2055,Z5774,Z2055,Z2055⟩,⟨Z2888,Z7054,Z2888,Z2888⟩⟩,⟨⟨Z289,(R (R (R Z4777 u12 12) u76 76) u112 112),Z289,Z289⟩,⟨(R (R Z1231 u84 84) u87 87),Z5282,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R Z2240 u123 123),(R Z6286 u116 116),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3352,(R Z7288 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z473,(R (R Z4871 u12 12) u76 76),Z473,Z473⟩,⟨Z1735,(R Z5476 u91 91),Z1735,Z1735⟩,⟨Z2461,Z6775,Z2461,Z2461⟩,⟨Z3574,(R Z7539 u98 98),Z3574,Z3574⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z5015,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1899,Z5666,Z1899,Z1899⟩,⟨Z2677,Z6887,Z2677,Z2677⟩,⟨Z3775,(R Z7716 u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4627,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1030,(R (R Z5176 u84 84) u112 112),Z1030,Z1030⟩,⟨(R u57 Z2086 57),(R Z5800 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2945 57),(R Z7087 u98 98),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4797 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5320 u91 91) u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2270,(R Z6562 u116 116),Z2270,Z2270⟩,⟨Z3412,Z7346,Z3412,Z3412⟩⟩,⟨⟨Z519,(R (R Z4890 u12 12) u76 76),Z519,Z519⟩,⟨Z1802,(R Z5501 u91 91),Z1802,Z1802⟩,⟨(R u121 Z2541 121),Z6806,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3641,Z7584,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5058 u84 84) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,Z5685,Z1937,Z1937⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6915 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3808,Z7759,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4739 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5210 u91 91),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2138,Z5830,Z2138,Z2138⟩,⟨(R u57 Z3021 57),Z7133,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1409,(R Z5390 u112 112),Z1409,Z1409⟩,⟨Z2323,(R Z6723 u98 98),Z2323,Z2323⟩,⟨Z3458,Z7413,Z3458,Z3458⟩⟩,⟨⟨Z653,Z4921,Z653,Z653⟩,⟨Z1825,(R Z5540 u93 93),Z1825,Z1825⟩,⟨(R (R Z2607 u98 98) u116 116),Z6832,(R (R Z2607 u98 98) u116 116),(R (R Z2607 u98 98) u116 116)⟩,⟨Z3675,Z7614,Z3675,Z3675⟩⟩,⟨⟨Z899,(R Z5086 u84 84),Z899,Z899⟩,⟨(R Z1976 u98 98),Z5711,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u126 Z2806 126),Z6952,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3859,(R (R Z7817 u98 98) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4758 u12 12) u76 76) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),Z5252,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,Z5860,Z2194,Z2194⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7203,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4851 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u1 Z1666 1),(R (R Z5447 u91 91) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2393 126),(R Z6746 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3524,Z7495,Z3524,Z3524⟩⟩,⟨⟨(R Z699 u94 94),(R Z4960 u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1851,(R Z5572 u93 93),Z1851,Z1851⟩,⟨Z2658,Z6864,Z2658,Z2658⟩,⟨Z3725,(R Z7661 u98 98),Z3725,Z3725⟩⟩,⟨⟨Z940,(R Z5129 u84 84),Z940,Z940⟩,⟨(R u71 Z2016 71),Z5744,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2851 u63 63),(R Z6990 u116 116),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R Z3982 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4150 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z983,(R Z5155 u84 84),Z983,Z983⟩,⟨Z2062,Z5780,Z2062,Z2062⟩,⟨(R u64 Z2898 64),Z7061,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z4784 u12 12) u76 76) u91 91),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u57 Z1244 57),Z5290,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2244,Z6382,Z2244,Z2244⟩,⟨Z3359,(R Z7299 u98 98),Z3359,Z3359⟩⟩,⟨⟨Z485,(R (R (R Z4876 u12 12) u76 76) u112 112),Z485,Z485⟩,⟨Z1770,(R Z5482 u91 91),Z1770,Z1770⟩,⟨Z2472,(R Z6785 u98 98),Z2472,Z2472⟩,⟨Z3591,Z7547,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z814 1),Z5027,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1905,Z5672,Z1905,Z1905⟩,⟨Z2681,Z6891,Z2681,Z2681⟩,⟨Z3782,(R Z7730 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4663 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1056,(R Z5181 u84 84),Z1056,Z1056⟩,⟨(R u57 Z2102 57),Z5809,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2951 121),Z7097,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1328,Z5352,Z1328,Z1328⟩,⟨(R Z2289 u112 112),(R Z6646 u116 116),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3422,(R Z7360 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z599,(R (R Z4895 u12 12) u76 76),Z599,Z599⟩,⟨Z1813,(R Z5522 u93 93),Z1813,Z1813⟩,⟨(R u121 Z2548 121),Z6811,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,Z7591,Z3647,Z3647⟩⟩,⟨⟨Z868,(R Z5064 u84 84),Z868,Z868⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5690 u112 112),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2755,Z6925,Z2755,Z2755⟩,⟨Z3823,(R Z7768 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4744 u12 12) u76 76) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R Z5218 u91 91),Z1108,Z1108⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5839 u112 112),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3034 57),(R Z7147 u98 98),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4838 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1464,(R Z5400 u112 112),Z1464,Z1464⟩,⟨Z2334,Z6727,Z2334,Z2334⟩,⟨Z3472,Z7448,Z3472,Z3472⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4927,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1829,(R Z5547 u93 93),Z1829,Z1829⟩,⟨Z2613,Z6841,Z2613,Z2613⟩,⟨Z3691,Z7624,Z3691,Z3691⟩⟩,⟨⟨Z910,(R (R Z5092 u84 84) u91 91),Z910,Z910⟩,⟨(R u7 Z1986 7),Z5723,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2813 126),(R Z6957 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3866,(R Z7830 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),Z5259,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,Z5958,Z2207,Z2207⟩,⟨Z3317,Z7241,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4857 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1700 65),(R Z5452 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2402,Z6753,Z2402,Z2402⟩,⟨Z3545,Z7505,Z3545,Z3545⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4972 u93 93) u112 112),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1866 u98 98),(R Z5582 u93 93),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R Z2664 u116 116) u123 123),Z6870,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,⟨Z3733,(R Z7676 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R Z5133 u84 84),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R u71 Z2022 71),(R Z5754 u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 Z2856 127),(R Z6999 u116 116),(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R (R (R Z3994 u12 12) u76 76) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36601 ok36601)
