import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s39631 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131950455947275) (lf 6789194543922755797030) (lf 90117)) (node (lf 12013887651) (lf 14362329174) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 1117019159881777254) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454227529) (lf 630578721601978376) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 109960827576454) (lf 918839886428602432) (lf 109960827576454) (lf 109960827576454)) (node (lf 1062946280693907620) (lf 7527136372163099492404) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13758931085) (lf 1130488178797658132) (lf 13758931085) (lf 13758931085)) (node (lf 2056419) (lf 8191120055436793167880) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 126454307012636) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740197) (lf 102263037968442) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098995421161226388) (lf 138001863180320) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244301) (lf 7969759128750899150860) (lf 3244301) (lf 3244301))) (node (node (lf 50031738740763) (lf 1026906485403975708) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 9150666034429723279432) (lf 12819325087) (lf 12819325087)) (node (lf 105785658223678075989245982) (lf 1130522265537675312) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162439) (lf 909808495569223700) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138823) (lf 1116978478823964700) (lf 792726999885283370) (lf 1138823)) (node (lf 1026919682631049378) (lf 1032298) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259987013) (lf 1130494775062216712) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676909) (lf 675614713043927048) (lf 15906676909) (lf 15906676909))) (node (node (lf 81000834017453136398098442) (lf 1117002668079775816) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879702695) (lf 918833288486420532) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 134700107366420) (lf 16040714443) (lf 16040714443)) (node (lf 16712130775) (lf 7305793433487435923464) (lf 16712130775) (lf 16712130775))) (node (node (lf 5704491029) (lf 774704906270769180) (lf 5704491029) (lf 5704491029)) (node (lf 16577405079) (lf 8412670166292385923136) (lf 16577405079) (lf 16577405079)) (node (lf 8191327264458147414166) (lf 1130507971080994852) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162395) (lf 6124994653782087483412) (lf 3162395) (lf 3162395))) (node (node (lf 8043618171440365453450) (lf 126455380754476) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953518256) (lf 9150666036628746534988) (lf 12953518256) (lf 12953518256)) (node (lf 15504023779) (lf 1130512370872401982) (lf 15504023779) (lf 15504023779)) (node (lf 3539277) (lf 7969786155846221561878) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1409392645) (lf 15436177510) (lf 882806689014251576) (lf 1409392645)) (node (lf 58827831877675) (lf 8486367059599694495788) (lf 58827831877675) (lf 58827831877675)) (node (lf 14564270277) (lf 1103503963624030216) (lf 14564270277) (lf 14564270277)) (node (lf 132507192058031) (lf 6272586614173472079880) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 647199) (lf 1080981567373705302) (lf 647199) (lf 647199)) (node (lf 11216124835161333678096) (lf 1116991671688314932) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1974473) (lf 1130512368188047382) (lf 1974473) (lf 1974473)) (node (lf 2056379) (lf 5682263784414951669772) (lf 2056379) (lf 2056379))) (node (node (lf 954862087519248516) (lf 837755299711893532) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8120639541) (lf 9150611986836148224064) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 1103489671985922086) (lf 14564384981) (lf 14564384981)) (node (lf 3309863) (lf 8191048004439824875540) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 131953878499386) (lf 1302559) (lf 1302559)) (node (lf 55530505183301) (lf 8486484176279750525014) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497435301) (lf 134703328591940) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375461) (lf 891797393312579610) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1105927) (lf 94567329153068) (lf 1071964470836527172) (lf 1105927)) (node (lf 26941055131661) (lf 8486484153190006341676) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416455883) (lf 1130500272888872972) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 74773770272776) (lf 974947) (lf 974947))) (node (node (lf 1695919) (lf 126452293746699) (lf 1695919) (lf 1695919)) (node (lf 1482931) (lf 8855337977568157040698) (lf 1482931) (lf 1482931)) (node (lf 14698569923) (lf 1130512368456482842) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 6125012663782550487052) (lf 3195139) (lf 3195139))) (node (node (lf 5973155863) (lf 9150485866255372320796) (lf 5973155863) (lf 5973155863)) (node (lf 1126002723126591642) (lf 8855392028460266979400) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 122610245066907) (lf 1130514568553513002) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391797) (lf 7305676346494193844244) (lf 3391797) (lf 3391797))) (node (node (lf 14966841503) (lf 126457259802696) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 119855224012890) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941351) (lf 134704670769240) (lf 135805726941351) (lf 135805726941351)) (node (lf 3285391) (lf 909835981346619424) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 774704907143184412) (lf 7453313359374526644262) (lf 155659)) (node (lf 29140078338083) (lf 14630764634) (lf 29140078338083) (lf 29140078338083)) (node (lf 118211393167559) (lf 1117024657439916144) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196222757368004680) (lf 6124985639985762959368) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 221195) (lf 1116998269764829248) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 9150449850652492824628) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 1130493676355878932) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 7969786148149640167432) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 10470015004) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319140) (lf 7896107289032050409536) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48934106488855) (lf 138002265882656) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 792710507210866700) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897477251082) (lf 85770363551772) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356228129) (lf 954875279644983372) (lf 35738356228129) (lf 35738356228129)) (node (lf 14967038159) (lf 1130534360165761072) (lf 14967038159) (lf 14967038159)) (node (lf 3293511) (lf 7969687076654419230742) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1204363) (lf 11543863340) (lf 972870984980430890) (lf 1204363)) (node (lf 1026919682631049348) (lf 7822230229749414133804) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259986953) (lf 1103483072902791176) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856929895) (lf 6493929528659879837704) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112711552966797) (lf 981896878281670732) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 954862084163272756) (lf 12819226795) (lf 12819226795)) (node (lf 13893214409) (lf 134700240994326) (lf 13893214409) (lf 13893214409)) (node (lf 2023639) (lf 7453376393276635529224) (lf 2023639) (lf 2023639))) (node (node (lf 99516339626131) (lf 7527082315773431414812) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819161239) (lf 954868682575216704) (lf 12819161239) (lf 12819161239)) (node (lf 9076798001593970114710) (lf 1103492970386636836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293467) (lf 7453160227091591118868) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236557) (lf 105565196386356) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 8855401042256591503444) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 1130525565012131902) (lf 15504007331) (lf 15504007331)) (node (lf 3473749) (lf 828744801788035094) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630683653) (lf 16107266160) (lf 909828286778523704) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 7527172396562072010796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 972888033719779464) (lf 1103512759717183496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131957436039342) (lf 7453178234893030866952) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1187975) (lf 1026940571136852058) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 1116991672091082804) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080977173958426768) (lf 1130525562327777302) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 8523735135) (lf 6272559594774731063308) (lf 8523735135) (lf 8523735135))) (node (node (lf 14429642899) (lf 7379562406379015110684) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 1035933475868033088) (lf 16711688377) (lf 16711688377)) (node (lf 16711885015) (lf 1103500667102363686) (lf 16711885015) (lf 16711885015)) (node (lf 3244331) (lf 828743699054985236) (lf 3244331) (lf 3244331))) (node (node (lf 6375612447) (lf 116561118134336) (lf 6375612447) (lf 6375612447)) (node (lf 97926681079912863791333380) (lf 1026938371241181270) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074083391570215076) (lf 1103500669249847366) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506533) (lf 828747000811290650) (lf 3506533) (lf 3506533)))) (node (node (node (lf 581639) (lf 98965375500340) (lf 999907975907491910) (lf 581639)) (node (lf 1351104630041640972) (lf 8486529189186280128556) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 981896882577490058) (lf 1103489670241091596) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811059) (lf 7969732104954111623176) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 1117024658312331376) (lf 2214731789) (lf 2214731789)) (node (lf 1532083) (lf 918836585679126586) (lf 1532083) (lf 1532083)) (node (lf 1531272257522516036) (lf 137999044902938) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3285391) (lf 7453178237092054122508) (lf 3285391) (lf 3285391))) (node (node (lf 3825377289) (lf 8486457122796149047324) (lf 3825377289) (lf 3825377289)) (node (lf 69823350956063) (lf 963880279876485192) (lf 69823350956063) (lf 69823350956063)) (node (lf 1126021967331868826) (lf 138000118644778) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3522869) (lf 7231952420594004721684) (lf 3522869) (lf 3522869))) (node (node (lf 10625612834976808796176) (lf 116561923440716) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8412670172896167502018) (lf 1035953265735155812) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846502) (lf 138003608305758) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359091) (lf 118754235842592) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548883) (lf 864776899690758172) (lf 8781478932684030279718) (lf 548883)) (node (lf 99517413499043) (lf 136354743648356) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023109831) (lf 1130484879457419272) (lf 127008023109831) (lf 127008023109831)) (node (lf 1630363545429098538) (lf 7010429355525432049672) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1269899) (lf 105561572507659) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 8486403092794760036404) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 1103483073708097556) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 7453313342881852227592) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 7379472334386467536924) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296204436) (lf 900825487046672448) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610110881991) (lf 16442523680) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293455) (lf 828739304229896204) (lf 3293455) (lf 3293455))) (node (node (lf 120407194837147) (lf 98967589650476) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953509409) (lf 9150566957436944203852) (lf 35737953509409) (lf 35737953509409)) (node (lf 1004422578034032798) (lf 1130514569493037112) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3195211) (lf 891795194289324054) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597587) (lf 12886040640) (lf 8781478938181588418608) (lf 1597587)) (node (lf 1324114368627269638) (lf 7084387488397454164012) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 57730333745161) (lf 1103489669972656136) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826572574799) (lf 7305586267904576503816) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7527046286980976582794) (lf 1117004867103031372) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 9150548929844295155764) (lf 16040583343) (lf 16040583343)) (node (lf 16174932169) (lf 1130494776001740822) (lf 16174932169) (lf 16174932169)) (node (lf 8120901689) (lf 8781541966586139164680) (lf 8120901689) (lf 8120901689))) (node (node (lf 117108525670533) (lf 8486313007608072929308) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989974287270054) (lf 9150548936441364922432) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 5973401685) (lf 134701181108260) (lf 5973401685) (lf 5973401685)) (node (lf 3244321) (lf 6051225691885624573972) (lf 3244321) (lf 3244321))) (node (node (lf 1279038238836817932) (lf 12080463924) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235326147) (lf 981901275455766612) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 1103490773510832196) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391835) (lf 882787997316579350) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074084997) (lf 1032203) (lf 7305793463174249873470) (lf 11074084997)) (node (lf 102816082649251) (lf 9150485875051465343020) (lf 102816082649251) (lf 102816082649251)) (node (lf 50032947060803) (lf 1130485979237498892) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856913457) (lf 738665108095631368) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302667) (lf 119856096428122) (lf 1302667) (lf 1302667)) (node (lf 864788446912544912) (lf 8043645209526441345082) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107619411) (lf 137999044313114) (lf 6107619411) (lf 6107619411)) (node (lf 1040505) (lf 7231790286609372577804) (lf 1040505) (lf 1040505))) (node (node (lf 1543675913) (lf 8412580074508629049372) (lf 1543675913) (lf 1543675913)) (node (lf 34638576050203) (lf 9150666030031676768320) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885001) (lf 137999850209318) (lf 16711885001) (lf 16711885001)) (node (lf 3457325) (lf 972858889278324756) (lf 3457325) (lf 3457325))) (node (node (lf 4228112407) (lf 126456722931776) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 9150666042126304673878) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 138001997692998) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309929) (lf 91266444738592) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1630343) (lf 918836587893719098) (lf 1630343) (lf 1630343)) (node (lf 130304007577771) (lf 1035922480751755308) (lf 130304007577771) (lf 130304007577771)) (node (lf 182524098199620) (lf 1130514566540247052) (lf 182524098199620) (lf 182524098199620)) (node (lf 2056437) (lf 7305658325498614562824) (lf 2056437) (lf 2056437))) (node (node (lf 3288604689) (lf 94568469331996) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 981886980462428218) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522401300) (lf 137999849668640) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178761) (lf 882782497342226444) (lf 3178761) (lf 3178761))) (node (node (lf 5972959241) (lf 954848891365916700) (lf 5972959241) (lf 5972959241)) (node (lf 11732696719620923834398) (lf 1026930673317609544) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1826911) (lf 1130507971886301232) (lf 1826911) (lf 1826911)) (node (lf 3244351) (lf 7453340371076686266388) (lf 3244351) (lf 3244351))) (node (node (lf 2886000675) (lf 117661971955796) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 125352782151780) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 5460866824533992112136) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408249) (lf 7969759141945038684196) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138821) (lf 1035913685531148316) (lf 909818391173873702) (lf 1138821)) (node (lf 125906229502117) (lf 136354877866086) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489772093574) (lf 134699301470216) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175177957) (lf 7969660047360073564168) (lf 16175177957) (lf 16175177957))) (node (node (lf 42334217805837) (lf 981894679258415176) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 8412634130898297126964) (lf 4228243495) (lf 4228243495)) (node (lf 1827023) (lf 1130512368053829652) (lf 1827023) (lf 1827023)) (node (lf 8523817079) (lf 8781478916191355863048) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 8486276978811053899804) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308695) (lf 918839884214009920) (lf 12819308695) (lf 12819308695)) (node (lf 122609976631495) (lf 1130496975964553252) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227927) (lf 891789699013197836) (lf 3227927) (lf 3227927))) (node (node (lf 120409073868947) (lf 116559775957036) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115624272048) (lf 1026932873683042380) (lf 106115624272048) (lf 106115624272048)) (node (lf 6913040483) (lf 138001058168888) (lf 6913040483) (lf 6913040483)) (node (lf 3375437) (lf 7969732112650693017622) (lf 3375437) (lf 3375437)))) (node (node (node (lf 872488965) (lf 14228217940) (lf 1071953475720249392) (lf 872488965)) (node (lf 1035923583015338118) (lf 837764097147093036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 1103492968507588616) (lf 110514274869385) (lf 110514274869385)) (node (lf 110620845065368920025317422) (lf 675614717875765256) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385041) (lf 1117009265149542484) (lf 385041) (lf 385041)) (node (lf 62125695672337) (lf 1026919678201331764) (lf 62125695672337) (lf 62125695672337)) (node (lf 13758963857) (lf 1130504671606538262) (lf 13758963857) (lf 13758963857)) (node (lf 1121531563521802424) (lf 972852293282758664) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 954848892909928580) (lf 810733703289798684) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1107989973884518550) (lf 9150566950839874437184) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 66526426865737) (lf 1130500274633703462) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162407) (lf 7231817312605183361044) (lf 3162407) (lf 3162407))) (node (node (lf 10537353364) (lf 105565599039546) (lf 10537353364) (lf 10537353364)) (node (lf 14161633475) (lf 116556689129556) (lf 14161633475) (lf 14161633475)) (node (lf 1603338648727093284) (lf 1103500669115629636) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3277151) (lf 972859989864153110) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221601413) (lf 981879286095626284) (lf 7969885260326791331908) (lf 13221601413)) (node (lf 837764100167843978) (lf 918828890439909420) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99739700883462732043010058) (lf 1130493675819008012) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192107185) (lf 891787497707929608) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1433735) (lf 1035953267681312868) (lf 1433735) (lf 1433735)) (node (lf 1080969475564880016) (lf 8855301948771138011194) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14295916691) (lf 1130500273828397082) (lf 14295916691) (lf 14295916691)) (node (lf 991297) (lf 8191020978444014092300) (lf 991297) (lf 991297))) (node (node (lf 3825475607) (lf 7822320292945868685340) (lf 3825475607) (lf 3825475607)) (node (lf 105015911211163) (lf 9150503904843137646664) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275530) (lf 1130507971483648042) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244337) (lf 738671709728833556) (lf 3244337) (lf 3244337))) (node (node (lf 12819095707) (lf 12885934144) (lf 12819095707) (lf 12819095707)) (node (lf 125907840344261) (lf 8855473103149164445786) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526599) (lf 1130525565817438282) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457387) (lf 104460584468512) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79174032212100) (lf 102263910383674) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577765) (lf 1080958477025542188) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480331) (lf 1130534357749841932) (lf 15906480331) (lf 15906480331)) (node (lf 2056439) (lf 6789167505832317108232) (lf 2056439) (lf 2056439))) (node (node (lf 11879456905) (lf 116558702215196) (lf 11879456905) (lf 11879456905)) (node (lf 1387139475112869908) (lf 1026922978078392378) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 119311307415701) (lf 134702522892320) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293449) (lf 7969732107153134878732) (lf 3293449) (lf 3293449))) (node (node (lf 50029859676187) (lf 981870487788011548) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115691405471) (lf 8855473093253559795784) (lf 106115691405471) (lf 106115691405471)) (node (lf 69825364418639) (lf 1130512369932877872) (lf 69825364418639) (lf 69825364418639)) (node (lf 3547567) (lf 7969885233938512265236) (lf 3547567) (lf 3547567))) (node (node (lf 15235063971) (lf 136353669906516) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 1080990361923174502) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642343) (lf 6272523563778688778248) (lf 66528037642343) (lf 66528037642343)) (node (lf 3187075) (lf 828752498369429540) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 136348502523915) (lf 7010591501604692099110) (lf 155653)) (node (lf 15235113123) (lf 126458467762266) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 1117024657037197418) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738633) (lf 5534689829625983565832) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 109960827576452) (lf 981890281211904064) (lf 109960827576452) (lf 109960827576452)) (node (lf 1062946280693907596) (lf 8412580087702768582708) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15906480269) (lf 134700106776596) (lf 15906480269) (lf 15906480269)) (node (lf 2056403) (lf 765686710423339016) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 10469851164) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 1080966173606936634) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098997070629994644) (lf 134703462531104) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3260685) (lf 765688909446594572) (lf 3260685) (lf 3260685))) (node (node (lf 50031738707987) (lf 1035913683316555804) (lf 50031738707987) (lf 50031738707987)) (node (lf 864796144299262110) (lf 1080973870188331080) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14967070935) (lf 1130525564072607792) (lf 14967070935) (lf 14967070935)) (node (lf 3211591) (lf 8781559987581718446100) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204359) (lf 11543085063) (lf 7969822195638356869162) (lf 1204359)) (node (lf 1026915284114751620) (lf 136355548954736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 1130496974085505032) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906480301) (lf 6051207670890045292552) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293082253) (lf 109960223506504) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 8043735278220454035508) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 137998642249748) (lf 14966972615) (lf 14966972615)) (node (lf 2040055) (lf 7969876220142187741192) (lf 2040055) (lf 2040055))) (node (node (lf 5704687637) (lf 6862999529118679597084) (lf 5704687637) (lf 5704687637)) (node (lf 12819259559) (lf 954868681233039424) (lf 12819259559) (lf 12819259559)) (node (lf 9076798002144061571222) (lf 1103489671851704356) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195163) (lf 6493929535256949604372) (lf 3195163) (lf 3195163))) (node (node (lf 8043618172539877081226) (lf 11543593004) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 1080976069211586636) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 1130514569895690302) (lf 15369789635) (lf 15369789635)) (node (lf 3375445) (lf 792716004769005590) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483134469) (lf 1106026) (lf 7969885253729721565240) (lf 2483134469)) (node (lf 32438747488291) (lf 864785693569187884) (lf 32438747488291) (lf 32438747488291)) (node (lf 13490495625) (lf 1130525561388253192) (lf 13490495625) (lf 13490495625)) (node (lf 131957436235982) (lf 6789095448238279049224) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 647215) (lf 1117010364392734806) (lf 647215) (lf 647215)) (node (lf 106114751783085) (lf 98964503085108) (lf 106114751783085) (lf 106114751783085)) (node (lf 1646737) (lf 1130514567211335702) (lf 1646737) (lf 1646737)) (node (lf 2056429) (lf 666609712812425228) (lf 2056429) (lf 2056429))) (node (node (lf 1237015) (lf 8855274910680699322396) (lf 1237015) (lf 1237015)) (node (lf 8120705081) (lf 1026926276613275712) (lf 8120705081) (lf 8120705081)) (node (lf 119311441764553) (lf 1130511269750145062) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326247) (lf 693635713455046676) (lf 3326247) (lf 3326247))) (node (node (lf 2214846491) (lf 136351925076026) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 981902373625217110) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820260036) (lf 1103512763743715396) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391845) (lf 909811792090497050) (lf 3391845) (lf 3391845)))) (node (node (node (lf 73735) (lf 918833289358835764) (lf 909835983359918150) (lf 73735)) (node (lf 24741897609229) (lf 981879283881033772) (lf 24741897609229) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 1103483073171226636) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974931) (lf 6272631650169745866760) (lf 974931) (lf 974931))) (node (node (lf 7600842271574581133446) (lf 136348502524010) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550840499) (lf 900822188511789114) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 1130514567479771162) (lf 14698569875) (lf 14698569875)) (node (lf 3219847) (lf 6272586616372495335436) (lf 3219847) (lf 3219847))) (node (node (lf 2214764553) (lf 9150503880653881835548) (lf 2214764553) (lf 2214764553)) (node (lf 9224227823600260169882) (lf 9150539933640156676168) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245001371) (lf 1130522265135022122) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424565) (lf 765693307493105684) (lf 3424565) (lf 3424565))) (node (node (lf 999903581552459926) (lf 131954818023496) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747289221) (lf 9150666044325327929434) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143297191) (lf 138003205652568) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309935) (lf 999907975236206624) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 286731) (lf 810733704162213916) (lf 7969822193439333613606) (lf 286731)) (node (lf 55528894341157) (lf 126459138850916) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486189767) (lf 1103458883646619656) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196226605860028488) (lf 6272559592575707807752) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 352267) (lf 1116998270033264704) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 864790092957876276) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 1130494775867523092) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 792708308187611144) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 6641602571436743295004) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319124) (lf 8412616123096857378880) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232641470535) (lf 134704670638112) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211535) (lf 8781442889593360089100) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897410068490) (lf 9150666010240467468316) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 8486466156383682871372) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967038111) (lf 1130507972423172152) (lf 14967038111) (lf 14967038111)) (node (lf 3342663) (lf 738672804677025814) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335435) (lf 12080734260) (lf 7231952435987167510576) (lf 1335435)) (node (lf 1368103) (lf 810742498040643628) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 1130504670667014152) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826572574827) (lf 6789077433839769534472) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 6346382602072256233604) (lf 1026932874287022156) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 8855392017465150701620) (lf 16040452267) (lf 16040452267)) (node (lf 1695949) (lf 137998775877654) (lf 1695949) (lf 1695949)) (node (lf 2039929) (lf 7969885227341442498568) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 7822230220953321111580) (lf 117108525670547) (lf 117108525670547)) (node (lf 16577454231) (lf 8043744292016778559552) (lf 16577454231) (lf 16577454231)) (node (lf 1777753) (lf 1130514568150859812) (lf 1777753) (lf 1777753)) (node (lf 3522845) (lf 7969669061156398088212) (lf 3522845) (lf 3522845))) (node (node (lf 15944730714125) (lf 116560312827956) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 9150548947436481200212) (lf 13356277955) (lf 13356277955)) (node (lf 1035953273856082082) (lf 134702925938750) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490133) (lf 7969849206241004863510) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630814725) (lf 16643981323) (lf 972878681561825336) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 7822320301741961707564) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1663051) (lf 1130534357481406472) (lf 1663051) (lf 1663051)) (node (lf 1080995317645164718) (lf 7969687068957837836296) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1302673) (lf 1035947770123173978) (lf 1302673) (lf 1302673)) (node (lf 132504104607917) (lf 7379562422871689527354) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 134700241584150) (lf 1728595) (lf 1728595)) (node (lf 8523735103) (lf 6493920523659648335884) (lf 8523735103) (lf 8523735103))) (node (node (lf 14429708439) (lf 7527136358968959959068) (lf 14429708439) (lf 14429708439)) (node (lf 136902151184565) (lf 1080969471202246720) (lf 136902151184565) (lf 136902151184565)) (node (lf 136903762043081) (lf 1130522264866586662) (lf 136903762043081) (lf 136903762043081)) (node (lf 3260715) (lf 882786895388737556) (lf 3260715) (lf 3260715))) (node (node (lf 2080595991) (lf 117660629778496) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115941660810297348) (lf 1035945569153761366) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099008066820014244) (lf 1130522267014070342) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3539301) (lf 972862188887408666) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122439) (lf 98965375664180) (lf 1071965570348154950) (lf 1122439)) (node (lf 1351106279510409228) (lf 9150611975841031946284) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 981897982089117834) (lf 1130511268005314572) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 679987) (lf 6272640657369000624136) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 131950456062064) (lf 3288473613) (lf 3288473613)) (node (lf 1466531) (lf 918836587021303866) (lf 1466531) (lf 1466531)) (node (lf 1531272257522515988) (lf 1130534358689366042) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293443) (lf 7969687071156861091852) (lf 3293443) (lf 3293443))) (node (node (lf 5972860937) (lf 954848890023739420) (lf 5972860937) (lf 5972860937)) (node (lf 69823216705583) (lf 8486484168583169130568) (lf 69823216705583) (lf 69823216705583)) (node (lf 1126021967331803290) (lf 1130534359763107882) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3359035) (lf 7969822183543728963604) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 125358016593996) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 8855473108646722584676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1071983720075411622) (lf 1130534363252768862) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391859) (lf 122052770775072) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548899) (lf 918820095219302428) (lf 882796793409601574) (lf 548899)) (node (lf 125905692565667) (lf 15301853284) (lf 125905692565667) (lf 125905692565667)) (node (lf 7896134315035445444742) (lf 1103464381204840456) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1630363545428901930) (lf 7231790284410349322248) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1400971) (lf 918844284206678088) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 900818889976905780) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 1130504671472320532) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 7969822176946659196936) (lf 2007253) (lf 2007253))) (node (node (lf 14161207443) (lf 7822194192156302082076) (lf 14161207443) (lf 14161207443)) (node (lf 12416606375) (lf 7822338327135587500096) (lf 12416606375) (lf 12416606375)) (node (lf 122610110881943) (lf 16845176864) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326223) (lf 7305793435686459179020) (lf 3326223) (lf 3326223))) (node (node (lf 102814874558611) (lf 102266124582956) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362543137) (lf 981896877409255500) (lf 4362543137) (lf 4362543137)) (node (lf 1827033) (lf 1130522266074546232) (lf 1827033) (lf 1827033)) (node (lf 3244363) (lf 972859988789952534) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597603) (lf 13422878792) (lf 882802290967740464) (lf 1597603)) (node (lf 10847144907794593103878) (lf 7379535393577343860780) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12101532535098123534344) (lf 1130511267736879112) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 69826438324327) (lf 7453160220494521352200) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7527046286980775231620) (lf 112159515197516) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959783715651750) (lf 9150566944242804670516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1974479) (lf 1130496975025029142) (lf 1974479) (lf 1974479)) (node (lf 13872496543862660726840) (lf 8191264170624869285896) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 117110136348821) (lf 810733701947621404) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989974287270038) (lf 963875881829974080) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526426882121) (lf 1103512761596231716) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277089) (lf 6125012668180596998164) (lf 3277089) (lf 3277089))) (node (node (lf 1279039888305586188) (lf 131953475846196) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13624729795) (lf 9150611997831264501844) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727339076) (lf 1130512371275055172) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3440987) (lf 7453376400973216923670) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221568645) (lf 1138814) (lf 882809987549134910) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 900814491930394668) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979623499) (lf 1130488178260787212) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584210993) (lf 747672307484590088) (lf 7584210993) (lf 7584210993))) (node (node (lf 1433739) (lf 1117012563415990362) (lf 1433739) (lf 1433739)) (node (lf 1080969475564880044) (lf 8412580091001303466042) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430150867) (lf 1130493676758532122) (lf 14430150867) (lf 14430150867)) (node (lf 1040497) (lf 7305577262904345001996) (lf 1040497) (lf 1040497))) (node (node (lf 3825393685) (lf 864776897476165660) (lf 3825393685) (lf 3825393685)) (node (lf 1414164371814629418) (lf 1080969472141819968) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1117012018962530504) (lf 1130534359494672422) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3522861) (lf 81370840039444) (lf 3522861) (lf 3522861))) (node (node (lf 6375596055) (lf 12885770304) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 1080981566769725526) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 1130534361642156102) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342697) (lf 882806686598234144) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1122313) (lf 981886982408585274) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 1116987273641803820) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495237412451287052) (lf 1130525561656688652) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007267) (lf 747672311913824264) (lf 2007267) (lf 2007267))) (node (node (lf 9731940489) (lf 98966515908636) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 9150566947541339553850) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 138000118136864) (lf 119311307530437) (lf 119311307530437)) (node (lf 3211529) (lf 891789696731185164) (lf 3211529) (lf 3211529))) (node (node (lf 5973155873) (lf 8043744272225569259548) (lf 5973155873) (lf 5973155873)) (node (lf 11732696719070832476190) (lf 8855464086054305038408) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 52232909938767) (lf 1103489672657010736) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277119) (lf 855765300040679444) (lf 3277119) (lf 3277119))) (node (node (lf 11208532131) (lf 125358553464916) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167501956) (lf 9150666049822886068324) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454243941) (lf 5682227753418909384712) (lf 62129454243941) (lf 62129454243941)) (node (lf 3449251) (lf 765702103586127908) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 85771235967004) (lf 8781559997477323096102) (lf 1204357)) (node (lf 125905692565637) (lf 15436071014) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466157489704943750) (lf 137997836353544) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177933) (lf 8191020976244990836744) (lf 16175177933) (lf 16175177933))) (node (node (lf 80999653353768227677749252) (lf 1026930675263766600) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 8486421107193269551156) (lf 7449468967) (lf 7449468967)) (node (lf 1958095) (lf 1130514567077117972) (lf 1958095) (lf 1958095)) (node (lf 8121147495) (lf 7231979435594699227144) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 774704904928591900) (lf 1220629) (lf 1220629)) (node (lf 16577454265) (lf 9150503900445091135552) (lf 16577454265) (lf 16577454265)) (node (lf 118211661586583) (lf 1103478676735262756) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277079) (lf 972854492306014220) (lf 3277079) (lf 3277079))) (node (node (lf 6862900449933387776138) (lf 117659287601196) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953567416) (lf 1080976068272013388) (lf 12953567416) (lf 12953567416)) (node (lf 7181475939) (lf 1130534360702631992) (lf 7181475939) (lf 7181475939)) (node (lf 3440973) (lf 6789149499130388987926) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1409359877) (lf 14362402902) (lf 855785091249979448) (lf 1409359877)) (node (lf 1400875) (lf 7379562415175108132908) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 1130514566271811592) (lf 14564270279) (lf 14564270279)) (node (lf 110621361578709332567638062) (lf 8781325793804024987656) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 647185) (lf 981902375571374166) (lf 647185) (lf 647185)) (node (lf 11215908654132681342992) (lf 1026919679543509044) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1974477) (lf 1130507970141470742) (lf 1974477) (lf 1974477)) (node (lf 1121531563521802424) (lf 999873891047030792) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 954862087519248530) (lf 7379535384781250838556) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1515577) (lf 981890280339488832) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 1103483074916057126) (lf 5973385289) (lf 5973385289)) (node (lf 3211559) (lf 7305604288900155785236) (lf 3211559) (lf 3211559))) (node (node (lf 10537353356) (lf 119859250413626) (lf 10537353356) (lf 10537353356)) (node (lf 15235375299) (lf 9150666041026793046100) (lf 15235375299) (lf 15235375299)) (node (lf 130307497681093) (lf 1130522266879852612) (lf 130307497681093) (lf 130307497681093)) (node (lf 3318163) (lf 747682203089240090) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 1035922481624170540) (lf 891820485338775620) (lf 11074183301)) (node (lf 837765199679471754) (lf 9150539918246993887276) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99740291179273090748661770) (lf 1130494775330652172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194289) (lf 909801896485847048) (lf 16175194289) (lf 16175194289))) (node (node (lf 1695879) (lf 125353654567012) (lf 1695879) (lf 1695879)) (node (lf 1080969475564863632) (lf 864793391492759610) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14698602707) (lf 1130504671874973722) (lf 14698602707) (lf 14698602707)) (node (lf 925761) (lf 666609717644263436) (lf 925761) (lf 925761))) (node (node (lf 5972959255) (lf 7896107269240841109532) (lf 5972959255) (lf 5972959255)) (node (lf 1126004372998078634) (lf 918844283602698312) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1558297154224275482) (lf 1103489672254357546) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260721) (lf 6789149498030877360148) (lf 3260721) (lf 3260721))) (node (node (lf 14966579355) (lf 112163608428616) (lf 14966579355) (lf 14966579355)) (node (lf 125908377215173) (lf 1035947769519194202) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526567) (lf 134703731245130) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506539) (lf 891820483057057824) (lf 3506539) (lf 3506539)))) (node (node (node (lf 900799099506311300) (lf 102263642112058) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577741) (lf 1116987274044571692) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980237) (lf 1103464382010146836) (lf 13758980237) (lf 13758980237)) (node (lf 2023651) (lf 7305676339897124077576) (lf 2023651) (lf 2023651))) (node (node (lf 1187977) (lf 117658213859356) (lf 1187977) (lf 1187977)) (node (lf 11363446580124630417428) (lf 1035930175990972474) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1098997070630109380) (lf 138001057775648) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3326217) (lf 738667311682322444) (lf 3326217) (lf 3326217))) (node (node (lf 32437539397651) (lf 9150566931048665137180) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953575599) (lf 9150620998433449492552) (lf 12953575599) (lf 12953575599)) (node (lf 12913148743045081579550) (lf 1103492971191943216) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178821) (lf 8191246162823429537812) (lf 3178821) (lf 3178821))) (node (node (lf 11476983971) (lf 14228111444) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 1117019159479009382) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 6493884492663606050824) (lf 62129454243913) (lf 62129454243913)) (node (lf 3219847) (lf 882795693897973796) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 10470121500) (lf 7231952430489609371686) (lf 286725)) (node (lf 8338730055520019054755) (lf 14630600794) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118210990497987) (lf 131949851967594) (lf 118210990497987) (lf 118210990497987)) (node (lf 66528037642313) (lf 5682263782215928414216) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1138699) (lf 105562445267008) (lf 1138699) (lf 1138699)) (node (lf 1062944631225090188) (lf 8486367063997741006900) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062962225558880396) (lf 137998641659924) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056371) (lf 6789194527430081380360) (lf 2056371) (lf 2056371))) (node (node (lf 3422773267) (lf 131951865233436) (lf 3422773267) (lf 3422773267)) (node (lf 99517816152213) (lf 1116994970625966138) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 138001997414432) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 6789194529629104635916) (lf 3293453) (lf 3293453))) (node (node (lf 85231410240267290920763402) (lf 1035913684658733084) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 1117002667207360584) (lf 1581121) (lf 1581121)) (node (lf 14967070927) (lf 134701986414640) (lf 14967070927) (lf 14967070927)) (node (lf 3227975) (lf 972858890352525332) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335431) (lf 11543830572) (lf 828755796904312874) (lf 1335431)) (node (lf 1026919682161262724) (lf 16107159664) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333745223) (lf 1103478674856214536) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080994217999302828) (lf 6124994647185017716744) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 112710479126669) (lf 954875280248963148) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040468655) (lf 8412670159695316156468) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 1130534358286712852) (lf 16040714439) (lf 16040714439)) (node (lf 16577781975) (lf 8191237149027105013768) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801187861) (lf 7084360458003596869660) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819259543) (lf 8855392024062220468288) (lf 12819259543) (lf 12819259543)) (node (lf 9076770979996205891734) (lf 1103490771363348516) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244315) (lf 6789077440436839301140) (lf 3244315) (lf 3244315))) (node (node (lf 1286173) (lf 136350985551916) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 1117004866230616140) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 1103500668712976446) (lf 15369789603) (lf 15369789603)) (node (lf 3391829) (lf 7231952421693516349462) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 1138794) (lf 891813888269008952) (lf 4630618117)) (node (lf 58827831894059) (lf 9150449846254446313516) (lf 58827831894059) (lf 58827831894059)) (node (lf 119310502109321) (lf 134699302060040) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957436235950) (lf 7010456377123196321800) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 81605370723245044590002182) (lf 1117010364661170262) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030849709) (lf 9150666023434607001652) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174882961) (lf 1103500666028621846) (lf 16174882961) (lf 16174882961)) (node (lf 2007277) (lf 6051198665889813790732) (lf 2007277) (lf 2007277))) (node (node (lf 10256777031044682629126) (lf 9150422815860589019164) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953526453) (lf 1035933474525855808) (lf 12953526453) (lf 12953526453)) (node (lf 136903762043093) (lf 1130512369261789222) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162411) (lf 747678904554356756) (lf 3162411) (lf 3162411))) (node (node (lf 2214846487) (lf 12483280954) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 9150566962934502342742) (lf 55531042086981) (lf 55531042086981)) (node (lf 1099008066820260004) (lf 1130534361507938372) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424613) (lf 972862187813208090) (lf 3424613) (lf 3424613)))) (node (node (node (lf 188423) (lf 954862086377865268) (lf 8781560015069509140550) (lf 188423)) (node (lf 26941055082509) (lf 9150566939844758159404) (lf 26941055082509) (lf 26941055082509)) (node (lf 927853687049044106) (lf 1130504670935449612) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974899) (lf 6493992579054663139336) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 9329164394) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 8043699252721969889338) (lf 12148170915) (lf 12148170915)) (node (lf 8043744303020015894674) (lf 1130522264061280282) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3227907) (lf 7231817308207136849932) (lf 3227907) (lf 3227907))) (node (node (lf 3825475605) (lf 918820094346887196) (lf 3825475605) (lf 3825475605)) (node (lf 1564735) (lf 954873080621727816) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 1130525563669954602) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473717) (lf 6789194534027151147028) (lf 3473717) (lf 3473717))) (node (node (lf 4362346525) (lf 136352864600136) (lf 4362346525) (lf 4362346525)) (node (lf 125907840311429) (lf 1080983765792981082) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805189808295) (lf 1130534362850115672) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342703) (lf 108858631045152) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 548875) (lf 837755301926486044) (lf 8191183122324250886182) (lf 548875)) (node (lf 10773132750418740527108) (lf 15301689444) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127008023060679) (lf 1130480481410842632) (lf 127008023060679) (lf 127008023060679)) (node (lf 61030076604459) (lf 6493920521460625080328) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 614411) (lf 105561572507655) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 7822320306140008218676) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 1130496974890811412) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056518695862450) (lf 7231952413996934955016) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161191059) (lf 6862963500321660567580) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 8855337980866691924032) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641372183) (lf 138003205521440) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244303) (lf 7305739392490930634764) (lf 3244303) (lf 3244303))) (node (node (lf 87421711769747) (lf 1080949680932519964) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592305) (lf 9150548943038434689100) (lf 4362592305) (lf 4362592305)) (node (lf 122610245099727) (lf 1103490772705525816) (lf 122610245099727) (lf 122610245099727)) (node (lf 3490121) (lf 828744798566613014) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597579) (lf 12483354682) (lf 7453313364872084783152) (lf 1597579)) (node (lf 1324083581831888902) (lf 9150395803058917769260) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 48933166948361) (lf 1103486371437723656) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856929871) (lf 7010438362724686807048) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7526974222789667537028) (lf 1026932874555457612) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 9150539922645040398388) (lf 12819226791) (lf 12819226791)) (node (lf 16174932173) (lf 1103472078725873686) (lf 16174932173) (lf 16174932173)) (node (lf 8121032793) (lf 8191246156226359771144) (lf 8121032793) (lf 8121032793))) (node (node (lf 117110136283283) (lf 8043591149838238384156) (lf 117110136283283) (lf 117110136283283)) (node (lf 16577257623) (lf 963875880487796800) (lf 16577257623) (lf 16577257623)) (node (lf 48934106603593) (lf 1103500666968145956) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178785) (lf 8191029990041315360788) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 125356405981236) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 963886876946251860) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 138001460822078) (lf 1876069) (lf 1876069)) (node (lf 3539285) (lf 7305793441184017317910) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9463472261) (lf 16644137080) (lf 999900279326097464) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 8412616112101741101100) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033081294923) (lf 1103463281961631756) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407076245678) (lf 8191047997842755108872) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433745) (lf 1035947770391609434) (lf 1433745) (lf 1433745)) (node (lf 132503030833297) (lf 7527136375461634375738) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839167571) (lf 137998776467478) (lf 5839167571) (lf 5839167571)) (node (lf 8523604031) (lf 6789068428839538032652) (lf 8523604031) (lf 8523604031))) (node (node (lf 963857191810515078) (lf 7822284264148849655836) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 136352328261812) (lf 1116998268758081600) (lf 136352328261812) (lf 136352328261812)) (node (lf 14564368585) (lf 1130525563401519142) (lf 14564368585) (lf 14564368585)) (node (lf 3309867) (lf 891794094777696276) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 119859653066816) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853827) (lf 1117010363385987158) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 1130525565549002822) (lf 1892455) (lf 1892455)) (node (lf 3408231) (lf 828752495148040224) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1237127) (lf 864793387331960839) (lf 1071967769371410506) (lf 1237127)) (node (lf 97318390292645) (lf 1026915281496997932) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 1130512367516958732) (lf 1679437) (lf 1679437)) (node (lf 1666396739890462770) (lf 6789149491433807593480) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731785) (lf 136348502573176) (lf 2214731785) (lf 2214731785)) (node (lf 1466515) (lf 8043744288718243676218) (lf 1466515) (lf 1466515)) (node (lf 12544182333624451366932) (lf 134701180551200) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3318163) (lf 747674506507845644) (lf 3318163) (lf 3318163))) (node (node (lf 5973155861) (lf 8855392004271011168284) (lf 5973155861) (lf 5973155861)) (node (lf 11732417495893935505438) (lf 9150566955237920948296) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1126020317460381850) (lf 1103483075587145776) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3391803) (lf 828743702276407316) (lf 3391803) (lf 3391803))) (node (node (lf 2617548835) (lf 136353133035596) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 9150621013826612281444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108012517094375590) (lf 134706147213416) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3252619) (lf 130849266532384) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848892238331932) (lf 7453376409769309945894) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 15435907174) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 1130485978969063432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1630361895557480490) (lf 7305577260705321746440) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1663115) (lf 918844284475113544) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 7822338320538517733428) (lf 4228243499) (lf 4228243499)) (node (lf 1695947) (lf 1130507970007253012) (lf 1695947) (lf 1695947)) (node (lf 2007221) (lf 8191183105831576469512) (lf 2007221) (lf 2007221))) (node (node (lf 12013756563) (lf 8043555121041219354652) (lf 12013756563) (lf 12013756563)) (node (lf 12416606359) (lf 7896125303430559924288) (lf 12416606359) (lf 12416606359)) (node (lf 119311441649815) (lf 138004682096672) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227925) (lf 8191237151226128269324) (lf 3227925) (lf 3227925))) (node (node (lf 120409073885339) (lf 105564659515436) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362477601) (lf 1026932872340865100) (lf 4362477601) (lf 4362477601)) (node (lf 1818840) (lf 1130525564609478712) (lf 1818840) (lf 1818840)) (node (lf 3260747) (lf 82470351667222) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7158066364012550996100) (lf 13422911560) (lf 891809490222497840) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 8043618180232095678508) (lf 15503515811) (lf 15503515811)) (node (lf 13490512069) (lf 1103490769484300296) (lf 13490512069) (lf 13490512069)) (node (lf 69826438324303) (lf 7969669054559328321544) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 139271) (lf 963886877550231636) (lf 139271) (lf 139271)) (node (lf 1450033) (lf 981883683269722164) (lf 1450033) (lf 1450033)) (node (lf 1679561) (lf 1130500273559961622) (lf 1679561) (lf 1679561)) (node (lf 136905708437720) (lf 909801898499457032) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 117110136283269) (lf 8855247889082935050268) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107986675349635222) (lf 981890278997311552) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 5973401673) (lf 1130534359360454692) (lf 5973401673) (lf 5973401673)) (node (lf 3293473) (lf 6272586620770541846548) (lf 3293473) (lf 3293473))) (node (node (lf 86322065875085) (lf 136351522422836) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 1026937271729553492) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727339044) (lf 1103492972534120516) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3473755) (lf 8191246163922941165590) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000375941) (lf 837764098019508268) (lf 891817186803892286) (lf 10000375941)) (node (lf 783720904639398026) (lf 8412634126500250615852) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 58829979639883) (lf 137998104789004) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584161841) (lf 828737101985218568) (lf 7584161841) (lf 7584161841))) (node (node (lf 1695883) (lf 119855828156506) (lf 1695883) (lf 1695883)) (node (lf 1080961229026328720) (lf 8486367067296275890234) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698586323) (lf 1130494776270176282) (lf 14698586323) (lf 14698586323)) (node (lf 1040449) (lf 7453151215494289850380) (lf 1040449) (lf 1040449))) (node (node (lf 5972877333) (lf 9150449837458353291292) (lf 5972877333) (lf 5972877333)) (node (lf 1414164371814629402) (lf 1116998269160849472) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1794139) (lf 1130500274902138922) (lf 1794139) (lf 1794139)) (node (lf 3178801) (lf 6789140490831622602772) (lf 3178801) (lf 3178801))) (node (node (lf 6375858207) (lf 131954281152576) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 1117010363788755030) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 1103500669518282826) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359083) (lf 972878680487821344) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1140924421) (lf 981886982677020730) (lf 1140924421) (lf 1140924421)) (node (lf 130303739125925) (lf 94566456573996) (lf 130303739125925) (lf 130303739125925)) (node (lf 182524098150412) (lf 134699570495500) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007251) (lf 8781397851398063046664) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 105563585773596) (lf 11879456909) (lf 11879456909)) (node (lf 31339638464533) (lf 981886981804605498) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530389) (lf 134701985955872) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227913) (lf 909804095509102604) (lf 3227913) (lf 3227913))) (node (node (lf 5973155849) (lf 9150548916650155622428) (lf 5973155849) (lf 5973155849)) (node (lf 12953575611) (lf 9150611991234194735176) (lf 12953575611) (lf 12953575611)) (node (lf 69825364451415) (lf 1130511270421233712) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309887) (lf 8191237155624174780436) (lf 3309887) (lf 3309887))) (node (node (lf 11476967587) (lf 126458065109076) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1080989263351119972) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 630578716770140168) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473785) (lf 7969786163542802956324) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335429) (lf 1080949681804935196) (lf 6789194546121779052586) (lf 1335429)) (node (lf 125906229436549) (lf 16107044970) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 1103472077786349576) (lf 1646665) (lf 1646665)) (node (lf 16175177901) (lf 666607518621007880) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000833945388945089052676) (lf 109960491778120) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 918833287144243252) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 1103500665894404116) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 7305766411889671651336) (lf 8121147479) (lf 8121147479))) (node (node (lf 3556941843) (lf 8855211860285916020764) (lf 3556941843) (lf 3556941843)) (node (lf 12416508055) (lf 918839885556187200) (lf 12416508055) (lf 12416508055)) (node (lf 122609976533143) (lf 1130500274499485732) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293463) (lf 5682272796012252938260) (lf 3293463) (lf 3293463))) (node (node (lf 8043492070650799079562) (lf 119858310889516) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953567408) (lf 1117004865827848268) (lf 12953567408) (lf 12953567408)) (node (lf 6778806339) (lf 1103489673596534846) (lf 6778806339) (lf 6778806339)) (node (lf 3457357) (lf 7969759134248457289750) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 15301959780) (lf 7305793459875714990136) (lf 2483101701)) (node (lf 25841543503907) (lf 7822284272944942678060) (lf 25841543503907) (lf 25841543503907)) (node (lf 13490512009) (lf 1103500665089097736) (lf 13490512009) (lf 13490512009)) (node (lf 110621361578709332299202606) (lf 693629111553441800) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 253959) (lf 1026938371845161046) (lf 253959) (lf 253959)) (node (lf 11216124826914795126800) (lf 9150620987438333214772) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1679505) (lf 1103489670912180246) (lf 1679505) (lf 1679505)) (node (lf 136905573990584) (lf 1071931485487693832) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 954862087049461892) (lf 7527109337371195686940) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543157) (lf 8486529200181396406336) (lf 4362543157) (lf 4362543157)) (node (lf 8120901717) (lf 1130504672680280102) (lf 8120901717) (lf 8120901717)) (node (lf 3227943) (lf 7453178241490100633620) (lf 3227943) (lf 3227943))) (node (node (lf 86321998758028) (lf 126456320278586) (lf 86321998758028) (lf 86321998758028)) (node (lf 1613893) (lf 1080980467258097748) (lf 1613893) (lf 1613893)) (node (lf 130307497681061) (lf 1103503967650562116) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342687) (lf 765696601867157530) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221666949) (lf 94567328989228) (lf 972885278631592004) (lf 13221666949)) (node (lf 1417261) (lf 954857687458938924) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385855918090) (lf 1130496974353940492) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177905) (lf 972852292208558088) (lf 16175177905) (lf 16175177905))) (node (node (lf 1433759) (lf 1117019160485757030) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 8043681238323460374586) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 1130507970409906202) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 8781316788803793485836) (lf 3162371) (lf 3162371))) (node (node (lf 3825393673) (lf 8043681221830785957916) (lf 3825393673) (lf 3825393673)) (node (lf 1126004372998078618) (lf 7896161336625625464904) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1558297154224209946) (lf 1130511270018580522) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309873) (lf 8781397857995132813332) (lf 3309873) (lf 3309873))) (node (node (lf 12819095703) (lf 116561655005256) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 1080983764853407834) (lf 117111478853765) (lf 117111478853765)) (node (lf 127008828350631) (lf 138002266128458) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539307) (lf 999906875724562464) (lf 3539307) (lf 3539307)))) (node (node (node (lf 900799099506311300) (lf 102263910547514) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739076749) (lf 9150422829054728552500) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 1130485979774369812) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 7453250292487068925960) (lf 2023635) (lf 2023635))) (node (node (lf 1450129) (lf 119857237147676) (lf 1450129) (lf 1450129)) (node (lf 1387137825643986964) (lf 8855473085556978401338) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1098997070630109332) (lf 138001460477984) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3178765) (lf 6789149493632830849036) (lf 3178765) (lf 3178765))) (node (node (lf 50029725442067) (lf 981870489130188828) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953575583) (lf 1117002666804592712) (lf 12953575583) (lf 12953575583)) (node (lf 12913288357382577569822) (lf 1130514568956166192) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195205) (lf 891794097059708948) (lf 3195205) (lf 3195205))) (node (node (lf 12013854883) (lf 125358687682646) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 9150666050922397696102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 7305541231908302716936) (lf 66527500755017) (lf 66527500755017)) (node (lf 3416479) (lf 891802893152731172) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 774704906874748956) (lf 7305739406784581795878) (lf 548869)) (node (lf 1351717) (lf 136354072559706) (lf 1351717) (lf 1351717)) (node (lf 127007083520195) (lf 136347898544234) (lf 127007083520195) (lf 127007083520195)) (node (lf 13282160193960349040712) (lf 666607513789169672) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 106507) (lf 1080969472745799744) (lf 106507) (lf 106507)) (node (lf 1062946280693858444) (lf 864790091615698996) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695823) (lf 1103472078591655956) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 7305703361494888349704) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 136349911810076) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 7527172407557188288576) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775721031) (lf 134703730999328) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326221) (lf 7969786150348663422988) (lf 3326221) (lf 3326221))) (node (node (lf 85232590831888008332066826) (lf 1116978477548781596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356228145) (lf 9150539935839179931724) (lf 35738356228145) (lf 35738356228145)) (node (lf 14967070879) (lf 138000521297968) (lf 14967070879) (lf 14967070879)) (node (lf 3260743) (lf 999880488116797460) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597575) (lf 11543085067) (lf 8781478934883053535274) (lf 1597575)) (node (lf 8412526040113556504708) (lf 16644030584) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964745) (lf 1130500272620437512) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 6272568599774962565128) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 963882479503720524) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 8486457135990288580660) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 1130488178931875862) (lf 16040845519) (lf 16040845519)) (node (lf 2023655) (lf 882780300735184904) (lf 2023655) (lf 2023655))) (node (node (lf 83418980840616371454885892) (lf 7379508363183486566428) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12013854871) (lf 9150539929242110165056) (lf 12013854871) (lf 12013854871)) (node (lf 9076798002144061472918) (lf 1130512369127571492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3277083) (lf 7305586274501646270484) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236565) (lf 11543756844) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 8412679184486756958292) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 1130522266477199422) (lf 15504007363) (lf 15504007363)) (node (lf 3424597) (lf 7969822184643240591382) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 16107044875) (lf 8781541992974418231352) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 864785694911365164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564270217) (lf 137997836943368) (lf 14564270217) (lf 14564270217)) (node (lf 1080995317645164718) (lf 7305604282303086018568) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187979) (lf 117656200593419) (lf 1187979) (lf 1187979)) (node (lf 132504104607919) (lf 1080962875072053300) (lf 132504104607919) (lf 132504104607919)) (node (lf 1974417) (lf 1130522263792844822) (lf 1974417) (lf 1974417)) (node (lf 16779215084) (lf 6124985642184786214924) (lf 16779215084) (lf 16779215084))) (node (node (lf 10671546515) (lf 837755301054070812) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 8855473088855513284672) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 1130514568285077542) (lf 14564384969) (lf 14564384969)) (node (lf 3195179) (lf 765693303332274196) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 109964048269376) (lf 4228128799) (lf 4228128799)) (node (lf 97926090784102505085681668) (lf 981902374967394390) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099004218327990436) (lf 1130514570432561222) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457381) (lf 6789149501329412243482) (lf 3457381) (lf 3457381)))) (node (node (node (lf 319495) (lf 981883684142137396) (lf 972886378143219782) (lf 319495)) (node (lf 1351106279510458404) (lf 981879285223211052) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 981897982156300426) (lf 1130507969470382092) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 811091) (lf 6789140484234552836104) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 1117024658043895920) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 8486421110491804434490) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 1130525562596212762) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 7305604284502109274124) (lf 3252619) (lf 3252619))) (node (node (lf 5972959253) (lf 8043735265026314502172) (lf 5972959253) (lf 5972959253)) (node (lf 69823350956091) (lf 9150548940839411433544) (lf 69823350956091) (lf 69823350956091)) (node (lf 1126021967331868874) (lf 134701583761450) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3506485) (lf 792714905257377812) (lf 3506485) (lf 3506485))) (node (node (lf 4362346513) (lf 13422805064) (lf 4362346513) (lf 4362346513)) (node (lf 125908377182341) (lf 1117012562812010586) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846534) (lf 134705073422430) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3482023) (lf 972888576092618784) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 864776894657298439) (lf 828753597881057318) (lf 286739)) (node (lf 10773348923200854310916) (lf 131956697071716) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127008023044291) (lf 1103463281693196296) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098570) (lf 6789068426640514777096) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1155211) (lf 105562176995392) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 8412616116499787612212) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 1130500273425743892) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 7305739390291907379208) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 7084324429206577840156) (lf 10403111059) (lf 10403111059)) (node (lf 1098977826827436180) (lf 9150485886046581620800) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441748119) (lf 138003608223776) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260687) (lf 7969822179145682452492) (lf 3260687) (lf 3260687))) (node (node (lf 102815008792731) (lf 1116978477951549468) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592289) (lf 963882478899740748) (lf 4362592289) (lf 4362592289)) (node (lf 122610245099679) (lf 1130512370469748792) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162443) (lf 882787994900365334) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335443) (lf 12885426187) (lf 828759095439196208) (lf 1335443)) (node (lf 10847144907794593103878) (lf 810742499382820908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 1130507969201946632) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826572574823) (lf 7231799291609604079624) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7527046280383705464964) (lf 112159515033676) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 954862085505450036) (lf 16040452263) (lf 16040452263)) (node (lf 1695945) (lf 1130493676490096662) (lf 1695945) (lf 1695945)) (node (lf 8121032761) (lf 891787499989942280) (lf 8121032761) (lf 8121032761))) (node (node (lf 99516339626117) (lf 8412526031313100505116) (lf 99516339626117) (lf 99516339626117)) (node (lf 855785096216887446) (lf 8855401031261475225664) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 66526426882133) (lf 1130525563267301412) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211553) (lf 675621314945531924) (lf 3211553) (lf 3211553))) (node (node (lf 1279039888305635348) (lf 126455917625396) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161584323) (lf 9150566961834990714964) (lf 14161584323) (lf 14161584323)) (node (lf 55531981545509) (lf 1130534361105285182) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359067) (lf 8191237156723686408214) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000343173) (lf 1106046) (lf 1071957873766760504) (lf 10000343173)) (node (lf 96218878664867) (lf 8855337969871575646252) (lf 96218878664867) (lf 96218878664867)) (node (lf 58829174317131) (lf 1130484879725854732) (lf 58829174317131) (lf 58829174317131)) (node (lf 1974385) (lf 693629116385280008) (lf 1974385) (lf 1974385))) (node (node (lf 1695889) (lf 119853881704455) (lf 1695889) (lf 1695889)) (node (lf 132504104607889) (lf 7896071256936496496698) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107603027) (lf 1130534358420930582) (lf 6107603027) (lf 6107603027)) (node (lf 69826438225983) (lf 7010429357724455305228) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214780949) (lf 8043645193033766928412) (lf 2214780949) (lf 2214780949)) (node (lf 1531963) (lf 105561572851776) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 134701315325990) (lf 16711885013) (lf 16711885013)) (node (lf 3440941) (lf 909808493555613716) (lf 3440941) (lf 3440941))) (node (node (lf 6375596059) (lf 125357211287616) (lf 6375596059) (lf 6375596059)) (node (lf 125907571876035) (lf 117656200757334) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616135) (lf 134703462809670) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178857) (lf 828753594659684384) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1368199) (lf 864793392365174842) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 9150620983040286703660) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 1103492968776024076) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 7231871349203642138632) (lf 2023669) (lf 2023669))) (node (node (lf 3288473609) (lf 136348771008632) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 8486484160886587736122) (lf 12550824099) (lf 12550824099)) (node (lf 1531270608053633044) (lf 137999715434528) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3350935) (lf 765688905285763084) (lf 3350935) (lf 3350935))) (node (node (lf 3825475593) (lf 9150539909450900865052) (lf 3825475593) (lf 3825475593)) (node (lf 96114251527134608856825886) (lf 8486529204579442917448) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9224371956382669815962) (lf 1130504673351368752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211583) (lf 7305766418486741418004) (lf 3211583) (lf 3211583))) (node (node (lf 2885984291) (lf 13691240524) (lf 2885984291) (lf 2885984291)) (node (lf 8412670170696942895236) (lf 1117018059967381604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720617126) (lf 138004682096744) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375481) (lf 6789149506826970382372) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1106053) (lf 981870490002604060) (lf 891803992664358950) (lf 1106053)) (node (lf 99517413499013) (lf 131956831289446) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 1130488177992351752) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13355938164155175485482) (lf 7453151213295266594824) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1155085) (lf 963880280748900424) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 7896125296833490157620) (lf 7449468971) (lf 7449468971)) (node (lf 1695943) (lf 1103489670777962516) (lf 1695943) (lf 1695943)) (node (lf 2023543) (lf 828737105206640648) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 8412490002516081475612) (lf 14161240211) (lf 14161240211)) (node (lf 12819308711) (lf 8412634137495366893632) (lf 12819308711) (lf 12819308711)) (node (lf 135804250415255) (lf 1130494776941264932) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211543) (lf 7969885229540465754124) (lf 3211543) (lf 3211543))) (node (node (lf 120409073901723) (lf 112161729380396) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691389105) (lf 9150611993433217990732) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 134702523285560) (lf 1859683) (lf 1859683)) (node (lf 3342667) (lf 6789140491931134230550) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1089541) (lf 14228185172) (lf 972874283515314224) (lf 1089541)) (node (lf 15503581351) (lf 837764095804915756) (lf 15503581351) (lf 15503581351)) (node (lf 119310502125765) (lf 1130512367248523272) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826438324271) (lf 8191029983444245594120) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 253969) (lf 1026937272333533268) (lf 253969) (lf 253969)) (node (lf 62126769446957) (lf 8486529193584326639668) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174915785) (lf 1103483073842315286) (lf 16174915785) (lf 16174915785)) (node (lf 136905708437688) (lf 8191327221019652587528) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 810733704834072708) (lf 9150395794262824747036) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1107989974287171734) (lf 8855419045659984740416) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 8120901719) (lf 1130496976098770982) (lf 8120901719) (lf 8120901719)) (node (lf 3178789) (lf 6789095454835348815892) (lf 3178789) (lf 3178789))) (node (node (lf 86321998758028) (lf 12080627764) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 1117009263874359380) (lf 15235342531) (lf 15235342531)) (node (lf 1603336999258325028) (lf 1130514570298343492) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162463) (lf 891795196571336726) (lf 3162463) (lf 3162463)))) (node (node (node (lf 11074117765) (lf 864785690750451719) (lf 972881980096708670) (lf 11074117765)) (node (lf 837765199746654346) (lf 8486421102795223040044) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 58829979607107) (lf 1103472078054785036) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175194349) (lf 882780298318970888) (lf 16175194349) (lf 16175194349))) (node (node (lf 1302663) (lf 119856096591962) (lf 1302663) (lf 1302663)) (node (lf 8855301943827497320592) (lf 864793390150582330) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916739) (lf 1130496975293464602) (lf 14295916739) (lf 14295916739)) (node (lf 991345) (lf 7969660049559096819724) (lf 991345) (lf 991345))) (node (node (lf 2214780937) (lf 864776898818342940) (lf 2214780937) (lf 2214780937)) (node (lf 1414162721943142426) (lf 8855355999663247949896) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 52232909840411) (lf 1130504672948715562) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211569) (lf 7305649324896429572116) (lf 3211569) (lf 3211569))) (node (node (lf 10671579287) (lf 136352327729216) (lf 10671579287) (lf 10671579287)) (node (lf 117111747322053) (lf 1035947768177016922) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118798886) (lf 1130522267282505802) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3441003) (lf 101162049536032) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740205138888510980100) (lf 102263641948218) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 9150666019036560490540) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980293) (lf 137998105378828) (lf 13758980293) (lf 13758980293)) (node (lf 2007219) (lf 6494019600652427411464) (lf 2007219) (lf 2007219))) (node (node (lf 1187981) (lf 112160655638556) (lf 1187981) (lf 1187981)) (node (lf 1387139475112869924) (lf 8486529196882861523002) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 117112149942421) (lf 138000520839200) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260681) (lf 972854491231813644) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 8486484144393913319452) (lf 1269787) (lf 1269787)) (node (lf 106115691405487) (lf 1026930674659786824) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825364451407) (lf 1103490772168654896) (lf 69825364451407) (lf 69825364451407)) (node (lf 3350935) (lf 7453376399873705295892) (lf 3350935) (lf 3350935))) (node (node (lf 12013838499) (lf 131955623329876) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 1117018060370149476) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273498697) (lf 6051162634893771505672) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506553) (lf 792723701350400036) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597573) (lf 1116978477548142599) (lf 7969786166841337839658) (lf 1597573)) (node (lf 810742502000967812) (lf 16643981418) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964805) (lf 1130493675550572552) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676941) (lf 5682272789415183171592) (lf 15906676941) (lf 15906676941))) (node (node (lf 81000834017446539126980612) (lf 1117002667811340360) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 9150503893848021368884) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 1130525562193559572) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 855758702970912776) (lf 16712130791) (lf 16712130791))) (node (node (lf 3557007381) (lf 9150359765465805717532) (lf 3557007381) (lf 3557007381)) (node (lf 16577405095) (lf 7896161332227578953792) (lf 16577405095) (lf 16577405095)) (node (lf 9076798002144061571270) (lf 1103483074781839396) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3326231) (lf 675621310113693716) (lf 3326231) (lf 3326231))) (node (node (lf 8043618172539944263818) (lf 125355869110316) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115624272048) (lf 112158642618444) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181492323) (lf 1130511271360757822) (lf 7181492323) (lf 7181492323)) (node (lf 3490125) (lf 7305703369191469744150) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630585349) (lf 15435874315) (lf 7969876246530466807864) (lf 4630585349)) (node (lf 32438747504683) (lf 8412580083304722071596) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502125705) (lf 1130522262853320712) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507192058063) (lf 6051225685288554807304) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 385055) (lf 1035945571099918422) (lf 385055) (lf 385055)) (node (lf 91882494649641645491191824) (lf 1035926878798266420) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16174915729) (lf 1130511268676403222) (lf 16174915729) (lf 16174915729)) (node (lf 2056411) (lf 5534689831825006821388) (lf 2056411) (lf 2056411))) (node (node (lf 7822230220957683957892) (lf 8043618171436002656284) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524816023605) (lf 8855464081656258527296) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901705) (lf 1130507971215212582) (lf 8120901705) (lf 8120901705)) (node (lf 3260711) (lf 7969687075554907602964) (lf 3260711) (lf 3260711))) (node (node (lf 10537304204) (lf 12483117114) (lf 10537304204) (lf 10537304204)) (node (lf 46734412161093) (lf 1117009264277127252) (lf 46734412161093) (lf 46734412161093)) (node (lf 125909316706469) (lf 1130525565414785092) (lf 125909316706469) (lf 125909316706469)) (node (lf 3514795) (lf 882790193923620890) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 1116987274916986924) (lf 999906876395864132) (lf 13221798021)) (node (lf 26941055131685) (lf 8412679162496524402732) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291233317385788735498) (lf 1103478675124649996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507124990128) (lf 999873890375434248) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1695903) (lf 126452897923174) (lf 1695903) (lf 1695903)) (node (lf 3959857203) (lf 8486403096093294919738) (lf 3959857203) (lf 3959857203)) (node (lf 14430134419) (lf 1130511268944838682) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 675616912067182604) (lf 3187075) (lf 3187075))) (node (node (lf 5972877321) (lf 8486403079600620503068) (lf 5972877321) (lf 5972877321)) (node (lf 1126004372998013082) (lf 8486457146985404858440) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1558295504352788506) (lf 1130512369530224682) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375413) (lf 6789167512429386874900) (lf 3375413) (lf 3375413))) (node (node (lf 14966579351) (lf 125357748158536) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 1117012562409242714) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941383) (lf 1130534361910591562) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244399) (lf 107759119400992) (lf 3244399) (lf 3244399)))) (node (node (node (lf 109960357789828) (lf 900825487650652224) (lf 109960357789828) (lf 109960357789828)) (node (lf 792728653582860428) (lf 7379562419573154644020) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15906480325) (lf 1103466581033435156) (lf 15906480325) (lf 15906480325)) (node (lf 2023603) (lf 7969759126551875895304) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 125354795368476) (lf 1204243) (lf 1204243)) (node (lf 1387139475112755220) (lf 1035930177333149754) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9002984002601856041108) (lf 134703328296992) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195149) (lf 7453250294686092181516) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 9150611967044938924060) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 109959619362888) (lf 12819325103) (lf 12819325103)) (node (lf 12913288357382309134366) (lf 1103500667773452336) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3342661) (lf 8191264177221939052564) (lf 3342661) (lf 3342661))) (node (node (lf 15235080355) (lf 136353804124246) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821732469624815622) (lf 1080990362862747750) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 7453115184498247565320) (lf 66528037642341) (lf 66528037642341)) (node (lf 3383707) (lf 6789167522324991524902) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p39631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c371870b018a03c466885571a1d458e36080cb21ed45763608241138a18cc4de515b9346269c31989a09b371b040fd825a8dd3091418b8d9b06521ba4667514b83de022c240847b1b8a377c02583a70029446e026807c848b446c1225137870a454217ad0ad0575091689b8d351aa607b403382f5011e452c12286c122b63624151826f1ad6022c149915d22c60e0c1cb822d0e7a1fb4896870d01c6121c0625163848a0bd41378d6b0526022c03381e11bd6441c8b0c0c50e1a457e373873d2229457617a8d15229603b4625804d2125456e89b8d351aa607b417a808f048a1b0c36082b505020aa412d802f225e33ac044915b22b203c468a515b8d820aa417a808f04b600948a58487220e038c0f08deaa2b30a34033911da23a031289bc2f5048a09cc13b8d6b1b12022c1459137038207840ee8deb199e3454883806501e2031438686e70e7a456488a8d52a2b344dc0ee8ccf1a2a0c5c0ac8d9aa2af0e0c8aac3170741449e8938738a2a70ab419a51379a2a44dc06c915522a6312a8aad137055a354c17a824504ee36241398d6b03e2019c078828b04ba08b40ab8739199e1b7c18c87551b360e4415d515385ea015c8a58078a2a30aec856822ca29f1fe439c513785ea091413b805722961b041c183a1226e424c62542f5848a1b0c17a809301a2454414242f5848a453468a86c305ea0a148a881dd199e055c0a7914ea2a309148a68d1505461b041c183971b3605940b7914f994a312c02d90b6a2331fec39142f598f209148a68d1501d24464151808704ba1b0435f826d04b634d400e802f0066010c8978ceb0352026c37e86df0e420bd41c180df03c207742358deb199e377c0818557030d0bd68978d35048a45343428671072e366c1848c791a2a33ac0dd81a911e60bd409b8ca4a29b1b0c3608283050e024c1549146a297091436186c1018e032c0668383059203dc1419149850e451e0fa825aa28b1fe43c05143818a4506391913f8ff61c2a122c2451b36345489f81dd02b2333a89fc2451a2a44b46cd816502de3294625804f21f201e288ed11d0e2143e636090f8a27b1b0404780910376206c120880ca2771b0435f91398122067a885d10b0352023c63c512d8d0a19e4036806f06690916122806b189644dc68a42458d8244b41228d89072e0e0c899c0cb05a109168918d6b048a097c69a826118f234548998c4b226f0c6489ac157199d44ce02b913181e601e2897c1d921dd44b606691231ad609141518d8904be34d41308c790632333c02b8d1502ae01e4625512b8e3644a63f0873ea24f1fe4378512588da1162891c6c10453024c114511f88f6119a84ec0952139447611688258dda1d02122c6bf0d0619e44d3899d104a09140f081d91bd633ac2ba85571336377c8598528848b269c12286d51329208e0268078848b209466782451b361ba60ac8d14848b0e144d186c1132620a488e8d6b048a208c41386bf133a446c1cb8d151b1203c4888848708aa1ba46ef84bd08cd209636089931052209435f899d03ba444c675817f11e206ec0dc8055223e448c18c83a0a247077415180f501c602bc25682d4a2431d0406286ed0e21447e0ee8d150d8226541c183190546366c1c88d88a2271b0435f9112a23b1b04114c2a904ad0886110801d0451446e68a911983821b0435f81c3038a33ac66791178122444a05ec0bf017a44560f8822ca227043c0d151118576443e062910d8eaa1fe438446e98d821afc07882bb0eb61ba439981e9034a442c0cf8ceaa21706940d381a9194a31e4884c0550155441e35f848f091644166e990b31bbd440e4d291018da2269a87fc06b00fd43f627c813ca1f701bc15681f3047143e606680f921ef0e841c150f5803e00cc10f50f380a64212878c0f300f943be36086bf21db02440d150eba1121492874c6830cf2105420b84a30a45439e34086790bd1439636082b10c9a037c1c150e38d260f5c27d50d9a1b21daa0fec1fd03fe1a323b0c7fd0ec1438634a82e10615437e351868f06921ae286ed0a10069436e02b8222a1b31ffc3af50d7899e13aa3d3c7f30f4d435634786b6a1a71e8c3d7c7ff0f5d434634786b4a19f1b041ae835f05de09523b1c7f30ec5433616782c701c5432e268855aa19300bc01885aaa18f080c1558254a18b02940dd50c38d0219cc36350c1854e095285fc67b0ce6153c35a452d8a5a133427450bd803600c41f550bb86ba0d8485cc09303ea0aa412a45198a3a146408c50b780d603e403c50b5860a042c09b50b3812a12741d9846aa16304dc0178224a15f0af4856c7390ff21d521b0c6c106c142ae03884150d4a104a854c787214f1f8438d50a585c60c22851c0d501b600d2850c1f703f21a3284fc071093a104a84ec49f08d5426e1838136a133129c0715097821a139284ac67b0d0e148a35dc69f0d75424e03580788f6f1fe43db5091820e04e235ec5510d79423e34786bca11b01ac07c807c8a4f0a9432545218a4e19f4290508b9876155c6215083812a0eb48415089892e01c421a83ab0829421e0358497087a1052842c06b01f6110c03d508388ee12542315081892e10f4209507f843a085401a507d83f6094a83dc7f10f871ff43e150798c461b1a83bc4530abd41d63458675025e0c2a839c4af0986038a838c117033941be26b84d90069) (ReplayFast.packedGroup 6 0x6c04886bf0d82067c035920ea42f34240e28cc2a42b0c648ed520fa26206fa8adc9a30dce1ba4891915b23b1476e8ed8ca7038632aa8ecc1c119e6070c0e28cd7143a32ca8adc28d0456019c35f86810cf218348ad89a70b9a17c431590b323691b9e15a86e6a27f031489f87468e8b1fe43a246e78dd202d434086790dce483c2f89215009a01448a6912322b6346668c91d918b94856373921380d647da907c06b23ee10f400f806b016a1a0433c8081019e17a420a5209892a11aa903c5930a4947ae03580fb087a0202878c491091a121c03591e3234e31c421e804d21e11b9e37386e900fe0c649039209091a12448f552098dd201fc18c86e7240e03c49048c23011647e2904c6c101260aa412d802f03d644bc8ac8089182d481e07886c1240e024c154825704b64534012802f006644bc90492050112055c65352098d7e121c246849308d6376407b81e101c5481e9049207091a1244907921182ae330a907c6bf216648360ab8cc0a4171afc6b090b31abd48260459202a40f03c48fc920382ae32ca8fcc06705224582373c07f00ce1ba414880b50d7e1a0433c91f923c21b9c68490b30be2341424885d5107e285450d92050c5633cc8ae910e8dcf019c148808d091a031438686e70e7a480c679920581260aa4360825b03d64562901c06705224452900c6bf08ce478c2368039013908ce0f885d5046547fe0339115046217546af51fd8fda1cf28fdc6810cf217a48ad4d1984ca098468c51f980d647d48fbc0fb00f147d600d804d00a2013c897914d18aa06ec6778c8519a206ac13288f0a3e71fb437a51eb8d7e30ec8598c3680ff0c6403f51e9818a1c2436fc6df23171cb40f4407f816a462c8f48cb100fe0714678518b8d820214044808b19aa34dc0ec918aa3d303940778c2100d647aa03fc0b51962019437491ef0522031438686e70f0a33c403291ef02ae053c0ad8c211916352c035804f00fe10fc22290931a8a350c06580cf1aa20e948f485cf080547c63068d46a3df1afc246849123db351c8598d44a2e701940629173028947ae07780eb1842208c62d51e98d7e141428685911a99479e3ff876aa3cb17442ea8dd0a3c71afc04a90b308ce11ec6364bf98b9e2fe28f0c0f101de306a8efcb4d0da22d3a8eecb450dc618bc5a751db838a072c66851d984be31628ebcd470baa371a8c1d183013d47563fd86fea21f443c15e51d3a23e316a8e8c6bf19aa338c2ea90b319c1473e636918718e547363648be0a39703dc8e4c057015546f604691bd00ce07748c38d65238f073c8e2d1c5018946f603680e501de03ac61191bd18b9471638686e70e7a08c28e1c08b00ce07c48ca824923831cec8dfc7fb0e8d46f602691bb887a01ea8dcc0672329461e2519186a36f18ac5ed51b59a8e30ec8ca80ef215d46ce0e181a92363031404e91af8e121fe437e51ad8d822bfc3158afaa35701b403d91a9809a013c0de511f892a447a8d3c48d0922371a377c78b018a1bbc38946ed8e721d0436f86ed0de21e248b451a58dce468e38680c4a3430314384870d0dbe1b9c378878522d345a403b519f8fda1e128cec27304ad466e3a087bb0f11466603380691a89465e0f5825aa32b07c411751939af246462ea83a90805447e04786bf223d463e3428679066946361d4850d0805461e35f9186a31743bc154802f04b54626154825aa30f14742c8517b8d7e123424891779afa42cc6bc51138c1a0ea42ab845e943b0244889490fa166373205ac0b5229a448c18b890f143943de07f8103225e335a50ecd5719e60ca40ac8cb2921f02d418b914d055a01bc36090f707420e0c19480cb03b206ec50e890f197233ec8bb814f00f2013c649490f84c245ec6558ca7072206a4487517b82a60564642918122f5319667090b319c528766328c5502b231424e0ca1d048227028b7d16f0189322603c804f00a232228c2c09b0576460e37f87fb0ead43de18b90f6a303013c03c517f812a45f624a80e2a1ef35bc67b832902b232d235bc1bb0d7e317468c8cd719e635846b282650352155c48a40b5862e02d415686e922c643dc0ee86b6a2f7057460d51718fda1c62371cb53169618cc5a346b7a2e21b8c35b51799a1e0e446ca46b787421b0c32f86b6a2eb274c4ec862b13a91ade33886790d6e45d465c917799f6055c6155175a2ea19444ea8343144545d666681591a251b8e02b86e2a2e71c643f6870ca2e333dc65a81591add43de15686c121ed45be38882bf22db1bb43ae516ba2d6339c0e98ca6a2d7072c0e78cc8a2d3001c1fe51678d0219e42f38238a2af18346614d9b8112022c66b40b5855a1b0405a915694c7335c0e58cb2816b032c0ee80b500de32bc677814f02ae322460f805500f102d60ee80cb016a33dc65a8157184e215e02686e380de01e205ac6e9055a023c6cd8a6303de07640ee81e10382037c361828104be0c5c05a83a110ad02d604786bf016a03c4371911f1a11215e14b808b0d7e215c6688cab1a1e040c03284930dc60314684870d21661b9c682871922cb14340a24857852e022c8b287550dbe1c243a2824922ce0e4442b8a470c6a03128b3ccb91b2a019424980c4a2cb0a5c04786bf05760e4465c80650dc6447c6c84a6383ba32cc679831702b2355a393c7e10e4d1b8e14b808b0d7e12343068a630492)) (q (ReplayFast.packedGroup 6 0x76450e81c101a2018c35f86c12532057491e815719f633f49538c85052a00e408480c503421c240d287f90dfa026c12e8263248633ba94cc07301da4784073929919ed4aa614a828b1ae14a9e62a91f519094a660bb876b01be03740768c55223e4a64684524383e6490c90a52a5a512076c94152a381be0374244848d1b9a37ac950c5e30c994a7e3068dd8a53b055c67840bd8d7e02f294dc29d1ad54a66306929793a6345294ad25d0d86193c32f85e31abe35e46828da1052a03bc949c38b05814a460ab8d08a51f055c679528d82ae3452945c42307f94a2650e81db199249dc0ec8cbb045632c492e8cb3052a32ac07681c100c6022c06287110f761f8c38787e10ee61c343f687850e121fe437881770ed6037c06e80d701a21afc8b48ccf0d9e18341b88cc3071611ac65a8033250a4a1e2e68238a2d3037c06e80630c9a178c2e68cc1199a10a48b452858382032c06e86cf0c7a0dc4327838505b108ae0ec8a1d0d0a19e41158338a32f037406886c1222a08b48cb8cf2a507055c68752818926441a93fcd092166341293ec7e10ee549ee679925b19dd49e69338c50a4ef1afc245848f198642cc660514782ae33f23a6c7bb0e9934763608d1d1aaa024c8a35275873a0d32938d27119d5496e0fa925aa4e701b40ef8513029949c61a88d6aa4df11ac6be526d83ea0a0a935c29f1a6d49a638984010f171ddc3c55267811e1b041378256a4cb1eec39451afa35e0312931c05704e607d410f52618e1603128a0c351018a45040c2525f9aaa0d446b8525d812625aa92dc6c1012609b412c523d82a248f2686c3170739331e6868cc6a4b31b445fa525780b607cc10f525586a20612929c0ed01ce33dc67791c918a949468f98700a49f0d44123524d8d820764925c2a3070549260458246a48f48ac06252418c7e1a0433c9240a48b43bc08481bea487024435f86c10036016c02b9232a483125c2f3523f853e096a4b5c6c112d51db63fe876ca31f43bc0848a1d231e31f491ec163195548be035922e8e0b1d343dd8704a47703d413b82d0a4731b4c5a751c9811e03d413b91c892d707ec153825a926725ac5548121126525ae08f812312d548de3a680150f761baa91ac01b009a48ce0df81a0a4571f843874d0d9a1a32ac0b88c149a1b057c0ad8c1a998f331c6868157187d483e06580d723013206152849b13a7196c324419f81221afc36081a3033e00bc00d8109043e09dc0df47b18ffa1ec24d8c7110189210e66e8a1d19751dae36089bf14421dac1b2836713a60e6c1a489b08ed71b0442286bf24561dac6688a1d22120764897819f1956321400d81bf108644c40a88c1a8ed71dac9158843241e0cec0b2816f246628746408c17009e43e403c520f8ed648ac42188450d7e1b0491692350236058c18c8ca7182a0764897819f0036483a91ac3192467329c8848c7ca45b32e450e8cda8ed7288436a876a8f4b1ff43d2476ba456274c3b58159029e336c8848c9293631b4450f476b8d8226fc19d922d0ed648cc3ff8a1f0ebe0d2c4d8814f24630b7c17c522b99ba33f450e8cbb246248aa1aac2df06a948ce3688a20a463210c0ab814f185e3254917c0f9230148b636089bf06aa0b7c1a289b0a45733f41ce8d71072a274a914c46b1b45489e12d8d58a44b1b6c6025223849a457c3a452218dae301290fc2df05ed48766d1848d1b5d486604886c12431486e3688ac0a433096412b802f01ba43ba909c42f007e01da8fdc6d9180d28760eb8a1ca3eb024435f86c1021206d40d0518f82ae0544642407f856a01fc37480b523f545e666b860d19c543e606590f8933b0144909499ba116305a03fc6c10562266c1c1807f056a0e824cdc2b100fe0ad435f86790d06037c0ee81e10c9a0e848c785e30a5226548bc89a7133a15d44cd51ed820645ca8b2c49b01c5456e145828d1a6d43de0328d651abe43dc0e991649347055c6114993809e484a05ec48f091647b203fc0bd00fe264c0ec912f143a006c18b9213196233c40ab8c2093271afc4ce86c1132606e4478817f22b501fe05e82b500fe126c35f899d0d82264c88489a300aa456c0dd817f11e1268e35f899d0d82264c05e82b500fe0ac4884915b02fe23c44d18648a2b70c5c66a5109821244ba4d1c1bb105212ec07b80ae933307cc90a46b78196034488442f585ea1adc62781a718a51ade0d681a919010bd66428cd10356315205ec2f5017a456c89182b50ce21a0c909801b009a013c02991f5225e06ec28080f11b36448c35b88f11332048464642f5817a456c89191e105ea006c8978d9b0632268a8acc14f18210bd618c912305ea44bc6cd915b23c202f44d1c6b71846209e9018cf28d6f0ac4146806703e24564243864d0c92173432790af23290bd68ad82b123c202f4146822b00ce448c35f86850d0600bc0148031104e032c06f81dd03c21934324846b0b9a193c17a81d90156366c08c921513461ada90ac307043d268e35f899d1346443c22a91b485eb00a401886bf01be11ac146822b00ce06346cd899d1346443c22a82f4904f00c4014915b0562478405e828d0456019c89186bf0d820e0c1c2899d1346209c888848708aa1934324846b0b9a193c17ad1b51ac102f68ad82b1051a448c36081c1016e47641c1838505ea02f28adc6e722b648540e090ef0212) (q (ReplayFast.packedGroup 6 0x19342e6822b0382034403186bf0d821ff466880ed18ca49e412d803303d611ac890808d19c549e66cd8cd703e24482632c6bf0916123c63247fd9a3a037c06e820f0c9a173432481c100c61afc04492790ffa4a2c890848b091e49fa945c0ef0cb633da3fec0dd01a21b040f581f10ff949e604480751a3a037c06e820f0c9a173432481c101a2018c35f86810cf21b0407685ed07ea42cc93c81eb03e2096c905848b238949e63279121045e122c39c87f90cb61d549498d7ca21b443416040759a3a037c06e820f0c9a173466681dd256601d40e08063108633f49138da9011203b489091978d7e122c2478da31a5f42cc6d04d1d81be03741078649199a077468e8299051a196c6b84d1d81be03741078649199a077469f828f0cb634e2107cccd03ba083c1c7c38f05360a7469f438f9aa60a646d7420fa4f233340ee92b30456070406e80d100c61b041c78d5319d634546d78deb220e022406287090ff21bc439b8d1d1ad6096c12b81eb03ea097469a803d224201dc10785f71bdd34761158ceb011207040319107018a1c2c3fd87470e46037c06580d10d7e0d440f8824704ba442c0c281890006155c6ef846708da46cc448d11f18f10e3e93c8ccd03ba4acc11586bf071e35346d48ce7112235941a88d1d091a1244487c90f1bb134764488d6503e208ac67380890382037c06880630d7e0314385870d0ff61fb43a38785049a18346ec90b308d637341d183ad0baa4a2c6df48918456339c04481c101be037406b80d100c61afc360825b006607ac0fa846b1a5e376401e848d224203142e685d50e1237343fc871a871f49e466681dd0382018c35f8493232e0e741c788910112031438687ed0f0a4adc68e8cf11a7e351c69c92bf8d9e4afa921c38b1675347692181dd073a037406886bf0d8207ac0f6922704b634743678cf31ac24afe1c585571675490e24981c123bb018c044911c912333340ee839d092608ac0e080dd01a21b0466a8cdd19a2336466b86cf0716096c44881eb23b90e3e66681dd232e0e74249822b0382022c1c78cd519ba334466c81f1071647728cbc49324f208ac0e080df01a2018c35f91970ed633549218d9b19ae45e4062860d216611ac38691d119c20e8c1d687ed19be1e1494552438456070406f80dd01ae034403186c104b6499c01981eb18a6021c01c80c522421c242e685d50ff2338438dc6f10e35465e24992790382018c04480c50e1a1fb439e9243232e33c2921c49324f207040318089018a1c343f68785071e4adc38787e10f721c243fc86fd199a077406e80d10d824b0436792bf0aae358412b926704ba490c63852c18112037406886c11ab2095c933825d2486319a95fc1c10af94af636785570af94ae635f8d591ac21b3c2ab8bdaa56f037c06e80d100c61afc360844b08d600cc1d183ad04b6357469b92b524150e3e24992790382018c04480c50e1e1f843b9870d0fda1cf43c287090ff21bf466681dd01be034435f838f2166119c235846d07460eb488f92b725764ae463681a924014aee0448d4318b600fc0d4809ca573018c11952b780c633c46828d01256b1754945438f83821afc93b838f256e368a1c7c6cf06a20e3c1b752778d7e1b0493b8cfca55f18345785279999a0774959822b01ba1afc36080ed01de039c6688cfd1a1e345467b8c5524ce447c67992779a120d44306855715e1333695980750456070406e8063194e32c46648089255e49dc95a8cb32572333c14d8ccd224203bc0739279196933362e88ccca57301d41158ca72566332406f80dd196249dc95780890382018c32686490b9a4aec890828d25714486890822ea56b01d49598cc924ee32c4957822b194e02240e080df01ba018c14992b5199e193432485cd045e1d043dd8711018a4aee07792b98cb632d295ac07519620a4c9598cc924ee08ac65386bf256a330c95bc557239b18348e652b58456329c04481c101be034403186bf216611ac66083a3075a175465f842307fa1e143f6870d018a03b465552b383be0784958c6850cf20ce2957c0dd01a21b040f581f104b632ca956c6bf091a124493f52ab81be037432686490b9a193c894d12904614a763068d58a3bb0a6c03180ef018a1c2438687f90fda1d5439e82c1045e193c31485cd23b94a5e14680df01ba193432485cd0c9e08bc894d0ad05811ff612d8cf280eb055c11592ab0fd601d466847eb83c233f203ac15700ea343a38dc415083a01da375c7fd0fd619b203ad29d02ae037c06e8075051a0a6c94b8cf680eb018c081871b1a12155c24580890286070406f80d700e6465c3a087bb0e221bac38e8729018a05140c391e100ea331c282850d034a3414929843b03da104c1d180148e37070406f80dd01a21afc36090b308d63414019850d04b60514679871b052644a488a52ab82861a1433c836506714a9e12e8246a54b037c06e89d2a137016c84d5299a3e61d62913c0dd01a21b040f581f1244d4a3e2c98da6a48700e492152898b9a1932921c1a9013532166b5925b1a6928ee3268d88845708ac944929d03b2037c06e80d10d7e1b0c92e92a5248632142458493091e441c905864d0c92178c6e88d051b42371c32d846723c6447c23b839d050635e425b8db3071609842178a3aa487022c043808d18ba48f688f8d60990b4974944928f2512) (ReplayFast.packedGroup 6 0x31406f80dd01ae034435f846b24de0eb46cf417b82f618b2966c297196635942868bc30c6e2f1a316c62d03ba01d418b8a3ba342055c51d462d834a31ac9349229041e08ac03a925d1b3607040318d591b5e33f414b81a70352031464a8c670e16472435b87fb1a42097437087470c594b2e3678372a59349a491480750456037c06e80d701a21afc962846b24de0eb466f52b78d9e15f2953c46d08cd32be6598c51195e1adc8b3c1ef254d31ae115807524ba366c93481c100c648a494380c50e1e1f843dc8c6b258a459c6b58d61256e33ca8b3d22918d64b14115807524ba366c93481c100c64a1c062870b0ff61d1c1a89167048e09749645167a45201d41fa80dd01ae07ac8b352c9a45231ac9628351045601d492e8d9b24d207040319287018a1c3c3f08773041e032c06e82d1070a0db2963c38505a14b1603a925d04564b0e3b5917919d54b066388c790aae4af6306845ea56f45a4952d2bd1ac945a603a925d22d14a6e35f86cf0aae25f2943c295253531ae9349229045601d492e8d9b0382037c06e80d701a2018c35f846708d611dc88f846d18d635ac6ae829d24de0312635d269045601d492e8d9b0382037406b8063052a03149378cdf18d600e48d98d00a4df1c343f68785074600cc0318423250e0ff2934d2290922123c6f581df226b44d468a5229a54a083a901c46b1ac1469e18b81dd234333ec8bac15d1955344e3f58d0e99730c5c51dc16f1971083e1078a3b1ae2077467b8157196928ee03a925d041e35541158cd901be037406886bf0d820d4451d917b1b1219249508d871af210a42448d7d08ce447c67b84b70376318449dc1a9127528ee03a925d041e35541158cd906a2037c06e86bf0d8228ec6bc90b31afa4a846c48ad98c1a1b2c5804457852a0d4400880130316115c1264a3b845601d492e8d9b041e355414a81c100c6031438687ed0f0a037c06886bf1b0e10a451d83fd07460ea49374a3b81be03742e685cf147527062148d8a841f2b6414780df01ba270432486c300ea19342f185cd041e08ac92e8d9b0382034435f86c119a233cc6898d0506a210a46c584891a12119c88f84b7050631541308a329b17018c8d04ad9938201d406f80dd0c9a178c2e6820f045649746cd81c100c61fac6798cfd1a263414687828b03ba10a42478cab018a143493449c1841e01d405a8cfd15b201d492e80b51a3a083c1158d9b0382018c3608d15255a03143868cd119e60e743f6835115b62b5c3c2860d13812b6603a820f016a0e3467e49c1a55a037c06880630d7e18cc68490b308d634141d183ad07fa108c68049a3a1663762318c6d517c118b603a925d1ab208ac6cd80df01a2018c35f803d03de005412483a30c1a48a2107c07501be03741078649016a268c316838b1b5e19446d6462d841e01d406f80dd0c9202d41ce89a31382497468e822b1b36070403186bf0d861b04318862d19d635ac9388a3115a22b5c141911108aa447c6ef462d845601d492e8d9b0382018c3164631845601d492e8d9b0382018c6d7862da22218b43188b4e9383037c06e8649056e27048ba8dae93830adc36089b9056e037c06e8649045601d492e917524e1268e03a80df01ba083c32480b5073a49743608d8b13822d4c56c8b4b048235ac6ac86cf134545a60ef920293834974360838b138235626c5c07524ba037c06e820f0c9202d468e839d045607040318d8b1b361b048b78b5315b22d2c31a92711b5d362e1c8838b00ea362c6e8420f8d86083c32f510da34e374c2448dde933336a40ef8cba841f083c886825d22d2097c1308998a5671c24062499980ea05bc4cc81df063a365293fd11f1b4526660ab816302de31446578c7d1972015c4cc516980ea083c92e89a380e635940ef89a319654436361807501be037432685e3041e193c115925d1b360704031910d0506447c8b48d651abe35840f084891a3a443a8b4c6c300ea49748868283223e037c06e864d0bc6083c327822b1b360704031828b24fe0784883916907163384671848922dd49fe03a80df01ba19342f1822b24ba366c0e080631b9a3764244910ea2d30a2c361807524ba4434141911f01be037432685e3041e193c1158d9b0382018c35f86c1073a441c1c5835122de0afc5688ad70eb21d5c22a87ed0ff637746e386f50e8e10a4123800500ed4436107807f073a441c1c58994a20f36a40ef8dd182ae32ea518c38b06a228c2107c07524ba08ac06f80dd01a21afc361820f0926122c2478c65220e482c32685e31b8e3744233911f2106478c25b81bb050636cc0d48261085e2442107c64f0d86197c2b8822b00ea49746cd81c100c6083c0f18d1d018a1c243fc875525260b041c88d8b863a362a68ed2a9051e3562666c0c5221e1c243fc87552526356412f8d20841f01d418b820e8ffb4434062420f8d0601d406f80dd0c9a178c33c857103ba14a492e83a1041e0a2c6598d5f1aae14341c889ca841f08ac03a925d1b36070403180c50e121c343fc87ed0de21e140ab916880eb08ac0e080df01ba018c9598ccd03ba083c324864f1a3a01d466a8cf11a7e353405e808901da031438487f90eaa1ff49498d388ffb037c06e89d3041d01d606e820f2566034403186c100ea1ff468780ed254a360c1c5929703d607c412d8d648ffb347406f80dd041e)))) (q (q (ReplayFast.packedGroup 6 0x31291ec49b0d0219e4158864d065217b291bc06d00ea1afc24d910b1ac2356404a8467056219248d3c4bf01c5444e2ab80750d861b041a891130c5a024c155825704b607d48a38dc7092e468632480e30cb6455e07b8286a28f1b0404982ab04b600cc35f84a108d5444e1a8848f07ea155c04480630d7e126c8858d6119e628ec04a846701da00e423691b305120a3c1078648a217126c3408679012625ac155822b8bda19320bdc70d23e601da03ac0dd01be08ac0bd80ef01ce01d466c8c53223e274c9624d018c924a8432d8d7899df1a0c33c83f50a521afc6ac8cb31aca35ac28686cf178d32fe88f8c7298fb36a4633855724fd28ee6b28c5d0aae48f2107c65b1aa901d60bd80ed00ea469c0bd80ed01ce315488f8d0900ea4974679820f1a2a183435f86c119fa28ec1a883a715e23404228848115d128ee0bd80ed01ce315488f8d0900ea4974679820f1a2a18340778cf7017208ac6cd86850cf233f493b83511a1e077c65581031476494c67781b903e609dc02b9215066528ee031803d03de48dc126420f82f603b406f80dd251619220bdc0750456037c06e86bf02f6083c67090b325424b12125c3510315083e125817b045601d492e8d9b0382037c06e80630d7e1b0451d81e103be31f465f820f22ae42cc88991470e461fec385910b0189451e0c3818902060d4465d420f997e28ec0ef81e1049605ec06f86bf0d82468410786b72166442e8b4921d06a22bd4578863525191ade682910d0352478a107d1a1197e037406f807502f628ec0f08c7d03be092c107822b24ba366c0e080cb00c61afc062870b0ff61c8c3a3879122161adc85992290206062c1a89146a45332ec661920d88ae4af235bcda106a21ada8d0d113147532fe06e80df00ea28ec9509156947705ec03a925d01be03749148a3b18fa07748d04a3ba45201d4107817b197e092c115925d1b36070403180c5241a0c5c0ee8a3aa41b1c3c3f087b90e161fec3c887470e46366c0e086bf24aa06240c38011241a0d446d08daf21664af46d1520d8e1e1f843dc920ca4ab070406580d10d7e0694906910b24aa368467e90b3034e06a46d18c9518ce183402a845d08da02b292ac6bf0d820d4435b8af515e242cc908c6cf253d442e68a8daf22160d4412e818b001e091a906cd591aca4adc6b547138e26031256cc3510d822b628a5ccc90aae330a64fcdeb0aae32e2125c17b00ea037c06e86bf193e07840ef8c7d0496455c85992a122d2055c8a55169999e1234661515783be4832883d25d1abe4a848b34c7d98fa0a5414b8da1254236ba63ed25d1ab2357c95092868497092c64f81df03c205ec115807524ba366c0e080df01ba018c35f80c50e161fec391874718fa42cc9509113220e06140078103049a455c6675107993e444c0f0857106a2441c67e511380ea49748b48cf298fb33046af8da102064952125cc9f03be31f4889824b22974ab468a424b80ea49740bd9167041e08ac6cd80df0196018c0d4824b091a478c908424b8352030c0be817f0d8232e48858c7908aa113412e827715d2092c69a914b0e921fb43725167a41612346b54c7d993e077c0f0807524ba444c63e8cafa50e4b4263ecc9f03be444c0bf81a502f6083c115807524ba366c0e080cb01a2018c35f80c50e161fec39187470f2249a435b90b318fa34543f58d0908ae183422d824b08da026412e80b118a931f60bf81a503be083c115807524ba366c0d381a902ae31f462891c9195d1ade0d28d05034e06a464c8c6d23921adc8b38d26a4d301d492e8826993f327c9349283a5063322934cc9f0d7e155c90690b324223422906c17b2209444e03a817b01be03749509105a41a341264fc075041e05ec65f925d0c5a08ac6cd81c100c61afc0ee8c6b06a20a540628c9f0e161fec3918747245206140078247049a09748828dcd1bd642cc94f5105845601d492e8d9b0382018c062870f0fc21dcc0bd820f019603742ab8cb90d9e4b1c1b74cbf81be037435f89d32502373495189a2993f069403a925d02f618b40ee8c6b052a0d441158d9b0382018c35f80c50e161c3c3fd87e10e8e1dcc9148cbf1b9a37ac68790b3034e06a46ec8c9f18e6183435b825d049532fe635829506a21afc2ab8cb90d9e0dbc0f28d05216649da65cc6bf220931ae35f8da11b5242cc2ab8da28c5b482c2ab8d6482f708ac03a925d1b360704031922924d205ec6758cd725920a5c062417b98d648a403a925d0d7e1b040bd8cbf15e232e40f08d591b5e18b43068da299731afc0bd86c1197e2bc457a911324520fd411586810cf2078c37486330bce2bba0bdc17b222631ac9349229045601d492e8d9b0382018c65f8cb9018a4b4c1fa86bf0cf21a0c29481e3259a1ba265cd11318d608ac03a925d1b36070438587fb0e46061c0818cbb197232aa65fd11318d649a4914822b00ea49746cd81c100c632fc06292cf25a70784968cd59052e36ba967c07524ba08ac0f191a18dd20a5c4134cbf98d632fc2b881e1220e1faa65fd11300ea08ac0f183172342055c889926900ea037c06e80d701a21afc6648557198611ac93783ad197d444e6359269245208ac03a925d1b360704031814303ba26646ac8daf052e031438587fb0f2218b48898da28c5b08ac03a925d1b3649a40e0806318d648a46d78d59052e) (q (ReplayFast.packedGroup 6 0x108c0778a3b018a025c38482830ff21bf43bd809f0792346443ec5ad044502861c680950d7e15dc070846b00660a24360887d053e0964050887ba23e4a8a050c25d030619e435f838d21661a042f8809508d60eb42339281039e022403186c1018a1c243fc86f1259a1b3c88f80a116022bfc31484bb160502860448063018a1c243fc86fd012a1afc233846d02fe02849008c5b18c2175443d52cd80c6374c6e2926f807e108c03b487d830635ac43e80e7147515de1c6809503064a040e7808900c61afc8be857700de49743169287018a420c24a8d5d24de11aa8bec09500ea1b0407280e71476096c012917c8aef060c1b2838f0d7e0e3404a9281039e022403186c1018a1c243fc86fd0aee21f4964c25b00664822929c039013d21f63678183250202240e78365071e018c06287090ff21bf433c86bf071a42cc34085f1012a1b043168d370baa2bfc0bf8a3b092a00e4953809c8aef025404486bf0d8235ac12b825b04ba00cc0fa84691a6a11b423d803d013e31e21c6c55703064a040e780891bbe15dc43e8d61071a368c15682a3259a4b221c6c55710fa35842bb82890306377c94081cf0112018c1a886cf24a60a846be80ef018a1c3c3f08773071a0dba929c1830aae377c367887d1ac20d442bb8289039e351c0f8806306e61dc43f6873d0459488e3678351039e44763878de98fc21dcc1b9487d83064a0404481cf0aee0a240318557053e35f407780d312d6351c6ef82a91b461b3c43d85d11bb921ee06287110f761f8c329863c8aef060c2ab8ddf2502073c044807500c615dc6b08297223a21ec6d192cd018a1c343f6873d1bd2488a43dcd610d820d44367887d10f6038c07e9252a23b060c2ab8ddf0aee358414b9281039e0224031911d018a4b360768d08a23b060c2ab8ddf0aee358414b870d0fda1cf4966911d1b454b3638887bb0fc61c3c3f087731bbe0a5c94081cf06a21b3c1b78385259a35f41c58d08a59b125c6e380cf1bbe0b64327863d258f173c6ee471b9bbe1a0433c86c1258d15de0c185571bbe4a040e78089259a15dc38d52cd81de039c6be926718e14b266a391f91af94b1e2f891d715fd488e14b87491a8d1c6e03186c1012625ac12d8d47004a00cc0f581f5053634ac062803d0e1244843fc85cd0e36475a88ec7491a8e37a61948317229605746c8474980c644522bbc0d50306155c6ef9281039e022403186c112d6096c6a381eb053644720c1c08900ea018c35f81830aee37a404a90b30942451c2358dcd1aca0eb46df803f0846447c63980e7234e0a2415282af1b06353413081f1048e01dc8f98748a34f025425086bf08d6009c8d386489bd315dc0c1808900c637649638289054a0abc15882ab1b0635346d48d6501de07c40e692c91b9a37a422a92229bd3018c06291210e1217343fc90890de236fc9098de8a593122489085d31bd14b1e24d85771bb2060c04480750c92196c6c191571bd2359437a828b01de19342e6806324fe37349508d4d03e24654890873d08aa1fb43a4824ca4ff03bc24489c0a4d349fc38450ad8eaa49a23aec2c1215a445237ac1c31a1d15de04481cf0eba0a2415282af056215dc6358d711a7e4a346d645778eba0aac15782a5051203840698557039e060c04486bf0dea42cc233911f08ee11ac1d1928b254612ec03186430b9a4b146a285771af14b16031848f234a4a7a951c0ef01ce318294fc0630f0a1cf41fe8423232a350a945c557039e02240318a3b241635740738039091e4a2a37ac2ab055e0a9414480e100c635846be8d4701de15dc32786411bba4a346e390891b6e00fc21780770dea1fb43ac9268a51b03bc24785d3138115de0f886c10c86173411791210e7a15dc3f68b030e921dc412382b706dd4a2e211817b82f60312941c4231b1549fe3fc86430eaa49de3279269871a0b023aec557039e022403a80630d8249a424d86490c9a193c32d85cd22ae49546d18d611afa0e0c077828b070a0b043ac875d0fda1eec39e8711232a03146a3848f2542371a92ac6bf24a949a62ab818300ea1afc24d86490c9a196c2e6915724d220b492ac09508d6009c8d3482d80ea126c324865b22ae1b049299255105a038a92acd7d0d861b0492a52698aae073c044920b1476083c6b4848f01ce0a3c4e051578d82024c12d802522ad49560478c710506098442a52539afa35841b286c30d8203dc684839d246f31c4141920384c228c28d3c6bf012a469c23351578d861b04049825704b6038c0fa91568dff0fec121c5050299060e0c1928302fe0604044806304861bfc14482a505620aac63e8d59232e35c4073803904c246868d7809a8dff126c03a86bf0c921bfc04a846708d612fc894c02701c5444e12f807e8dff155c0c192912295090e2ab86bf0d820d4488980250042009c06c80db04b6480a0c1c07500c61b0403681830dfe36a4158838306520e146a6849b0c921934327865b0b9a090c6c146ff80ea1b0c36083511aca024c155825704b607d424d91a0830701b403a80630d7e1b042ab9113030631ac158838306520e1424d923d0c921934859864f0cb617346a38d7d048703bc1469128830701b48898557030605fc0c0808900c61afc1fa848f246e126c91e8c7d1b46039c01c809508ce11ac23683a3013a1c0437f87ed0ff61b9438580150486) (ReplayFast.packedGroup 6 0x108c6458d4b21fa350a1c6c3a900c6031438687ed0f0a01d435f92a686df024c0448063018a028403a86c1053e496c571825704b6097401281eb06de349c1c68dc69a4f128c62cc0fd01c50e3638587fb0dc21c243fc86fd0112018c6938c6d007a0e321b7c08900c6031438587fb0dc21c243fc86fd18b200f46f48d4718b60ea41b74de980c637a262cc70b0ff61b8438487f90dfa02240318d2b18b20ea401c836f86de026a95ac29d0112073403180c50e1a1fb43c280750d7e358469b92b51abe461c25192a3a54632ca95ac07500c61afc1d492a78baa100c2829135893216426dfc0a1041e01d46ef8dbf221a461c89a4dbf9ad6024c4b58365071e0734044807500c61afc06287090e1a1fe43f686f10f0a36fc6e991870946333c951c59102064a2e28291729b7f0ea46df91a5884e46762c98de49b7f024c03a80630d7e1b041fd80770a0a00e401e859118f234d4070919c990b1c343f6873d1ad6024c4b58d5306ca0e3c0318c8503da08b2107c1cd0112018c25391a524ba0abc95086491abe499c6df87850fda1c34062828f041d469635f8075094e164422891f9234a499c8c3851123a649be6b1815f1965499e65f910b1abd32fe1fa8489197d47e614782991a71469603a8451094e07340448063018a1c343f687850e7a36fc8fc8d5f234a494e1559288a3f31afc25385910a0a0734044918723a647b465951d38556455a8d2c0630d8235146af8093055645f612d81eb045d36fe35f8075094e164428280631b7e0ea420183fb0b9a109c32682ab2253164c6b14dbf87ea32fe8858d6088a3129c0c1c2a513a5028635f8183014211448598dcd1b7e32fc43d8da90dea31f66f58c7d052e1244044806303e237a62ea912090f732fc04481cd10f532fe0738cbe90f737ac14b86bf21663734248809500c6031438487f90dfa21ec6c1911f092a2c0c639487b8d7e42cc6f58dcd09220a5c03180c50e1a1fb439e887b1bd142b6150862c9bd337ac14b8dcd00c608cc6a64dbf830602846f586bf08a242cc6e68491012a02246b2896b1a9a0a6c2ea8de90ca636a40e68dbe9bd302846b2845101de45f414f8d829b7f36fc35f90b31b1637326dfc6bf2166373421190831b7d1146050845101da343a6d7cd4d1bd61a0433c86c11b9a17c46cac5d515f52b8e14f926688a3060c0508deb1bb212342288da915c631f66a683171b2a05bc6874ae3830602846f586531aca0a5c04480631a1e070c8b046538112018c360809312d60aa46a6825b053607ac11687410f761c4437a80c488a3060c0508deb08a2497456c8d6488a3060c0508deb091a02240e68063053a031438587fb0e8e35342288d650c1a0d440f8824c88a302840c18deb091a02240e68063053a03142288d830ca60a7406287090ff242b2228c0930e161fec37087090ff21bf4050808900c61b0414f926704ae096c639825d03d600e41c6d253013611441b7c17d002902860c18075071a0284894836f15c6039c63e82ad0c5a02d2571c0a103060e34894836f0ef60a5c04a9281039e022403186bf018a1c243fc86fd15c602d46b891f918f92c0e13091d295c70e34894887b854236ba1b7c1cf01120d441b782a110f60dbc15082952502018c062926f0e1e1b3c6f4436f86de039c44886cf0d8227121b7c29500de08ec35f90b3012a4a0403a80630d861b04062870f0fc21dcc6d7926f0d9e0dbc88f9083092a4694141846701c62c0c51c84b9056e35d457184231af149be940829500c6031438487f90dfa362404a86bf112247e6130849523a74a9c929512981420e340c1912923a647e40738c7d054621ea8fcc183071a028489491d30ef6025435f80e108d60eb41d1828921664a040e7808900c60314384870d0ff21fb4378878525160a8c8fc92c50baa49bc6a1528b83061dec0318c6b1a7e4ad46cf51d3812a1afc070846b075a0e8c144867921661a042f89281039e022403186c106a24a2c06280e723c622443678aff0baa474a945c289039e1c3c3f0877325964a2a94fcd451aa3173c6a8528b8e1e1f843b9870d0fda1e1494080631ba637141b984230aea0fea894c38d00ea44a4316887aa25302840c191290ef60a5c35f838d2166025494081cf0112018c06287090e1a1fe43f686fd251647e488f9083092a119c235846d07464a7c2ea92bb19e147e63bd8d4523f235e2945cdaf07194a0e678816f1a7918b604a86bf0c5944a60c186790d7e0e3485986810be202840e7808900ea1b041a891290d9e2bfc5808629234a2c0a88ed11d0189469624a9254a25344a40738890a253354c0f882950d7e42cc04a928100c60314384870b0ff21fec3788747048e36bc6c492cd04c20eb463c847d08d136be35f809500ea18b624a80fd225211aa050c0a10c5a49746ac8329104d18b60c180a10ef60e3404a9281039e022435f862d1b5e038414482a9053e11ac6358d3f1ae20eb42ea80ef2506367a6d7c62d071a025435f86c1259128ee315862f235a05fc4c1477b8dd236ba316c6bf071a42cc0c19281039e02240318d6b1a6e0a6c316917d234a15da316c1831ad634dc14d838d012a1afc070846b075a4a2a2bbc73d053647fa050c38d012a060c94081cf0112018c35f86c30aee0384144846708d611b4019801f07460eb4050925d054218b46ae8d55007e))) (q (ReplayFast.packedGroup 6 0x18b20bcc17d07ea36fc1b7877b0922022403a8ae100c6028439b87850fda1c3406281790302070c3c087f90dfa05dc360844b112221dc04b8039013a114c0dd89408e6f12441fa86bf00ea164428280630e6e0e8c1d48dbb23ae378c2004dbb8d7e2bf604a846a95c31b04144829705360e3c1c18d37072e024c07e8a3ba25a038a39bc4910d7e01d42c8850500c60fec20184270baa1cda50aca15142e18ac50d4a398d8246b457e494785220a6c69c417d814201d4342867906ca05f407280ed01de039c67b8c55011e251c24c8943259e34124a3c17d01da039c62a808f01de33dc43b835101ca01d46df8943223e22424a1c06f0542038a448c3f50d0219e4360836f0be2342468a8cf10c1a365243bccf315c631521b7c6810cf243f20bec0a100ea1afc36186c106de08ec1a8887708960254859849f08ce05f44488943215a35e48f19287252a025c1308cb90c6a0a0c51c4943812a1afc050849f08d642cc03a8027047605dc36186c1128645a46bc91e3012e09841418d05037606a44864943812a1afc24f84672166112c0bb86810cf21b0465c85f123c6025c25d86b70376250c51d8946912305f4050807510ee0dbc1a88491112224ec519c2af234d24ee04a86bf093e11ac1d6802700ea119c1a8823b06ca1b0c3609169223e164c25d84b505060e7449d8d6315c228cc15b8aca9ac7109c2118dba927705dc0dd86c11aea318467b84231275224604a86bf0142127c23583ad08ce05dc3608dc508f6224421184b51a2a06ec49d417d8d7e028403a8877093e1644282809508d60eb41d1846708da42cc1b78295039a022403180c50e121c343fc87ed0dfa1e146b18db3007e05f46a590ad1af2478c130809e82fb21dc04a86bf0142127c23583ad216601d41d185910a0a0dbc14a8089039a018c06287090ff21c343f687851ac636cc01f870b0ff61b8437e81f1002a05f49004d6380c60fec21384230b2636ea43bc0a100ea1afc6b184870b22375c43b8dc7230e14448f68cc295d30abc950487781420dbc6b18dd7090e0d44360848d089a11545748877250e49da953c511198d4a1e157928690ef1b0443c887700ea121c1b286850cf24a9c8b492cf22194a9e1b280750d0a19e4967929586ca1b046bc8d05073a4a461c58ad6a50f12ec32451698d0219e4152864d1a4e17b26ebc4890b2634240b88dd69ac70dbc05080750d7e358c8b48ad91b8e461c2518cc30b2214448f6c15f1bad45a66b1836f052a02240e68063018a1c243fc875506ca02848b4927723da0abc324864d13a64a5293bc6bf00ea45a42c88dd3233a14440af8de493a70a844e951ed81420dbc14a8089039a018c062870d0fda1cf488a8d4aa34b018c2e69120a33b374c8c38ccea307073404491eca2d3128c2538dd29ac70dbc14a8089039a018c062870d0fda1e1405080750d7e358c56c8dbf0b2214146f192c70801378e21385931bad36fe24c80a09ac70dbc1a88dbf1ac6377c157882c9ac70dbc14a8089039a018c062870d0fda1e1438587fb0e8e1c8c05080750d7e115c8b480e1055e358c2c84dbf9b7e0dbc14a8089039a018c062870d0fda1cf438487f90eaa02846f18ddf1a8e35f425391950b9a49dc3214de386de0a5404481cd00c6031438687ed0f0a1c2c3fd87470e46028403a86bf08ae12642c8850507f610a421385931bc536fe1b783511b7e0a848b4882d1bbd45a61b782950112073403180c50e1a1fb43c2870b0ff61d1c39180a108ae350a6dfc3f501421a0433c8dbf1bbe129c87ec2a5045536fe1b782950112073403180c50e1a1fb43c2870b0ff61d1c39180a100ea1afc22b84991a8616441528d638a0a46941fd4d5d884e37926a1c07500c61afc24c85910a0a0fec20184270b9a19348ce436f839a028404486bf0d820dbc22580952166127c233846b08da00cc1d68d431292451c12d8259053e09746ae8cb91af236cc01f91e323064a9a6aec6bf216612446e28891259a00fc928809e9293025435f849f08d60eb403a846708960d940bb920b1aba12442118d6b223e469c25a8c5d03760a94679839d035235541c589489a871afc03a849f0b22141404a846b075a0e8c01990b306ca018c3608d6312d6451c12d838f053e0314384870d0ff21fb43788785259a350c9628d449a87018c1fd8403084617546a14d638d7e01d424f809508d60e8c2258063241643f43c287ed0e1a031414491a7250d0dbe0508075041e36fc1b7910d091a461c948916886df36fc14e81cd0142022403a80630d7e031438687ed0f0a0dbc92e8d612252357c8c384a319661644288815f1ac544a692e83a9093243f603a80630d7e164428283fb084e44a21b7cdbf053a073405092b506de43f405081cd01124b446a5c0750d7e35148c384a319621644288815f1a954b4614e8063018a0d9403a86850cf24b14967d18706714b266c0815f19694b16049870d0fda1cf438487f90eaa0a7403186c11af24a9c95dc25d04b207ac11652a7853a0aec1c58d04a1fb0a7404481cd00c6031438687ed0e7a0fd487e8d4723ae08c287ec08900c6031438687ed0f0a01d435f83a9071a083407085910a0a0fec21387378b26352a106c0930e161fec37087090ff21cdc378808900c61b0412b825b04ba007401781eb03ea345c01e8015041a01dc08082f3084e) (q (ReplayFast.packedGroup 6 0x497404480631b1e126c65780c51b6612646d44db38e161fec3c8849b08a2497424c887a9b1f1144150925d0142022403a8063093632bc062870b0ff61e446c78d919ab21dec3168a611b45363e0448063018a028435f86c125a2321638787e10f72028495b8c849abb268c6d14d2f8542497403780a100ea1afc3608add0b2249dc8568c7d06a22bc443a860d1a4e371a63ecd5f0a3a14449374add8d7e1b046e68d651bd642cc1a892af1bb1092e38687ed0f0a1c2c3fd87910e46114492e80a1011201d403186bf10f6164428290ad07f62334008824a90f702840448deb1aca21ec6ec8a6187524af24decc7d1ac923560e69168919b1c343f6878524ba44a46b046f5839a073c6d4445180ea1a1433c86c108a20a8c1c18397066a1bd446a82a30dd24a04246862d221a461c6ec46f588a21b04151807507060e5c89680a10d7e26f437a80fd0c5a060c0718d470dd2024c468860d1a6d1bd64de84510d820a8c03a8383072e44b433c8685066a028435f868103061ba453081c30dea164428e80fd1a0a17c407185d51199298622880a1137a060c37486c1054601d41c18397225a022435f8a6115ba363c85980fd1b22038c04988d10c1a355a530c9bd08a21b04151807507060e5c89680a10d7e1a0433c83f506de1ba42f885d5119a31624dec9bd09321bd24dec45109361ba436082a300ea0e0c1cb8089137a298456e84971a892b76031829b018a1c343f6873d02de28ea530c4971b1d194e3298d649477018c116911503da49ea4dec49b08a21ba436082a300ea0e0c1cb92830112018c14d85d523891bd60e786f488af0a4c88a4451814201d435f845101fa115c2438183243a232c697445788a203f4050807508ae36a467e84990306232c6d091871ba1115e22880fd014201d435f81cf08ae060c3bd88cb1b4201c48598da31346038c14f8a3a93471afc049929d11a1232e3bd8d3f0d7e1a0433c86c107ea17542f888cb119a2f5c5778bdb01c618ac14f8bd91ab20b141208a6088af114469f808900c6125424b849b1b4636841c7877b07521754062870d0fda1e141fe84291b59114605080750d0a19e422b89a308a226f44e9d2cf0d6f1afc24380a102ee443404a8467223e420c2c984b5037636cc35b8dcb085a25724dec6bf090e01d405081770d820fd4248910d012a119c31690830b2612d414f8d6324e22b724d1c4870d7e23549408deb092212344d1920091ab121c0c1445788ae12640e6808900c601d4228838f018a1c343f6878502fa1cdc4de417d8d7e01d42c8850500c649dc2c98d5d02f9115e05080750d7e1b044e9818308ae35346a986cf01fa2bd446a88d701c60d449354457839a022403189d303060e3c062870f0fc21ee405086bf0d8245f41fa90b308ae47b41a88af124222bd28f6c07100ea47b46b292d381fa4a1a8f6c1cd01424ada65cc1a92535115e0e6808900c6031438587fb0f221d1c39180a10d7e1b046428cb901fa0d440f8845708b221d40c4824708da02640d2825d016231e28bec0a100ea1afc34086790d8217c490092d30baa232c5eb8aef17b60d44367862b1aca47b45ec49d389360e3c8be849713a545f605086bf0d0219e41fa85f122fa35346a98d518d9e35445ed517d839a022403180c50e1a1fb439e80e101aa028435f86c125aa17545778bdb06a21b3c8be8d64a5ab07340448063018a4b4e05086bf0d8237ac64292d186a24b1e3668af4a58b1e0c94ac7fb0f214a1e049829f01c5495604a8466a4031afc34086790d8237346e985f10d9e2f6c57a8be111aa18a41a88be51abe47b614f90fca39b03d407151ad80c6031438487f90de201dc0029120a1fb1b0404982571b7f0b340714a3ba39a35622c0c6cf0b01274e05086bf1b9a374c3678a088803354c2e98dee82fb0fd41fd840107460ea46dd91d71bbd05e66338ae31ab1028603a86c1014205f40bc80e501da03bc0738cfd19ee31541518383011e0e5c24c8a3a82f305e40508075137b01cc2c989bd230e331a4decd0502e2372a488c77b056201d4360838300e6164c1d08319198d05e60508dbf02fa05e448889bd016a4a3c0b88cfc937b0fd435f80a100ea16440be80890cf21a0c157864d15c217348d3859322d2149491e8d71255236b493f8da2922305e41fa8dbf02fa028404480630d0219e436089110ef617c42488737128e1e143f6870d018a070c0c08cf10baa26f2488c3f5014201d46df817d0456274c2448911084e378c94782b124aa1922488cdbf07ea05e411589d309121afc0be81770d86224406982b1055635c46d18d59223e119c6338283037633f425a81a904c22442448c3f5112108ae3408679051208aa4e9c3f5014236fc0be86810cf2274c213928f056208aa4e9c3f501421afc03a8dbf0b221414044806313a60314384870d0ff21fb4378878507f6001c03b49d382fa070c44882b119f922463408679045505e61fa86bf014201d46df859102fa022403186790d0605e485689d30ef64434570829722d2031487e88911b4545a60bb81c323b60ca467e50fd87520a84037850500ea018c38687ed0f0a100c2e68239005603f44a14ae1a4ba1afc2c886790d063564448c593065214920bcc3f51b7e05f4050808900ea018c1b7877b09222b8439b87850fda1c3406281c302f2342467e87818546) (ReplayFast.packedGroup 6 0x8ec642838f17c2022435f86c106a22bc40c5800f048e09848f1874923e2354a1b3c17d17c20224031822b071e031438787e10f721c243fc86f101420d9c6d08bc300e2439c8448d9f007e01dc20e842d0832369c28285110af636a21b3c17d0456060c05086c306ce354c6a588d71a990d9e0be8be10112018c115838f018a1c243fc87550486028435f8bdd0f9a471406c80e10b9a323c50486bf0d8218cc3178af106ce0b02647c08900c6031438487f90de2374c6c7908900ee371420e842d083236446f24bdd82fa08ac121818301421afc6b5920b08964ad456e86cf073a490c67947cd81261b043e6417d97c20224031822b071e031438687ed0e7a1c2c3fd87470e461c243fc86f104860fd40be8bdd06a234fc119877a97bb19e434085f10142022435f86c115e22bd443a818b03122bbc0078101034a18cc1238ca5259a0974130805d18f2251e07b80aa82fb19e4115868107ea17c41c78be10486028404480630d7e1b040be8d3f1ab21dec04985d517ae44845ed81eb0c561cde12c825d221d05f6050822b0cf21a041fa85f117c20224031838f018a1c343f687850d7e05f46a98d37041a1cdc6a88d4c841b038424a820d0752351a0bec22b17c20224031838f018a1c343f6873d04861b045ee8c8f012605f432792bb221d05f633c868107ea17c405086bf02fa1754697894682fb022403180c50e1a1fb43c2824302fa37ac9468dee991f0fd48ff8d6a97bb08ac33c868107ea17c45f0808900c60e3c062870b0ff61e4436080d501c2126424a8bdd0f9b1f3412d4bdd9ad621ec2ea92b884572f840c1808900c608ac5ee92a9018a1c243fc86f1191e368469f81f1234a42246cf92131b59323e0448063018a1c2c3fd87470e46090c05086bf0d820d4443a818b0312003c0d2824704ba098412f8c8f00c645825eec49b030601d45ee91d31ab12f765f0822b0936090c0c1808900c60a3c06287090ff21d546a1920b1a6e2f7420e8d170c9e4a4c6794d178112018c062870b0ff61e4424d80a10c92190c06691a50992004c8924be1839a070c67e422b8456060c95482430142022403186bf0d82031438587fb0e461d1c5f08d3f06a221d40c58189001e0694123825d04c2097c647cc5b2396345a5f0c70d0fda1cf43a4422b87ea126c885822b1ab207345ee84291ad11f360f591dc8487060c05080750d7e090c3e68d8917c235e46e5849718b236cc6aa4c598552455a5f0c0b51a72362435f86810cf20fd42ea85f114051f3612183650306022403a80630c4e126c15891570c9a35542e687cd1a0234e44888293238e360a3e6c2b109361934340867907ea48f42f68cb5062e05746b742438306028404480631ae207346478d89053a031438587fb0e461d1c3c882431af2372c3e6925d241a35523e6c4971ae2362405086c30f9a360c46bc6cf0cbe1afc5f086810cf22f9431485e917b5090e0c18d71039a02240318c8f1b120a74062870d0fda1e1438587fb0f22028462c925d1aaa090c46b842710f6164c6c04c599b12316424c8736991f060c6b881cd0936323c92e82af1a02355412184291b0d323e0c1849b1ae20734050808900ea018c35f86c123f2031438587fb0e46323c6bc91d30f9a497c9638d82991f060c6b881cd014202241fa910b1aaa497c121818b0312109c21180ff020206946c08d75191e017427c81389b971afc8bb4db38c1a28126c8c5050a2a460c6674d8f800a47726aec2571ab11f3603a86bf0b22147428892c88dd71bac3e64d4380ea474a697d1b717ad31661fa86790d0217c435f8d711a7236246c188738d9e17545ed42438112018c0c192a9018a1c343f687850e161fec391823b014201d435f86c124be21cc0c580ff0022040c1fd824319692f760448063018a1c343f6873d0e121fe43788d3700ee00141164bd987ea35946b08cb3075243dc286871f0f160fea4a3c6bf17ca2f743198bd891af35c44de8d8891ab0e3c4a3824488a3038406a86c104b6095c0f5825d22a1092e8ad82931a71060e05080750d7e0ad4228806f24ba0a8412584870306441c68088d50ef603f407188d70c6a234246ad281014201d435f86c115ba0d4435b88751a4d060e24382a107ea18b40c1910c8497114446a84510542497403782b5014205dc03a86bf049631641948d2f1a021ba441380fd0c5a038c04788d10376183440b8d09035231c2697c4972209316612584510542497403782b5014201d46428d011aba34bc62c8d429abb1dec07e862d1aba038a62cc6bf0d8231626a1c6bf1ad6356436780fd11ae038a642c499093618dc4668bc3137a2b725e1c4971b4126f635f86c106a21b3c57a48cd8936125c6e94637892e357a125c45124ba028404480750d7e0fd4125836506522f0c0c186e9119a040c31b89bd0b222b84282829722e52f0e125845106524974050849b0dd2233431b8499137918de1fa86790d0615c42948636919b092c228807505420ca492e80a10112018c659862d052e330c0628a61252a1c2a31bc0890d7e040c2868bc3178e18dc8b9424b88a20a8492e80a1011201d40318d8f030632bc062870b0e1a1fec3f687910f0a3644642824b10f642b44668de3075229846a14c858112018c228925d0542363c0c18caf018a01bc05080750d7e1b046428c5986a221d462c4d8f88a2))))) (q (q (q (ReplayFast.packedGroup 6 0x42412d862d1345270624b8ce09377038403a862d014202e4640838f01c2035403a86bf0d8226ec50e81a3005e042412d89a29377121c07080d501421dac3608ceb19aa338c8bc808d15c6096c62981eb01ce37a24d1c0a10ed621ec4a4860d0eb925ae3068cb29293333c49dc15119491d763ae8cc2921f287495848d79ad6175469b487b889e32ca43bc2991a6d20b62e98ce88ffb210c66e86bf0d82024403a87cd834604240a88c948e47024489d81a30046042439180e28f27338450e81a3198204240a88c988ebb054464d472381ea06fa2bbca1d19661afc360809100ea068c084844f82a232320c1c3fb017b451437840b983a207546648a1d19cd028605e80ed01de33dc0c180bd01ce03b405d80b901ca028404480750d820a8c3c083831a1231541cb808f15c644b467d80e319e6125c24d8d050dd229843c987ed0e7a28ec678832922e9060e05e80ed030633f2121cd3f0ef61afc34086790be23684107c5d517ad060e36086bf01421c8c05e80ef01da33dc05e80e701da21da0bed1190f0502f60508075030605f424380c3041e02f437480b50456124462c857722cd02f6107817d090e060c03a86c10c4e0ac41c18649070a193c12191a722aa0d940618911089e1adc05e8d4c8d6f018c3ae444f9afa122c6c142438562189c1b28075041a469c6b0848b12223592107c17d0306028435f86c1041e090c115844f06a22bc457a8635073a3454233c38b15a1113e0be824325021afc90e877b1b5242cc24886b68487083c0be848700ea090c0378ae9055e469c2278da10912368a227c4870c9201d48d380a10d7e1b041a8882d15e221d422780e3097e2b92121c17d090e01d403986bf0486119c8cb8da91b42164428e92a68e470d444dd4467841e0d4436080a10d7e26ea121c243041e05f424380a102ee1afc244848f0e4636a46d18cfd012a447c84184670b2612d40dd8c671ac606a44ae472382fa123c244818301420d44391893b1bad1c8e11d86bf0d861b046ec911f050631cc1308a34848705f4243818300ea090c1578d01234e12246be4243830635c4107817d00ea1a1433c82431af2372c24592cf1b05090e0be81830912123c6be893b1b05083e0be8183014201d43428679041e4a041158243092212348b3809312d6274c329c6bf121d090e35f877b073a34541c589cc845745ec6c4420f82fa060c03a820d1ab208ac905844b0916083c6b2422b891e32fc4a48d64841b121c8e9417d83060284121817d04561ba405a88d5041a15de03180730d7e1a0433c86c1137628245028633048218343158a03236a42cc2f8420d830605f411580b511aa1ba412180a1011205dc03a80630d7e1a0433c820d18b234dc5048a050c66280c2f883f5241646f453191c4841b05f40c1822b016a2354374808900c6126410680c5039e194a106c07502fa1b040708383070a090c24b8183045602d446a86e90e1a1fb42bb8451041a3512228c06308a115de2bb8d36845705f40c180750d820ac41c1915502fa0ac40c180750d82090c115828b0e46126c324864f07060e1431383650112018c4888d4d039e1ff2391c24304560a2c03a817d0d8211761588383070a018c88a87390ff21d54160864f06cf126c324422b80ea05f415883650306018c24d91a718b235a411592a106522b846af842917b108ae1218075030605f4158849b18b219342e691a71ac2189c1b2808902ee018c34086791a6e24442f6915b238a46f48b5417d8486060c050808900ea018c35f8be102fa497468e80c50e161fec39187470f2208ac1b387cd10f61dec6d090b31b46268c30692bd08ba0044009846d030e09240d2825d04c2319c07b80b090f7321468e8be101121afc360835115e221d40c58189001e040408181a5048e0974130825f23c6235c91489bd0c1a2b748c38dc68f9b0d9c1158be10112018c121818302fa497468e80c50e161fec3c887090ff21bf405086bf0f9a1dec5308da3012a447c24a8b0318cd1f361b3822b17c202240318243030605f492e8d1d018a1c343f687850e161fec3c887470e46028403a86bf0d820d445788af510ea062c0c48011001e04040d2824704ba098412f87cd11ae26f4319887b0806251e282859091af329463c8d3500b6251a3e6c6c10d7e02841a8887515ea02240678499092a21ec96086cf0156329402d8d3486cf08ac5f0808900c6090c0c1817d24ba3474062870f0fc21ee438487f90eaa028403a86bf0d8635ac6ac87cd06ce321446b859115ba1b3c32f8d690ca22f9246bcd6b0142141463e858115b91f366ac8d1d0d7e0e646ab8387166a2cec31582c086cf0d9c0be925d04562f8412181831a3a028403a925d01121afc18e92a319dd0d9e0be925d1ab208ac6b58be10112018c12181831a3a031438787e10f721c2c3fd87910142126495b887a84572f8404480630486060c0be925d1a3a031438587fb0e8e1c8c157822b06ce126c3268ae90b9a36844e08dac86cf0abc03780a1011201d435f86c106a221d40c5800f048e098424d91a70c9a038c41685cd01ee31dc574927f18d908ae157925d0936193457485cd1abe27046b4417d97c2090c050808900c61afc115838f018a1c2c38687fb0fda1c8c3a387910e7a05f41b387cd1b4234fc3bd90b31b46465495e85cd074e42246cf47cd8142) (ReplayFast.packedGroup 6 0x11460c1862d014301d435f86c108ba025405081a3006211ac24f87488143117404a8577049602dc05f8183014201d435f86c119aa336435b8cd705520e0c12d83850066114423546b78aee028466c8cd50d7e1174859844b03061dac34086790d6e1ba42f891d122ba268488f914c8d6f092c05b80bf030601d436082b109420e0c32483850c9e1ada22ec18300ea1afc360845d0122068c017918908ba28740c1875d0dd21e0612580a10ed6476430692168ebb060c2bb83650c4e24443a4ca1d04961d240ab81d31a1d1d2665581c9199111762bb824b016e02fc0c180a100ea018c3608cd519b2117404991230552096c12e838303d644da22ec0a1049602dc05f818300ea1b04466845d19ad1cde253836e889f28cc05a424b9086092c0c187370c5a113a39bc18300ea1e043a4444f9086092c2bb86bf2166060c05080630d0219e466a8ce119b20a3422786e90be212442ea9279107e4812125c8430306092c316c329062e028466d815d194d092e0c186850cf2092c3168a1d0e921bfe9268397066918b607680a119a1092e0c180750d7e1a1433c86c10c5a0a241c186ff012228740d18335005e0e5c12d824b104d1bfe360818300ea0a241c180a119aa0a3466c839719a205bc66d462d908615dc0c18365014233646718cd50c5a122c246891119cd18b60508ce3011a060c03180c5240a1c348af8cd68aef060c05080750d0a19e436082a307060e5c19a8143143a48b40b78cd0830702840c187fc871b121c2448ae91b41060e31680a100ea0e340c1806f24ba1f345198577038e238450e8cd08aef1afc8598095014201d436085770e6e33822bbc6bf012a01d436085770dfe1cde0d1803124111bfe050807500c61afc66c8ca71b3633ac0778491018a1c343f68785092a36ec1d183ad19be108c1fd85050a1a16446734577814201d40318a1d19b2366c67580ef0922031438687ed0f0a12546dd803107460eb466f84230dfd060e35f838d2166028403a80630aee02dc06080b9093e16446dd88e10a0a0e8c1d68a1d0a26337c6708d63007e060c03b45778d7e0e348598095014201d436087930c5a0e343428679134647e4227844b0142018c6758cd919aa474424880ef092a36ec1d68cdf084646b4376800b045d113e35f90b3014201d403184a1228e36ec01883ad21de337c66c8ce119aa335c01f842301de01dc37887f90e7220b48ca438d8aee0e3492e88cd0d7e1b0404880750346042450e875d0aee0e3492e88cd0d7e1b0404880750346042450e80a10ed64974227438d8aee0e3c316838d121e028403a8ceb119a33646718ce119aa0234246873703a202e48c38ca68e6f03bc04980a10ed6018c36080c50e1a1fb439e91c5045a18a40f58736871b15dc1c6925d10f62332227c891089e183449d489192d6333a1c6c62d0aee0e3c1c6884380ea463a1c6c3f50cf21a042f8910d014233ac6718cd511be175404680a119b203bc1c68ce70d9e286a2bbc0a100ea1afc360849b0aee210c03782af15d23384048913b0346038c08488909087126c3168577121e47e405080750d7e338c6708cd51086164428e8511194e057c6724843814201d48e98cd703e2023466c80ef00c602e46738c65018a46949344577893601d435f86c11086024489d81a3004604242bb82af01c6224607b81be8aef126c4218a1d11c218b43a486bf0d82024403a81a30212224415585770eb923860e881c719551d2607680ef19ed15de244808d23f21afc360809100ea068c0848a1d00c6031438687ed0e7a15dc3a48cb102a2322a421c49b0c5a028466c8ce3051e023442182af0c9a1734674927f11bf071c66848438c5a028466c80750d7e1a1433c88430b22237c67285130671237e050817119a1210e0508cd5011a0a3c05c8ce7251a33a23e6d2a91a3a3552316c0a100ea1afc360862d19ba210c04887cc8c5b320403a862d11be497415087231375237e31680a100ea1afc36088df11c20254859846b19c200c40d148e191be32041c7862d00ea2384391829f10f71afc360809100ea068c0848a1d12921d7435f86c1012201d40d18109143a02843b5860d10f5252635f86c1012201d40d18109143a2522470c0a10ed601d40318ce119d6335467188cd00e20234246809324b62b8c14f90fd1a4e334c62980b919ce07b407386cf224218a451248df99020e3c31680a100ea018c35f86c111be164428288e108960254235803300620e8c8778ceb19aa474424884030f121eec3a0923f0142018c1198cd691c318b435f807511be16442828c81071e463c1fa910d0142018c6758cd519c623342ea83a924b6100c669878903da1eec3a0822e91bf19e4640868107ea17c41c7862d014201d403186bf0172237c225809508d600c41d183ad21de337c6758ce723a2108c24886cf07fa23843c287ed0e1a0314073911f18a5237e33c8c810c5a1a144d186790d020fd42f880a100ea33ac66a8ce7119a03f436785d501260a7c46f80e29347287419c47238d7e1b0439148cd81424b0a316c0a10ed601d407089a324ba274c46686370c1a18b424b8dc693a7038406d8c8124ba26ec35f86c101aa01d40d1802f04721a0433c83f50bcd27060459172937702843b5807519d618b48bc49a38142126407080d5190201d435f86c11376270450e81a3005e)) (q (ReplayFast.packedGroup 6 0x1b0c141807518461d1c6134455814211546b0835100ea30ec0358d7d073a34241c5857701e601340a184a700fa0e3e3408679087a13041c741438d7e1b045688adb00ea30ec0358dd90aea2b3c0a185948aef35846be86c30d8248da22ac0a123f2073404480750d7e1b041ce8577184234dc69c8cf100d603ec1a8838b01e221b456b8ad108a6115456680c50e121fe425a872d03d2069c0d48c8b18b6015403d457781420e7424d91f90d7e119c2c88505048e15dc1a8874903c61d723c0c4b500f91d762c980750d7e1b0460d8c3f23c20e2c56b8ad108a611545669183090212d460a8c331596461c20f8c368e9302848fc839d048e1c6e03a81e3184d15de03a81e31845091e03381cd01121b0c360828303761adc1a881f10e3615dc3a48c5504c203ac51b824708aa44fa3a4c74706a215dc36186c1071628c456b8d1908a60144566908509091d1e03a86c11836480c606471b86a2019c04480750d7e1b046138cf718c201ac07d80e9035224344a0893f04c6114c22a91b30082322235bc1cd01121afc6aa8c5d19e606a4075838b0c5b07a44a9894f0e661154923446b8e1e0312233c0a1073a10040f186c30d820a0c0dd846706a211ac2bb85571a1e480c63945778d7e1b045688a350716098462a446b8d7e1b0467b8c611b0606a42ab893e88cf1afc6aa8c5d19e635940d4838b0aae253a200c0750d7e1b046118c271836266c1a88466871f17b432141e3809a01ac89841438a8e01ea050c6c10142034406e81c1028633746718cd5011a019c14c8c81258633ac92d8ae304ae096c2468cd318a6097400e804303c602e40748cd083c701d460b846f210a337a0a1c0a101ba034403a86810cf21b040a18401185e32040f18d5904b600cc2f4908683c71004640921d0ef60e3c0508d3f244e368c03a8c2f0286070406580d70c1a11ac0f187eb087a446c0338075185e022463380e9018a1c2c3fd874700fa092402882631a4111ae06581df0495117602890b6889f013485b44018802050c03a91eb187510063428679067232040a183f50142032c06e80d10d82077c121843d2356100400e804d04b60dba200c0cb01ae01f21b7c6bf0d820dbc1a8840115ba26f449f862d1a2910063608557193e343c639860d035225021b7cd6b18ba33cc65c8d64848701d4625899b1886306c4de8c2315c606ec0bcccb91819050e04480a10382037c8cc836f221a0e3c2008da31a7e1dec6d09227075217540a18cbb0206090c3068d5902f2496c6908043002a1b843fd870b0f0603148c680e91a25090e33c8d3f01be0dbc3bd8da10baa01d461786810be21b041218afb02fe260c90781b8828734fc06f836f0ef636842ea86790d0217c435f8143133233f42ab82430c1a35640bc8ae3035206ec4bb44018cf2028434284010672037c1b78ddf23ae19e434085f10d7e077c6ec86cf0e362f6c1a8817f1ac2261457181ba880319e434283390142037c1b780dd01a21b040ef845d080211ac2278d648143028403a86b7185d028636080a101260a7c12d80250aee1c8e07e849701c51ade05080930d820a7c235c46b04b515de36080a101260a7c12d80250aee194e07e86378932038a2bbcc810d820284049829f04b61174235c0f908a1117633c86810be201d435f8c21189630dc4cd8873188511460128181803a01e205cd1af013d028634086790d82028405c92c3039a072c37a8da31a7e35643bd8cbb230e18342f88da1048617540c08afa8173117466e81d101721144653445d839a072c37a8cbb08a3461c39b424b80ea30bc1fa80710d7e31ac21e807d009e01348d482f512f1028634286790672092c64092c308d615dc8c383f508ba03e405086bf0c6e368c67e8c6b0ef6183421e91ab08a225e40d48c668c6f461c1fa92c31b3618dc56c8d471a12194c0339281244610f4062845101d231c231bc351230e0fd407c86bf0d82345464f843d2356114449f862d835231e22bbc6790d0217c422e80f900da1b042bb8da31a7e36843bd88cb0baa183457d817f130646a403c45778cf21a042f880f900da0d442bb8d471b8e377c2ea8a39098202022bbc3510cf21a042f886bf0d8210042c885130aee183457d91e5253d15de33c86810be21afc3608d531ba637946f784250ba62bbc57d8adf08a612d4573440186a21b04200860d16021b3c6d744018cf21a042f88dd31bd6155c200446b9902092c24c849708d6368c6ec8ddf06a21b3c38d446b88d636a46f583510c1a36ba235c6790d0217c42ab8c850802090c306877a88031afc3608351137a1004577445d80ea1afc34086790d8230846178c3b18960d443068af11336461c2f88d95186d113e6b586810cf2357c2f888d72571092e6b08c811ad6123469b806700ea308c07c8cd700da02846cd8cf30496113c06280e910463172228c04d01f201b403e444f9ad6123469b80670d7e1c343f68785089e461c2c88d5f0a0a0ea446b8402889f1c3c3f087b91ad612349528d58849735ac34086790c6e126424b88d71aca17c495c408380a6020a0c1c04d226102860508295052634fa050c8771ab101d603a818304960284156832908a2113c8ed8749093e1c8a227c4510142060c03a844e88a3060c05080750d820ab418b8383074211440c180a100ea0ab4194925d0e461e043a484a70dd1) (q (ReplayFast.packedGroup 6 0x1f346cd806f055e050c24d86490c9e090c1a891f706df1afc36186c1009e01348d4805305ea121449f894108a624f2121cd5519e6499c6af80f100d20e3a106d25d00ea1afc3608c23184e306c200874706a21d741c582af094e050c56b8ad10c9230dc2298acd188e12dc2408acb084230ca050c07b24ba01bc03a86710d0219e436182a1041a32040508c2f1b4635643bd860d06de36842f38dad0472173c00e81f3210a34842e28d9f0b622fa2050cc81041a01ec150925d00de01d433886810cf21b0c36080a1187635846ef835106de371c2f38ddd0472173c00e81f3210a34ac2e28db70b622bda050cc81041a01ec150806f0d0219e412180f906de02842f38239003a130403e436f81f210f403e8019003e349c2c59080849710342924243a4ba01d46258ad91845083603d925d1b3601bc03a86bf0dea08346178da31ab233f46d480f90916155c640877b195e1834467824b1b4229843c887fb0e160314074882318cd08361218dd91902377c367807b24ba3584684807518761b0c106845d18e206ec1428d2b0352098c490424380f6320412180f90542497403786810cf208340dd836f07ea179c0c08238841b03e442b4143894a2ba2050c45d01f20a8492e806f0d860b54411828480f701ec66a806719c602340508cdd23f233643b586c119a2071c1c580f1041a050c9618ceb0126123406287090ff21d54888929304ba18a412c81eb2241050e0788cdd0716335403386850cf2050c2448ce106724aac8c3414381e2071c04683950c9e050a1cac0f1038e019c1c7c0c50e121fe43aa9292841b028403d8cdd19aa47e466c8cd101e2338c04681c700ce339c63280c50e121fe43aa92930c9e050c675865119d1050e033849b0c92190c15585cd24f101ee0a180a11b460e7467e807b0ef635c434086790d86197c2f48dad0ca20e54371407b9ae233f40788d3f051a019c03a8c2f0d8201ec25380fb071e08ac69081ed041a12246d084670c9e115406880dd0c9a173411787390ff21d5415e825d04be3572106c075185e03ec1158d2103da129c07881c3051a019c044912124a60832115c06b0455119e253864901ba1156947918702b632ea106cd5900ea30bc07d80f103860a340338089018a083422a438f894e0e3a22ac0f1051a019c03a8c2f00d63334115c05100f9083638687ed0e7a129c106407b99fa070c03a8c2f00d602243608da9091603ec11580930556442c12d843d003a01ea115c075185e03ec24d8d7101e2019c14680c50e1a1fb439e806b1ab208346d69195199a174c02891bb1b41083614680670c9e190c2e6919482f31f843dc857c8287083405091f90d0a19e41ce814302f2351c6be8d0900ce0e2c078862d0f2637620bcc1430d0a19e43c980a1073a083423381791a7233dc1158d891b06019c22a42478c1a37aa0a1c0a1073a08348fc81cd011201d41238c3b1a8e35f46ef8d0900ce0e2c0788143012618d404b87810e661f8438790f1018918d66be8d0901e2022463881bb0352255c4a9863523d118b66848ddf039a022435f86c125021b3c0628b3b15b61c240bf86de828735f4684838b00ea30ec035839d056635842bb8351011e013407986370285091e050839d041a091c38d81790c5a1c6403a81e318351c6604991f9039a022403a838b01e21c646a98c2123de1e0439987e10e1e03140329199230e32c238cc0f10716024c0e6808900ce1c6424680c50e121fe43968781039a02240788067091a031438687ed0f0a01d435f84990b2214148c18c15230e464461b471980ce03c41c58093039a022403a86bf189612642c885050f021cc439987ed0fc21c6438780c50912467408181448f0303cc026806b03d206943c080ac8c5b15c48fc81cd01121afc0dd874901c21644282862d19e234549568c5500ce03ac06291830e1a32ac3f691870f0a4644682462d839a02241c580f10fd6316c0d4880f0c591fae0e6808900ce18b40d48c79091a460c0628c510e1a473c3f683a90baa1e14201462d8d7e18b20bcc0a1073a08340bc81e300ea1afc6258c1b1336310c1c586cf167505e61ce81bb0e920364066817907161ff43f58067111a1b3c6a64179837605e468a8d0f2536209e8c082f48ffb0e2c3f5848d08aa31cc365c1a90d96255a3f5c6bf1bd631e42ab81a9129d05e603a8c4b183605e4621471b873a47e469c8cf70456362403384551b061c6c03381cd01121afc63080e9018a1c343f687850e9203842c88505230632d48c391928e93024c36186c12292095a22ad1f9039a022435f85570d9e2cec0f3857d018a48ac3dc424781420e7410682b308aa119c3ae806b048e023c0798636848f0284106839d08aa1b0c360828303761fac3a480a1073a47e412347eba3f234dc03386b68ebb01d43608c4b1846306c3068351252111566aa8ad91b110836050845501260aac360825b03d6009400e86810cf2083406580df0c9a1fac3ae80751842306c8f0806707164a5a3f5c025003a01d434086790eba309a106c6c301260aac360825704b607d41438025003a097410691f9039a02243f5913100ea308460d91e100ce0e2c88847eb80ea309c079916488ab028422a87eb1a8e35840f880671afa34241c580f1252d1fae22a86850cf2119c3c9c1df06711d768dd85ec8e9333c49018c5a8e8f) (ReplayFast.packedGroup 6 0x118a059c08f016502be04780ae8b8b1a442e2430d8d2a0c32187c695061d119604a846488d30254234423980de08e212dc09304b5094e049825284ab024c12a42578126095a390c09320f90966049825886bb1b041ae44fd8d2613f22b4c6bf0ad115ae35f856a8adb1afc2b645678d7e159a20ac071082902060358080815b023c05640ab811e02aa058c08f01610536036814c8b871a442e145cb8d22172a2e3c6910b8d172634885c88a071a4c28144ff8d2613fa27dc69309f51406349850080fb01ac03e430b8d2a0c2a188c69506210c2634a83088d731a3c35c43638d820d8a1afc6c106bd0d6e360835a8e370244838419d812206720cdc0910335068604881a08adf1afc2b7441780e2105a20cc0710831104e038841280f3112c03c438f81260e3a38cc69f21a11c4634a90a48e1f0ecc84f470d80a24232385c07518951c2603a8c428dff01d461f46f580ea30ea36fc075186d1b3603a8c328d9701d461546b780ea309a35ac075184518ee03a8c208c6b01d460f463180ea306a316c075182915de03a8c108a9701d460644b780ea305a233c075185d115603a8c4688370ac48b24401811204040d3818486df1d9417ac7e70ea1091e30f86c6848b152c35086b48487090c0d481a71da9090e77a81ab1e9d079e14780f107160aea0d1c5750ae644720cfc0710835060e3dd8774830349943a04143853207341a8911506e61cf43f6877080f3011c342867900f2287437f4079834644b40f380f900f2024c0c0838e80f3079c0d1814300f206ec07c912d23020bd44814143a25a060a03cc0470cf21a140d1833503ba44b41518681037601e48c387370be21ba4961860d1a6e33cc62e8d5f0352175440c865280f3050c02381bb03ce03e436082a30cf21a140d1833503ba0e0c89686bf00f2067c1218d0e833f06ec07c86bf033e090e2ab8827102d067e06a8d65033e091c6394079808e01e4679860d19020912107c7770f2d01e602381e70cf21a140d1833503ba44b403c81a3225a079c07c81bb0d7e1b0c360820f23020bd449f824104862452107c6bf18ba06a447e4079854603e40718487011a155c2298d4d1aca31cc033829301d246cc01b807883cf1b0402382a30cf21a140d1833503ba0e0c89680750d7e305c60d81e701262b8c89181bb181a0dbc16582c90352038c48488fd120a266c31584a71895079e02382a30cf21a140d1833503ba44b40f3836f011e320432980470dd201d461082a30d7e1a0433c899b0e4630dc2f8820e86df011c03a8c1b182e0a8c0dd8c0d08aa06a44cd881b0ca5091e32481a9059644f440441a3808e0a8c04686c1072e0c641c191db01a2035c06581e103461004360804705460e5c1c180cb01ae0dbc41186c1008e0a8c1cb83830196091c168436f86de011c36082a3072e0e0c0f080750d7e266c106445580ea306c3b586bf037630340d4897886df068c02386c105460e5c1c181e10196035c068831923b602341b78401a4b62b8c891838f04ba007403c8075182e306c4cd8c1f181a040c02181a901d2026c0c386fd071b1fe4390436f8d82011c15183970706032c0f382d101ae208c123c6c30487117414241e780ea308c3068c811895068e02386c105460e5c1c181e106321afc653914b03ce068c106c6311669079e02383190d820a8c1cb838303c2329c8a58cab0d7e2b8c0dd8c510352253c36a897c83473204448407b810e03ac13280430135011e03d807503ce011c121925d073a01ec0d18a1d00ea309c60a8c1b0716456403a8c23184e1b0c8fa8109181a0a0c877826103b6291c3668c4283cf30bc0d1c1a3071a01ac03c913101960dba0d1c109241e43ba023c24300de01ec03a8047034630ba023c07b143a1a1433c8333048601bc03d8047034703e4106419f848e3592062c03107e1011e12182a124ba01bc03d8a1d00ea30ec60d8c15184602340e38065052a3204625848d0c1a03f40cf8c430d9e011c16c8b4f0c9e18ec3f187bb0e22079c0624047891a0a5403a8a1d182a019460d81c7011a011c062814f01d230448fa8c0c833f02440ed8652808f1c3c3f087730e161fec370829500ea287460a80651836071c04680910d7e1b041c2834506e21b3c62181db1a4e068c0cf8c3701fe042460f83a9182207bc0238014871f1b0491f438d809e024435f86c124690dbe0df913a8487243c03d420d81221afc36080791046006c0279232814301940338cb080f701ec050820d19ba334466c838b073a01d460b899d19b2497466b86c319a60a0412f8994841b028403d925d0287320496140a180f649746cd806f00ea1b0c050820d185e368c6b88d5902861dec30680fb048601f40278051009a46a41408d1905ea246a121c77b1ae201d461786810cf21b0c21e865f1b5a179c6d0865117f1050e6b88cfd01e2070c03a8c2f24ba1f341578143071a368403483a9018a1c343f68785093619342e68dad07fa10848798d9e841b02841ce807b24ba01d41068c3b1a1215dc0268400841b01ec050839d041a090c1c7835106de100603791f6872b07cc111438f81f60e7492e87cd00de35546b58cf307160e3c21e911b19e606ec3658c5c871f49746aa8cf3071603c424681cd1b36357c03480c50e121fe4396838f011e1e021c7c06903761ada121c07b01420e7410681cd24ba)))) (q (q (ReplayFast.packedGroup 6 0x202c091881499d7133429884ea99d313ac673c2f919cb1da43d64ce189aa15b266fc08f012206ea66ec61d0505336e047809301223b8c7de81ad1e692bd62448af499b3034c06382d499ab1a5436346b98d421ae2669c1ab1ded1bbe37783fa99a30a9c0fd8238999f0a8466649e993e627a41e089dc84030804101868c999b07cc11c445f89120ea420192c508bd1b7603381ed0db9332624683a90baa100a661cc5515f93306046848b0f1d32fe14c81d5234532ee07580f11be932e602a80f504de02ba65ac1d906b2066a659c569210532c62528418995f0a7c12a4cab853e09b40fa8252994f1b4436c8b48994b1b446524b798c0617fc5bc4ca58dae2ffa5b9c5f90bfa17d45b94c9f8dae1b445c14b5196a6327c36986d516a1327e60486db16a92d4e36b86d10db22d4a64dc4050069148603685209823136c6084bd78a82134c5eb4c998b3616da455c05f1275226e64480e301220d82449c89b11260f0c455489b878a0efc44d4c959dae057c75f4c8f8d421524868452180e2148222cc55708b1322e1308c8a991b016c09e4c8b81361c149244c8981260aa40714c8580be00d2640c1ef04c6492263ec5a718f31a9c3464c778b92187c31080b298e712442e783fc98a312746284c6d8d460d1c35c4c6b8a82151c1f542db81ea02ba169c2db019a0b4a633c37505d20d6a632c0a9037d31864d989b50bfe26b262dc9770741316635190d498ab136c2b441418212066a09dc141003604ea629c58508c931461d9841498971afc3634c158b4a084c2e243f3982a11ca1f4c3e9003e0fca623c0f7015d310e02c847d075a0faa61fc6890b9130ee2c18594986f135427e4c3385c60d82333c7a50f8616cc33384e8985f13542804c2b8d5214a2613c6a90665308e1ed84d309fd30861ed8502983f1a1c2e285c300be0ebc1f54c1b89a613f260bc3e10b9130563bd8798982306542b44c0d8b4a00d25fcc5a50b4600d25f4c2c51b7d2f86099830e836304940d847538ea609a25eec2cb07390d5e16f835697b7126426380e297b3166c30a4bd7826613f25e1c4cf0abd2cd60338789233e20948d1800b045d2c0e00d821e8dd70eac21b84128baf1bac2eb4b0180b202b21b9c35106e52bee183805b04492bde8ea878295eb0ea42148af187fa02f605e807695df019428687c721520512574c6950d220892573c03f01de10bc03b436d851e0e2c4d8818306d92b965728e5b01ce3bd2572c0ed01d237fa571c58d15c3136c2b3471b8c4612122b0c5610e352b7e02f8223044200cc09983f095bb033c066864895b30a8c49f82d495af136c2c18566921f0eac28e890e95a3066c89c81170acd2b3e3788076959b111c0404a638a2a10ec53188e08bbf00f403b45d98bb2177c3464acb8b561a32531c315064229861db83b50d1928ee0458295228128e6893822e946f1fec1f54a35892e105242bc27b10ad28ce17a826694630a8c1684a0585c20c224e9c3ab0a2a23824dec06d03ba038a4ddc02f026d268e21e807c9337197436349998aaa062a4c2c2e906c1260e30e828492f30de4071497785460784329491183c224424b5c1390282042c184494f8a86134c8714949874a0fea4a0c505029924fe30d86c6927b017c1f5441b83ba01b420d493b8ff60fba48dc77f08e10cae19583250d19245614685d10ca218e2488c2b12131243e2518412921b07842c8435385be0d4a482c64f0c15240e1f680330449238624b841291bf0334065838291af00cc1f648cfa142088a466c68f0d8d232e14685d10ca242bc11748918a1a0512446c02f044d21ee03b8877a24e115a439c5d3074a0ff2436c497033d215e24180ae90870ac4416c4a501c5209e21e822a9047430c2e1480f81ee120405747ff87560fba3fec6db05751fee1d883af0d1909f613e86c68ff3013c84947f38e6607a23f6c0eb008609943f047eb866e05323f4c05121251f9e083909a866f1aa4198432f865e19fc19b47e5a3360ff23f1c49325091f8604391848173021c05c47d980ce44823eac06723891bb603486ec8287019c0a147d38116493a3e8c28f25251f360468a608b03124c2c0423380d208ca3e3c48b23191f1603890e88f7f016c85847bd8d8242ea391c0710e451eee14991c28f7301d44cd47ab80b648523cfc0cd22c51e7603a908a8d7b1a3c35e407780c601da0c2c089030908b6033822c813f021c04f4249811609220c3c089030d062e044818a87ff01a41ff43fd80d20ff204dc0870135116e046845a87f701a41fd440380d2100a0c4c089031108be033822e8463019c118414580ca051222cc08d08b10276043809c849b022c126445f811a117a122c68f04891e5e03691808f271fcc3e240158fda005238ac7ed0e291e3e3fc92b28dbb1fe436e47798ff21e3a3b4c7790ed11d4e3bc87528e571de439547918f7e1eaa3c6c7bf0f3d1e163df878c8f031f9c3ec477f8fce1e723bec7e70f8d19b63ff866c8ef71ffc3ea47778eee1f923bac7770fa51dce3bb87bc8ee31ddc3bf475d8f761f8a3aac7bb0fa11d463f087b88e671f8439946e18ff61b82372c7fb0ef919b63f4866c802b1b9400a46e18dc2005236ec6dd00291d1e1a881cd052a0db222bc06708ad10060e184008e83024c863473d8126430235dc68f0d751ce602d90b48e6f01c48404463812a) (q (ReplayFast.packedGroup 6 0x1fdc4018def0a1a091c2478ddd00d601846228e1d08aa1b1c45385411186237475e86570dae2302453c06b1d4e01142b8841d0046005c2a9813d027241c418381a50b8e224c06c80c900d6018423684bb0c4611e404e82d51d6a1bf4745828d1981091e035868f0a92153c7538455116a0f0c1df88bd048e229a739c2931ced39be036806b1c5e108471c4ddd90061fdc038806f00d639c473784211ce5200e6ee842f1e8e01c40368fb702ae3f9204fc265013d200640086d71005377603887f71e8e01b46ee50678c3234fa7a3c42908461fdc7a384230fee10a40ab8fde9e9f055c7d84f4780da3ec23fbd0671f5a10740138023002e3d3c27c8f4707de04f418385c50d021fda7a7c41d1d4a01ac2bb8f4ea103380c83ec4291e5d23062a088c0a0e301c403686870cf614a2833c41d1d4a01ac3658f4ea0bb1eb43b482fea07b4174747842d20794176213841f1d19416622a86c69fbb10942158ea09be737cc70c4fd38852109c7c24fad9f5a37ba6ffcdff20b210c482d4dff885a37fa7e0c4230852109c82e4fad8ae2165271ec1f10fb137be6f78e3d1f5a107421184271f823a946dc4fc1884e10a42118075083a1b1c75b905c9f5b37bc71e8075083a01c47d68dc920ce10bc7a790589f7b0a4c8dc4fad9c7a10c42168075083a01c482d8dcf1e9f1b1c75bc0db019211fc6eb84c89d4711fc3634e3d9bde38f420e80db019201c40358f4f09923a8c7d6842508563a846eb8eb700d601c461a86c69f5b3a8c7d68eb7083a3a9406480db0992375c3634faf84ca443a7d6c07100d63aae757841f1d4d3a8e064841d01b6132475b806b187a01c4755841d0d8e3ae46eb84211d453e9600b8c471efb18743634f4f9bde3d3c038806b1efa3b9e7738eaa9efb01c40358f7d1d4210ac7574f7d80d6107c2128ea69e9f37bc71e8eb7083a11fc77bcea50d8d3ade06d80d700e201b434186790d7e14942c848a580d6229435b4ea5804e005c349869107dd38f603580711d5a3adc2128eba9bdf37bc20e807100d6009c00b8ef70b261c247568ebb084238f23fbc4f90fed38f671e8ea48fef3d1c3fb4f49a2261ad27a3c4f91e8d22de01180170d2a1a4c09e48a581b601bc03580271b7601e603c86f49127224c45283c1116d3bde77b8423085e01c42c990689def3bdc6f74f47804e005c1f7861f07d538f627c8e3c9def01d420e8027002e3bdc27c83ef07d63cd634882469def01b477b4ddd9bba3eb277bc5931f5e055c7ee4eef9d2e10847464ee79d46108475c4e3d87de0fac30f87f69bff10bc8334def9bde01ac0388e151ef63df421885931ef137be6f78429084e3e142c98f869bdf01ac70d806b1bde37ce2128e1c9bdf01ac2c98e1891bb175414d91a3233e100c008917291b3236446e4deb8b42171246cc5fd0c0623626f4c6870cf614923fbc023002e335409e47858f0a1fda2f7c76105fd17ae2f7867b0bd537967d281571fa5378e2b3819c9bbf377c7e081ab1de5377e0d681a71dcd37760ab8fda9bb301c40368f9102a23d326ebc027002e186c30c83ec9b9b036c0138dcc9ba337446e9ce071be206a47024dd19ba237d40d58e3c9ba306b40d38df29b9b186c2324af1802600145784dcb8c32170a6e3c3c90dca1bca2ccc5990b65371616583a09b4f01b40358da695ef2bdc04e4dbf8d460d2486a4db78c421b1a6c8c6a3068e36426d9d299057936b671081611ca9369e6d18da71b5a36be70781591c0536b6036806b02ca36a60a78e2a9b4f01b46d1806b1c42381c0a98e549b47368c0b7815702c63c926d1cda31e92057478f4da382a205a47c64da1845e44ac0a24d9f824648c43b3879119d536566729230987f188410c8c3f06113646037806d05c20cd26c7c6210b9536262d085ec9b0f0a343ec46ed8dda08ba6c1c25b05d20d726c0c1ed1afb0a6c11740f3809a03ca645c4a508291ca606780cd0c9906161d6846280070d441308729030a000c0078c8a8e531ca4393874d0e061f4c002809a9af3155c0c54d7583aa0a749654c8b8516322a6b8c1cb02060512571c3bb0d191eee0da81408c73118457140f381e601f215cc08d0c1a07c43ec822f0f761d0c15c87770c7135be19e89b48a43151c29090729ad706ec0df810921d935a625083bb08c935963c0860e9ac71e043da4d5f829a0ce26aec06d029a00a40714d5980de08e401580e29aaf1b043634d5589a6354e354868c90db21b42244d51809e43fa6a6c6a321a10bee1e184f10f521eb43be87690b6e19a417d4d4b8786351e2cd85b299d3198c3328ce89a8b0f0430185b28dd31ba415886449a8706ec0dc8055015d34fe2d085c29a7317dc2cc85b31a6f11c469ac78d0f9134be354851e9a570b9c096830e8ef71dec3074d278c4602a41414d21879e0f7c01a40c58036031268ec0590165346673690050846401a68bc08f0126188410c8284947328e403b4d15a04a3c44130902e9a270254048856a9a1f1a7c86a46b98a921ae2684c79109d1341630c86c69a03153427d4cfd8b6a33ee3be876499bb023c04982cb19b9092e352824a99ef150460d475d8c7a1d744d84cf38ec2487a678c59b0b69336e0498cdb19e206a40d58f4699e3336c04780931d92069c77748498dae21222a2c54519df1a848684ce1812a0244670486599de048408f886499df) (ReplayFast.packedGroup 6 0x1cac27781af0cd60e4c17c515596361b545d251518da21b648908b1d12ae2d0c1e281250b362f643eb87930f4e16cc35684f0a297138c0cc8568a2931a942f351418d820ba463e513f87661274232461797b2185c55d50a9832a42a289ec6911aad44ee1c0835aa27317f45055137892a2bf2838c095006a04dc8385131821204da896d12d0daa1b4459c512d96761b645f34bbba25a1b4c3688bbaa25b2ef436b8bbea2532334593d1290daa2c9a894cb290db22efa892d1df0daa47ea890d1211af31b646bc512195921b54544511d853e096a88dc031003e04f288ac01f044912e625c80e2a227137401a510d869a347a350c6a10a3d441e3c887c8a1ef128415590f6a20b0eec1d685c2a1fb080c0fa85c4a1ef096c0198afca1e31a1c33d851ea1d30f6469f50e783ae043c0ce50e38fe21d843d282f90cd613aa86cc0fd05b1431e26f868c9787133c5e190c3a1a613a2860c6d112ad42ee26f8149185542d619f8a1ea16319bc36350af85920a1a856d2870739426614f9098975b0d5c86c921e964b2eb459486d316492eb636a86db17792c7e58f86d517592c8e5dc86d51645185e2cf86330c2d2d2e5a586d524492d2e91c8b4a81b3036401a50a98ad219d462550a587ca23b610d85c891d723ac36986d1180523ae9108c0691cf239c36986d711d9239e47586d111cd2b1e36886d7158d37fe6ff86d30dae2b2284fd21b1585426e82e84f0964f1b4459350998556197a7e0c1fb054e096a6ffcac70da22b126cdc2ab0c9135e63688a8a80070a3c0014a3b839a28ea3f0c0eb0fc135be2508cc29a730f0469c4cbf80ce32fa577c1d315dd0dce14a8372813f010c04f42d780ce0b5a6aacfc11bfd2de60e78d7891770d0c6b748a58d263552449c5f516f11f4e14a87d28fa303c43e847cd89121f322c0c1d50b0108ce14b82328f8f01a43e3485783b6224a3cfc0f710ad068607a879e81b71afc36081a1006244e406f8afd03b2011a06bc6c1004a036412d802301ae43bc6cd806d00d618b425b810300e21b7c01386bf01b62bf437a8489114a01bc31d828d11761c242c88505039647848b9508d85c60d6a2b0c1db0ac11c861538720a117187430d8ef72116033c05880af1e8e007c234508b8c3a186c77b925508ca3d1c00f80b29def3bdc7e280aea10b125492a5071875a14027e2c01d003e3ede12a80e108c93ec62ea86ec8ad706542b54fad803e3e9624a84649e8f06542b4868b06c13bde06680cf04aa00cc23246eb894614443754eef841609a2775c19519751d4e3a987dc9d4b0ba41984ceb824633aa750c54309f53a1e017801b044939ee34583349ce70b8c1ae4e6f874a0ffa709c0f70161380612f81e69bfb1284578c2ab0c8d1bb657886ec9bdf4124827860d2049334e1e28c98992f04941e28c969007200c6698fc482db05b47014b7b8c022dea5f6c6a90d4e105a302c6010bf618145f64ddd8d4e16842f34dd993ca17e44f04d8793be2dee3028a1093b70f141e189da96e717cc30085ff16f52dbe5ba8b7316dd35f60fa8222997713542b448ff83b6050246ec68d0ff623662d4803491870eac470473d83f61cf2322c8f111fe082c47946438c86038432248c1854208e215cce1902ba3caa064c5d51af9018603082b9083a03242118429118201b4035862d0d8e3adc7d848c180da3a9465e40c980da01ac030862d0572304c06486c6916b155c71940c9883a3adc737406180c2054445a8061057201ac0a780c8917f19d43378528917b133c27448b5916a107475b841d1dee01ac31848b5829e0182453c1ed1b0d224e2b1819c9077087c2e44803835a069c77548018d0e17b23fbc42f1b610ae603087f70236376415c47f780c2058c15c4479a3aa026a16bc08b03e21b82123c2471c610ae6035807100da38c40308247829e3962030c8030fee01c403580611cb201ac064ce5700d61084730406190061fdc038806b00c23bbc74740619bba200c3fb8def00e201ac45a82471d423abc038806b0dbe10740308dfd05ae1b1a030c06b00e21b7c0e4841d01d2011436380d900e201ac01280610cba187432b8dcd1d0e09547588ea9051a39ec24985d10571018606d80d9019201c40358061004a1324236862308f209547548e7b09160a4c05c826105aa3a1a123cfad0fee200c6f78ddd00e201bc45e82470a9e15044008e6f0ba6143445f88c30bd6181432b88c09003107440188b51bde22ec45e82d7039201b40358e391c0203a445342d781b603242418fa50991091e3fb880300d6091c70984211c39091e6ee88030fee3eb46f78571083a01b40358023002e04f418382470ba61084717850d05ae154c83885c711b201c403786a50bd90b5e2a4883a848f200c6f7806d00d6091c2868e38848f1fdc401806b1d4e10747d687f7100637bc6ee82470aa6008c00b813d060604e445e848f0392036406b80c9004a0e9444984bb0c46120c23c880104aa06ec56b90ed06b6237465d839705ad32ee03580611ce61c4c65d80e91bf539ce1468e7291bb123c06d80d900d61e2c20185cd0baa192c75e4893883a036c06484c90c32224a45ecdef1176200c45a86c69127107444948bb8ae2036c06b807100da01ac01380230d0619e435f862d1b7643bc294850d0f7222ea45ac06b0046005c34a8693027a303a453c0871f5a))) (q (ReplayFast.packedGroup 6 0x422c2258a29152a2aa44958aaf154a02642cd84c107d22a341e084731e2a1e64364877a85f308ec5ec41b1835e186c845861d0896167c17c81b113121b444c386d50c2e254a0d8c61b0c3a0fcc2b281b114de2e7c36a86d11632185c5ce41b18c3618645ca809903620efc2608b708acb187453a86d50da2290c30b8a7287e7186c30c861d153a2ae45158099078a13041f4813b02423b4217cc3f305f215942d9820b078a334c3e487cb0f221da40918d348b6706bc30e861b0b3e18642d989810daa1b444a8861712fd184e67384f08b6715941f982f9035e187430c844b013206c41df85b30daa1b4458586170c3245e22d9c565089606bc1f982f9013206c41df861909822dda2b2c1af0c3a186c2cf856512ca252c368861712c515961f982f9035e187430d86190b66184c105856507861b5430e86450c2e186c2608b068c8b1b4430d84c116b1184e36a86d1162e185c5cb45b38c3618645cc820b0aca0f0c2608b5a8acb04948ab8c988a5b2f6411d8c6685f306bc30e861b0b3e0be447844cb82460e4e5fb87c885f30e4c26583c50b3606bc30e861b0b3e0fcc17c914b1b9a1b1422581250a5a159436886d50c36186430e8a450e32130429583e9027613c47ba87a90d923592296c4cb089606bc1c983c507e6049430e861b0b3e0be48a58dcd0d8a14b42b28a468a5b187436c8a7b0e3214ac278891b0f51132e0d7861d0c36265a1c9c1af0c3a186c2cf83f305f2452c30c8dcd0d8a29b436a8565147d0be630d913f0c32187422584cb0a5a0be448c85b312410be61e2861d0896049430986d107260f1430e82f90fae45d44d042f98ec61e9c27884ef0a5619ac847833b05f10e4e1c98a2e8c2718743098a708c2f0ba463383750d460d2439e83308c27187422584c11a72294a296c61b0c3a295c52c91750fae1e4c2608b411491132e30d86190c3a2954536891714d204948ba87d70f4e1b4453584c1149a0efc29684f109de297c29584cb0d4116ce8ba87d70f2619121f9c3f30b6606bc30e861b0b3e452c6e686c5089615943098617078a458c4928a8b013211cc368879b09821e9c53f46178c362a02309c6c50c3a373430d914b0c26159635386c1012a45a463385651f8a08048a080348c27186454143f387e616ce89481ae8b3f3bdc7a343f3835e187422582e907e6458c4d4916918ce0dd40ca823b0e7a184c3eb87db0f261e3430b85b30b3e2afc3688abc8b671a8c1a483308b3f167c49783c50b6611cc2fa8099126d24be30d8aa10da22a7a30bc61b0c322a64497809908e60efc2608a8e87e7186c30c9163150a45a463381950476185c54d8ab707e624c230bc6330c2e2a8455d89390fb60f1404c9150a2c71b544db51298c3a264284cc207077a426a606c5cb0b8a0f946064d4b99f60bfa69bc6a706690296052916297df0ddc44d4b438e7a3a920d7c4bb035d29fe53f8a8907861c64295812109e12d062fb8d4a950b2a145454a6f878a02640d847a18aa243420d7c1af2132319c3d049558676435241dc05701651e863609128835f42647a387a1035e26243688955130d06be0d7883b035e42647a387a114de1b042258b4116862fbc8b5820b078a34dc669516b919a25fa5f7c8cd12c5252e4b286d512952d0e36088cd123d2d067a38c6721812b8e368893694df24e436086d122d51e860d7883b035e42643d08a6f0d82112c5a08ae3168602648bb88cd17dd45de1e281b096871b044668a7295c725545ce43b987722b8a5a0c6ab18ce4492537cac30da2255456047a1835e20ec3d04a2f94f645d453747a1835e426451787a108962d0c360917701322d040d883bf119a45e62608b74961713045855177a132319c36088cd22a91e860d79099145e112c5a187a118ce1b540d786c1119a29123d0c1af0d82233453d41b1824a11cc3cd87a10f4e1cac27781b1099605dc2b44b438db21b448bb917901322d0c5a0c20b078a2d025a1cc67168545e66338b1ca2ef1b4436c8c67148d28be0d78a2f10773e94019801f107545d62cf86330c1d28be51786c1119a26d2540caa10daa2a02541ca830daa2aea8b3c09908e53ede07e82d0945f06bc2258fb70b361b445178aa101320f14239879b0f2635142608a929f6f1b4455d4ef79f6e3f1477b916684d3082c04c82688ea745d43a98bb98da22ee23a9c6d1171229743a98bb4a2eb1b4455746458c8a334a8b5c8cd126d45a6174837506b90fce04c83c507e62f628b3c19522c704f40de5099835e42623a9c20b01321d4c5ec5099892a1194019909904a93ede01780311f6d45463c6847290770eec1d6883aa153015c05641af8d82233425d81af215245448b047dd8fba430636c90c0a2c345748afca270daa275a8aec6d922b31b444ec51578f921f2c3b487911a6b34d417e515185960a041418057192d2a163198a849a6b19ac2774c9781ee02b25fbc79109e12d066698d3508e506be25d81af12aa2c9c24a8465077215a41ac8bdc835f06bc4aac68f1aad06be89e84bb215206bc24a84650062007c1d6813f16822fbc5608b9d12aa261a5a0c6d117e22b0c5cf898912ab325c6ab41af847612ec854844b1aae19d42b4817706b22f74890915122aa06bc3eec98f0daa25520d7c1af16822f641e283938fb61e3423841af824a1b545fb8bd9078a1f5c3ee87630f4e) (q (ReplayFast.packedGroup 6 0x2943e087af097612d435084cf0f460f0c300852d14ee082c56247af89762eea1bcc0a50d2a24643608cd5150a239c25e84ab090606ec0c783791ee91e8e5c286d317011a8659d8be6814b44940528617948a15ae36a8a7a814b02945938b510c361b0466a912d2242082c260852d07862e142aec6d5161d14b66b188bc86f30ddc856835a841b0de4106855d0a5a185c2b58bcd173a301c5ef84cd078a15d427487a30f5e26542ad456b8f4e252c2db81770ad60be41e28a65178a1a84559456b97222e3454f8fc50aea15aa3d3cbe705f22e9230bc379041a15740ca91688a5b0de4106855d176e2e1c8b48177032a2ebc7e2845320ee1ed43c0852c8abb2c9c2ae912d224a0be48aa45b7964224ba2aec195125e00740ca8b94841b185c10644e587821572106c4e502ee06544e68d4b041a2c8c2db8a43099e15d42ad87b30f4e22f41e286d5163116de5178a75158622f410587a90f5a1df43b485b70cd2048c17e4a438daa2cb24e6c4e5032a352c4e68a67163e0be45218b8e94cf13940bb84d114ce15d455a82f90ab61ecc3d388bd07861b545838b158d461e8255ac6d51391299e4fd82f913dd273653389cd178d299e3de8b9314ce2ec455a83c50d43133410586a094871b5458a49cd8daa2caa3dec6d5139913963de892f16420d1c184437989ca12ec1bc4a33831e290a1bcc8eb164a2cdc1bc8fc514661b4c5e84a338aea1b4c53b894b1bfe082c633916906ea08ec0bb839d0ab60ad451987b486f30de459dc6d317c52cde5ea8bbf1812133430084b5170915ae2b58cea965f0cec1844b2589762d4251ec69f0f41139630b84e48d9312ac2c844e58d82339c2728b4a8ad7434c2ad44e58ad61b046738a3d099e139434f84b50d922c9436a8b0d20e22d1a592cb8320e22ffa272ca3d099e15543608ce70d1e13940bb87a10d92289436a8b2f161a15d41e190c30ab51b2636d86d3162218061e186010d9128f63608ce7164915ae30b856a88c3033c2c84379832a0d741bb837908c115ae3608ce7147a0dfc1c084610ad61b5436d8be48ad72cec3698b3688c32a140ca892f218a009407184610b0a15aa83dc3c316b141c61e185f70d913f1626784d1175521fe030887e9eeb12f425580e29e8f07d486d40a58d82065426d80a5125e0d843548695040133ee67d82f69e2b2a4c6a28aa09def43341d04dcd8d4a1a3446cc5a711b134264a88034951f0f44280479380be0fb40198222814b0bc40ca84db18220d74497856d0b1e16341bf801d004a00cc23280a511351d8e3c9876305fe0bdc08d86691a1214023e0ca85032a1ef449783610e7a2a3a2aecc9908a61f043d7855c99a7150c60d4a8f832a0d84101803306ba0de460884db0b1a15b454790c508c9252e17182f112950e4e1e2839319a52a0e26e8c7c9297319c1ba83450e7a252c3548a828ef31de437e44ef99ca13ba6b2c20b134d33ee67d8c989ac7441c64c46a18d42334a69ac3471a6915ee23587510af5252e174894b1d490bc601782f0911b016c4464d5f87862e226a5c6a31a730d1c86a4d3582660c2a684c3bd0b6d341604b81ba99cf186c4664bc38b36184225cc4a90971183e6b1860e905b01c4416447188a611c217cc453078a22f45e187a902ee1e0417c836089cb1b044978361005e00cc2728200964300740178b2098f306e45fbc1bb17e3015409e4bd98246426a5dac1230c252e5662381ba96ef137483f4b71893e49525a1c4dd0d192d06097821d061d2c8609e81b8962734842e14b0b8e7a2b8e18b835a957f0f7c2e34abd893e119255dc5a115512ae60fa8cae956f16842e34aa9881a4522552c6191bd52a7630c85ca9537007401983ea95331a442d08c78952b42cc28f4a4381a2290a547c025040a09440714a85812200ac4974a83a2d20dd40c7814d065d2a065608a9f08a62aca53fc35b073a29c614f80f505a90d7e1ae835f01260bba178c193125d0bbe17782f1006929be048808f037929b62d2820494d7038406782d4890b44dc2424a698d22341252fc3e114af0eb42324a558c322332526c37505d2357a524c5ed0bd212942094a4381ba07848674a3f8c3e43a251ec6a305d20d6c1ae873d031e064c6af4a2f97e20f145cf48dd8d8200d417788dc9457319c1ba8b4293430eb4234499582ee45a24c0c61d1aad25fe24a910508c9259685a8b4c87e70a8432f4027804e0fca4a9c031003e04da4a8c6a70b521a324a5c73d06b524be1b0835d12570aa412a49258d26246630d8d56922f41ec35948f1875a229e02e83ec835f2c7404c8a46804f06bc77584d5229612ec01347db8d4a1a323ebcd4b1931009e24a84650066009c00f90708f370ba41bf835a8f3303c4453477b8d4e23723a9c05f00b61402364cd470d4334243e4466b84162652333c3c51785191609184ea8b672b8c49c43f3892a0fca2cfc05f07dd15961e2866687e712ec92a41af897606bc84241b18cde19cc2f341af835e187430d859f03620fcc4b886d10daa25bc30b894c87e70fcc0d7861d0c36167c0d88619211615942d98645041619ac04c813b023e0884762466b8c3618745c48b870daa185c58946458c3a297452d86d50c2e28f22d9c6190c3a2ed45d986d50c2e2c822b2c1b1035e186c30c861d08961aac5938c6704761d4a1f9c1af0c3a186c2cf81b10c32) (ReplayFast.packedGroup 6 0x121c9444b478c32140467b83d51492197c2598a8a9677015c6e283a1043e07cc88f807892f31a4430c86c7223e011a3abc6190eae25e259bc6810b891d5e02b8757067602d46e28b1e8eaf02d43ab82be96630fac2d185c4960f0b2c140839d11ab0aa412d42bf8c3237ac1c280f3011e193c0d286910d8e1a0406b86cb0c6a17246218047072e1adc31891e1160e12dc18c81c30c5a040c0f4872f0e6a44648b681870f722cb412e80a305020afc4888cd111a92cb61148f48960f310c023912f165642f405482591e911d5e05a838501e61864327869100ae498c3638b070c621b2c35a90670eae022c0da84b7038632340178107043e18b412e82cb00ca1adc1ce828b23c21b9c1bd916f090e1932124c60d04912c1e583880e8eaf498c02b83850c32193c34886c70d7e1b3436586b50aee0124596821f04ba02a416590850d6e011c37a828b062e0e9c31d81b923c244bc15f80ff05ae1d5a596c1b9165700cc01786bf21da44bc06f8b259b76011a591c335066207740a64b218d221fac0c6c69115122dda05ac6190d2202d40c686c70d0a2d0458f4461819611820c6c18d0c321a4459089190b912c8605a818d0c32015c10f85a50b852c7e25d8c4696330ab411c4a8b8562193253dc4a30829292e7f48eb902ae3ee24b2ca8b14f51fae1708d52867f1fac19740b5831a419c07986190d220974054833f0d8e1a0435f85c908d209cc13b8a4b0dea011c35a86b70e1602d41458a350c1a18ec36f81f104664704124433f8152063483380f30c321a442d185c9043209cc36386bf0d6a0d34365833f210a292c37a870b0c1a1b444b24b0d832215a252fc6192279063602c808f0c321a4452f8deb101e028c109827704fa2c1c32f80d724820f54320803501c604ac0c64b0798861a44054821904fa42f4023912f18f12b6e83f82e715b52c163538a7f0d192b6e094830a95832b6c1208b4e92cb25945604ab5866a2a4e089868c9517301c1208b0494bf297c4074a898d52431a542c12900690b9e17282e7006929161ea8a4494ff0bac53f4a4b94961b1a407c059101d299628b850f0d191ebe19f86d10f5d297e5328c43092a297a53fc2ed006920ce7d1850d20690186030883294cf0abc11c4a658d2218644e68277149b1b1c32f8a4ba1ca011a331c66309d1291609989e294871b2c3634a3385c20c3a0c6c18d0371278e695830f05ca00d24e6c61912f31a442e289198d021b1a48bc6a909be0bb434648d3a0de00d409584fc91771a2c198433f91760cfc51348bb96aa0d04545433f867e26da451c05d07d604f417087fa8f5f22ec4eb47a7829630aa350c6a100c21b44451474f8216043434646c99bb2278a300c0a30375139607180a31ad50dde1bb8978897b009429584bd09ca12ec300456b853e0b5225ec4bb16a200942958d4c814b029429d853116cd0bee29e853f14950bc601482fa814b2eac29a8b62804b1b040528693004a1b1c2b584bd0c4a1ebc1748c6722d20dd4178823b0e7a063c1ce839b149a0ad419d867d0d921d3c88046c9897a009405287a70d2615ac36086c70c4a1ebc633837505d21b24469854d07360bc48b4818f0e7a293434b833b122d1ebe36086930d8e337c26985410982165427d84b3098e266c5198dd70f5d245e3688ac31526166c30189171e2912f60528693004a24646338375073a0a7c25e82d48ad71b040528693004a1b1c2b5862506ea1d8e4cd839c8e9f082c3b1874f04cd15ae66f84e50a9a153c633916906ea063c1ce839b053e0cec3508f7489cb1b0434986c70b2a11fc51984fb09aa134c2b5402585d2029434984e512321b2401289cd11a5009652180a50d26139448c80250d5615342a086d10db244945998b1d1622166c1a0869d0c06245c6a24a43804a1aac3d39120939b1a4c48c86c114851a6634c869d17a513965a9802585d2029434984e51232009436089cd148733dc269813109f61aa43fd84c107d928be0ab8fa6939b029434984e512321b2401288d38b2a28cc259859089cb13945a846c989aa0654497803311a515ae364859489cb3534012c7a7014a15042a78693139a24640128195224a44842b581770a9a289c89686d509c90096174835d125e0e041bf80251135234e7758c530ad915ae469820b0ad52736052854f16a1265610589a492970eac20b489b8966131c44d48e39cce3e5c0ab8fcc91a719ac54447a792961e9a44fc5f717f91e9e05286930f4e24641718133113e0c3a272cb3116362d54587857509c9227e0df8057188e06fa3e0c6030bfe278a3dac45317191e9e05282e31a6a2d42350c061113d029617487a7014a252c35047b38fe21aca3d3c0a50c030ba44a586008d430bc46338375073a0b1c1678255003a04f40df84bb015d18061788c6706ea0e7414f825514fe16de00e813d037d02968ae80a48a5b10342a38448814b0ba40524379878a41ea17dc019027a29ba17cc12305f508365c186d516190296542820d014a323c17c88e3224a16dc47542f98a5a08340528c8f06f20be44f643798a5a02941068c8f06f218043d38a8511a62cec2dbc4b3098e1a842db818f219a1ebe071837707391a8626384b30d821a544cd8d43073a063c5f7460186f21e9c89682f90daa2c6a296c20d191e27e21bcc583182102961068c8f014a12ec47540a586f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x294e349834b083a43cc0d281a90dba12642dd839c91630fb401881368dbb036c25b45bb8d8e11fc725434b94a60d2c1a2839a869716ec529812d16b611fc36184f90b2a12640d490f30d2622c475b8e4b07420d2c36e88b29c97266c07e84c891670c6452746dd834a025c0488cb512ee0e8436e830704fd22c62dd84f90b2a07845298b5b08fe069487988b106ea0502458c595035222cc527806d06321af41d08bc312ee09e4458809910bd22ce2ca81a90da2293c036831907422f0c4bb8279116602644304a538b7613e402e81a521e644c402e8a529bc710d44614b5b8b7613e42ca81a9034a43cc3498d5711fe12dc3634a538352069409b8107149f294c5274b57875212241fe4a5382e2056c70f4a4f9c96055c7c445bb835a43cc34985770b761b1a36eca4f16b516ee88084fd0b26153407490f319ee06b40d480870d26436c2dd86dd08fe06b40d481a51e3a293c30e876314ae378a527c6d114a51d8e06580df09911b7623f801b00620fb431086190dae2d5c04c8a4e8b7711fc2bb8b831c0a32cc79e8763029a006c01880ff02220fb447085c10b763cec798868d07521b741968f328ec7032c06f81dd0ec61322880d0f3035a06a40d284f30b2a158470281711e7d436e86d90fd8a9e437a52bc49514ad436e3d1861d0c362d6e528809916b1294e529809916b53cde00d90da9b5f43f46d78b831e6d43f619d816f1b5e2e0c70250f7a50e319a791c1651b5d297e7918a5f1c193c7678e81571c0936be6d18daea1d316fc11350db80620fb23b8c14f02b23b32383c7710e0d2b3607d8acca1a718842e14b83821e2e0a867c04f0279431e24e83b3033d4316110839521870b841a2805b0615268e07e89a29b0317446c087430eea181a85acb3507fa42be00690ad80261f6255ec3ad1579429630e82808b0b161424a85669b6703bc6d98076844f017c113509d82664382845c6870ad215b41dd8abc97bf1a545ef507ba0de13ea2bcc57908d541de26f8524a0e3178c224501f868a43825e1c34514091df62cd877d0f022f0c2da4a95a13a2a527fcc05f165d3fd62ea85d120893fc60da819c82f7018c0bd4027a28e009c87b86590cea15a232cc6590d8d009e73980269fd3024c047827f10513f3607d806b03c218da7e2c093054e038a7d1c48907520fea7ccc435121d040608081c3030d215e08788569123074c4484f2382c6055c7914f9782ae3e627b5c0ef00ed3d261ed8dca959f05440a78e608cdb0b7c33646dd807a1b745674bc39786081c11d82809e2b1874165865e9e0f1a4c34684f5061d34fe1ed8d3e86e707341b94f018c46429204fc0eb013d30563108c1496571b0459547e3853a1f8a1b6c1c706d91f962ea87e501913be625d84649dd70b2416180e29dcf017485e81389ccf047c9184e558a9a16522adc4d102fe156a6ecc05d07d5375e0b48f6b1d2605447d34da9850e0a14161825a9ac7028c8574d5380b201740db4d459aaa3b9a69ac1490a4a29ec2914ceb82920cd2544ca7f1511339e33e867f02312fbe2d183d50b85000e075800296632cc42e540d981a6036252fc163029e38a2450c8c50a6a228244bc5370a7e225a2f0c5e10d1929360f083828f571a9c2f640b5816a29343d5821914be2fba522c3e71489290e26a84d921d91eae3d587af14853156320825a94871eac1a68a4d016a18643488a5f17de086c87f8a4298a706fc0dd81091919310e02e813c98570bb48764c178d02170a608d255008d2fbe30c828521fa2f9a1afc03503260d7a5a1c6a916852f9e1428287058a096a5f1d0ff0dfd2b6e10e8ada976306fc0dd812917612f7e1708c7c84cf09041334bd58b0631525e3cff91e22098c8124a4d8c3229348338691016a2f1a5e6cda31caa36a47074bc79aae2cec3634a4d8976293430c8691189501fe35b807f0a95293630c87ab210a1a446ab86c7008e2d545264bbf87aa135c280491b88a6246a5dbc6a5218d2ec60488034975702440498360965f02545974b2d965a407c78382631fe92cb6596825f04ca3c02596cef904c23fc231ac6b7008e2cb431a42d1818e034c1684ba58bfa286a5cac29f04ad2e4e26d8d5297231b1c92281ba80a7014c87f4b8383ae05325bbc0dd22652d5646f8a3096a718642e247ab816a186434886c7037606fc3d5910917b901fe891807f04c21ad23d5c6910d8e1a046ab8b3b0f5617225a7c1f504b11eae0dd81bf165644243d5839a96971b4458342b985c60c2a0b4c2b902d2054c71a4b4783b243b2581c02f16051ed65e287b517992d0602f85c29677035c0dd81bf01222cac084910900ba011c597c3ad00692c1e1a089b692f311a42d183ad0b910afe4bc8f511c32055c79541a185960a1a05ac0b50342297c58382bf00ae086458f4b078c321a4409986c70d061a142808b41061e0f8410c8c46857f186434886c7057e1a1459749798eae38d40b18f928eaf053c0a88e5c8343297c05a80f30c321a443ab86c70d021afc4bc8deb0b92305c02c9085008e068431a83970d6e2cb41408b0716560c648ed86e72112442a0d0cdc5034202ba4bcc0b50d2218643ab86c701e625e459d80f3016a1a4430c86c70c62498c35a808b0d0219e43418385034a0e5c18b86b70c76456c8f0806703e22d1c0da831923b60dec37381e90e621cb48fe878f045e) (ReplayFast.packedGroup 6 0x2b7a05fc2090b2a126402e80e9070a0e5c18b835f0576097430e8275030e07a405f81c506d6100401c87e08803389c71281f11c76232c71c436b856219220c3c27504ba0d7c074872f23aa061c04d828b051a00e473542bb8b8211fc113803307da130431241878e6a45b41af80e904ba0aea0a0d0f3002a13e40208209198e07ec1c28693030e0974363862102820c7c18387be847f07a4399875a828303a4021809b0dfa1c0c3a2873303d2070405f81c703860714527810902820d3c640823f02e23e741ac8faa847f38b465a8e26830f43cc00a84f9008208240c3823f063d0826104836b02b60564749436b841238ac0b98e34841305c40b78a2e830f0dac020801509f21654879869304120e1407490f303f6005427c859500820dac021840104c603f40c384c10ac2055c0ad856b1cfd1586226856b1c4d11361c2817102de3e9c1cb80771f561bdc0e387f2880303a44038809013625dc381873303d2071c0e28e2d02e23eaa1b5c041002a13e40fd90f3070a0d7c20083a1047f005402e8307047d061e07490f3002a13e40208cc70b2a126427b81fb070a1a4c20e836b030e0eac85588c306be15840e281e907421cbc22691d500f60c7a2b0c41d075642ac2b08cc71c6a05cc29f8e2b089a0c7c1328c8f123d1586663817102de055c7d383f7089a0c7a1afc35f02e2055c7d0435f86be38a2226c3070e724284874868c86d71074104ccc7093216ea0c3c209083a0e141b5847f0742061c200c3f7063f0c7c0b88f9687ef03a403d87ed0e0602fc3f9436b998e1b1a104c20902ae0d7e0ad8e88863f39a40ad8e22847f2c0c09b423d84720c7c0fe42099f4238a42138f9e830f017418385c11205059601683ec824f00e404d411d8dae2472080c47714ad025e8508afa8083005427c859509ee07ec87980970d26040408e81df020e01740a683450642160c09b8041037504761cd84f9020216540ef806d09f2165424c86930d8e0e8423f82a30ca6392c4cd8cdf103a1af436b882082031afc841804706520c6403c83a0808301b40489117033a319c1ba82e904021fec1af4015a1e6061c0b380150b2a1dcc15f40158b2613cc2a6818702ca03a487981fb012e06fc0208385029e0fdc67b80870d26230c00a8e370c5a38c45e681c900d2123c0f4872f0e5a44648ea878f013a026c23681011c3e295c08e8e27024e38b414e828f1c76297c24d85ba824f07641ac8ad0823b0a541308e2d072e297a080ce3702ee040465988b4802b153467b88c309e6061c0b280e921e607ec020838507ee021c3498b83196600540e181e90e5e1cb488c91d50202100404e809b024e0824034878f023a3a442ab8e9484133ab42ab8ea8824f1134759848f1d51047612e834f0f3a0a2411f811d1d02155c73e411d84a60c84100401581d243cc67b8b83030e05941fb8041012e06fc0fd8087070a1a4c2738e4d1c8e390c72481c900d20ea40f487310e5e1cb438a91d51982026c144825d023a005409381eb047a08241798e411c7e094c11385c11aad04765c1811d063245a41a28e4512460dac49c43f782c6061e8798097037e33dc0fd818707ee158445981c3039223fc5c18f40916703a487981fb012e06fc0c383f700720e140f4873123e601da2b0c1570b261dcc0b88f2a87ef22cc67b85951c36153427988c312b638542868e031706381465d8cb314a625720c3c0e921e6025c0df8cf703f60e140c38b830ac2153c2c983f711fe07a44be872d1c06386c3db848f0a1a15fc368897492fb0fdc2148b830afb055c79743f7970610744618e150697055c793418799ee107446180e921e6025c0df81fb070a0d2c0e181e90e5a1edc0c38e1507ee165465d8f7b0a9e420c7bb848b0af90fde2c981711ef1061e1c280e903f643cc67b834b038607a439687b7012e06fc0c383f71167164c3b98b8c87ef165465d8e1b0a9e420c247857d1c2d061e1fb838501d207ec8798cf70696070c0f4872d0f6e1cbc88c8097037e25f42ca8cbb0a9e420c0ab8daf03ba22cc0a680ff030d36be0e18f2d1e52123c2be497d99ee164c24c81e1186e16421fbc38501d207ec8798cf70696070c0f4872f22320fdc4be4b8d9c322d6e0ad8e0292fb420408181870aaa420c45985931fa637ca1fbc069070a03a40fd90f319ee0d2c0e181e90e5e4464396841d1186025c0df80870ee632ec8418e11116625cc0c483f70f1e0dac4be48b3916610a470d8a538aae385a459cf870aae3e023b9ccf70b26077c27e84d9029915f62ab897b0da215f21a5c41d11863ada0fdc1fb069610744598cf7118606a40d6877316b523fe0e481c51e591dce0d68b83083a230c0ab907d1e4d07ee1a5841d116633dc46180e921e6294c0d281a90dba06b43498e151c0a2e0c70181c50ac2153c2c98e1b0a1a36bc20e88c31c2a164c70d848f00d2021c1c283970d8e383423f81fb0e2644443b980990afe1b445c641fb85120a2c1468e0b1c120d640fd825a9167294c1ba84f90b2a069447f86930696107487981a90dba294c24c85bb11660e822b0c5950ac213f2529d0f3034a06a436e834b083a1a4c52985950a8213cc27c88c31e3a0e7436385bb08fe038406f84950ace2b440ce802f003600c408a83ed06b6188412a4e119c223dbc2148f729e3b06a40d68eb79c0a2d6e79d84291e85)) (q (ReplayFast.packedGroup 6 0x10743488693058a187412e8dc1188a0fa446b880b0cb6018c2368477003a006401b805f18ea37b46ed8723050a039c246825b038202e41c0829d1b552066347869505960d3440c842f05961a3c34a87af1b2d2066165880d102f1a3c34a834d0f5e30a240ac80b01e60b2c6188dc1086236e428a88138d1e1a54409834d0f5e32da409c68f0d2a055c0ae834d19f1204625d83e8901b107416680809017016446b4809869a1ebc67c8163192120164b481231261200e091812112711f3e50985f713cd1dae50d86d513a119ae4d4866b139d1abe36a89ce82a7368c5e68f231c0e054c710408381f2020a356c0f90101183e26987da89d704cc53742438c9237720dbc6d111c90086010860e835b133c09084ea8043337c01081b710a61b44435402190a606b401086d9203e204466d87c710de1abc4148241110906b642984bb048606b43e386d90d5e20a43b586ad10211dae00c802b04462f0a356c88511062204356886e8d5f337441846ad84821ab20d6c4bb036e00a400c81ac848712ec0db80290032090c0d6c1370359090e30c84bb1a2e090c35788131036114c04980951a2e202440d87c7101a09046b0861919a91abe3e3809501221abc4cb885d10aa114c0bf8ce319a91abe3e38095011e1abc3e780990ed621e42298c7119a91dae0bf82410ed633523e7c871048222ba357c7c701260244356887102fe335c66a46ad812a023c049809101323bfc771845302fe21e2121c7c7011e024c40b88a910b202644688c5d19a906b6433880b10c621a422981ac83d3200c0f441b78c1e06dc00c802905e61ab40d28137035a090c06a80c7011e00b4048811f03d212ec67b854d082601f40c388450d5e10a46e946af9842114c44a424390a633dc2608896835b0254047809104861f3c7e181ad1dd11ab60478091037620120dbc2f3011e00a400c8091027a06dc40288530d5a0244179808f003200a409e81b710ca07a4357860f05e60064014813d011e02440db88650f9e205442986ab09761304048889d0aa622545ea84531131205642986ab01221074301855311b612ec5ea88ad08a62322357c2f3011e024400c8029027a06dc432860f10a61aac016834110321abc20e85fd102a07a42a984bb18d6419c42048198d5a214a357c6af0b9a0bcc0478091003200a409e81b710ca0354069802d005620140f48835047205042e981870a8e067a3e7c095011e02441218f3c8d5f16b4307864f10a6181c3e7914f0d5e0bcc0478091003200a409e81b710ca205466d8fbd028220e4069802b186608e240ac819102a30ce833909915493086670854d113130361ed85ba97631534610487590ea21c422988789307023c0498982971b00640158224968b153427e460f9092214a010cce10042023c0168029003200ac09c8bb102791566229860f0ab123be34f89549117222c4774b018cfe1a242f34adf8072182c20f86fb8eea1bea23ac09908e90dbe1b782669117337444548d190ea09044684ad58ba63ac2544c1ab1dd9295e32d8ddc91df23a436988ee830f377c0c34a419482295c6fb825f1bf5295e13082631cc9222e52b888a94bf3b142d88ed094af1b544774985812602444c24a5381a603543264a4f89f20fba429c84d1b7e214c36a88308f8f024c0488c3282fb1f1c0be8b78948337e473182651ced28be30f8c0c942f19fc1844a0b8c3e170a466c61d119923b631083e711d927de14280f501592576348869512b927d61e28d4693e311741d049dd824627e24cac9430bd125f636889fa92bb09dc11046698cd20bda41bc83702ce34424adc47b01ee125426445218a42038a491c1ed051a08ba23ec47d07e12476224890381ee120458048ff886a370246bc6910d261ffa290c5890a4122ee4b78123126d22d608d86930d2a22ea41bc837116a1a3c34a853d02462ac241bc52b106e14f429588370d1e1a5409189b4917729bc43248378d2219cc337868f0d2619d441b89f3107227e42ff86030bea27dc4ee89f5081a14942f3851f03be129c32084c501c522d634989f091671a9c19c48218d261b1a40ec5110e1d201e00e88d68fe7015405947ed8c4243d23f0c621043237aa3dfc6210b891e761f084fa8e8b2a2401a473994822d141208ad48e6b28cc1a6473180c61cc2399c6c3050218d2398c06500d238c2397c1f315f51cb63498c4a8e2b015c6234703964a0eb402346f799ee150435ec05d09f51896253836a8bf3187c2e545bb89a63a820d3c1ad034e3b822b5c67d117515862488fb0889b00fc1d3846f1b8e107e073807688030aac12d43f7892e10621afc54f21a10c7e18f901920c61754836431f863e40542e7901a863f174c2e8906485770aec0d581a71de10aee77281ad1f7d061e0c38ed28283050476341fb803e01f20f4ced71e7e06a47a841879e9a06a479d41419e6606a47a240e99da23b1c769849103da0e9420f87e4808301045088a230be6286205fca11132a26d2020c041141e17e450540418bea17fc50b4015870a1a4c87981fb002a13e40208cc70412050409986c7017e0c7c074839707ee0d7a074c0e921e6005427c804103f605040998cc70d261b1c2ca80bf063e010c23f8499070a0e742dd899b083a0f6c0c3862504ba026c381873303d2071c0e28e2c830f055c22640bf88fe170405f839d04f2) (q (ReplayFast.packedGroup 6 0x65e0b98ec7137a3b641c681c1189e31340cb8ed5011a15c43bb88c31dba24547678cbf23fa286c75f8ec302de298c7664a1b85321f5411685cd001e4a2c65845718876230a0cbc571032d274e14d880a8ae312d489f4197876605cc76389bd01be03746278c4d18a21c3c85585cd0ae23b4401f842f00ee1bc48a78fbd1d9242cc66184db032e2666100825a8ae311dc89f438d81be032c4de8ed9091e122c7698ed507660e3420e842f1da211dc77c84c8871b02ec4de8ed9091e3b4c1c686f109163b541d98077118600dc01f843b1da21c3c23b8c6a8187030c0b98ec70ba608c21c6d14f071a030c0b98ec70ae217347de822f1d9207ac007890b0382037c06e81d703be3b0476c848b1daa0ecc12d8afd069e26622b8c5711db226f60ef890a922b0774485c90b1d8515c606f857109163b5462883b3218e10ec64a81d7198505ce4cf8ec3115237c418e8ecd02e624524cfcebf137a232248acacd1dad22a64548ebf1d8605bc4cf48a991522322461ced7108705c476147779db63b0c0b781711d9a3b5c40e87771d8e230c18e8ebe903b1244249848d1da63b6476a843b10391dde14d81c111863afc76180ed10161074214842f1da6274c768400d801a3b2420185cd19a11276038802101c6322414482ad05463b247638ecb03e2210c11780ef0e861ddc48a860d093a3b52506c4a5033d274601089d11d9e11444fecdf106520c5c75f815d1d99114622889bc93a30a3c14e8ecb1dba03f424d8942937b3afc454cec3159a22a2228d0f31d8603f41508edb06520c9c18e8ecf1d9a0e242288239216e014452f830d156e26b44e78dbf0682284231ec0f9054218f24cfc31d1d9907ee21e81fb210d265e22b87430f16142473749699d8a297c6c04939883a10bc20a83ab1da1210e01085d30ba23b4c4218edc9263194476d400b83a2019400491a322e647f4007822e801300240058da092570a241508ec703e2244e117912b1ae1236e0e288da91a3234475f490b82ae3afa472c1111525236e75f81c711a30ca476748cb82ae37c2464cdf11187055c76148af81f610ec7618df102e23b5a456c56d0b2110fe761843f1153056c76b489d8ba23b6a44cc06b01f2038a3b8c31706521dc475f4895884e22162c98ed68f1f071c147878e9107022c14a91a29103449c1184879851a0a4c76592d31d911cde1d9873690d71fec642485783be05323f2c5d31db51f7e07d84508fb33b247628ecb04fe097c4cf463d88a208e21b4c08b1c79001607d8005083a08aa002c86f1db6194414d84910baa215c3ef863d0eb203ec03582b5216a0b040e083691d9e21ac0028ed90fca12641d48c890fb23b5242bc5d50922467c8fe83fd002603223eccecb1d920a4c0f885d5045e47f43ac8edb0ca21f6476787d11d851f6624887d91db23b0c07881c904ad1f663ec88571d8521c60108eda8fb3174c045865109221f64437c0f11d8521ae249886704ad001632885d100420a340f5800b000a07c476482a904aa096c12e8359057a3b043ac91f300ee37c44358ed90926073c3ec486b85523f3212bc6510ba21f64045808900163b2476088cb06b20aa412e82568fb30a3403387d9221e07ac0f8825d12563b22405c5d10002202a24ec49d00e217446448ec903e23ef4465914f04be1bc4762913f08ee3b4457388271be121a60ea81cd1db2158c760486783923b0a000c001001628e2432c1d11d7e14745c14857838a070c75f8ec1037e215a431c4911dba24446b484bf15b92166760885383863b0a11fc5d5074a124420141e783ce0e2c0e3823e908b0c24870883980b604e241ac83518320574654483582de05646094831906239747ea815d1f2520c66d6815f02ea3e3240dc15f02d605c478f481994fe309a409c14b101b1aa429147cf8f9e244c091890a8f9f047c0908a288ab313442ac42cd9bca05bc0ae8f8e858b1a4434a81f3044902e605c82cb102e0b34260808081731a3c34a82cb069a02e4162868f0d261a5416587af17e2203467c40b98172204c01e86930d2a0b2c12e881901ce107c37991d50136069409d87cf0a5d20663478695069a1ebc63148158d1e1a541a687af1a3d11f602c86910d2611f209fc05d027d11f61d6847c8fc700ec3f148138596204c16282cb0d1e1a5440a816f22192056349869502c6323429748138d1e1a541a687af19f120360b1852e90170a6c8d647e39886321a162c68f0d2a0b2c1a686950d1e0b2c3d782c50fc6041c65b880982ae33e23f1c2c505961a5434788088f9f0b2c34a868f0f5e0d340b18cf88a5f1a3c34a834d0f5e3242162c01b059a0b2c16244258a5e27f2162d093102d02e640c80b9058a37046d88425085236e45668c30858b02e4165868f0d2a43cc1a6868f0d2a1ebc6c68d97085230a205cc81b10321074348868f0cb602e4137880b102a356c6e1870f1b6a18345068603143d02e640682cb102e0b1440d80210e46206420e87e311861c3c6348db50f9e02e23f1c2cb0296204a3e7c81b058a008424b82cd059626f440940b9903610c4162865b1032107434886930596097405c88111b8502e601c80e7010e018c010872303821a44349848d106202e4235871308da49f43bb83e91b7236742c98dbd0fc61b3c3e748318cee1a3c34a829d1b3a36944618515069a309a40dc80d1032) (ReplayFast.packedGroup 6 0x43ea410fa2563ef2064c72523fa07c411640bb82fa03fc018810f1d82022405d818301923b7415282b105560abc7658ecf1d923b1c437835100ce04440c08ed30c963b643a58ed516f2122c8a141818176032476e82af1d8e06041558ec903e205f43f2822e830302ec0648edd055e3b1c033810f1d820ac476782ab1d920d441528ecb10de060c070808902fa03fc018873b23fa446446491a2822302ec0648edd055e3b1c1558ec903e20a94765886f05623b3c070810f1d82044c088817d189e31342e685d91da624540c0822e819302ec12b8ecb053e0a847648ec7049a1cec06485cd1f790326126873b0176095c76582a11d8e0a7c76481f1033e0324769419f8176095c76582a11d8e043c76082a31d9e0a7c764835102220d8c0708031033e146476c8edb0d9e174457f424d821e3b0405d82571d960a8c767829f1d920d441508ec703e2060c070817d01fe00c48df9119049a062c30688ae84af043c76080bb04ae3b1c1568ecf054e3b241a8811106c60ad418e8ecd070e0e7c4dc4257830602ec0878ec1011205f412b8ed909262274761806710de26c48b683691d920aa41608ece857b274c76d425790de05f4018801b005e095c248848d09723b4c76a85cd0a3a23847cc8737083a3b446f88edb0ca22b9c4b486f922da1d5415e860704ba21f212bc06710de060c0878ec1011205f44d8916d04ae3b3c76182c192621f4212bc86f04ae3b6a0c1c10f10b105e6061849d1db502ee76182c11daa02ec76e8389021e3b040e181831d8e02ec76e889d03063b1c0878ec1011205f40148023018605e407180e50fa90b060a484651da602ec76e848d089600a401180c302f2038c07281831d8e043c760811302fa00c40cf85cd058222b476c446581763b740c18ec70baa15ba05dc0290046030c0bc80e301763b3c08981110062313c6268a8b0c9217342ec8ed30ade3b5425f84648adf00a401180c302f2038c07281831d8e043c760817d0912214c04487d4858302240e787d482f30b040bc8ec9090e033c05d8ecf03063b1c0878ec102fa00a424b841b09323b4c76e8ed90baa073c1b442c18306043c089832d093212542b78ec1092a3b5424c8ed90aae125c76e85eb1d8e125c76985d5140505e60878ec110a6121c0c18ec700ce043c760808902fa313c626846b0e4e05e407f8031005e096c12a834f0316155483c846882f3043c760808902fa121c0c18ec700ce11ac39380ff005e3b5412d834f16f2126476c40bb821e3b0408880ff005e0d9405d82c10e4e05e425384a10eb63b620bcc2c10e4e02ec196810f1d820d940c18ec7022604440178c4f189a1e542e685d91da605e448ac1cd02fa03fc018835106d223260c58489115f155457e8ed48f2b193405d475b9daa2de41a881788e9735bc506464b8a3a2832160c0310222044c05d810f1d820734044817d03063b1c033832d08d600a401180c3090e038c3ca8ed90eb61cfc1b2802f0ca63b0c765838b0582193c32585cd0e951e566278c4d091e3b4c2ec88af19150cb60118029018603948b240bb821e3b040e683650222008c014802f01863b7419680e501c6125c24c84951da63b6476a86cf0aae02ec3ca87cd02f30bbc76440bb89323b6424a8ed50aae02ec0bc432d9dba0cb40878ec1011205f40e681831d8e019c25c89b1104a22741b281831d8e0444087802f0e970bbc2f0cfbd1d9112e6088810f092612442468ed91da63b5428c90c6865b173476e810f1d8207341b281831d8e019c088817d005e0bbc76481f106a20cb4126860d1daa0da41c4c111021e00c401180290186121c249849108ca3b6476984b90a322382196c08902fa03fc3a591bf0e4e49840c58491091a155476990b31da90bbe1ae825a8307043c7608089022604440be8c4f189a0ca418e8ecf1d9a07341968ed300d21dc42f08edd05de3f042488ec906a223244d881830e8e0e2476148c99f823b2401180290186039407184951daa18344df432d8222044c6278c4d065a1a3401785dd047117962ee85e50d1922661a7825a90f303ec4644771805e08e20bec87902fa3b7414e8ecf0ee23b0a0bec49b02f90bbe176810f06520d720bec879051200a401780c302fa096c764828b052a3b2c767889913f905f60148289004621e4018801b005e313c62682ef02fa08e42f0c5db0bc105f6018834f10f20a2407f80c30226138c08b84df1d7e2bf47608ed50c9a17342f18ed302fa164476c48799d8e008c14d8edd0186126c43c491381860532439c89911911dde0e28ec28ae30a6c28685d51225111625280c3054a21c444c4443854a4592124c297049107b607d8080838320947de4197883a111476d88731da1030e76184431dae030c0ad8ebe8187030c76581971be2070476d81731d8e032c0ee845d1d9e3b14849829903da007c48a822e8887030c76581971be2111c35641c18e861e2c2b88edb032e37c40b98ec7083a111c21e84431dae3b4c76885d31cde141c28487771db1030e76d81971be23b0c0b98ec703820a340788571083a111c21e84431dae3b4c76885d3074a42d4061848f0e863b643c581df07fe142475f49158b9a174c8438ed28ae3065c2b88df08eef077c75f4571819602020cbcedb032e0e360768ec2832f0e340b98ec70382065c76985d3085242d414c89151d9d)))) (q (q (ReplayFast.packedGroup 6 0x173408a8ed3000a3b7476d802100d60024061849b21e6038c76882af055610841d28ec71d922b347de8ed70e86265c3c58ebf12820ffa0a1c0fb022a3b4c76d81431d8e174c0028edd004201ac00480c3093643cc0718ed1055610847648acd1f7a3b5c3a189970f163afc4a08e6e828b030c0064143800a3b743ef8a66822b03ec0028edd088a3b2c2528edb00423b0c03580c301c60a2415782ab05623b1c7648ecf03e203a42e6822f23fa1d6470088271d89001676d80050b9a173c76980e981f607ea002d1eb21e62b3476b8115000a03a47624005a3d63b4c2488edb21e63b4421083a507fa1e2441281ed022a3b1c07d806b0186001476585e1250e0a7c13684b105a904560a1883f03da47ac76984911db643cc7688421074a0ff43c580fb00d2008476180c319a23b2414b88db0e2621bc76589430542333c2588239022a305416a4143a3d63b6c313802100d600242f5814300a207cc01a85a70d4e179a0a1c62723d617ac0f68ed309223b6c8798ed108420e941fe919f01f601a4761806b01862adc08a84511f8a3b2c258886f0ca2211c46d82912345045676d90f314be3b140f691eb1da612447688421074a0ff43c191bf01f600840618ec90fb207bc4a182a1092a12c476a82d504ba0922088c0091225043e02890fe8193074c0ea88d08177071c76140b7871a37c2032c00901860534282851d1db21b3c6ba858102860d3c2aa90ed1d81003607e8442801300c405d8ebf02223b4c0648ec10012121c24784891db23b542b184631d8612d40f688ca80133b0c05b81151dba062c0048ed9001a043c76381111da602ec75f806502fa006c0e28157234637c40ad919f032d04560888ed3021e3b1c2ea80091db202dc006819f01763afc0be8777030502de0cf810f1d8e044476980bb1d7e05f408a80b7041e3b742ea800b1d9e0aa47648fbd0e861e2c664823f1daa420c76840b7833e043c76381111da602ec75f80ff016e21bc76582a5053e051476e8ec90e3a17540e0420f833e02ec75f817d01fe0ac41558ecf1d9207444e04115833e002476c80c91d8202ec75f817d01fe158c76a808d022a083c76e82b11d9e07448b9420f822a032476080091db2158c76a8555033e043c76381111da602ec75f817d0baa002c22f8ecf0c1a0aa47644115833e002476c80bb1d7e03fc05b886f1d960a9414f81451dba3b2438b92950229067e0048ed902223b4c05d8ebf0a122212087c0091db2043c1538ec9055e3b74045817d05423b2c43780bb1d7e01941568ecf03a21c4c107811501c203fc061894722e504560648ec102223b4c2aa85630f9a3b52087c0091db202ec75f80230052030c24c824c801b008c01480c301ca18da004c0091d8e003415680bb1d7e074c0888ed30a1a0324760817d01fe043c8b9808b1d920d647e0410f805e043a006c0091d8e00bc006886f1d960a84087c3630b9a08e2006cecf001a044476980ff01763afc448917100123b1c0e9850d01923b0408a806502fa45cc4418ec9054e062c76e8c270d9e231a006c1111da603fc05d8ebf11221c7c3c5917100123b1c0e9850d00ca05f4087917311060032087c0c91d82045c6278c4d10de3b2c150823d0b9a0d8a004c19f1d96044476982571dba175408780bb1d7e074c286817d01fe0d8c0049172821f044476980bb1d7e03fc14f8ec9021e224212bc19f1d960a9412b818b81923b04018802f01160234764818b1da9095e0cf8ecb054a0cb405d8ebf03a60444769850d02fa03fc8b941979dae065c87f419f90de02ec75f81d302223b4c286817d03331f940c1418b8942096c0cc8afc83072cd485784028193044476980bb1d7e01940be80890396060c763819f1d96032443785cd03163b64286848f0e261e2c85684028317062c7678029033e008c0648183017605dc67381111da6095c2448ed510c617b212bc08903063b1c05d8ebf0396067c765886f019217340be87d48317067c0c58eca833f0db476e80bb1d7e00a406182a510e60db424d8edc81930db476e849b01860db476e8ecb019200a4011872901c5062e064886f005e062c160819f11323b220c5c0bb1d7e008c01480c304ad0326437836d1dba060c76380bb02ee339c75f81cb02223b4c0be80ff0186038415882ab1d9e3b241a880c90582062c24785551db2164426f920686db0db4765886f070d0db61b681111da6060c76385d501763afc14f8ec903e224ac2b88509110a3b621c3c1111da6124405d8ebf039605f404481831d8e17543ea436d82223b4c24881831d8e175405d8ebf039602240be87d506c7044476980bb1d7e03fc0118029018603940718499092a3b645778ed4830700bc0c1836310de2304765436382ee0d8c1b682a7055a0a847648ecf05823b2a1b6c1830ee10d8e0888ed30176008c01480c3090e12442478edd1db20abc07182ed0232138c26f8460833f02ec75f808900ca067a160c0bb1d7e02240328351033f0db4761418382ee044405d8ebf004600a40618183055e067c12bc487049b21e4071419f817604440bb8183055e0cb42ed8ebf03960224769806502fa03fc018801b004600a40618c4f189a11ac85388911ae23b6428284a70b22138c582418399ce2c042f386870231060608a81170bc9044605d8ebf003604446f8843f21fd044605d890a8003) (q (ReplayFast.packedGroup 6 0x42406d80d7012200c459281bf054647320c6c2e103191d6e85e88a28eb30bb455a47578c3a2f9a3a5c0ef15e905560aa87568c6b1b0431a473f8d2a1faa302c6bf1725029630280a48e770bac4a847378c0644e2396c3ab076a1402394c05b21b9049e13081268e4b03ac7d747238cfa39ea38fc1d50d9e1d7238ec63f08163772153c67b0d121a041534717826204ac46c47138c3a2082278c61d059613c40d04205846a0812383cc5b07351bb631188208dd7103435284d30a3d1a863118d568cd3153c2ca4659a13e2b0c36a8dbf150d18ae3158bfd0c66300a315c62b0c5e2fea325cc01181218a460346378d4a14922c7c58f1619189626085528c0f086451946058a7e14dc29e8b5c88b313e422c45fd80ba293a2fcc5a10fb5178616f82fc8bb70ccc19a82ad030517667e78f9b02ae39b22e3c3471409161e2a7908e8ae3134c60d84fb00ba0fb41d883ad0756149418c8315008e22922b7c2e11641158e07a8ad8808b01141e387070139146610587c30ec2142633485b489ff03042f444f18442089430e926c80df0ac40f081bb012201bc5ed86248973288c253c6d11449127e36b849d8da6289a037c1bb00de06fc6df91090562129c45b849d07421964324449d8562129c19d86a1032b1304324406f856207840dd84a707060ba40ca85910d521274036806f066a0cec32484c100c1127615881e10376129c0488bdb06d511ee08f8123129911964a985ab2192007409b445f87b217e2221c80d1a5e052464d41f1893e07c21c6c38d088627aa22cc05d22360fba228ca610825112e00e802f0271111608481ba888727a41c683bf13bd10fe097812911b1100e02e893a87c70c1c646438d93b627a21c4c8050242047c5534387824a426a1b6c48b08b10da602d805703790d8e086911286b30b845ef8d08869f1874396432d97f208640a1419d82120672160c055192d0af602a80ac85570d1c87042a794c2105a148c69505ce2c94346400b8016181414886030bfa2faa148c60505222fca14fc58716190a462d68605113d097e017801b0445095e173830e849b171c344830e84930f8c280423f8b422afa11ed0c3178508be097830e841f0b841848c27042e052401a4209a07640941a88fc883f710346c441f1875a2bf20e8c1d10242048c49a41d192da047c55541c7838e259c08f8aa2838f0484091892c80e301c47848efb04be3c0a0e0c98b023e2b120cfc2e9185502ee6eb80bb033e3c940b58e2a833f057c0aa8e0e833319f43458332832f1a446db418b81ba08e20bec2cb073105e630e862309910016037800482e70824418416d89a61e720b4c1251b2a13c20a2c3db09fe1a1c6e541438c42172208ac17706ad044609481b88193085c09a830e815703dc05540c38d822082060c6890cf60cc205dc16902c205d40b640b782123fc2038c0712042098c7fb407184ca09847f9403788f63eb4623400b96de224c5b98b8080130b8c18740018002267a002c1f310d5000600080fd0222002476985151dae00144218df0801300146f88ecb02e63b1c088850500123b6428988c280130a342478867000203940cc40078756104a000c009000e3b4c038800102e63b1c14680051be221bc03180c3092e002c76d802101c60aac764808b006e468c1b491f30b9a2b9c8448ed0806f002c0038ed300e2125c0618edb0042038c1588ecf03aa073476c88651d81002e76d800b1daa023476e80071da6125c004800102e63b1c14680051be221bc06185d1093a1f5405d8ece80173b7400480071da600040b98ec7051a00146f8886f006e3b3c00590c718a2107421d8edb192a202c28e81d51db1002e0b980071da6000476e80371d9e002476380051be221bc2e6800b083a0af443490b2801705cc0038ed300023b7401b8ecf00123b1c14680051be221bc387850500163afc28a851d1dae3b640ea8edb0862202a01bc0071da6125c004800502f237c2004c99f000e3b4c03880051be200040b98ec70012030c6278c4d029a146c28a851d1dae3b64249848b1dba3b5476d8871076645fc21882ab1d92115c8a786f11ed62b9c01b8ed114fe1dec84440078012030c05b80c1000d02de0028df1000221bc0b98ec7051a1f940a28eda800f267c4a0899f00da02dc244848f1daa001c76c40b7800205cc763828d10de0662003c0051be2030c8bf8895000205cc763828d000a37c443785611dba3b6c15585d31d923ef43a1914f0f161bc41ff80071ed5000676580011db5019683c84c8800300146f8818b0002008406185d10ba63b7476982a510590006000806d133d000608a8edd004200146f880c302fa032476385eb0536050c94380e31d9202dc151808b1f7a3b3c39f91fd24fa1d440cb80651d7e32540e8881d0001065e0028df1085e10c47688ed70dd6207465f8ed8819300840618943090e065c76984950932274476a8ed9000a37c4046842901920e346c5419785420084061872282fb00146f8817d031722a4763418383fa08e20bec1151dba00840028df101860a6c0a1928701c63b2405b82a31f7a3b3c39f914f24fa1d44378817d1da612440a2417d800a37c449c80051be201dc01f80651da232541d584370829050e14d8021000a37c406180e1090e050c0a287231da5051621486ec8287001405b411580420512002c0fb0286) (ReplayFast.packedGroup 6 0x305434890670b4224f41d591411bba315431f8903050518fe2ff90670756295a1acc6ab0bfe02d4561869100421a9c8338aa500be2bf401883d3075e0eac1d690f51a3a45046c48ddd06b2267431f804700fe0c5c5aa837d12212bf62d084bb12792bbe01088e7128e170a1f9c23914ce0fca060c5a504720302573c6a70c8208dc2f44add8d5234d249ec6191b9624f42e244f389e61a32429c1d910a52b6e854828295b300842e585c507ce251a562c10f00a6172a421c8c70b4615ba25fc5a3108512b625f84ad01c52b0e3688ba513cd2afe1a68334956b053419940258d820092557c5370a7a2e9a556c4531fcd2aae1e688d2954f0d0c4e749df8066007c1114737803602ba2c7c4db0b1d17d639b85f50e6e277a301c2e1068a2f0c86283308bff17fc26086d10c052a8e3538331066608dc0a38d5c95271a4c35f84d50d192a2e03c807e950f1a4c460894c896312c426280e2950b0dfc1c080e294ff078c1424a718616278c4224a6f8db22762531c2e106320534083830a943704d450d47b385d21ecc1ae499f8502267c14146038c06279a52fc0b916ed180e3018a12949f1a1c2ee8528903b1bdc40e46bd8d7a13f2522c6f70a8220761f6881c94731ca42804a2f8a7e2da24f4c33113d20cd2228c49708a117fe50685ff094d28a61a2909c943704b401a4a0f86ea0e6a27fc6a705460a9427f4a0d8dae4962501c2771ad527f65c1833893d708d43d549e986fa05324f1c107066927863ac8b2293b70df407144dd89ba25a24ebc1090271274e46081ee89df133c277923093a3150440e49c18a8216524dfc6d1137b1b6458849ad815206ea3d1cc9f0f451c1e66f87070b29267e02b8224932f134c4b442498232092401a4301860221aa4bbc501106a136426b8217042200d20aeceb902ba3ee24b8c2d904fd25b6225830e90fb154c6f04017802e21f2448c017112121ce00b88728303005c0c044e1802e13823a2c0170e891ca600b8728905b005c4164723802e1c8a38bc0170e2d1c1e00b870684af005c12b432d802e0cb2107c017041d0d8e00b836291b3005c46c4969802e373221fc017087d110e00b84428523005c1484359802e0d624b3c01722fd21ae00b886a92a3005c7fc400d802e003240cc0171031148600b8520929b005c5824947802e2fe24a1c01721ed250600b907a9273005c7754935802e2cba0c6c017031924c600b8ada8adf005c2b74377802e0dda469c01711a50b9e00b82e6925b005c522492b802e3dd244dc0171135245600b89e29227005c53f44e5802e1392488c0171ded237600b88dc9217005c51748e7802e3482472c0171911236e00b8be891a3005c48848cb802e25da329c0170ca5232600b90cc918f005c83f40e3802e038a461c01720e500d600b80349183005c83740259efa00923d9cb83066519163118cd4897b1a8425e45658aca1eca17ec4cf02460bf432248bb8c4602a414245f58bea2782382c0b31a3a0154280437996c60de45ba41ef87a213ea021c04304c607bc04d87050fa522de00b812f150922be5088341135922b6083814c915323940a648a39c7205bc7ca487f82ba056473043c7874a0f1a30dc61b1041213e08d901e906b21fc18740d7826621fc5f0406d8266228c5f0406b82ae053c6074061860e0afa011c55121bd005e00b80610676213c06b806d00d620d44cd83a0802f018419d884f00da01ac011801711ce437c6c8854f027a054a030c8ad11520182456c8ad115e36440118017027a369a457c349109d22b687e884e9153130447348a38d1613f2447c4cd09d921fe3458500909f213c36a887e859b0b347464889859a38bc0ac8e56910f187466a487f90fe1b44447487f91121a8c43f90d5111121fe44786d3110e0cec260887e913f279450885f71431227608b81b89133031c03e47c191321f046c38a0e9133288c5bd89e487d70fbc1f5861f1bd50236043808d1dd122560cf835b21d9224e06887c70705224635485251bd21a0c34587448ccf114c33348858a9a140a43ed06f0a011d165a1874486e707341b983510ede44640c448798da21b5c5d148738d7e1a34270c4e309c200d20c0c407030200d215bca23134a0adc4eb447988f21e0a438cfed1fca17547e8486f89ee425a434c4f9027500ee03b841f00760002390c68721e244fc2b342298e4208a4198484390864252433cd65136d0a2e0ee839b16ed022e045828b2345192e315864a90cb03b40738ef2830b12840c24165803205923d3c4150f4d204e2c5881290c714e44f34859811e09fa429c2b10705200e4018971023e2aba423c1490231210e53d8de88e47305458942ad83320ab4391482d81a629fc416483f8112155c245857a906306ac001482d8d52454c40c4827891a45ca40ec4d309f5202e6ca90d6900b22ec090811f15591fae2a08c3a8fcb3d4c5678f948fbf1a242ed433d867a273a14cc299052a3ffa3edc441211237a217ecce505f90cf619e89ac8fb319fc33b86850d162662307c6930c1d1cce36087328fa31b0459d44bd8b5a12f2012c5ad0049000e0e68002854f19cc15347cd84de29c23cec2731e8d01fe8a6807e8f2b0b2c852441f8072107a3c5c4a11b351dee2a18c22834318740d046f789a61bda3bbc1d7222d1dc633c86810c8617b425286bf21660dac023475da1de))) (q (ReplayFast.packedGroup 6 0x1f0422a4c9f8b2a03f44cd8c9b89321322366c6df0d9a108422a4acf89f23b9a2bec57d159d318e6318a1e992b06a402147e58aae3ad22bec7e502c615f2567cacf1c3931c66a28d551fba31c2418d0371f9640a482b8f8510623c6a5dbc53b13f10aee0c38dd108460aec0008c9503523ce226ecbb709ba00d264acf4b08463d32520c0710862290217dc2fb0a76296a1f7c03107dd32167ef8f4f1d4d00266df8009190928a62e086c6818316840604009801228a42a94c8580120d143834acf959e38e256ac61b07d905863688a1280130d145bc800882bb05740ba81611c7127a66428095075a0b9a172cb83065d00265e18c9500122b5480f812d05ca12ec3c98a6907aa115401088c685cb002480f812d05c232541728a6920ce19e464b89e885cb325456a8695218a0b941d0447f88fe335264bd0fb199e0e6264acad5074231ae1cd80fd188f0a8c16a4b2da3920e8256acbc300122b5410c86950b0e17d422a86c704f20e824b2c53f18d50b9e173896495ab0e8410c8695059609e468787c120b10ae615c8e710b9e39d255cc4a7093b12745114911988e27b2004c0091785228e596910290ff017459d413980ba0fba004d01f00120c1c02d813900520e6c1be84b312210b9625d865d0d8e1afc84280788573174456a41e993ce1b444f2419b868a2de208ec87f1145002655c80f305721aac05285531aa2043c87f808100120b9400d80cd019603e412d819b03d209fc596811c95730ae43558553014a0d641a28ab902ba412a645c031003e04e253cc6d70da229e215ccdbf05720cec2a98ab916f205ca55cc2e118a909b61368ab8991325441d6821507dd321602e805f0621320675a8e830c1a3af2638cd551d5531ae29a89fe98d312642ca4c5b8a6a23125bdc93904fd2de66a8810f062125ae23f882092cb286c18542b9857214ac63680a4857336fc3d1834518b636fc2a98b7b16f225ac15c825920461b4c4b24c6393da114c5034b7b96f6412a62ec5fb143130fe61f903e98b736fc5114c5586120c2c02d909097b7177419a401787b62f6c55b8307002d314682390110ba6413a61fce930846410a4b5cc3f043225ac1884c4f8d7e065a626c94712262292623c6d113dd236663e88d91299005e10a80169417024c0478284922b1a443634835977e20d41f3891489d7282c46384ea9877188466a4c3384320f6c0a14c2b96e2011a611c6ab2249308617b86650d65301e2d0860e980715848c54c01850a44741434bfd81e635440df42b996f20b8c38882b9125e08744eb4a8f826204ac4a34a4f823e0bfa496c6d11639242e6a8889f88463a5a196c1210246249a0a1cd2b065a050c34480c8831b1a0c0c644bf8b4212fa27fc2a109fd21be33d8a4e8beb17d444f412781ce049a275ca0b1215035e49684eb01ad01b6275806c875f0ebc4374a0b8b46282a046c0890119211626b8a8e871f1b0c143838f05091e3e1708844831b1a1c0c6456181e21e3a0f3c0f103cd0a6e14d8560865b345c196493192622e4a13ac2751aad25ae02e896a925b13ac4964485803e029c02e848497f7418483584231d792fe682f906908463aea5f9d0551d3e108c8294ba98dae2ea25f5c7fb17d301741f84be78d1a1fec27b8dd8968b2d1468048dd8d2a134c67b86f7025a25a2392c0870e49224e06988928a531a543e388dc83e3011c85981f10a512d161ee83cd143623045a24bdf89ae286a222c445037d2276361868d0e9e22725bcc21505c9035e09980d70a0208745bc42db84ee0b6a375c5430dd52f6e10e823e975314dc29e8ba897ab0abc1b34bcd87b62a72544c28d1b65069e29184370a5105060a081a715123eea5d3c8e71b952e960998cd2958343cc03f4a479582291a5c9c309062204bc173496d916e0b9c185471f89261c7a41cc3090616097c41c46418c8217aa172c2e512d907ee35281fa95b72b6c1404b81821e1b2a5bcc215118101b60998bbf00da13f426c88c6965f168459749978d26265a5bad04308523a4a5b9c4530482026477f4b6f82ee34125b1c80f037d2cfe36a8b3e96bb041c42b48d387aa234a524c5a100422fbc2e18a49046a28e2279c6910b7e13ca0cfc19f0671282e1e98a0a96771d3c09c47ed80ae016c0df473f8b4236241d58a488e77134c34880210b421cec48b873f0fd92cd601a894716852a1e26f8adc8fdb1fb451cc3d5150d1fb62d08ab70b861fb451c4b2f87c2282a590c6ab17752c4e6ee8b05895e1922580c39b119616521acc359094f1b5c2534afd80662bf2391c6210e452bfe06e80cb05a9030633d86890d021a1c34885db020e053406e81dd01812bf6018801f21ea18845774ae7854203f416a4a398d2200842e186c314712a1e2d083e7150d2b6611b864895871aac3d7493d8db206bc860435989820d622ffc6cb10410d662ff8359127a12ec30c8a570d5602d426380ad158612cc263861914ae008460a88c117de244c2d08a9915ce2c94071914d0c7e196c2098ddc94af006c1f38a5715b124f625d86ab0bfe02d47098359127a2b0a52bcbef0d2200842e186870d0219ec51c493d8966131c30c8bef00421a9c8338aa50b42017c8798ae701c618fc2098a491bba08d432d88c1043e2a1c03f82908c7f134c2a08812862b0c5451b43598d5617fc05a835909762b0c2ff8619183e) (q (ReplayFast.packedGroup 6 0x1e9c19d8a050422438402d8b45135f00241a1484789be211a422c093011e0a0a3d3c33b15863714422463f868226ba1c1c82d0706293406f87a683df1874502821121c21a545eb863f0a82274441081ef058227a44c0804724964532448c2e1005203444498ab4841f1aa41708309042243846458c55041e43ec19a444386c622442218329185526ce1a089b28f670dd43d94a4991aa3f0419845d58292175485d4a2181ba037c32649f58706066242cc09310b12506555894093df110482549a7a4a2107a030c06102e5268e25a8008931b2434394495d8cf242c2486c033222922c613e8c528a67135429947379a861cdc876486384420bda29cc3c30a71089e403822684b7096c60045598aea15621a1c6d1068520fe36c883f22b1189e3138f14908b0d04563483f85ee2f0c5a547cb89fa1af445884fa8ed300c4543473b83ba298a102c5a90409050e10c81428b231afc8598047094607842c885110d820a8c52683971602008400c89a308a91c7e35f84b5210a011c257890c8d4b0bb455146659a7e2922124c845049106060488180839f073c41f4663853a1c7a2dac6a50e75071e0d281c68acb257436345378da2200a17fc1bb037e04245a342f786b21b4417b8537094e28844f7861d034220841a781e305fe282229bcd870da227bc4fd8a2113ea1b5c3e48a250f22130443185648a67337c2c28cb28187030c138c37504e2319a12bc0310252095a17fd08508a61bd217bcbc306b2361c3688663173e35942998a590a321fc452e87cb0ed20bdc17f866502361acc67b8537171d14ce3688d87173e35945e1866306b216d44d385190fe21b5c29987cb0ed20bdc17f866502361acc2958b630a0524865278a2e8b6b2f0c6c386d10cc62e7c6b28359124214643f886d70b6a1f243e5878d0ed20bdc17f866502361acc2958503186e0ef467384c1131a2f948b384531809339e67b8a2e8b6b0d64299ccf10b7216d41de866113a21acc2998a4f89822f4a490cd6506b2248467387cb0ed2293a673ccf114e92e7e3688bc3136d2e261ac8cf10cb1198e1ac89b71aca198c5c48a5d0f961da409182fe94bb33c45cf4663936e35941ac86ab0cc614643f88d8b0f961da417b86650d66339c537466386b229741e286630b71362e2dc83c513f5198e3e487910a7a15961e286630ac9361e6ad816096cb0f141e08b648c6f10342a386369b030f142dc4ce78982339a158c2b107390dde46483770731176e0a485da90af215c2ca49fd85d227f41ae4d75898202d25e7c1511f212dfe1fc8f1684b7015412d45338da22f3c2998b7e945f14dc517466d89a219b26b7c37b06fa3132547c687151e1402626ccdf1185067e3bb819e8fbf1a1c34087de87cf0f9c1ea8c4c8e6f1cdc6b54d6985d20dd4633873d05c90816175820495bb134c60d86bd15b925e64bc804695bb254c56e81369ac30dd446a4d5b939a129a6a3c6ab0dae37fc5dd81d11a8d234e47688d29aab0f6c55b4d4799d2438c3594d4581f20a1a59bc621166e065a69ac6cb14d134860ed80e29a2f1aa434685251a270c64023425b93ee0af4066825a96c314fc29e8b609a1300245a84b4d81ba2d32571ccd115c529be29f853d16c922f63688bc314dd0d0e1a189d886b732bc1cb835a8a7314e445e4ce78da22eec29e8ce69a0b13040044ce78dae2ef42b2887897a714dc5e9497185a225c2672c7fb159525c60498ce48eaf023c3ab897099cb00840478ce492e3024c04780c701a625c2661ccc31aa133960388fe899c700ac01685aa99b71a544674cd78d0e2d4a664c1e308ba0a0a138c27107392e4648389ed013226925a6c0cb17212ce61df83f91e252c6e58d8b4d08a62ce2565d0a115950b6e02b82da998f0b0c46142e781920c2410882e6974f08545d34cc38986424a5d3c947174d2e4616a839c932f04d44cb490ba08a242c820437997220de2660c0011bea054476f430386062f9a64dc03506c6041c29144618b2a118464d49d387aa286a3ccc13513a6286a172c2e506b917565268c2684ab17543cc41ef89a607bc50d8c1a833b24bc0ce80dd04aa44ea65fcb7d16b2114c5b64cb3853e038a64fc4f9172d31ae1e08c8497e73a7c7ec81631ee52ece5d98bf297b71a54435830c977f131c1154bb397663a6c2149050976710bc2108e9c972f322c09c49bd826a2502270cd1309c215a22aec9bd0da215724fbc9f705012e465c88b9717652cfe3698b3e972f0efc1e18b9697230f041e18b86968b23045a24b85927e2d424dec9bd170905d60b881751fad2cee32586e89333230459d419b823a3a5c7eb81571f5100260cd80088dbb266413f40098d2a0d140048bc3047a337c1d0839b06fa0dec36e86c3172224ac16d46dd87422f0c34a86c704f21b725c9c50f06692cb628d83348dbb1a541d0899b18d5152e5c98211042e25b2004c34500121ae436e868506122cb41a286dd00121ae42a54b2d8432371465846dd868a0e841a280090d2a0e6c1be86dd0d520b8411e901f17861a543c78b3b18aa00a419a8ccf0b4221bc5df858912711b764e88ea30db920762a089d10756207236ec541193d152e360868506122d3c35a8b2d0a961b7431881a908aa0d644c3891f048225125dfc2e1107128761708695167631545ed41c5977e231a0e1c1c3038a12dc50e862c9963) (ReplayFast.packedGroup 6 0x1aa408e833b21aa127a0c5c159014e0cec3d94159814e0cec0c58159072606bc3d79067075e1b04920870316aa203c56043af83161a9c0d785a1014e0b8434a8393154a419c02f821510e60cec54c83af06150f966a5849e8727056419d818b061b1a9c86a8b50856b2e0c0dd4159814e407c004823d1786062c170833b059e08dc0ac826b174e131438e89db0d4905660c5833b014e0b8480f82cf046a08dc0048159116e101c0d783671bb905660c5833b014e0b8480f82cf046a2f0c4ce80090d4e06bc06088890d8634fc62a8158835f0cec0c58d0f023a18fa0c5c33b014e062c50282e121c204a44c886a300b606bc18682b5174e02d215ac0a703160cec50282e121c204a44c886a316a206be053818b0676438450282e10252002464b85630e6e0cfa0c5c18b0982186c1c9818b8676029c1f287af108e22bc41d800903160ad41ac85e10da21b641fb81ae8bc320ec4a586d10db21f7a15ac3e5014e211c19d87af12821784457818b1076322c2a984171115062e05383e5108e17844a089af06760854170818b0cf200243d782b50c32208215ac2d3056e288c15a8c5d0d9122be1f2861f0bc2029c423821506760b844ae818a9117279450c89ff172225945bf4847814e0cec50247df908e2d220d7cb2916922ccc4ab8b11035e2ce458e45e18bc2029a3d7c219140918fe50986d114210f9605383e5061b047419d830d093f2a9c508430d85c21a8c18690e1025a264450243e5893e029a1c9c33b07250cf646e888b1a010b9633d87de814f17541f280a700460cec6e28b4b0939029e1f2811d06760cf405386b9115e1ebc3488621189637ac17283a10ac6355c50142e5823a0cec05386b9115e0f94310833d0f5e2b1417286211bd6086c67b863f0d6204da172c13b06761ae408e88af0c421a4436385370aed029e19e83e5023a0cec62c88af0f5e1a443108deb05ca312c05383a10ac6280a053c11d06763164457833d0d4e0f9431085a10b861cfc6f5821b0f5e0b9456286910c7e02942a980a70dfe28dc191839a8c7f18846f5821b0b42170c3488c4b182a1b1c5f78b2f1116268434280db006a011c194811907422b3c58040a78c421a440538be30d8d0cf61f2833d0c421a4419d8ac518b21ebc6e286c70c7e190c385433d823a0cf46df88ae927b0f7c1e7893d11cd26661ed8a8f0b8518fe32589b30c7e18bc5834533922600d43a280db0a65176e34886870d02168c2ed45378a6e2012053c621003a086c0538da88bb71aa448985db006924f60a486b1105a08e246ec6210b4a084c2e4488b8d0e23b446042ad855a27d2358c6a90d61211e36c89bf127a2ccc1fc8f1890330cec86a87ae87cb0f942eac33b18b21eba299c2ed108d0f9619d839b06f60df43d3833b07410f4e3698a1282db15040b64383803600c40a484df070620621b1cb2b18f109a61e983e51225047613485ad0a6600ac00c833b023a2504502888b044509d6502821721c208441b182e118aa18dc0048c8b105a275c3c786a70d2a28742ea827506c107be5028211042e438417088dd168a330c00481ef1961056631681590c61265e1b385e691131a54170868d047a266480f47b38d520b845e18009192e2224198873786f6230a299c533128204748af461b92822d422f0c2e106760c2a299c269093f0cec004839393d20e6a1b2c12d132d0ad632182b4859f1a9c1c942b58c9640e2135cdc52189049652d8125123d09a64a0811d136a127c4a087af023a0cec6e289a504160ad44fc812304d6371439d8a1f04d2270a15acdc5134a1cec50f89c3048209a41d08563058e0b3c5ca84c10a66020435a861b0e6d09a64d282410416241c08f85e10eca0bd413484bb13d909ae1d0839b056a283c4e1836504d5127e4a0811d1446250424f42e585d21ecc63383750d4e334417249d5944a1b544ea430d85c20c34870818b042228122ccc6d30db62762265c4cb0b31112e4e483c3138d0c36170895508960c3412f8991964643ec666833301ba05324aac2e1140a43840978129072a2c8a4a0c6a312a9112e225818b83162c644f18b2283170ccc198818b115909ae13585e091130df40a5832e90530cec444432b8a1e0caa396c9530e5909ae3b2875f05ea479c1358b6f06a91cee51586a91ad11ac61768cea8c0b0ee423443dd85060a1c0fa8d608687150c1a1413182620f74280456386fa0e6a1a1c6bd128102ae02b80aa841f2d946af41f9840227da08ec20f023a20a42d680190056088c047809306b207e45e182d100e107e608e85ad041e0064015822301a6031c047809306b2264441f84bb05aa01c208ec6b10686083c2d68b4b047a2f0c6be8c67218a097c00482e10d2a0cec08e81f910720e84383839b0a8e0df45918d6b0cf2158c16d41f98b5a083c1a18b4b178608f411181f9218a097c19d89f100120b842a686ff114a293a08ecbc3047a088c0fc833b13e20b8434a83590c0a0e6c39d811c949f215c19789e986f60df44614991868226422adc5750ab51e9e07e80e309660b521c9cd37020e2c8a107c20f06760d0c6e28848841f1e9c19d8a0506b2083c311834319aa27c422a420f93d21e9c19d8a0521c20b8434a83590b5a0d0c00489f108aa0e4c354854717d61c1c296820e872743846e28ba9140a081c08d86ab10f22eec1c988ea93d3))))) (q (q (q (ReplayFast.packedGroup 6 0x39469d8d3d0d1619fc34480111dfa021c01c832505d20bac17090030c5e40141718305200e047419581a31f8e1ddc0eb8b8312ce2b820d1d00d039203b40d481a28657037414488a923461414129d19f1291068e0bb90030072403403181a304a606267ff82990311094e043825308020974808809b053a46ba182c1071a7634f428a814d170603447e381a9013a40241d990c70e5217a47f7840100863ffa171c1070c5e401401c8073083a346428a870f11c22e0c80489531f8e069404e41a39f8e400c013900500ba13e409e830505c63fbc02187d91ffd009e7e390030072021c806806301ca02744a490090f06467c8ea88832346026c7ff828f053a09748009011004e0b52008c07302e2402c101900d0392058c7ad85d901da018c0d1832a801f401c0448fff053228ec44189b10022003c8cf874d0fa60fec12e880f1a31068e0eb8fc70112077480180dd00aa023c80681c9020e0ba417582e11226052c09b813d0746069427084f904de3ffc14c835103122bb42ab90090766401c08e8d190ddd06261a8808903460d44044818906e61c9c2bc426fa006094c12e826f03ce4002195c055011e1a2433f82030bb2041c69d8d3d11520c9417482eb05c20cdc282851520061eec09e83a3200e04747e384f9011234641fd919f1106468c7ff829d08024042101cfcf06de39b2072c0fb1cda018c07b8efd0072021c7e780fd2002032c0638d3b1a7a05c42ec816320163d6c45681070a0a14542899007023a40340e4847f01ca1bc48f991450ac20d044a483fb20063ffc80283a30656080c02e803488ff03ec7368fcf02e2402c2ec80cb02c63d6c45685150a2e041c69d8d3d083a346427c875b08fe310a072c0e500ed0dbe2ec81630a262d747ad423b9946328436341bd86de487a08ac1bd04760452252c5e90bda12946cd46c981063cd21ecc8f9023e26aa19bc913066d020e3408f010c42170c1ec84810d9201f404180cd0e920a0a364c4770d6b011c5458317014e1b2a352c6210d2202a483c86810fa2170a303c2191662181c02e8d8e89e3304436343a7933202d21b6c3451b8906860d087ed09e10d8e74387ed06da0d8c112436d91620882196c32d124e0484546432d865a047c4ac409d874e11bc1b68779013918be27c8c428c3700744dd406f91a2023c03745e1824a28b22edc221017e34c22eac7ed043d152e17b8c62898b1a4459a420d8f4636fc10644b78d460d7a24fc7f1040e33ca248c2e915c627f2247c6a71a71119e5b486d116ce2da46df86d51611112e59f8bf48887006444c4417945e274453744058436084c01a43ff8d460d321f7cdcb0b463e92084c1bf0376042486743e58d0a0c3a1d7c7dd013245521c8c15b02be3982180c301084210bc72c43838e121434316434181d6022a16cc6d5138d0afe06e82d882ab0afc40d834102aa059c710434190362d6c70342d981960b62181c27905a50c067ed84291cad090e16990d901fa090a156c0d3018e0b444c182d884eb24fc1f4424381c205e2119c01b07dd08a622589ce83df2b4408c419b8d2a0c0a0cac1e3037d062e34a830082bb40f461f41598e5a105a034c06300d23a3a094c0ed19290476803848f2019029e053811d0042031c00c909308a9047605380d501a60cec08e812902b2057435388910316065455d418b814e05640cd80d1023a04a40ae818b05c20cec353889115321f1c156851b01aa034c05a82428337029c08e812902b20574170833b0d4e224460380290f1d062e477815d85c2029c06a80d301a2031c014833b1ab2224c19f41598baa04a6053811d0042031c00c833b02b236fc8498129001205740fd839b0652066a0aec0a71b7e04a400480c70032424c01080d501a60344014833b1aba337c3c7854d02b9056608e80a7018e00b4014801906760564004909319be1e3c2a683db181a21b20acc0a71b7e04a641583411099047608e883d014f0cec053869505c20564354818b04520c2c502805b0252435410a81ef080a08cc83380b509763b9a119c0a702b208a4354833b05c20c2c0c58129140a085434a805b03de002486a87af133a0b4c35b82b706b211520f7c6bf147e10340fd8547088504a608e80a707ca0cec05382e102b21aa41148a050d060c2c4ce86c10316173428280091a1e103436f82330422292435a81ef0252315431b4129801210741c281290ac622dc87783a3096e0ffc3c38789214e49f44128d710e8e18b423383291f7a18ea119c009081a0b843548a050d020c2c02d83950bd908a60c58159014e0cec11485a10ade2812114c11d04520ebc24f42298316056435480a7178608f4004840d0452336c86288008453029c0c5815905c2407c1b2833b0d2a2a0c2a5827483170cec053815903161ebc35482e1098a1b043408229140a0854119899d07220e0c49e8dca8707062c19d80a70f5e056487084c505c21aa43608229046628144ce839118b208541c180b50f1e10164e9854113790e4616986430d6a1adc3858405072218c2202c6c1148e1ce431786e28467281410a82e10d521ebc36082290d0214140048c9713e2107449e86b1066218ec35a8dcb118e1ba41d184050dbe12441fd919b0465131619d80a7031605645028393a1c2016c1c943af86761ae40ac4393842a176c2b741af808211520c5c18b02b2) (q (ReplayFast.packedGroup 6 0x1a606b814318ee172430c8c0917420adc4c58a7705a618ac04540679a96019c30c884d074e086441d8069060e085410e88c10a020f6c1ea805314d23e9435a40698c32029c034810f0bfd01a67a480c121c1019e01c806716a215340044067843229dc5d080a700da20ec4c580991e1e0d145a84039816e087410a8039010a01a201cc52b01ca00e403384fd1142230205bc52b016e019c66b84fc816f2f0c0728a33025a04d405b40e5868e161a05bc52b00da23a45e8898b1742251c29a820d07b630cc6aa8c7705a629dc15b864b0117190c04c8f0a810b14ac18382150b0e23a45ef89d309f501a62958bb109fa083433e88c106be316a033c52b0072029c6a889cd060e34d201ccbcd1e92051418380c0802702a408a88ba801f2b542cf4003800607ec07280b7048a1a4405386b10d96003c03383930072004c1ac8afd1432174c04589b5010a3c34034803500b61dec4ee80008117000c35880e500ce02dc05386cb03f60e4c0098afd080a1aa40fa825921723a92042c0030d62039403380b7014e1b2c0fd839300262bf42028359048a26940078a190ba617442d6841d010a3a3c73c8e990812115c13087431d0a1dd44828526810b004c00180a7001e09140fd8359143217442d6841d15be03ec3278643204d01a635481f7165a4282009c0390006029c00780b7083a3a5c0098f1101f6409201cc0b7014e1b2c00181fb01ca019c1c986b10d521a4402b89470e4643d410f891321420cd4532851b101e1122009c0b7014e3a5c365800303f603940338393001e16b420e81f524c624f478890410072107c136844d0de21bcc8179049229e1b941468231045a004c1e4846d07de44fc6fe808a80cf000c053800f016e14140488093010a023c04a80211e223a5c81290491f92039c149806700d23ea482781cb0206209a07dc877083d019e05b800303f6029c420800f0126008481282931d2e023c78880e701223f2404a904900ce1414034808b0a3a073c826406981aa034c00181fb0c99000e05b8505083a000c2e6840d014e01a407d80910126023c04a80211e223a5c8129049208a3f240738b5709121e1c8cf90a71ae23ea4194903b039a220a07dc6910006168407281f3016e029c365891711ce14b2001c0e503e602dc1228505199e334487d8ccd14ce029c06980dd0d960e4c08283270292131402b805b04361dec0018359136a269407d89f8820b039466680d303e624f487d8ccf048a1a441728dcb07322d4207dc12300023d7c1308f648007029c7888e97207640bc812904f1eda34543e781a5024e000c37e816b1f921edc825889524e615542c0904c81cb13041228d5b093901c6010808f01263364038885e817b0e84623839a816f078c4ce845f1ab6091407d909321e6363c606804f049a06fc4028b9100010276007808b9fea3142044c0cd054a2652043c359142102062aa9082801f003c7e74045827604dc08684fa804f2e344c64011820e18ba007c0e5001e39b40088f9b029e1fe47ad4011801e39b40088f5b02ce402c22380e5010100460078e6d01ca1e5a007c07302c605c42ec8f5b2016041c008800f0a2a053416780df08761062007c01100e605c48058203201a058c7ad85d9020e03b4803811d010e3f1c045800f004e139c27c8cbb200a346401f83a5011204dc4a980551dfa06a404e8045201211b42344089807e07748018fc70112072407680631ce60c2405b91c9051632ac77e825d053206a48d040b7807e02240e480ed20020a3c0bd402798aa04ea007c1dd01ba047480681c901da018c0078309034a400c7e38089073606ec91d90010716300a007c1dd06ba069406e900d0392041c07680730c5e401468c800f0ad60cc4586869717ee3f1c08e900d0376139c0d281dd2006037480381c901da018c013850b031209bc1d2803f03ba400c06f8089039203b403180b707fa02f43798076817b07d47f781eb00660e9480180890dca1b841e383cb020a11b42d785b108c632e42eb900920020e7c95f40b78f06467c37291a3078e0a3c2368cb92001009e2a68466801f01cc68c900520063f1c08e900700c634ec69e85050a1e145c0138efd001e0804177408b810e01cc0b8900b040604748038011201a07240b18f5b0bb2041c07680631a7634f40a686a90a0a143c53280b71dfa023c02a8947011618bc8028d19007e02f44a4408b811e401c69d8d3d061242843ce88cf04ee21ac7ff9001200a3464129808a816f34f469d8107029a299428786a91f8e0474803900d039203b401c81a903463f1c18480b70042403a0d1c039020e0534282808900c6039431782e3200a252404e919f0346402205bcd3b1a7a4284394886b0776401404e9008810f01cc0b8900b04060474008900d0392058c7ad85d9020e03b403180e50122075c5c1833f0a0a02dc77e8087051206948738cb50aaa3ffc2bd82970836404205bc0910f7606d405b8a850c720af2144cb830a1e1414803810700e600e41449009060a18bc17190051f4611bc57b43058a0a1aa404890071a7634f418490a100b6210c43588cf200a346412e847912910a265c1850f0d5202440838d3b1a7a0ee43948309010e2e0c28281d7020e018c072862f05c640144a4919f0347468c1448966802301cc0b8900b040640340e481631eb6176408380ed00c6) (ReplayFast.packedGroup 6 0x23c04980910412345442a41e5804202540498091041221d482441cf87be0f3c4898691081a168409384dc839b103409341cb9a1a0e820e3c50307ae014a0d9cc9119261b1a0d6c643056506ae09d81a983c604220d1ce3902e23e520cece8707c5062e36b86d11241042e017812b021606720c4c65501d5061e7c78e5702a23d2a0bec05f119d05ee41482cc828b0244049808f11260b44418412187b2048409188f282871b6c07540178602005a0a0c3930b4215ba086c5b5021904d632e8242825f0f6c19e41298052095a093c5a913d5047620e890a822b041c42b410d8d4e1992082c41d05f5040e02f8c8881d703ac4ea40fb896e0d32061c37518ce45a4061839d195e09440c787a681d736fc25c40e593ce0b646df81e881af1a5435182e1068e31b415585c712aa2de409783950d9602d65c988ce8163134c1a140ad86ea05f439d40498416166c16f8241243e2eb467d87650ebe012417a878123ce3bbc13386110c2a0d4c07581ab08de0a7424681cd236102662be831917e50236827809d142901d63e386c11e6e062a02cc00109910116622803b9b9e108c6e04039a0ba13b200bcfe51fbe108c730401587b62ec42a6805b0089000634886191896130405884bb0c32005408e89a10002039400b83f5007619a401c403b9a1e1a7c01d8d8900870c5c023403980b21a4425d84c1002a04744d08619000203940218a9b217a040c00b8b53040e323c06b80b107e631643518d4b07c643442bb80750a5628dc01c808d05ba10a45b58b5f05fa2a42046ce1b0a1a380a01cc5d300723d140ab8e0880eb119c2148e171c12174c07d40598982005408e86190002039405880d7014e323c25d89a1217a1a44021807500b2046c02386cb225e1ee40dc8347038e25ca021d0bd191e053402181dd008d01d600b80d701620e0c02cc4c1002a047430c800101ca046c25d8a9b16a6035c0a98347119a087a021cc590d460c5200bc0d7002e026201dcc8f09761a4468787190d3e153c39f8313146d005e30c800101ca005425d811d1342323c26086910042005c68787190d3e153c39f8c1f217a0c5c189804711b1005e00a8c8f09820fdc06b86df14a9000625d811d1342005464786ab01ae130434885970d021a2433d85a30b4a16842df90bf054e28dc86a8dd9217a01641a3803b029a2e0c18c80dd1aa6360c18e8a2100ea061c00b80011c2a3d5c79d8f6f1ec221940214017871224cc4018633002d01d603a808d071224cc4388163190102360008e1d1ea63d647a18f7302523d8a03ac0750ba60e2400080ad1ba2240203ac14100ea0e244af84291c1101d62e782b91eba10a4196403b8076047400a90bf09761a443408689098219ec51b80590b4637642d08c8f054e169435580d7016218642be8075000202340568e1b1c06143407d85d3016903ee5e58bc108a62e2a05ac3f31c1102b62d6864f08522b7a046ce1506963d3203ac0d7002a323c2d084c1054e01d41238163179d01d62d684bb0982035c00a86ab023a42fc2d18dd90d221a04344867b146e01642be864f00ea058c2148adf198101d630c84bb0982035c00a85a50b42047485f85a31bb215f403a85d30b9e02340a783f31ca5023671d8a671c4901d600a84c10cf643541a3811d217e12ec34886810d1228dc02c85a31bb216840df83888077005464784c10cf643541a3811d217e12ec34886810d1228dc02c90bd0b4637642d082a713421aac06b80b10b5a193c03a803b0af901d602c8ae5191e05345c183191aa6023418e8a21063e0e247bf8e171ee23e0c031866280772b943278075015a10a401d86fb0c1502b67f081571f6501d672d8e17029e38ca00bc8fb121223f42ac88f6802b130405a80fb002e12ec0868105002a047c54040158976130407d810d197e040c30c8115016227045f788e10b2a005c06b8075002a381c4348300802b040c0868115098202c430c84c70976295c056859501f604140f28b1b023a2b3c00a411d8c32208a03ac6190d2201d4363411581f6005c06b813b100a15dc534410d81ae186425d897f0dea2452082c98712f6114c4b1410381ae026200ac015000103ee06b80fa802f035c00b80fb86b2026622a8a68802f130405a80b10976186432780990b2a150400b40998012181c04c852b0fba45548968b27024206b43d487ad224a185c1d7877f0e56114c0d9847303ca0efc587409992fe384c07d8103020a02645ac853b170d04165d7853b16d9040e4b0853b12dd02665db8a5116fa2c3c0f2809908a63bd207dc7dd01f62db45be8b59161e079455640fb93f245541df912d099e13a43d4891b224903965a085c481af13045df90f3153902c625d80b116e244d40f0804714d102c630c86911232131c25d80fb01ae323c26080b501622dc430c86910b8a08ac07240d7898e323c2c4858b11b635d425d86190d22035a07dc4bb16e218643488019011e031c260807d01cb1ad436340d789e2239456d40c18116061a05bc2510f35022e50c89ff07f22792042c6910bf101b64338a1280d302fc68f4067869a0cc201ccf2f0ba63c8200bc0e5109a019c01c82e1140a01a435385a1002e2a94549806d0b921b0c783846080db014c51984f90dfe066a034c03900ce039406b8bc3106a34ac09a894700d20f6c02984f912961bfc61d87f31115))) (q (ReplayFast.packedGroup 6 0x65a00ac30702761a4c4a98001002a043c1f08a290d7e05d4234804282eb19e434084550ee20d642f4864b0e1504de09b86d110a104de0ba8137105d05d636a88508293000407541379b7e212a098cd4b143213040048ca68257062c82540fb805200c4173825e816f0d6405386b31842198467e40b186f6276a04bd26d050d015649c83a08017134c00580550a86274404b80b70d5243ac35480a7016102de35480a7049602c64ce820c812f01540f58203001627442a186a909a61a4c672824b0292025c5d2802709f9025e005869303d6080c02a89d10d52134c850854319ca092c0a4886b0042031c0538cf70fce1fa44f781751d2d023607680f11d15015634984d30d5207ac101800b00aa15140428ce513a102162fa810f08a901560f580550d261aa400584d32142080c0538753044a0024042850106ca025c047809519c22614449871b03c9021602a86930d52002c26990a104061d4c11281eb18fa19141f64055814e002c02a81eb0406021408786cb00662bec67b408589a61d4c34080a70d2627440428b251b76150468b807c810b1afc34086a9014e033c11586cb0bda0c5c18e81f080ab103c20889d100aa0084221845480ab134c005875304060fb435f90b30d0207ac349805505ce084402986b5060e02a4299405589a6002c3a9820307da2c94269800b0ea615044098cf7125607ec15182a91a4d002e10181eb0d52134c34980b1001600ac0478ce3071e1a32005c0b1001602142dd83cd09a604c4669812b174a01542a286a9014e1a4c01a808d19a207f41a686c314fe1b2a046c4d3001616ec2a1808d086a34ba046c00b010a2e9402a854503d61aa455f800b129e02142dd8abd09a604c41e68cd3025600d40588ba500aa150c101854503d61aa405386930296147407d82010d52029c1a68067011a0d8405b81b50ca609fa046d24b214a010404640fb8d82083402388df0f2d02c600580850b760f34269813119a604ac05881cd006902c602a82ad10b102160058cd300aa150c4a781eb0d52134c27d86bd079a02140fd8a0501f6229405882130b5214a43ab40fb8d521b0436186bf04b627dc4d0824f008e293418c81a6816315144a7820303d61aa42698693114a060c0fc40558016334c02a820303d603ec4528ce31786002c2a1894f0d52134c34984650162080463381370b1e422c39087bb0b1a2dea09bc0fb00aa07ac452800b0b761f6c34980fb0d52002c4a781eb0c0a134c02a8203114a338c5e18465016208043ca8c6703fe1514053814b0eee180409b84091272038c1bd81ac826f253c17b821a81f72f0c0058543129e134c36186bf141613f427d86bd134207ec0238d6306fa0dec29040558016150c4a781eb014e134c349824b081a1bac02a86810d7e13f45b88d17008e082487c879680ab002c2a184d3049605240f5869319a6015435e88d880ab002c2a184d30496052c0a48bc30032034c6268136801733dc10181eb0d52134c34980550d86229400581fd01f616ac3fd89d08017002c07dc0550c46080c26981eb0d861a4c63e8a448017080c02a86a90a8a188c30e80fb0016029c04685410ae10236321808c8437190c50c809d063e152c1a640fb84060154311881c80ab03ec00e8055071e208207dc0fb13a2282c10181eb0d52134c27c8525101a0eac2518a7b07da084c2c88b2505020aa40f0892a8427134c34988a511b21c5c04240fb9416080c0f586a9014e134c349814913a213e402e80fb041a1fec1f68035040222ec4818284841b1afc10483ad1529082668986ca8407065c2a08c0d0d0223b404186bf0d8218840f580a709a61a4c60d84fb07aa2684023820300fa345c18c8317082220342c881e1108a453416084e511a6093c1098a6c8407011c05384d30d26080c03ec6cb21f201f2101c0470d02345c18c87c483f7021409b41f98b562b2c00e81f883d7274437b82eb05da07ac0478035079a0f4434283e705c21aa426986930a821f2c2b887071efa1ae45a841eb8dee0bb417482e109a615044098cf70fd635ac09b41838c3a2d4207dc0f31a8a01f2042c1490d52021407d843520ed03ee2a38085803600a401780a701f6021464f84f9159e07ac09d83071701021607d84df02920bb4018801b005200bc354907719361da446b81830e1a164404281f6830703ec3b486a9006200a400d802f1936052483b84a311ae080c0fd81831d0e2c0c2e0890307b9080e26f814905da00c43548b25184e02160428096830703ec0a486a920ee1da400d88d703f6060c07981f70e320d320fdc307021e07da0c1c0fb0276060c00d803102921aa483b876905da44fc1f68c07021e1ad20c1c01b005e0f8411240fb829200c400d8029005e1aa487f818302723cdc2fe812d20ee326c25180fb0d821b0c2c88b251b7623544cf863481f7006c87f869302921aa483b812d15ba07dc0188029005e326c26f82ed0bca0ce40f081fb06f603ea0fdc149003643fc01484ad034633bc3e041a394960e440d141f789be0bb405386b10d9617920c1c01b21fe137c0a482ed00621aa4053869103ee20b435886cb010a060a0fbc691003643fc0a482ed006200a401786a903ee04ec43483e120ee326c25f913f17ce1efc2c8863483ef0d1c0008d0883d71a4413485bf0e8907a650389f9138613bc4da40918042) (q (ReplayFast.packedGroup 6 0x274416781308057003c053801f16f21b2c34a80cd01ba038402186c702f2014c26480011a9600aa029c00f014e007c5bc86cb05c212ec79a88390b0e00b2021c0e101ba033400780a7003e2de436586950d8e05e402184c90002035c0154043801e029c00f8b790d9612ec79a80d7005900ae053802b004217d403c80e2805b1f04015d041113e4112007c02b003e0024029800f0d4e00b4021831d1b11010e2d086a705c2029c3658a9921c20b8434a87fb0f5e029c27b887f12621f1c44982d1012100b600786a700a6007c1708695014e049c01686cb0ff601d4010830900862f6c07d88aa805b01f4007848f003e049c353802b05c20c743d58681076200b40308058805b003c00f802b063a1eac1d8802d0bfa1a0434386a705c21a540be830e805b003c00f802b063a17ac3d583b10d0201f424781270d4e014c17080090cb6018402c8741101e00b40fb88a280fb003c2478d0880eb411474b8427209617f4185400f801e352c684400f801e014c34a8d4b000217d422a8075026609d203ac05308aa00ac00082e1193e12ec08a8165100e1aa4021400f8002352c029802b05c21a542fa845521c20c843fd800f0b3e0c3a007c02b21c20c846a5801f05c233dc02985f508aa1a543fd8b8300ea2f841b4800e80eb2e0c02985f508aa1a543fd888700c212ec41f8d1d0182241a030c05f001d010e34a87fb1436100a015c02b00a60b8434a80750d4e010c22a87fb061e014c02e83eb09f2068a02cc6950ff600243f087350806229c50d86231415010e00f8075024e00ac02c834705c2002434a802100c21f8439a805d00862e5c09684f712060e3c46c4043868e002439a805d0fc2049c35382e10d2a2f84094843f127624d40214061804201d4353802b00b20d1c00f82e100121a540308be1045e1cd41f5843f075a1fec021c0430f5501861ac802100ea1a9c0158059068e014c004806100fa1f0416982b71bd6168435b861f033501f602e801f00ea049c015805305c2002434a8aa500f2327c5cb8799025a13dc7db88f10c6a236203cc2370c8101d601582e100ea01e427c830e80f301d40158059068e014c170803308aa0c3c1a385530d520b8434a84031e6a1d6a03ac02b00b20d1c02988bd1432084c0d14061805628ca018c0d9047100ae02c8347001200ac33c86a90d4e00c45a880610aa612ec389879280c317d402981a2806317044ae802b80b20d1c02982e100121a5401580310b7e170410c8079062e018434686c121ca05d45aa865e80c300c400480791126014c02c802b068e01d40c68553014a018203cc00900a601640158347006201d42df830705c20ce466680d301c21c0c2b7855302a901d62e082150b7e017c17083d500ea0ce466680d301c223041484075842a0c1c1a382e10d2a224c18b81c51182046434680db074e05d2018c69505c200ac02c8347010a22ac02f87fb12d60fb2015c05f00a60b8434a8031005608cc1f4893b0206120435a402b8062007c03a82110056254423b8f3680eb017c093822280570164018802b060e014c17080090d2a084403c80751e6e21ac02386b5225e237c0dc90a880f30b84064801f0012092403c83170dda1b0434088530be101e602386ec8057017c004802b012a224c0b28223008e1912018c059060e0d1c00f82e1001216fc10a85c104321eac2f3831700622a4c5978185008e28e460384f3021a213444b8144806316fc00f87ab046e179c01880d500021922018c0590b7e007c3d583170bce08541708695006221ac0818046806301642df801f0f560c5c0188079008e128459240798b82335202cc2e1001201643538d370666224c1848c59046a1a9c05380530d96007c1708695000a01e41198141014a154c5ba904a80f30b8451c80fa80b3014c17080a703ca0ccc0cc8c27065e1a8c668908d142e017c66681f301a6033406e80e100f20e5402c8031020225b40b9807d0b2607ba0f2cc5905c20c2417090fb066a1aa4029817302a601f627c855280f3014c365817919a90166275805880670d641098a18805b25c450d8734803f0794019803105c200b41da801f0d2a0ecc03c804711b20edc3a283f680f307941db83b5003e00c4016803305c21a5405390ff00f201f43a288d907ed01e61d9803305c21a5418d831706322984360862d00f2235439983070aee053c31842138bf605242fa420d821e354439a42098a3a14542ca41e583ca0d1c004916083ef290408241e584122fb451a88e1014e07b436581e50012224c34a81f705c208d42ee85e5006a183c83a878e84132fb451a88e1014e07b436581e50012224c34a81f705c234dc28d90e10e520c220f2c2e10d2a309c0f2833081071884041897884070e64388826d211907fe29d8bb483fb2acc5e28af31b3e2eba0fcc35f07fe161a064c0c9118107c663c813a83d70f8c183888c83cb146c2f241c786b22012027c04f0d5a0e82027cdbf1b8a07ac1d082c908ba07948799093009e0c446308acd03e2048c0e382f70a0627e20e3cc65038e04820f8cf551ed216c450884b505ed07ae7eb83a10592424c0278f6d02ce2b3482541e588ba43cc6c741cd893234820c7c18f22d106d63b18d6a8027046c00941ad85c20d14354826b14e1069e32c8a9f126e2acc53e8b731459005600a83070c36016c10f8621182e) (ReplayFast.packedGroup 6 0x1b6436889d9005a1b5c1ac80a70da2014c1ac80a70da21b5c016805714f200c43558003068a2b1c02c86b3006a010c5068bbd02da30346ad87eb19ee1c540da801480b31b5c355853d0a7e2ef43d18c0d129e218a001c6d10dae00b442486a900ae1aac001852b0a7a14fc3838bbd0f4633dc37b89d1181a12bc261805903f5000e1ac80a70da21b5c01688490d52015c359869b17fe000c5638043177a150467b86f713a21c1c0fd40038012000c25784c300b302c43014057805a00c436b8359014e01641cd83a106fa0dec16488490162015c00584ab1186259c17b82db001e2d8456b8d6b1a8d016601686d706b2029c3558345158e015c0058bbb024614f467486b280af1a640c586b280a71a645e986b2805b00b4024ccdd098e12cc0588bdc805b000402480a700a6151c007802c80a7029c368804900ae000435480590e0e364c25d883f00a608f40d684d319b5016600080a7068a00b202bc4bb000220fc260800f044e105a029c0a710c501260c580a706b21b44359869d140100d610580b680631b64018915880671304007403185d21b5c1ac80a70da21aac1ba8bab006200cc359869b0d322ffc01a8bbb00862b1c1a282028087048c674403585d21b0434984d319ee1bdc00587eb021625a2019c2e91756319c360818b0d5214f45de869309a633dc37b89d100161fac3fd8201021600d2018c0ad068a00041ba80a717ba00b625d886280571b1c0dc8b2b0ba9007e09b8048802f04dc3ea4005826e45ba001c0170b420014869801f169e170c68786c31b96000c1ac8021147e1a4435380a7005608d44ce8031080e44fc2f18033005a0e6c19183290086231c92b815280871d3c1858b028067101c02b883b006a0604088821e806308dc2d08dcb162500b615b83032056407481690311e0a11bc3068b9c805716840028dcb0006007c2e18d0f0d86434c00b820706b2008434886a7014e1d646c485e90816101c1b58649118e13fc1cc82b7143e26d44d281bd1385007e2d080051b961a9c8698a2b061900161e7800300420f7c48986a70d2216840028127002e029c4ce86cb1532170457781130e9e054a002c0a70d4e005c4ce86cb079e000c01083df12262a640e785a10d2210dc00f800513c1005e00180210b421a443538b53156e37ac11f83cf0d86253400b84370872007c4738235094a081200bc00300422adc6f586c3079e1a442d0823f129a244c3df8a051aaa343c1ac86a7024e239c4398117113a24bc1de80a7100a07a2001ca3f0b421a4435380a71b32005c01881270f56000c5a98d0f156e37ac11f8d55140a1efc1e7873d00e2239c489894d022e1d3c44e84e3125e3db40598605034e2f1c09240038062000c053802b002e126c01983db088227bc35d802d118a14c445c402d814e00c4015849b00660f7c1e785a1133a3a5c0938d990d221a9c473802d129900ce2d08dcb00c100c60538a3f227e412451f841d0b4216b421e84351d2e2adc86990410e2a1134788402b802e029c51f85a10d4e17a46ee913f087610d435d8ab721a6372c57387150e7a34546f78a72803f044c3a780ba802f005c55d801e802f005c2d080a70f5608dc015904b0882372c582402d814e3664089874f1f5205447b6402b8006062a00bc003014e005a00fc0a71bba005e21d812a801f003c0048d4b0ab9003e0048695003e003c0158347005a010c0298031060e164c363813500b200cc03a80850c9e000432b861d002e2fe40e48bfb092601e403e838d00c62744757883f011501f609b90331ff6416c12a901280c7018c1c6842309ea04cc38290351ffa405c78c828d0e4901e6046831d062e1cc45d981370392124c14e86cf08d649f43a883710afe0e2c419407580121a545c240598d2a00b4015834700b224fc68440618d4e1eac56c85e680b300ac004834716a21a9c0218695005a00ac01886c70b260c1c1a3801f0cae049c2f585e7063a169c4378553143620fc4264031805a1a54363801f001e00c4015834700860164004859300c2195c5a84031801e00ac1a3804300b201e4016801f05c2002434a807500fa087410a85930d8e42ec2de8843168629944498031067101f603c807d13be010c029800f00560d1c34a802d00ea00cc02c82e11596143c2be408580560d1c684407d8d2a00b401583470d8e00240c14075805601e4021802d068e003c34a85530a02135c26c80750422085c4bb86c72146031c0bc407580fa0024021802b068e00cc0078553185e01e4029802d003e1a543638017026a02642be8777037202ac15d8075071623d203ec009008600ac1a3800f00b20b84248837f0702226c5a840598cfa1aa402c407980560d1c004873480eb3d9c0b18e8a80c317ac2f3831d0d0e21bc02cc5010aa5014e015834700120832021c02b068e0024106800f003e31c2016c02d021e35441f2402d801e007c366402b805600b40008052805b003c5bc80a7003e05748708043026600b462c8552805b2814870805b001e029c00f8b7902ba1b2c34a86b900b23df401640598d520b8434a83950169010e0158a0521c2003c053801f16f21b2c34a86c700860164029c36700a5016600f800f140a029c5bc86cb21c21a54363804318b200b2029c0a7001e007c870811d18b23774019404380b60b8405380010cae221c41c8395013a)))) (q (q (ReplayFast.packedGroup 6 0x5c00686910ce619bc3478695008217b418b9274803b17340204017803a011400b80190d2610ec61e8db9007e32741f18107198a055c685403f807e1074348868f0082173403181511989018e0068d7f063a018c6a4401d803201d400e8c0f02ce306203ac6910d261a540ce817102d6320a022c017083a006400686910d261b1402288ff188a361401f80ef00ea08ec3978d4f051a3dac37c916d03d609743fe8a8880eb005c022843b1bc205ac6224045802e107400c86c5188a37046e7803f074a011411d815119960c740068d8501de373c339866f0bda353c14d8ded00ea21ec6b3407589362bc2022c00d1b0a03bc34886930d2a1cbc0f5813b1a9e0f8c12e81a51ed603fc37982d723aa359c04d827318e9007634886930d2a067200bc0e5008a039400686910d8a1a5424b8073188a361403380ef00b6088448684150826173428885151bce332c0e9801d0bc6353c00b848b1bb6256c3c58282802f0a3400b401d8ce619bc36285e9003a054411d40738d221a3c3e0406b8d221a4c21a87fe80bf017c00686910d261b1434a8221121a2ba41f88481012d006605380191b2d018e14688811ed5006600681891ad900464fc83c513d90036008800d0d221a3c34a86ad188a1f041ac80b9044202fc60e4011803200446f180628033003407280110d1e1a4c00c8dcf084e21f200cc693001a0394008868f086210a400c406980e600ee014803a80cf10c42168dc080c7003407280110d1e1a4c052855300b736e42178de0809f00fc01e8d22808b0114014c0290fee30d2014c421085230c200cc5531b91003600680d10052006400886930d2a22d485b814d027a320c607815718f5007602d82c4801b007400683591a22024c00886c5029a22b400d823b216e058c622401d8d260034347869500221b141ac8d11003a04ec11d809303be1b5c2ca862503a1007634a83591a221a4c00e8c7903ae024a00ec3591a22051c049400d801a1a3c34a80a70d221a4c00e80b9044201a405f804f183a113c0d58109100a321a027cced0d2a1a4c0b1808f190e075c0a381f0803b003400e808500ce029c03c806b009e0e6c0ee806280d71a44347869313f21a546308123008202140088677072e01d4459806b035604ec04a818f011a48c43b3879100fa32a460c815f011101f63478123011a48c43b387910d2201f46098171011328444ff85b1111d01f634781230d261a5433a815b10160a7c0fe406b8d221a3c34989f90d2a31840918c8318f6056c0358acd193901d634786950d221a4c4fc8c61024619bc33a831d03ae077c0a389fd18f215a44e1813b011231fc0bf81fc803b1a3c34a86930d8a34440488ccb03ae051c63c813b100a08ea006c68f00ce1a4434a807d017e02e400e80e3001a010403a407d813a01f400ec68f0d2a0a84161834d003901f604e80b90d1e019c00886910ce21a4c362869501c602ac2b28e870fd23234629814d00fa201404540ab8d221a3c6988041001b102c00681b0813b019c34a8691044201e440a82c70961019e3478695014e004434880cb019e03e404e82c900ce02ac03480bf19da30740478163115a321a055c6950d2200c41ac8d30813b03e406580a700221a3c34a834d19f2205c0b18063115a14ba04cc5ed0081023634789c281131a3c48340798d2219cc337868f15fe29ac16a807901120102008c0a70021019e3488695171a24e41104011811a19bc03380110ce608242f64067811a019c008866f0cee0cd41cb88b2812b1a4404a8c1318323074397806a812b1a440478ca919da05443978c82811f1a44349869502c6055c63d819d1959018e0318cb6811b023418e808f1a22024e66580918d8a055c0a78c45245e08ea047c08d063a1a44347869506b2023c05c8221017e33b46568157029e30749178c86811f1a3c046831d00221a4433a86370f81023600880670d2219cc3478d9700420d6403480b90f822aa42b1800c80d31a443478695044201a2045cc0f02ae320a042ca5f057d01f634786930d2a332c0e38c7a80cf19bc33b868f0d2a01f415182a100cd01f686c80b91f6d0076337867705460cc2008c0110d221a3c020801d002201d203cc6910d1e1a542ed40758d1e190c3258dec80c72024614401d80220d643218ded194a007431480ea803b1a3c47540118d221a5405c80110126023c0108b8d1a62359c63a826314a62174430885b0c6637b2008c011159a018c008801d0cde19dc34786950cea03a428f8499119623240334071817e321a031c0110d1e1a4c362869500c6483c0f180a7036604240e38d9680c702e40a58b77003a19bc33b83970671004600e80110d1e02e434a834d01fa19bc33b8a31066100463478695014e1a4405c8221058e007433786770d26018c05f8c1d1a3e0e5c676833902c605c40a58c871a5a04ec00882f11a4612b4258837880c702e434a869104420d6469880b90d221a54018402f806202fa00ec63d199e0a8434986950472029c00e802f027a018c614831d182601ac60c406380e20d640314071814e02e4348868f0d2a02fc68f8c8702c6054418e8ca880c7029c6cb831d0af901863648c4f032e0e7416d808280b30a94158405799be24e2029cead1f6a055c7f14005851a0012021cd9f139100d63698b4880631b44036402d86ea005658589fc8007) (q (ReplayFast.packedGroup 6 0x6ec00881cd0b29004600282c3009609ec0dd8027001a05dc13c8023002e14ac2a3854d056a004419d82f7008a2842008c1bf088a0e6c17f8711014e18bc471801102f501164fc8a1f0cce27b2013ccdf0322230a002cbfd014e009c022834917fa00240538027008a028c072801719be09741c28055073a072c18c80b1090e31a4002806900ba1f0417b857d142227b422c8c6a800b32c431881c30d6e18ec050864f01e2001202ac02717fa0b2c13d8cb1009501161d086cb04f6012a013c009002e06843b18045088a06ec87781bf19be030c6b58a430b0a015449c839d06360dec013806a808b005c1c68017001206843b18445008a437c2a4814d17fa0fa41a4817a808b005c00480a700e60bdc1f481a103761d8c2228bfd0f820de4642904106420c640a6831d008a067c1ce84db0b0a015a008c20705ee0044508404584e2016a00bc9a3002d00e603381490aa2019c2a78045007203ac053855101ca14ac0ff82f905be01b44e24039814e15242958bf51792048c2668d9f00722be4036c06300d901160728045077e2e8c0008b9880cf36fc2cc402b8d7e019a009d21f2462081c0094007800e00aa039c00706c501c60038450804f001c013406b800e1b72012c007004901a60038f7c80cb001c0324067800e41e2031c0071301017e003899a80bb001c13e405b800e355a028cab1023e25d2027c8ad029a1364280404b800e1b1a022c20f01c9005e00386230032319483c80a9135a312c2428b2b044a3002006c00d1b7e005a01fc5fb01c900f600384bc803b0f0400e403b86ea0e6c1ce82e918ce45a41a2835b0f9a064c06185b680530f0c072400d801a281a00cc0070d41005e3de8a08801b1b445044007800e1a443628695001a01441108ae903ea3322006c00d0236006434786930d2a20140ca8006801b001c349869503561b140068017050e0064348868f0d2a01c200cc6930d2a00a43688019100500a6362801900520d6411d40198d26001c34a81a8802f078c003c03d000e00ec00b40078032039400b8431000d005e00c852b01ca005c618807d1889005e00b86910d26204200cc019008a30f200cc0190d221a4c01d803f008a36e41d5890f027233140a88c9c807f039421780190b26378201dc03f01ca1a4434983e9007501162c98018807f12ec00b4019807e00f400c801709760394348869307d2019c02d403f807a1a4c348803f1022005a01fc03d0032005c01f86930d2212ec1c6403f99fe00fc0278157197900fe03480e4807b130400b40298d261a5409d4019802e19bc33a8029007a30f42918018807b005c34786930c4a14ac01480170d221a3c34988bf07ea10ec07284bb07d230c41bc835900061e142194029802e1a3c349803d187a189428a80170d221a4c26084bb01ca0fa40148c44807b003461280170d1e1a4c36286950032141441b8c0f020e2fc46468c0b050e30741328105003b130407240198d1e1a4c26080a4802f005c02e806b00e60064224801d187a01e401e401d80d6017403980190892005c006801d1afe346c6b985b1007b1a443478693008228444f9840d0849007602e80730032005c01f841d0d221a3c34980ef00ee1bc48a7801d0082173425a8359142227e44f683c51a46248c6a0401d803a01cc20e8017003200fc077805d00ee1be43aa806b08921a4434980750b9a41c420680eb0ca234cc6e185b1155e182200ec01700d634b402e80191b7216c4348868f010d0066035801902023754039806b003230f40068d7f002e34b401e84351b9201743a585cd00e900660398435001a0064022801d00be03b467a401d802e017403984350d221a4c02580c5008a0064031803d003a05c46814063886a1a4c34a8d250fc60076348868f003a1d2a02fc01700ba0034348868f1aee346c01e801d15e9012e25a8072808b0064039841d002e0034022846d08ee12046948d7b009631ba022c019008a11f40b88d06808b006400b8073083a011400b883f0d8a003414386910d1e1a5402f80bf18ad017e00b883f0d1e2e42022c045001a069402f8d291af631bc2ef925100f5017e3488693075a2fa40df4019802e0174039843500c60064348869300be30e41d6847d08ee2fa40df8088803319cc33782af0bce006202fc05d001a3094039806b086a017c010808501ee247440780e3034a097460c859503ce07846164085810a01cc21a8c35002e30740068c25083a0174348868f181602240d2807b0e02467c00e8b56811330740068c251816099436282870d221a4c062868f0d2a04fc41f85e1181d02160398435186a0ea4035805f002e30740068c2500c6107402e846d0902302c04f8701233e31cc5ab8c490b9a0abc323407380e6017203ec42b085e30f2035c05d0d221a3c03587c080f330742d88c3080d710ec0318bd500d501d600c805c80d710ec02e86910ce619bc34785e70081018e02e86910ce619bc347809880bf30d461e866f0d1e19d424a8499095230e4620851f0ace062c28387b480bb01746228d1102de055c6cb831919950176006866f0d2a01746cb839910310176006868f0d2a49d2027c68f0d2614542a94007892e1b140728067000e01ac282805d106e08ea025c9a7013d011600680ef01ce317a01fc04f1862012c60e401780be005a00cc6910d1e010200bc019008a) (ReplayFast.packedGroup 6 0x2140094007800600144fd8123014e00f44e292310ece00643c88029010a13b426680070a92280200cc00d13b213040a1401580061a8c00a89fb000b0bcc002401580060bcc01c90d080270bcc0b48387138a00644334005800a000a008c001028500366df80028017352c0014009991e000a003cd4d0005001687e81f8800745840028ab9000e00040018013005e00c405380010c7e12ec3eb801d1221001e6828ab8800b012455c4003800e002400280030241001e00280030236008c80f8536800b046c0df8cdf000a06e400580f700ea00343619219223e43bc023801b015e24ac25a82a3001203cc0038732801b046c00581bf002a0d24006811b037e001402584830e2a002c0f1801f101e06e40018b830afa004431f824d0056048c018401f800a06e403a81bf101e03dc2ca8cdf0a8e15244ad803b003e012c24180af003601fc03c8058803f06fc0798009000a1b0c65880070b950046008801f029e395c2d88e50803f388c2d88e2e8023046c0b18151030e16c47c5400d8236164c006839d037e06e40ed8c690eba012c3cf804d003603dc4a1815500fe01ec5c1400d837e03dc63480108017046c0dc8005037e2c7c01b801b0016017c8978046801712cc26380268007046c87e800b0002012431f8003037e00fc0dc852b004a203c28086831486017c0ec839c8007002c26090fd00160124000811b19ee0024001802f044200342fa807302b2020c7fe400d803e002e08d90fd001600d4006884f005900561d0804b01ea09ec05e400d99ee06fc07981b91706054a005c041023643f401a81ed002a002c006857c801700d442790fd023633dc280867d0d061a2c0058071006600840df8cdf1042030c24181b90ec6290a010c0030aea0082019c053006638dc0a78e5e8067046c0438163030d00560208035023607b467b8b830632015c0198683002a1402019c11b19ee2e0c01a81ed21fa00cc02780cb01be01945a6403380ae0034040804502c600cc03085751fd5011675d87e51c9d010608d8593007f140c2ca90f30ee6055201ac11b110a01dc42790fd005b00d4037401f9a0a00b408f801e805b43f4018401f9a0a43f42d990fd0092019c03680010c7e004c053811b19ee082c00f805b124a01a400e8cfb05ba1a9c016873a806b1b4c010c05d023e011200ac1010f71003655c84c122c212ec0008049001200bc31f9103006a0ef448884c7096600541de8013020232643e4878d08ea11c4035800b00fa003200ac031009200bc31f8021014e004c67d87d705ba0b7c08d805519ee0ddc1ba86a7002900d601f83db0982010487e803507a6112a01ac0eb0db617cc87e8034807f022487e80510ed600fc075405180021dac0078050811301cc2fa803f0291021e21180e4810b14ec072408387f2039203fc55521d900362b6800c80fb0644006407b8b06003203cc4db001901de0028b6280eb07645a640518d5e284a001c00300a101ce0018a1880df000c0e0406d8006207a035c003120d01a6001896280cf000c48f40618006289a02ec0031591016e001894480ab000c4e140458006263a019c00313fd00c600189b48057000c4fc40138006287a007c5f701c9002e26a800c8007000c0b08001094d000e053800b06b2000c3f887c3001e20fc1038cf11845002e1ac80030fe21f0c007883f040e33c4009800b09ae1a2c018802b036e0d14173402b86b2000c3f887c3001e20fc103802a8017003c41f80030fe21f0c1ac800b040e16e41de801307823404072402b8ec20112005c6d7002600c400586c1001e0d6441f820700061fc43e18cf10e262e6a005c6d9001e00c400580051259002e007883f06b2000c10387f10f8633c45cd800f002600c436c892d069e0db400586d115d5002e00680030fe21ec400980310016003c0158aa1152e156c494402b801e20fc24f8002802700ac00187f10f860d6400780131b02081c41f40138026003c43c402b9642004e00986ab164e0d6400187f10f8600ac10380131b021b64007892c8057003c41f4013801e0bdc00187f10f860d641038cf11772081c018836d00061fc43e18b89024617ba007c033001e00ac018400f801e000c3f887b10eda1d843f7846d0062003402d801300ba0154268859b0b3a1b4436c898902fe432c1ab83550abe15cc0ea829506e2116c94a876e80bb003c00187f10ec2016c3b680310026017400588fb001e000c3f887611ccd017600187f10f4a12d4072800d0a7225f202dc6d1138900ce00c8030801f00cc25a800e8067000c3fa83590062188c32c8d79158e0b2c313877c80631b440188a75094e00cc0188359014e000c3f885190cb100c68ae80030fe21f0c1ac85ad19e2081c5e1803080b3159c00640579976003202ac69d0cd901162848b88802f0efc0724005800a188400081970d4a313c02d8017036a018407986310386011413b83a10d6e1b9c1bd8366808b2cdc0024017800a313c0cb80010c42008c00b8deb1ab62cec0414017800a337c09781970432314c0f18277002d001600281e3132606fa013c39d0023337c0584005800a00446b7839c802f0e841ce80230c62070c03f86b701461b9c02c806f0b2a39542a3862506cd0046002802305860b2c00886790d0206bc00b843b132d005e66f8595198e162c38f401185860b2466f804b04f6))) (q (ReplayFast.packedGroup 3 0x48c01e40118a5600da006c00d002100f605386128063029c84d402b814e2f62010c0a70016009c0158021007a05a200ec0a70016008400e8030807f00bc01480170059003600683fe807b0034114403b801a11ea01cc00d0cd5000e3d08002806f434400140358d3e000a019c00d139d00c600689ca805f00344e4402d801a2c5a015c00d11e9009e00689a88047003459e4021801a26e200fc00d15a5007600680431351006e58a8002803328f400140158daa0012009c0eb0da60012008cc590005001e0068003001607e2002c00b000a00544db4005801a2764008800b136e284c0038909096a00144fd80a70052) (q (ReplayFast.packedGroup 2 0xbc01c803b0061000600984bb000e0004011802f006a0044013802d0006006401f80390055000e0038001004600bc01a80270006005c16f8063003d0006002800d0026000436a8032801b001c006802f0daa003400389fa801b009c0068003001e00a404284ca804f005401340378002004a00bc017010a) (ReplayFast.packedGroup 1 0x2c01b80150036004c0038001005e00a400280090006018c01040098002001c0028009004a0072002c007010a00ba001c007004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39631 : (runProg 6 (evenMask 217) (s39631,get4 s39631 0) p39631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h91 h94 h104 h110 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39631 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3963,Z7578,(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,(R Z5868 u127 127),Z1790,Z1790⟩,⟨Z2678,(R Z6729 u116 116),Z2678,Z2678⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4428,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1124 u94 94),Z5341,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z1963 104),Z6108,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2958 121),Z6826,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4916 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1316,(R (R Z5583 u117 117) u127 127),Z1316,Z1316⟩,⟨(R Z2187 u110 110),(R Z6320 u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3375,Z6978,Z3375,Z3375⟩⟩,⟨⟨Z615,(R Z5046 u127 127),Z615,Z615⟩,⟨(R u91 Z1591 91),Z5705,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2427,Z6520,Z2427,Z2427⟩,⟨Z3642,(R Z7161 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4116,(R Z7641 u116 116),(R u65 Z24 65)⟩,⟨(R Z912 u84 84),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1821,Z5980,Z1821,Z1821⟩,⟨(R u126 Z2816 126),(R Z6749 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z271,Z4508,Z271,Z271⟩,⟨(R u71 Z1161 71),(R Z5372 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R Z6162 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3047 121),Z6856,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4936 u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u91 Z1377 91),Z5611,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2237,Z6368,Z2237,Z2237⟩,⟨Z3441,Z7040,Z3441,Z3441⟩⟩,⟨⟨Z650,(R (R Z5068 u20 20) u84 84),Z650,Z650⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5750,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2535 121),Z6576,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3679,Z7244,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4172 u20 20) u84 84),(R Z7746 u116 116),(R u1 Z40 1)⟩,⟨Z1032,Z5242,Z1032,Z1032⟩,⟨(R u104 Z1855 104),Z6018,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2858,Z6767,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z315 7),Z4610,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1207 u20 20),(R Z5413 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u112 (R u104 Z2073 104) 112),Z6208,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6885,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4975 u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u12 Z1410 12),Z5641,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u112 Z2269 112),Z6418,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3505,Z7065,Z3505,Z3505⟩⟩,⟨⟨Z705,(R (R Z5112 u20 20) u84 84),Z705,Z705⟩,⟨Z1724,Z5791,Z1724,Z1724⟩,⟨Z2605,(R Z6622 u116 116),Z2605,Z2605⟩,⟨Z3775,(R Z7300 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z88,(R Z4252 u127 127),(R Z7817 u116 116),Z88⟩,⟨Z1079,Z5287,Z1079,Z1079⟩,⟨Z1899,Z6060,Z1899,Z1899⟩,⟨(R u57 Z2939 57),(R (R Z6791 u80 80) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4707 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5529,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2126 121),Z6268,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,Z6919,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z556 12),Z5000,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R Z1498 u94 94),Z5669,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2334,Z6472,Z2334,Z2334⟩,⟨Z3564,Z7111,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5133 u20 20) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,(R (R Z5834 u117 117) u127 127),Z1755,Z1755⟩,⟨Z2657,(R Z6694 u116 116),Z2657,Z2657⟩,⟨Z3823,(R Z7468 u80 80),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4056,Z7591,(R u1 Z12 1)⟩,⟨Z869,(R (R (R Z5171 u20 20) u84 84) u127 127),Z869,Z869⟩,⟨Z1796,(R Z5872 u127 127),Z1796,Z1796⟩,⟨(R Z2690 u20 20),Z6735,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4462,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z5350,Z1129,Z1129⟩,⟨(R u7 Z1990 7),Z6116,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z6835,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1336 u94 94),Z5589,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2198,(R Z6328 u80 80),Z2198,Z2198⟩,⟨Z3382,(R Z6990 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z623,(R (R Z5053 u117 117) u127 127),Z623,Z623⟩,⟨Z1612,(R Z5716 u127 127),Z1612,Z1612⟩,⟨(R u112 Z2432 112),Z6532,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3649,Z7184,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4124 u20 20) u84 84),(R Z7683 u116 116),(R u65 Z28 65)⟩,⟨(R Z916 u84 84),Z5198,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1828,Z5990,Z1828,Z1828⟩,⟨Z2826,Z6753,Z2826,Z2826⟩⟩,⟨⟨Z293,Z4524,Z293,Z293⟩,⟨(R u71 Z1169 71),(R Z5378 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2057 104),(R Z6174 u80 80),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z6863,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨Z472,Z4941,Z472,Z472⟩,⟨(R u91 Z1384 91),(R Z5616 u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2241,Z6378,Z2241,Z2241⟩,⟨Z3447,Z7047,Z3447,Z3447⟩⟩,⟨⟨Z654,(R (R Z5075 u20 20) u84 84),Z654,Z654⟩,⟨(R u1 Z1672 1),Z5758,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z6592,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3712,(R Z7255 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4180 u20 20) u84 84),(R Z7757 u116 116),(R u1 Z44 1)⟩,⟨Z1046,Z5247,Z1046,Z1046⟩,⟨(R Z1868 u116 116),Z6026,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6773,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4628,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,(R Z5417 u127 127),Z1222,Z1222⟩,⟨(R u104 Z2079 104),Z6224,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u64 Z3219 64),Z6889,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u91 Z535 91),Z4979,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1427 91),(R Z5646 u127 127),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u112 Z2274 112),Z6434,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3521,(R Z7072 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5117 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1735,(R Z5806 u127 127),Z1735,Z1735⟩,⟨Z2611,Z6638,Z2611,Z2611⟩,⟨Z3782,(R Z7360 u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4300 u117 117),(R Z7830 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5298,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1922 u117 117),Z6070,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2946 57),Z6802,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4724,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5538 u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6288 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3324,Z6926,Z3324,Z3324⟩⟩,⟨⟨(R u12 Z560 12),Z5016,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1563,(R Z5679 u127 127),Z1563,Z1563⟩,⟨(R Z2344 u110 110),(R Z6488 u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3570,Z7129,Z3570,Z3570⟩⟩,⟨⟨(R Z782 u48 48),(R (R Z5138 u20 20) u84 84),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1759,(R Z5853 u117 117),Z1759,Z1759⟩,⟨(R Z2661 u116 116),(R Z6704 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3833,(R (R Z7484 u80 80) u116 116),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4072,Z7596,(R u1 Z16 1)⟩,⟨Z895,(R (R Z5181 u20 20) u84 84),Z895,Z895⟩,⟨Z1808,Z5960,Z1808,Z1808⟩,⟨(R (R Z2741 u54 54) u61 61),Z6739,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4467 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z5358,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z6130,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6842,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4925,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1340 u94 94),(R Z5597 u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2220,(R (R Z6342 u80 80) u116 116),Z2220,Z2220⟩,⟨Z3388,(R Z6999 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z629,(R (R Z5057 u20 20) u84 84),Z629,Z629⟩,⟨Z1623,Z5730,Z1623,Z1623⟩,⟨(R Z2453 u127 127),Z6548,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3663,(R Z7195 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4140 u20 20) u84 84),Z7696,(R u65 Z32 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z5222,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1838,Z5998,Z1838,Z1838⟩,⟨Z2833,Z6757,Z2833,Z2833⟩⟩,⟨⟨Z297,Z4548,Z297,Z297⟩,⟨(R u71 Z1175 71),Z5388,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2062 104),Z6184,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u64 Z3090 64),Z6868,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z484,Z4947,Z484,Z484⟩,⟨(R u91 Z1389 91),Z5623,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u12 Z2246 12),(R Z6394 u116 116),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3471,Z7054,Z3471,Z3471⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5084 u20 20) u84 84) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z5767 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,Z6602,Z2576,Z2576⟩,⟨Z3735,(R Z7270 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4187 u20 20) u84 84) u127 127),Z7769,(R u65 Z64 65)⟩,⟨Z1060,Z5256,Z1060,Z1060⟩,⟨Z1876,Z6036,Z1876,Z1876⟩,⟨Z2885,(R Z6779 u80 80),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z324 71),(R Z4636 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1229 u84 84),Z5513,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2095 57),(R Z6236 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6893,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u12 Z548 12),Z4985,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1461,Z5650,Z1461,Z1461⟩,⟨(R u112 Z2285 112),(R Z6444 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3531,(R Z7078 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5122 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,Z5814,Z1743,Z1743⟩,⟨Z2620,(R Z6648 u116 116),Z2620,Z2620⟩,⟨Z3799,(R (R Z7421 u80 80) u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4380,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1106,(R Z5306 u127 127),Z1106,Z1106⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6080,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2950 121),Z6811,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4904 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),(R Z5562 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6300 u80 80),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3351,(R Z6938 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z564 12),(R Z5020 u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1578 u27 27),(R Z5694 u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2401,Z6500,Z2401,Z2401⟩,⟨Z3609,Z7139,Z3609,Z3609⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5148 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,(R (R Z5859 u117 117) u127 127),Z1763,Z1763⟩,⟨Z2665,Z6713,Z2665,Z2665⟩,⟨Z3859,Z7508,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4104,(R Z7621 u116 116),(R u65 Z20 65)⟩,⟨Z908,(R (R Z5185 u20 20) u84 84),Z908,Z908⟩,⟨Z1816,(R Z5970 u80 80),Z1816,Z1816⟩,⟨(R u126 Z2809 126),Z6744,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z267,Z4484,Z267,Z267⟩,⟨(R u7 Z1146 7),Z5367,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6144,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z3019 57),Z6847,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z436,Z4932,Z436,Z436⟩,⟨(R u91 Z1373 91),(R Z5604 u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2226,Z6356,Z2226,Z2226⟩,⟨Z3425,(R Z7020 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z644,(R (R Z5063 u20 20) u84 84),Z644,Z644⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5742 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),(R Z6564 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3671,Z7211,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4152 u20 20) u84 84),(R Z7732 u116 116),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R Z5234 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1848,Z6006,Z1848,Z1848⟩,⟨Z2848,(R Z6762 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z305 7),Z4584,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1198,(R Z5404 u117 117),Z1198,Z1198⟩,⟨(R u104 Z2069 104),Z6196,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R Z3120 u128 128),(R Z6879 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4951 u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1393 91),Z5630,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2256,Z6408,Z2256,Z2256⟩,⟨Z3498,Z7060,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5102 u20 20) u84 84),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1703 65),(R (R Z5785 u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6614,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3754,(R Z7288 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4224,Z7799,(R u65 Z68 65)⟩,⟨(R Z1074 u117 117),(R Z5267 u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1893,Z6048,Z1893,Z1893⟩,⟨Z2908,(R Z6786 u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z328 71),Z4674,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1233 u84 84),Z5518,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u121 Z2119 121),Z6252,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6898,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u12 Z552 12),Z4992,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1487,Z5661,Z1487,Z1487⟩,⟨(R (R Z2316 u46 46) u61 61),Z6460,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3547,(R Z7093 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1750,Z5829,Z1750,Z1750⟩,⟨Z2651,Z6664,Z2651,Z2651⟩,⟨Z3806,(R (R Z7459 u80 80) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4408 u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1115,(R Z5311 u127 127),Z1115,Z1115⟩,⟨(R u104 Z1953 104),Z6100,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2954 121),Z6819,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4911 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5576 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2177,(R Z6310 u80 80),Z2177,Z2177⟩,⟨Z3357,Z6955,Z3357,Z3357⟩⟩,⟨⟨Z603,(R Z5032 u117 117),Z603,Z603⟩,⟨Z1582,Z5699,Z1582,Z1582⟩,⟨Z2418,Z6508,Z2418,Z2418⟩,⟨Z3620,Z7154,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5155 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,(R Z5863 u117 117),Z1773,Z1773⟩,⟨Z2671,Z6719,Z2671,Z2671⟩,⟨Z3866,(R Z7529 u116 116),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3967,Z7588,(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R (R Z5167 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,(R Z5869 u117 117),Z1791,Z1791⟩,⟨Z2680,Z6731,Z2680,Z2680⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4440,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),Z5346,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z1966 104),(R Z6110 u80 80),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2959 121),(R Z6827 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,(R Z5585 u127 127),Z1317,Z1317⟩,⟨(R Z2188 u110 110),(R Z6322 u80 80),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3376,(R Z6980 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z618,(R Z5047 u117 117),Z618,Z618⟩,⟨(R Z1603 u127 127),(R Z5706 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u112 Z2428 112),Z6524,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3644,Z7162,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4121 u20 20) u84 84),Z7648,(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R (R Z5190 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1822,Z5984,Z1822,Z1822⟩,⟨(R u126 Z2818 126),Z6750,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z287,(R Z4510 u127 127),Z287,Z287⟩,⟨(R u71 Z1163 71),Z5374,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),(R Z6164 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6859,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u12 Z456 12),Z4938,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u91 Z1378 91),(R Z5613 u117 117),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2238,Z6370,Z2238,Z2238⟩,⟨Z3443,Z7042,Z3443,Z3443⟩⟩,⟨⟨Z651,(R (R (R Z5069 u20 20) u84 84) u117 117),Z651,Z651⟩,⟨Z1659,(R Z5751 u127 127),Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z6580,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3707,(R Z7246 u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4174 u20 20) u84 84) u117 117),Z7750,(R u1 Z41 1)⟩,⟨Z1034,(R Z5243 u117 117),Z1034,Z1034⟩,⟨(R u104 Z1857 104),Z6020,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6769,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4614,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1210,(R (R Z5414 u117 117) u127 127),Z1210,Z1210⟩,⟨(R u112 (R u104 Z2074 104) 112),Z6212,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R u126 Z3197 126),(R Z6886 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z493,Z4976,Z493,Z493⟩,⟨(R u12 Z1413 12),(R Z5642 u127 127),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2270,Z6420,Z2270,Z2270⟩,⟨Z3506,(R Z7066 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5113 u20 20) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,(R Z5792 u117 117),Z1726,Z1726⟩,⟨(R Z2607 u116 116),Z6626,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3776,(R Z7301 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4272,(R Z7821 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5288 u117 117),Z1082,Z1082⟩,⟨Z1919,Z6062,Z1919,Z1919⟩,⟨(R u57 Z2940 57),Z6794,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4714 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1268 121),(R Z5531 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),Z6272,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3320,Z6920,Z3320,Z3320⟩⟩,⟨⟨(R u12 Z557 12),Z5010,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1499,Z5670,Z1499,Z1499⟩,⟨Z2336,Z6480,Z2336,Z2336⟩,⟨Z3566,(R Z7116 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5135 u20 20) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1756,Z5835,Z1756,Z1756⟩,⟨Z2658,(R Z6696 u116 116),Z2658,Z2658⟩,⟨Z3824,(R Z7471 u80 80),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4060,Z7593,(R u1 Z13 1)⟩,⟨Z882,(R (R Z5178 u20 20) u84 84),Z882,Z882⟩,⟨Z1797,Z5954,Z1797,Z1797⟩,⟨(R Z2692 u20 20),Z6736,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4464,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5351 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),Z6120,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z6837 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4921,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1337 u94 94),Z5592,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2200,(R Z6334 u80 80),Z2200,Z2200⟩,⟨Z3384,Z6991,Z3384,Z3384⟩⟩,⟨⟨Z625,Z5054,Z625,Z625⟩,⟨Z1614,Z5720,Z1614,Z1614⟩,⟨(R u112 Z2434 112),Z6536,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3651,(R Z7188 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4128 u20 20) u84 84),Z7689,(R u65 Z29 65)⟩,⟨Z917,(R Z5204 u117 117),Z917,Z917⟩,⟨Z1832,Z5992,Z1832,Z1832⟩,⟨Z2827,Z6754,Z2827,Z2827⟩⟩,⟨⟨Z294,Z4530,Z294,Z294⟩,⟨(R u71 Z1171 71),Z5379,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u112 (R u104 Z2058 104) 112),(R Z6176 u80 80),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨Z3071,Z6865,Z3071,Z3071⟩⟩,⟨⟨Z473,Z4942,Z473,Z473⟩,⟨(R u91 Z1386 91),Z5617,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2242,Z6380,Z2242,Z2242⟩,⟨Z3458,Z7049,Z3458,Z3458⟩⟩,⟨⟨Z657,(R (R Z5078 u20 20) u84 84),Z657,Z657⟩,⟨(R u65 Z1689 65),Z5759,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u117 117),(R Z6594 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3713,Z7261,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4183 u20 20) u84 84),(R Z7764 u116 116),(R u1 Z45 1)⟩,⟨Z1047,Z5248,Z1047,Z1047⟩,⟨Z1871,Z6028,Z1871,Z1871⟩,⟨(R Z2876 u127 127),Z6775,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4630,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1223,Z5509,Z1223,Z1223⟩,⟨Z2083,(R Z6226 u116 116),Z2083,Z2083⟩,⟨(R u64 Z3220 64),Z6890,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u91 Z538 91),Z4980,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1433,(R Z5647 u117 117),Z1433,Z1433⟩,⟨Z2276,Z6436,Z2276,Z2276⟩,⟨Z3522,(R Z7074 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5118 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1736,(R Z5807 u117 117),Z1736,Z1736⟩,⟨(R Z2612 u116 116),Z6640,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3783,(R Z7393 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4312 u127 127),(R Z7832 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5301,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1923 u117 117),Z6072,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2947 57),Z6806,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4726 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5541 u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6292,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3325,Z6928,Z3325,Z3325⟩⟩,⟨⟨(R u12 Z561 12),(R Z5017 u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1568,Z5682,Z1568,Z1568⟩,⟨(R Z2345 u110 110),Z6492,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3589,Z7133,Z3589,Z3589⟩⟩,⟨⟨Z811,(R (R Z5142 u20 20) u84 84),Z811,Z811⟩,⟨Z1760,Z5854,Z1760,Z1760⟩,⟨(R Z2662 u116 116),Z6708,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3835,(R (R Z7486 u80 80) u116 116),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4080,(R Z7610 u116 116),(R u1 Z17 1)⟩,⟨Z897,(R (R (R Z5182 u20 20) u84 84) u127 127),Z897,Z897⟩,⟨Z1813,Z5962,Z1813,Z1813⟩,⟨(R (R Z2743 u54 54) u61 61),Z6740,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4470,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5362 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z6132,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6844,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4927,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1369 91),Z5598,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2222,(R (R Z6344 u80 80) u116 116),Z2222,Z2222⟩,⟨Z3390,Z7009,Z3390,Z3390⟩⟩,⟨⟨Z631,(R (R Z5059 u20 20) u84 84),Z631,Z631⟩,⟨(R u64 Z1625 64),(R Z5731 u127 127),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6556,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3665,(R Z7198 u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4142 u20 20) u84 84),(R Z7710 u116 116),(R u65 Z33 65)⟩,⟨(R Z943 u27 27),Z5223,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1843 u40 40),Z6000,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2836,Z6758,Z2836,Z2836⟩⟩,⟨⟨Z298,(R Z4552 u127 127),Z298,Z298⟩,⟨Z1177,Z5395,Z1177,Z1177⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6188,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R Z3095 u58 58),Z6871,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z485,(R Z4948 u117 117),Z485,Z485⟩,⟨(R u91 Z1390 91),(R Z5624 u127 127),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2250,Z6398,Z2250,Z2250⟩,⟨Z3472,Z7055,Z3472,Z3472⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5085 u20 20) u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z5777,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6604,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3737,Z7272,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4188 u20 20) u84 84) u127 127),(R Z7774 u116 116),(R u65 Z65 65)⟩,⟨Z1070,(R Z5257 u127 127),Z1070,Z1070⟩,⟨Z1879,Z6040,Z1879,Z1879⟩,⟨(R u64 Z2887 64),(R Z6780 u80 80),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4642,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1230 u84 84),Z5515,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 Z2112 121),Z6240,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6894,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u12 Z549 12),(R Z4987 u117 117),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5651 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2292 u76 76),Z6448,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3534,(R (R Z7080 u80 80) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,(R Z5815 u127 127),Z1744,Z1744⟩,⟨Z2623,Z6652,Z2623,Z2623⟩,⟨Z3800,(R Z7445 u80 80),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z141,Z4390,Z141,Z141⟩,⟨Z1108,(R Z5308 u117 117),Z1108,Z1108⟩,⟨(R (R Z1949 u46 46) u54 54),Z6092,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),(R Z6816 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4905 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,Z5564,Z1288,Z1288⟩,⟨Z2164,(R Z6304 u80 80),Z2164,Z2164⟩,⟨Z3352,(R Z6939 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z565 12),Z5021,(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R Z1579 u27 27),Z5695,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2412,Z6502,Z2412,Z2412⟩,⟨Z3610,(R Z7143 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5151 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1764,Z5860,Z1764,Z1764⟩,⟨Z2667,Z6715,Z2667,Z2667⟩,⟨Z3861,(R Z7510 u116 116),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4108 u117 117),Z7622,(R u65 Z21 65)⟩,⟨Z909,(R (R (R Z5186 u20 20) u84 84) u127 127),Z909,Z909⟩,⟨Z1817,(R Z5972 u80 80),Z1817,Z1817⟩,⟨(R u126 Z2812 126),Z6745,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z268,Z4490,Z268,Z268⟩,⟨(R u7 Z1148 7),Z5368,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6148,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z3020 57),Z6848,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R Z4933 u117 117),Z440,Z440⟩,⟨(R u91 Z1374 91),Z5606,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2230,Z6358,Z2230,Z2230⟩,⟨Z3427,(R Z7032 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z646,(R (R Z5064 u20 20) u84 84),Z646,Z646⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5747 u117 117),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z6568,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3674,Z7217,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4154 u20 20) u84 84),(R Z7739 u116 116),(R u1 Z37 1)⟩,⟨Z1023,Z5235,Z1023,Z1023⟩,⟨(R u104 Z1849 104),Z6008,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2849,Z6763,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z306 7),Z4590,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1203 u20 20),(R Z5407 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u112 (R u104 Z2070 104) 112),Z6200,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R Z3121 u116 116),(R Z6881 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z489 u76 76),Z4967,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1394,(R Z5631 u127 127),Z1394,Z1394⟩,⟨(R u12 Z2257 12),Z6410,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3500,Z7061,Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5107 u20 20) u84 84),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u65 Z1704 65),Z5786,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2592,Z6616,Z2592,Z2592⟩,⟨Z3756,(R Z7294 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4236,(R Z7801 u116 116),(R u65 Z69 65)⟩,⟨(R Z1075 u117 117),Z5275,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1894,Z6052,Z1894,Z1894⟩,⟨(R u104 Z2914 104),(R Z6787 u80 80),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4680 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1234 u84 84),(R Z5520 u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u121 Z2121 121),Z6256,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6899 u116 116),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u12 Z553 12),Z4993,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1495 u94 94),(R Z5662 u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6462,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3548,Z7097,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5127 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1752,(R Z5831 u127 127),Z1752,Z1752⟩,⟨Z2652,(R Z6666 u116 116),Z2652,Z2652⟩,⟨Z3808,(R Z7461 u80 80),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4418 u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1118,(R Z5312 u127 127),Z1118,Z1118⟩,⟨(R u104 Z1954 104),Z6102,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2955 121),Z6822,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4912 u20 20) u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1312 u58 58),(R Z5577 u117 117),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2183 u110 110),(R Z6312 u80 80),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3359,(R Z6957 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z605,Z5034,Z605,Z605⟩,⟨(R u91 Z1584 91),Z5700,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2423 u48 48),Z6510,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3632,Z7155,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R Z5864 u117 117),Z1787,Z1787⟩,⟨Z2672,Z6720,Z2672,Z2672⟩,⟨Z3868,(R Z7544 u116 116),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4052 u20 20) u84 84),Z7589,(R u1 Z6 1)⟩,⟨Z859,(R (R (R Z5168 u20 20) u84 84) u117 117),Z859,Z859⟩,⟨Z1793,(R (R Z5870 u117 117) u127 127),Z1793,Z1793⟩,⟨Z2683,Z6732,Z2683,Z2683⟩⟩,⟨⟨Z194,(R Z4456 u117 117),Z194,Z194⟩,⟨(R Z1127 u94 94),Z5347,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z1975 u110 110),(R Z6112 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2960 121),Z6829,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4918 u20 20) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1322,(R Z5586 u127 127),Z1322,Z1322⟩,⟨Z2189,(R Z6324 u80 80),Z2189,Z2189⟩,⟨Z3378,Z6982,Z3378,Z3378⟩⟩,⟨⟨Z620,(R Z5050 u127 127),Z620,Z620⟩,⟨Z1606,(R Z5707 u127 127),Z1606,Z1606⟩,⟨(R u112 Z2429 112),(R Z6526 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3645,(R Z7168 u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4122 u20 20) u84 84),(R Z7650 u116 116),(R u65 Z26 65)⟩,⟨(R Z914 u84 84),(R (R (R Z5191 u20 20) u84 84) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1826,Z5986,Z1826,Z1826⟩,⟨(R Z2821 u117 117),Z6751,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z288,Z4514,Z288,Z288⟩,⟨(R u71 Z1165 71),Z5376,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),Z6168,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3058 121),Z6860,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z459,Z4939,Z459,Z459⟩,⟨(R u91 Z1379 91),Z5614,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2239,Z6374,Z2239,Z2239⟩,⟨Z3445,Z7043,Z3445,Z3445⟩⟩,⟨⟨Z652,(R (R Z5071 u20 20) u84 84),Z652,Z652⟩,⟨(R u1 Z1663 1),(R Z5752 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z6586,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3708,Z7249,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7752 u116 116),(R u1 Z42 1)⟩,⟨Z1038,Z5245,Z1038,Z1038⟩,⟨Z1859,(R Z6022 u116 116),Z1859,Z1859⟩,⟨(R (R Z2873 u117 117) u127 127),Z6770,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z4616,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1212,Z5415,Z1212,Z1212⟩,⟨(R u104 Z2075 104),Z6218,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u126 Z3204 126),Z6887,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z519 u27 27),Z4977,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1421 91),(R Z5643 u117 117),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2271,Z6424,Z2271,Z2271⟩,⟨Z3517,(R Z7069 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,Z5794,Z1729,Z1729⟩,⟨(R Z2608 u116 116),Z6628,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3778,(R Z7303 u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4276,Z7822,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,Z5290,Z1088,Z1088⟩,⟨(R Z1920 u117 117),Z6064,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2941 57),Z6795,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,(R (R Z4720 u117 117) u127 127),Z334,Z334⟩,⟨(R u121 Z1270 121),Z5534,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2131,Z6280,Z2131,Z2131⟩,⟨Z3321,Z6924,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z558 12),(R Z5011 u127 127),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1553,(R Z5671 u127 127),Z1553,Z1553⟩,⟨Z2339,Z6484,Z2339,Z2339⟩,⟨Z3568,Z7118,Z3568,Z3568⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5136 u20 20) u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1757,(R Z5836 u127 127),Z1757,Z1757⟩,⟨Z2659,Z6700,Z2659,Z2659⟩,⟨Z3825,(R (R Z7472 u80 80) u116 116),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4068,Z7594,(R u1 Z14 1)⟩,⟨(R Z885 u20 20),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1799,Z5956,Z1799,Z1799⟩,⟨Z2735,Z6737,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4465 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5353,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z6124,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2964 121),Z6840,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4923,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,Z5595,Z1338,Z1338⟩,⟨Z2207,(R Z6336 u80 80),Z2207,Z2207⟩,⟨Z3385,Z6994,Z3385,Z3385⟩⟩,⟨⟨Z626,(R Z5055 u127 127),Z626,Z626⟩,⟨(R u64 Z1615 64),Z5723,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2438,Z6542,Z2438,Z2438⟩,⟨Z3658,(R Z7192 u80 80),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4134 u20 20) u84 84),Z7691,(R u65 Z30 65)⟩,⟨(R (R Z938 u20 20) u27 27),Z5206,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1833,Z5994,Z1833,Z1833⟩,⟨Z2828,Z6755,Z2828,Z2828⟩⟩,⟨⟨Z295,Z4532,Z295,Z295⟩,⟨(R u71 Z1172 71),Z5380,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2059 104),Z6178,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u64 Z3088 64),Z6866,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z476,Z4944,Z476,Z476⟩,⟨(R u91 Z1387 91),(R Z5621 u117 117),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2244,Z6386,Z2244,Z2244⟩,⟨Z3469,Z7050,Z3469,Z3469⟩⟩,⟨⟨Z663,(R (R Z5082 u20 20) u84 84),Z663,Z663⟩,⟨(R u65 Z1692 65),(R Z5760 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z6596 u116 116),Z2560,Z2560⟩,⟨Z3715,Z7265,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4184 u20 20) u84 84),(R Z7766 u116 116),(R u65 Z62 65)⟩,⟨Z1049,Z5252,Z1049,Z1049⟩,⟨Z1873,Z6030,Z1873,Z1873⟩,⟨(R (R Z2877 u117 117) u127 127),Z6776,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4632,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1224,Z5510,Z1224,Z1224⟩,⟨(R u57 Z2086 57),(R Z6228 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3221 64),Z6891,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z541 u76 76),Z4981,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5648 u117 117),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u112 Z2279 112),Z6440,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3524,(R Z7075 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5119 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1740,(R Z5812 u117 117),Z1740,Z1740⟩,⟨Z2613,Z6644,Z2613,Z2613⟩,⟨Z3786,(R Z7401 u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4369,(R Z7842 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R Z5302 u127 127),Z1103,Z1103⟩,⟨Z1924,Z6076,Z1924,Z1924⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6808,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4730 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5551,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2160 u58 58),(R Z6294 u80 80),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3326,(R Z6933 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z562 12),Z5018,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R Z1574 u27 27),Z5685,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2346 u110 110),Z6494,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3591,(R Z7135 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5146 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,Z5855,Z1761,Z1761⟩,⟨(R Z2663 u116 116),(R Z6710 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3854,(R (R Z7488 u80 80) u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4084,Z7612,(R u1 Z18 1)⟩,⟨Z899,(R (R (R Z5183 u20 20) u84 84) u117 117),Z899,Z899⟩,⟨Z1814,Z5964,Z1814,Z1814⟩,⟨(R (R Z2744 u54 54) u61 61),Z6741,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4472,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),Z5363,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6136,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6845,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4929,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1370 91),Z5599,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2224,(R Z6348 u80 80),Z2224,Z2224⟩,⟨Z3415,Z7013,Z3415,Z3415⟩⟩,⟨⟨Z635,(R (R Z5060 u20 20) u84 84),Z635,Z635⟩,⟨(R u64 Z1626 64),(R Z5739 u117 117),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),Z6560,(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128)⟩,⟨Z3666,(R (R Z7200 u80 80) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4144 u20 20) u84 84),(R Z7716 u116 116),(R u65 Z34 65)⟩,⟨(R u91 Z958 91),Z5227,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u104 Z1845 104),Z6002,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2839,Z6760,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z303 7),Z4554,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1182,(R Z5396 u127 127),Z1182,Z1182⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6192,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6872 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z486,Z4949,Z486,Z486⟩,⟨(R u91 Z1391 91),(R Z5628 u117 117),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u12 Z2251 12),Z6400,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3473,Z7056,Z3473,Z3473⟩⟩,⟨⟨Z683,(R (R Z5086 u20 20) u84 84),Z683,Z683⟩,⟨(R u65 Z1700 65),(R Z5778 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6606,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3738,Z7275,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4200,(R Z7780 u116 116),(R u65 Z66 65)⟩,⟨(R Z1072 u117 117),Z5262,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1885,(R Z6044 u80 80),Z1885,Z1885⟩,⟨(R u64 Z2896 64),(R Z6783 u80 80),(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4646 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1231 u84 84),Z5516,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u121 Z2115 121),Z6244,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6895,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u12 Z550 12),Z4989,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5652 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2295,Z6452,Z2295,Z2295⟩,⟨Z3545,Z7085,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5124 u20 20) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,(R Z5816 u127 127),Z1746,Z1746⟩,⟨Z2632,Z6658,Z2632,Z2632⟩,⟨Z3801,(R Z7449 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4392,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1109,(R (R Z5309 u117 117) u127 127),Z1109,Z1109⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6094 u116 116),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6817,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4908 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1302,(R Z5565 u127 127),Z1302,Z1302⟩,⟨Z2166,(R Z6306 u80 80),Z2166,Z2166⟩,⟨Z3353,(R Z6940 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z566 12),Z5027,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u91 Z1580 91),Z5696,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2413,Z6504,Z2413,Z2413⟩,⟨Z3611,Z7149,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5152 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R Z5861 u127 127),Z1765,Z1765⟩,⟨Z2668,(R Z6716 u80 80),Z2668,Z2668⟩,⟨Z3862,Z7518,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4112,Z7633,(R u65 Z22 65)⟩,⟨Z910,(R (R (R Z5187 u20 20) u84 84) u117 117),Z910,Z910⟩,⟨Z1818,Z5974,Z1818,Z1818⟩,⟨(R u126 Z2813 126),(R Z6746 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z269,(R Z4500 u117 117),Z269,Z269⟩,⟨(R u7 Z1149 7),(R Z5369 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),Z6154,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),Z6849,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z443 12),Z4934,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u91 Z1375 91),(R Z5607 u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2233,Z6360,Z2233,Z2233⟩,⟨Z3428,Z7037,Z3428,Z3428⟩⟩,⟨⟨Z647,(R (R Z5065 u20 20) u84 84),Z647,Z647⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5748 u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u57 Z2515 57),Z6570,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3675,Z7234,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4168 u20 20) u84 84),Z7741,(R u1 Z38 1)⟩,⟨Z1024,Z5237,Z1024,Z1024⟩,⟨(R u104 Z1851 104),Z6014,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2850,(R Z6764 u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z311 7),Z4598,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1205 u20 20),Z5410,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u112 (R u104 Z2071 104) 112),Z6202,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6883 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z490 u76 76),Z4968,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u12 Z1406 12),Z5638,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u12 Z2258 12),Z6412,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3501,Z7062,Z3501,Z3501⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5110 u20 20) u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1712,(R Z5787 u127 127),Z1712,Z1712⟩,⟨Z2593,Z6618,Z2593,Z2593⟩,⟨Z3757,(R Z7295 u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4240 u117 117),(R Z7813 u116 116),(R u65 Z70 65)⟩,⟨Z1076,(R Z5276 u127 127),Z1076,Z1076⟩,⟨Z1895,Z6056,Z1895,Z1895⟩,⟨(R u104 Z2920 104),(R Z6789 u80 80),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u71 Z330 71),Z4702,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,Z5524,Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z6260,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,Z6900,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z554 12),Z4994,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R Z1496 u94 94),Z5663,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6464,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3550,Z7106,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5128 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1753,(R Z5832 u117 117),Z1753,Z1753⟩,⟨Z2655,(R Z6668 u116 116),Z2655,Z2655⟩,⟨Z3809,(R Z7465 u80 80),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4420 u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1121,Z5338,Z1121,Z1121⟩,⟨Z1957,Z6104,Z1957,Z1957⟩,⟨(R u121 Z2956 121),Z6823,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4913 u20 20) u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5578,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2185 u110 110),(R Z6316 u80 80),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3372,Z6961,Z3372,Z3372⟩⟩,⟨⟨Z606,(R Z5035 u127 127),Z606,Z606⟩,⟨(R u91 Z1585 91),(R Z5703 u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2425 u48 48),Z6512,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3633,(R Z7156 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5159 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z5866,Z1788,Z1788⟩,⟨Z2674,Z6724,Z2674,Z2674⟩,⟨Z3875,(R Z7550 u116 116),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4054,Z7590,(R u1 Z7 1)⟩,⟨Z864,(R (R Z5170 u20 20) u84 84),Z864,Z864⟩,⟨Z1794,(R (R Z5871 u117 117) u127 127),Z1794,Z1794⟩,⟨(R Z2689 u20 20),(R Z6733 u80 80),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4458,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5348 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1977,Z6114,Z1977,Z1977⟩,⟨(R u121 Z2961 121),Z6832,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4919 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1328,Z5587,Z1328,Z1328⟩,⟨Z2194,(R Z6326 u80 80),Z2194,Z2194⟩,⟨Z3380,Z6988,Z3380,Z3380⟩⟩,⟨⟨Z621,(R Z5052 u117 117),Z621,Z621⟩,⟨Z1611,Z5715,Z1611,Z1611⟩,⟨(R u112 Z2431 112),(R Z6528 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3647,(R Z7170 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4123 u20 20) u84 84),Z7651,(R u65 Z27 65)⟩,⟨Z915,(R (R (R Z5192 u20 20) u84 84) u127 127),Z915,Z915⟩,⟨Z1827,Z5988,Z1827,Z1827⟩,⟨Z2825,Z6752,Z2825,Z2825⟩⟩,⟨⟨Z292,Z4518,Z292,Z292⟩,⟨(R u71 Z1167 71),Z5377,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z6172,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6861 u116 116),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z465,Z4940,Z465,Z465⟩,⟨(R u91 Z1381 91),Z5615,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2240,Z6376,Z2240,Z2240⟩,⟨Z3446,Z7046,Z3446,Z3446⟩⟩,⟨⟨Z653,(R (R (R Z5072 u20 20) u84 84) u127 127),Z653,Z653⟩,⟨(R u1 Z1666 1),Z5755,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z6588,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3710,Z7253,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4179 u20 20) u84 84),Z7753,(R u1 Z43 1)⟩,⟨Z1044,(R Z5246 u127 127),Z1044,Z1044⟩,⟨(R u104 Z1862 104),(R Z6024 u116 116),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R Z2874 u117 117),Z6772,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4619 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1217,(R Z5416 u127 127),Z1217,Z1217⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6220,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6888,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4978 u127 127),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u91 Z1424 91),Z5644,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 Z2273 112),Z6428,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3519,(R Z7070 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5115 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1734,(R Z5795 u127 127),Z1734,Z1734⟩,⟨(R Z2610 u116 116),Z6632,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3780,Z7322,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4284,(R Z7828 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5291 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1921 u117 117),Z6068,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2945 57),Z6796,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4722,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),Z5537,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2136,Z6284,Z2136,Z2136⟩,⟨Z3322,Z6925,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z559 12),Z5013,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1557,Z5678,Z1557,Z1557⟩,⟨(R Z2342 u110 110),(R Z6486 u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3569,(R Z7126 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u12 Z775 12),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1758,(R Z5837 u127 127),Z1758,Z1758⟩,⟨(R Z2660 u116 116),(R Z6702 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3830,(R Z7475 u80 80),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4069,(R Z7595 u116 116),(R u1 Z15 1)⟩,⟨(R Z887 u20 20),(R (R Z5180 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1805,Z5958,Z1805,Z1805⟩,⟨(R (R Z2740 u54 54) u61 61),Z6738,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4466 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),Z5357,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z6128,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6841,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4924,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1339 u94 94),Z5596,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2219,(R Z6340 u80 80),Z2219,Z2219⟩,⟨Z3386,Z6997,Z3386,Z3386⟩⟩,⟨⟨Z628,(R Z5056 u127 127),Z628,Z628⟩,⟨(R u64 Z1616 64),(R Z5724 u127 127),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2440,Z6544,Z2440,Z2440⟩,⟨Z3661,(R Z7194 u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4139 u20 20) u84 84),(R Z7695 u116 116),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),(R Z5207 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1834,Z5996,Z1834,Z1834⟩,⟨Z2830,Z6756,Z2830,Z2830⟩⟩,⟨⟨Z296,(R Z4540 u117 117),Z296,Z296⟩,⟨(R u71 Z1174 71),(R Z5381 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6180,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u64 Z3089 64),(R Z6867 u116 116),(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z483,Z4946,Z483,Z483⟩,⟨(R u91 Z1388 91),Z5622,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2245,Z6392,Z2245,Z2245⟩,⟨Z3470,(R Z7051 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5083 u20 20) u84 84),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z5766,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2570,Z6600,Z2570,Z2570⟩,⟨Z3733,Z7269,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4186 u20 20) u84 84) u127 127),(R Z7768 u116 116),(R u65 Z63 65)⟩,⟨Z1050,Z5255,Z1050,Z1050⟩,⟨Z1874,Z6032,Z1874,Z1874⟩,⟨Z2878,(R Z6777 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z322 71),(R Z4633 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1228,Z5512,Z1228,Z1228⟩,⟨(R u57 Z2089 57),Z6232,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3231,Z6892,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z547 12),Z4983,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1447,(R (R Z5649 u117 117) u127 127),Z1447,Z1447⟩,⟨(R u112 Z2280 112),(R Z6442 u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3530,(R Z7076 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5121 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1741,(R (R Z5813 u117 117) u127 127),Z1741,Z1741⟩,⟨Z2619,(R Z6646 u116 116),Z2619,Z2619⟩,⟨Z3793,(R Z7413 u80 80),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4372,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,Z5305,Z1105,Z1105⟩,⟨Z1931,Z6078,Z1931,Z1931⟩,⟨(R u121 Z2949 121),Z6810,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4732 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),Z5561,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6296 u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3328,(R Z6934 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u12 Z563 12),Z5019,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1577,Z5693,Z1577,Z1577⟩,⟨Z2347,Z6496,Z2347,Z2347⟩,⟨Z3608,Z7138,Z3608,Z3608⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1762,(R Z5858 u117 117),Z1762,Z1762⟩,⟨(R Z2664 u116 116),(R Z6712 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3858,Z7491,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4092,(R Z7616 u116 116),(R u65 Z19 65)⟩,⟨Z907,(R (R Z5184 u20 20) u84 84),Z907,Z907⟩,⟨Z1815,Z5968,Z1815,Z1815⟩,⟨(R Z2745 u61 61),Z6742,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z247,Z4480,Z247,Z247⟩,⟨(R u7 Z1145 7),Z5364,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6138,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3018,(R Z6846 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),Z4931,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1372 91),Z5602,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2225,Z6352,Z2225,Z2225⟩,⟨Z3424,Z7018,Z3424,Z3424⟩⟩,⟨⟨Z641,(R (R Z5062 u20 20) u84 84),Z641,Z641⟩,⟨Z1637,Z5741,Z1637,Z1637⟩,⟨Z2507,(R Z6562 u116 116),Z2507,Z2507⟩,⟨Z3670,Z7205,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4150 u20 20) u84 84),(R Z7728 u116 116),Z35⟩,⟨(R u91 Z961 91),(R Z5231 u117 117),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1846,Z6004,Z1846,Z1846⟩,⟨Z2840,Z6761,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z304 7),Z4566,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1197,Z5403,Z1197,Z1197⟩,⟨(R u104 Z2068 104),Z6194,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6878,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z487 u76 76),Z4950,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u91 Z1392 91),Z5629,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u12 Z2252 12),Z6404,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3488,Z7058,Z3488,Z3488⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z5087 u20 20) u84 84) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1701 65),(R Z5784 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6608,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3750,(R Z7276 u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4201,(R Z7792 u116 116),(R u65 Z67 65)⟩,⟨(R Z1073 u117 117),Z5263,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1888,Z6046,Z1888,Z1888⟩,⟨(R u104 Z2907 104),(R Z6785 u80 80),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4648 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1232,(R Z5517 u117 117),Z1232,Z1232⟩,⟨(R u121 Z2117 121),Z6248,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6897,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4990 u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5660,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2310,Z6456,Z2310,Z2310⟩,⟨Z3546,Z7088,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5125 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1749,(R Z5828 u117 117),Z1749,Z1749⟩,⟨Z2635,Z6660,Z2635,Z2635⟩,⟨Z3805,(R (R Z7451 u80 80) u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4406 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1114,Z5310,Z1114,Z1114⟩,⟨(R u104 Z1951 104),(R Z6096 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2953 121),Z6818,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4910 u20 20) u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5572,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2171,(R Z6308 u80 80),Z2171,Z2171⟩,⟨Z3355,(R Z6942 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z599,Z5031,Z599,Z599⟩,⟨Z1581,(R Z5697 u127 127),Z1581,Z1581⟩,⟨Z2415,Z6506,Z2415,Z2415⟩,⟨Z3613,Z7152,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5154 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,(R Z5862 u127 127),Z1770,Z1770⟩,⟨Z2669,Z6717,Z2669,Z2669⟩,⟨Z3863,(R Z7520 u116 116),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4113,Z7639,(R u65 Z23 65)⟩,⟨(R Z911 u84 84),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1820,Z5976,Z1820,Z1820⟩,⟨(R u126 Z2815 126),Z6748,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z270,Z4506,Z270,Z270⟩,⟨(R u71 Z1158 71),Z5371,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),Z6160,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),(R Z6854 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z452 12),Z4935,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u91 Z1376 91),Z5608,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2236,Z6362,Z2236,Z2236⟩,⟨Z3430,(R Z7038 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z649,(R (R Z5067 u20 20) u84 84),Z649,Z649⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5749 u117 117) u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u57 Z2518 57),Z6572,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3677,Z7241,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4171 u20 20) u84 84),Z7744,(R u1 Z39 1)⟩,⟨Z1025,Z5241,Z1025,Z1025⟩,⟨Z1853,Z6016,Z1853,Z1853⟩,⟨Z2857,Z6765,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z314 7),Z4602,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1206,(R Z5411 u127 127),Z1206,Z1206⟩,⟨(R u104 Z2072 104),Z6204,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6884,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z491,Z4971,Z491,Z491⟩,⟨Z1407,Z5640,Z1407,Z1407⟩,⟨(R u12 Z2262 12),Z6416,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3503,Z7064,Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z5111 u20 20) u84 84) u117 117),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1723,(R Z5788 u127 127),Z1723,Z1723⟩,⟨Z2596,Z6620,Z2596,Z2596⟩,⟨Z3763,(R Z7299 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4248,(R Z7815 u116 116),(R u65 Z71 65)⟩,⟨Z1077,Z5279,Z1077,Z1077⟩,⟨Z1897,Z6058,Z1897,Z1897⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6790 u80 80),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4706 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),Z5527,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2125 121),Z6264,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,(R Z6902 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z555 12),Z4997,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1497 u94 94),Z5667,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6468,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3563,Z7108,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5132 u20 20) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,(R Z5833 u117 117),Z1754,Z1754⟩,⟨Z2656,Z6672,Z2656,Z2656⟩,⟨Z3821,(R (R Z7466 u80 80) u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4422,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1123 u94 94),Z5340,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z1962 104),Z6106,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z2957 121),Z6825,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R (R Z4915 u20 20) u84 84),Z387,Z387⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5580 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2186,(R Z6318 u80 80),Z2186,Z2186⟩,⟨Z3373,Z6976,Z3373,Z3373⟩⟩,⟨⟨Z609,Z5045,Z609,Z609⟩,⟨(R u91 Z1590 91),(R (R Z5704 u117 117) u127 127),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2426 u48 48),Z6518,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3641,Z7160,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5163 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1789,(R Z5867 u127 127),Z1789,Z1789⟩,⟨Z2677,Z6725,Z2677,Z2677⟩,⟨Z3881,Z7568,Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39631 ok39631)
