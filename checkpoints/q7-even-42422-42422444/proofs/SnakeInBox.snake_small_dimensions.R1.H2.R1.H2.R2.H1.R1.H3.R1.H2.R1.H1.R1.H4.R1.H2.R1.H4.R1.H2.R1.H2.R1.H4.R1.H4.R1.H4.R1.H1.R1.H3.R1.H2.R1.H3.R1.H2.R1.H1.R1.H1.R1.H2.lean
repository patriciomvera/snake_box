import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s12390 : Store4 := (node (node (node (node (node (node (lf 188423) (lf 4563664922) (lf 188423) (lf 188423)) (lf 6913040483) (lf 963870381587218460) (lf 126450682888250)) (node (node (lf 58827831877675) (lf 891813885987291192) (lf 58827831877675) (lf 58827831877675)) (lf 2056411) (lf 100064014286888) (lf 117656200593480)) (node (lf 136351858475188) (lf 3195211) (lf 1026926274868150316) (lf 1117019159881777254)) (node (lf 14430150867) (lf 98960878764043) (lf 8412697181293080428596) (lf 101158828064788))) (node (node (node (lf 46732801187861) (lf 828753594659684388) (lf 46732801187861) (lf 46732801187861)) (lf 1892581) (lf 1026937269984591900) (lf 136347495776314)) (node (lf 1369121227842879528) (lf 3244301) (lf 112155286896680) (lf 9150611993433217990732)) (node (lf 1581246) (lf 3359067) (lf 1026943867054456876) (lf 101158828015628)) (node (lf 122610110881991) (lf 123151745351687) (lf 1116991672091082804) (lf 104457765683220))) (node (node (node (lf 1261056277933719572) (lf 118753161936932) (lf 1261056277933719572) (lf 1261056277933719572)) (lf 974947) (lf 125352782102556) (lf 954868682575216704)) (node (lf 93696104730989123407855654) (lf 3162407) (lf 1035945568885194792) (lf 1117009263874359380)) (node (lf 15436792007) (lf 3457387) (lf 864790089333997620) (lf 108856348983308)) (node (lf 6510288969) (lf 1117018059967332363) (lf 1026920777310076982) (lf 891813885987192852))) (node (node (node (lf 6509830173) (lf 7969885243834116915238) (lf 6509830173) (lf 6509830173)) (lf 8523817079) (lf 954862082686615592) (lf 1026926276613275712)) (node (lf 8120639543) (lf 3473717) (lf 98960878764076) (lf 1026940570264436826)) (node (lf 5436465227) (lf 3892543499) (lf 98964502806580) (lf 104457765732364)) (node (lf 69825498701911) (lf 125351036780572) (lf 9150620988537844842550) (lf 82466593652758)))) (node (node (node (node (lf 221195) (lf 101158828146720) (lf 221195) (lf 221195)) (lf 195719848542276) (lf 4832313372) (lf 1008922871206674490)) (node (node (lf 26941055082509) (lf 7969885253729721565240) (lf 26941055082509) (lf 26941055082509)) (lf 8523735103) (lf 8456192040) (lf 1035953265466703944)) (node (lf 1414162721943142426) (lf 3211601) (lf 125351037042732) (lf 16441966612)) (node (lf 48933972254741) (lf 1026919677798285323) (lf 8412724202890844700724) (lf 5368922132))) (node (node (node (lf 14362787991) (lf 101158828245028) (lf 14362787991) (lf 14362787991)) (lf 16644882660) (lf 116556688949276) (lf 1026926274868215872)) (node (lf 3959873587) (lf 3211535) (lf 125351037042728) (lf 1117004866230616140)) (node (lf 5033746499) (lf 3277151) (lf 125352782102572) (lf 111055640625164)) (node (lf 122609976533143) (lf 112157300195339) (lf 100064014319670) (lf 91262686642196))) (node (node (node (lf 18143888236557) (lf 828753595465138214) (lf 18143888236557) (lf 18143888236557)) (lf 811059) (lf 98959536521256) (lf 9150548936441364922432)) (node (lf 105015777091735) (lf 3408169) (lf 119855223881768) (lf 981902374967394390)) (node (lf 48933703852101) (lf 3482023) (lf 8265006135112823734324) (lf 104457765650444)) (node (lf 136904298930391) (lf 126452293746699) (lf 954863185017077814) (lf 104458973855764))) (node (node (node (lf 55528894308389) (lf 118753161773098) (lf 55528894308389) (lf 55528894308389)) (lf 8523800663) (lf 1035926877187244072) (lf 1116998268758081600)) (node (lf 3825639465) (lf 3359035) (lf 98964502642732) (lf 119855224012890)) (node (lf 5302214727) (lf 8455946251) (lf 8043735278220454035508) (lf 118753161773068)) (node (lf 123160269373654) (lf 125351036813340) (lf 105557948629050) (lf 82468741185558)))) (node (node (node (node (lf 1206988891270258698) (lf 108856349163552) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 134156258156770) (lf 1116998268757737500) (lf 119855223881786)) (node (node (lf 3288719403) (lf 891817184522174526) (lf 3288719403) (lf 3288719403)) (lf 1040449) (lf 963875879145439272) (lf 136347495776328)) (node (lf 69823216705591) (lf 3391829) (lf 112157300195372) (lf 138001057775658)) (node (lf 1531272257522401300) (lf 116553870163979) (lf 1008905281033994292) (lf 4563664916))) (node (node (node (lf 5972877333) (lf 101159633616932) (lf 5972877333) (lf 5972877333)) (lf 1630361895557480490) (lf 117656200593436) (lf 105561572573248)) (node (lf 1387139475112869908) (lf 3326223) (lf 954875276826345512) (lf 8412724220483030745172)) (node (lf 55531042086981) (lf 3391845) (lf 136347898544172) (lf 130849265844236)) (node (lf 5973401685) (lf 981902372551442443) (lf 8265006136212335362102) (lf 891803990382395412))) (node (node (node (lf 1279039888305635340) (lf 7969822193439333613606) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 2023603) (lf 116553870049320) (lf 981890278997311552)) (node (lf 1515577) (lf 3457325) (lf 1117018059967332392) (lf 9150621006130030886998)) (node (lf 1671371) (lf 3449251) (lf 864790092957876276) (lf 101158828146700)) (node (lf 1558297154224275482) (lf 98959536488476) (lf 9150548930943806783542) (lf 747680004065984534))) (node (node (node (lf 88859811084653856798556166) (lf 104458168549424) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7986667575) (lf 100060390408232) (lf 112158642372680)) (node (lf 66524816023593) (lf 3350935) (lf 100064014286892) (lf 123153758896224)) (node (lf 12396644407632502292552) (lf 4832165899) (lf 954862084163272756) (lf 104458168549388)) (node (lf 14967062742) (lf 981883680853491740) (lf 1035933474257109050) (lf 828744800177422358)))) (node (node (node (node (lf 1812111379) (lf 891813885987192864) (lf 1812111379) (lf 1812111379)) (lf 15504007367) (lf 8456306716) (lf 123153758814266)) (node (node (lf 7449468967) (lf 7969885257028256448574) (lf 7449468967) (lf 7449468967)) (lf 3318163) (lf 1035933474257109032) (lf 954875279644983372)) (node (lf 1564854) (lf 3539285) (lf 1117010363385823276) (lf 2416082956)) (node (lf 1761367) (lf 1026926274868150283) (lf 1035926877456089140) (lf 91262015537172))) (node (node (node (lf 5972959253) (lf 104458168549412) (lf 5972959253) (lf 5972959253)) (lf 15906676941) (lf 1035951066443415580) (lf 8265096213702441074752)) (node (lf 134152768102578) (lf 3277083) (lf 1026937269984591912) (lf 9150611997831264501844)) (node (lf 98531217785703672605851654) (lf 3539301) (lf 8412535051706494795828) (lf 855766396733407244)) (node (lf 8120901719) (lf 1035947767908483083) (lf 9150449851752004452406) (lf 104457765781524))) (node (node (node (lf 6375612447) (lf 7305766428382346068006) (lf 6375612447) (lf 6375612447)) (lf 2040053) (lf 8456077352) (lf 1008911878103760960)) (node (lf 4362543159) (lf 3244337) (lf 8456585256) (lf 1117010363788755030)) (node (lf 42336231399437) (lf 3219847) (lf 1026919677798449204) (lf 130849265975308)) (node (lf 137453652033738) (lf 116553870016540) (lf 9150566945342316298294) (lf 855766396733521942))) (node (node (node (lf 26940786663461) (lf 855785088834060344) (lf 26940786663461) (lf 26940786663461)) (lf 2039929) (lf 981884780365135912) (lf 116556688949320)) (node (lf 136901614297269) (lf 3162439) (lf 8456192044) (lf 1117018059967381604)) (node (lf 1728595) (lf 105557411594251) (lf 8486466143189543338036) (lf 999903577189629964)) (node (lf 15101313240) (lf 98964502642716) (lf 116553870278714) (lf 7969849206241004863510))))) (node (node (node (node (node (lf 319495) (lf 108856349032474) (lf 319495) (lf 319495)) (lf 7181475939) (lf 1008906378532012060) (lf 136347495497786)) (node (node (lf 26941055131685) (lf 101160439021624) (lf 26941055131685) (lf 26941055131685)) (lf 2056429) (lf 4832313384) (lf 119855223881800)) (node (lf 136352328261814) (lf 3375437) (lf 105560230330412) (lf 136347898544234)) (node (lf 14698586323) (lf 954862082686615563) (lf 981883681927544884) (lf 104457765601300))) (node (node (node (lf 5838921751) (lf 101158828195876) (lf 5838921751) (lf 5838921751)) (lf 16711999717) (lf 1035944469373550620) (lf 136347898544186)) (node (lf 1369129474381430824) (lf 3260685) (lf 116553870278696) (lf 1026932873683042380)) (node (lf 1581240) (lf 3440987) (lf 1117015860944044076) (lf 104457765552140)) (node (lf 122610110881943) (lf 126450682888203) (lf 954863182198292534) (lf 4563697684))) (node (node (node (lf 50031738724379) (lf 972886377069330468) (lf 50031738724379) (lf 50031738724379)) (lf 974931) (lf 1117019159478976540) (lf 8265105220901695832128)) (node (lf 93696104730989123407855638) (lf 3211559) (lf 117654858416168) (lf 1117009264277127252)) (node (lf 44535120453701) (lf 3506539) (lf 7822284277342989189172) (lf 5368922124)) (node (lf 8120901705) (lf 125352782102539) (lf 100064014434358) (lf 101160438923284))) (node (node (node (lf 2617548835) (lf 972868784883367974) (lf 2617548835) (lf 2617548835)) (lf 8121147495) (lf 963869282075574312) (lf 1035933474525855808)) (node (lf 35737953542185) (lf 3506485) (lf 954862082686615596) (lf 9150621008329054142554)) (node (lf 5436465223) (lf 105557411463179) (lf 7822338320538517733428) (lf 118753161723916)) (node (lf 69825364451415) (lf 8456044572) (lf 1116992771199942710) (lf 855766396733620246)))) (node (node (node (node (lf 352267) (lf 828753594659684384) (lf 352267) (lf 352267)) (lf 195719848542244) (lf 136347495383068) (lf 116556688949306)) (node (node (lf 1351106279510458404) (lf 972878680488017976) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 8523604031) (lf 105557948629032) (lf 1117018059967332424)) (node (lf 35738356244535) (lf 3244369) (lf 136347495497772) (lf 16844619796)) (node (lf 1531272257522516036) (lf 98963160465419) (lf 8486511179185817124916) (lf 2416181268))) (node (node (node (lf 14362787991) (lf 104457765781540) (lf 14362787991) (lf 14362787991)) (lf 61030076604459) (lf 981902372551442460) (lf 1035933474257174592)) (node (lf 12282405043) (lf 3244303) (lf 126450682888232) (lf 8043744303011894837332)) (node (lf 46734412161093) (lf 3342687) (lf 1117019159478976556) (lf 5368872972)) (node (lf 1777753) (lf 981901273039798283) (lf 864791188845625398) (lf 828753594659684372))) (node (node (node (lf 15944730714125) (lf 7305739406784581795878) (lf 15944730714125) (lf 15944730714125)) (lf 679987) (lf 100059182366760) (lf 963875881829974080)) (node (lf 101717107859607) (lf 3457321) (lf 1026943867054456872) (lf 8486511197877514797142)) (node (lf 1477229061188665412) (lf 3359091) (lf 8412580087702768582708) (lf 4563664908)) (node (lf 136904298930389) (lf 136347495776267) (lf 8043744286519220420662) (lf 972881979022753812))) (node (node (node (lf 55528894341157) (lf 855785088431358000) (lf 55528894341157) (lf 55528894341157)) (lf 8523800631) (lf 1116991671687872552) (lf 105561572851776)) (node (lf 66524279119913) (lf 3391803) (lf 100059450884140) (lf 1117012562812010586)) (node (lf 7449731147) (lf 2953117707) (lf 8265096207105371308084) (lf 855785088431357964)) (node (lf 123160269373654) (lf 136347495268380) (lf 954868679756480570) (lf 972859988790083606)))) (node (node (node (node (lf 1207006483456303114) (lf 5369102368) (lf 1207006483456303114) (lf 1207006483456303114)) (lf 1892455) (lf 105561572507676) (lf 1026943867054456890)) (node (node (lf 3288719399) (lf 104458973904958) (lf 3288719399) (lf 3288719399)) (lf 991329) (lf 981890277923356712) (lf 8456585288)) (node (lf 12886466742) (lf 3424597) (lf 112158642372652) (lf 82464848642060)) (node (lf 134154915848402) (lf 119852807700491) (lf 1026919678201331764) (lf 108856349032468))) (node (node (node (lf 3825475607) (lf 101160438923300) (lf 3825475607) (lf 3825475607)) (lf 13355938164155175485482) (lf 1008926169741606940) (lf 9150503900445091135552)) (node (lf 11363446580124630417428) (lf 3408153) (lf 1026932871938015272) (lf 8486511196778003169364)) (node (lf 11953868503918762827842) (lf 3424613) (lf 7084369478396991160372) (lf 82465788182540)) (node (lf 6510288983) (lf 1008923970718318603) (lf 8412580088802280210486) (lf 91264834125844))) (node (node (node (lf 1279038238836817932) (lf 8191183122324250886182) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 2056419) (lf 117653515894824) (lf 9150566950839874437184)) (node (lf 31339772813353) (lf 3506477) (lf 125352782102568) (lf 1035945570495938646)) (node (lf 1679437) (lf 3473785) (lf 918833285130944564) (lf 104457765683212)) (node (lf 1558297154224209946) (lf 100059182333980) (lf 963870384271835190) (lf 855766396733489174))) (node (node (node (lf 1884327) (lf 891817184522125360) (lf 1884327) (lf 1884327)) (lf 16712130791) (lf 918834384642424872) (lf 1035944469373550664)) (node (lf 8120705081) (lf 3547567) (lf 105557411708972) (lf 1117015861346893920)) (node (lf 1513254010252525640) (lf 125351036780555) (lf 9150539922645040398388) (lf 891817184522125324)) (node (lf 1843297) (lf 1026919677798285340) (lf 105560230330426) (lf 855766397136388118)))) (node (node (node (node (lf 3557007381) (lf 101160438923296) (lf 3557007381) (lf 3557007381)) (lf 16040911047) (lf 954875276826345500) (lf 1117018059967332410)) (node (node (lf 7449600047) (lf 972881979022901310) (lf 7449600047) (lf 7449600047)) (lf 3514795) (lf 105560230330408) (lf 963882478899740748)) (node (lf 1581121) (lf 3359063) (lf 117656200593452) (lf 91262015406092)) (node (lf 52232641372183) (lf 1116998268757737483) (lf 9150620987438333214772) (lf 2818867220))) (node (node (node (lf 5973155873) (lf 891817184522125348) (lf 5973155873) (lf 5973155873)) (lf 1957999) (lf 1117015860944044060) (lf 8412670166292385923136)) (node (lf 16376045746) (lf 3440925) (lf 1035944469373550632) (lf 1026937271729553492)) (node (lf 98531217821735768159698950) (lf 3359079) (lf 1008905279020417076) (lf 101158828064780)) (node (lf 6510288981) (lf 1035951066443415563) (lf 864791192469504054) (lf 118753161773076))) (node (node (node (lf 4228112411) (lf 855775194034716710) (lf 4228112411) (lf 4228112411)) (lf 2007269) (lf 819754091852234792) (lf 8486529200181396406336)) (node (lf 66524816023607) (lf 3375413) (lf 136347898544168) (lf 8412724223781565628506)) (node (lf 44535388872717) (lf 3416479) (lf 1035926877187407924) (lf 828753594659684364)) (node (lf 1826911) (lf 117653515862044) (lf 981884782781349942) (lf 972859988789985302))) (node (node (node (lf 10920724719606218145828) (lf 7305766438277950718008) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1693419988264353848) (lf 1008906378532012072) (lf 1026938369496236104)) (node (lf 136902151184567) (lf 3211591) (lf 105557948629036) (lf 125352782151780)) (node (lf 5839167571) (lf 112155286667275) (lf 963869283418030132) (lf 82465788182548)) (node (lf 1843422) (lf 100059450884124) (lf 117653516124218) (lf 8191327228716233981974))))) (node (node (node (node (node (lf 581639) (lf 5368971290) (lf 581639) (lf 581639)) (lf 7181492323) (lf 100064014286876) (lf 8456306746)) (node (node (lf 26941055131661) (lf 972878680487919672) (lf 26941055131661) (lf 26941055131661)) (lf 2007277) (lf 117653516009512) (lf 1035951066443415624)) (node (lf 1414164371814629418) (lf 3490125) (lf 1116998268757737516) (lf 16441835532)) (node (lf 14698602707) (lf 963869282075574283) (lf 9150566944242804670516) (lf 4563615764))) (node (node (node (lf 1491095) (lf 104457765732388) (lf 1491095) (lf 1491095)) (lf 2040039) (lf 116555346771996) (lf 963875879145504832)) (node (lf 3691421747) (lf 3326221) (lf 117653516124200) (lf 9150621000632472748108)) (node (lf 4765294659) (lf 3473755) (lf 123153758814252) (lf 4563566604)) (node (lf 119311441649815) (lf 1026932871938015243) (lf 1008906378532044854) (lf 5369004052))) (node (node (node (lf 85232590831888008332066826) (lf 828753594659717158) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 974899) (lf 136347495776284) (lf 8412679173491640680512)) (node (lf 101717107957911) (lf 3227943) (lf 117656200593448) (lf 8265123247394833252438)) (node (lf 48933166964805) (lf 3539307) (lf 7896071253637961613364) (lf 3221487628)) (node (lf 123709622509781) (lf 126450951569419) (lf 8043735279319965663286) (lf 104458168549396))) (node (node (node (lf 29140078370853) (lf 101158828245034) (lf 29140078370853) (lf 29140078370853)) (lf 8121147479) (lf 1008905279020367912) (lf 9150620994035402981440)) (node (lf 4362543157) (lf 3522869) (lf 1008905279020367916) (lf 1035947769519194202)) (node (lf 6376005711) (lf 116553869918219) (lf 9150503893848021368884) (lf 101158828245004)) (node (lf 105784551419033653416149022) (lf 98959536521244) (lf 100064014712886) (lf 82467935879190)))) (node (node (node (node (lf 614411) (lf 104457765781536) (lf 614411) (lf 614411)) (lf 1603336999258325028) (lf 8456192028) (lf 1008923970718318650)) (node (node (lf 1351106279510458380) (lf 999900278654894136) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 1040505) (lf 918839882200645672) (lf 125352782102600)) (node (lf 69823350956091) (lf 3342673) (lf 8456306732) (lf 138003205521428)) (node (lf 1531272257522515988) (lf 1116991671687872523) (lf 1008905279691817012) (lf 101158828113940))) (node (node (node (lf 2214780949) (lf 118753161773092) (lf 2214780949) (lf 2214780949)) (lf 1630363545429098538) (lf 1008923970718318620) (lf 105560230395968)) (node (lf 1482805) (lf 3260687) (lf 136347495497768) (lf 8486466160781729382484)) (node (lf 55530505183301) (lf 3514795) (lf 136347495776300) (lf 118753161543692)) (node (lf 53332287348821) (lf 1035944469373550603) (lf 7822284278442500816950) (lf 855775192826560532))) (node (node (node (lf 18143888187405) (lf 7453313359374526644262) (lf 18143888187405) (lf 18143888187405)) (lf 1666396739890462770) (lf 105557411594280) (lf 8265123235300205346880)) (node (lf 7010591510958326464662) (lf 3522857) (lf 1117015860944044072) (lf 8486529212276024311894)) (node (lf 99739700883462732043010058) (lf 3252619) (lf 8486367063997741006900) (lf 108856349032460)) (node (lf 1794139) (lf 136347898544139) (lf 8265105215404137693238) (lf 118753161936916))) (node (node (node (lf 56628540153895) (lf 101160438923312) (lf 56628540153895) (lf 56628540153895)) (lf 7986798679) (lf 98964502642728) (lf 1116998269160849472)) (node (lf 8120639541) (lf 3440955) (lf 864791188308672556) (lf 9150621011627589025888)) (node (lf 6375989319) (lf 98959536488459) (lf 8412670159695316156468) (lf 101160438923276)) (node (lf 15034212570) (lf 8456077340) (lf 1008911876090232890) (lf 7010591492808599076886)))) (node (node (node (node (lf 1207006484530044938) (lf 118753161773088) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 61029808136231) (lf 116553870278684) (lf 1035951066443415610)) (node (node (lf 4228259887) (lf 972881979022803006) (lf 4228259887) (lf 4228259887)) (lf 991297) (lf 1008911876090232872) (lf 136347898544200)) (node (lf 12886466742) (lf 3473749) (lf 1008922871206674476) (lf 1744994316)) (node (lf 16376307922) (lf 136347495383051) (lf 9150611980239078457396) (lf 5368971284))) (node (node (node (lf 5972959255) (lf 972878680487821348) (lf 5972959255) (lf 5972959255)) (lf 1941733) (lf 1026940568519524380) (lf 918839885556187200)) (node (lf 1387137825643986964) (lf 3490073) (lf 963886874261880872) (lf 9150593983432754987092)) (node (lf 56630687899719) (lf 3457381) (lf 7896026217641687826484) (lf 82466190835724)) (node (lf 66526426882121) (lf 117656200593419) (lf 8486367065097252634678) (lf 972868784883023892))) (node (node (node (lf 2214846491) (lf 8781478932684030279718) (lf 2214846491) (lf 2214846491)) (lf 2056403) (lf 123151745122344) (lf 981890280339488832)) (node (lf 3825655861) (lf 3522861) (lf 1117019159478976552) (lf 1117010363385987158)) (node (lf 44535388921925) (lf 3539321) (lf 954862082686779444) (lf 111055640756236)) (node (lf 1558295504352788506) (lf 3892641820) (lf 8265123229802647207990) (lf 82466190950422))) (node (node (node (lf 15436529831) (lf 104458973855792) (lf 15436529831) (lf 15436529831)) (lf 16712130775) (lf 954863182198259752) (lf 116555346772040)) (node (lf 8120639529) (lf 3195205) (lf 126450682773548) (lf 9150621013826612281444)) (node (lf 1513262256791076940) (lf 8456044555) (lf 954862085505450036) (lf 104458973855756)) (node (lf 53332689952801) (lf 1035926877187244060) (lf 1116998268757737530) (lf 7305766419586253045782)))) (node (node (node (node (lf 5704491029) (lf 972881979022753824) (lf 5704491029) (lf 5704491029)) (lf 16577781959) (lf 1117004865827602460) (lf 125352782102586)) (node (lf 35737416605737) (lf 3178765) (lf 1116998268757737512) (lf 9150593979034708475980)) (node (lf 35738356162593) (lf 3408215) (lf 1117012562409111596) (lf 2818736140)) (node (lf 103367511432038939215151174) (lf 105561572507659) (lf 1116991671688314932) (lf 3221520404))) (node (node (node (lf 10330573028833030750228) (lf 104458973855780) (lf 10330573028833030750228) (lf 10330573028833030750228)) (lf 69826438324327) (lf 123153758814236) (lf 8486457142587358347328)) (node (lf 16376070325) (lf 3490077) (lf 116556688949288) (lf 9150621005030519259220)) (node (lf 1753287) (lf 3359083) (lf 1116991671687921716) (lf 104457765601292)) (node (lf 5973385289) (lf 1117015860944044043) (lf 954863182198407222) (lf 855785088431357972))) (node (node (node (lf 6375596055) (lf 7969849215037097885734) (lf 6375596055) (lf 6375596055)) (lf 2007253) (lf 864790088797028392) (lf 1026926275271098432)) (node (lf 3825655849) (lf 3391797) (lf 819754091852234796) (lf 1008926171754922074)) (node (lf 1495237412451287052) (lf 3383707) (lf 98963160629300) (lf 855775192826560524)) (node (lf 53332690034775) (lf 119852807553052) (lf 9150611981338590085174) (lf 6789149499130388987926))) (node (node (node (lf 1333096278779019300) (lf 855785089639366712) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 16711884985) (lf 1026920777309929512) (lf 1035945568885194824)) (node (lf 136902151184565) (lf 3227975) (lf 918839882200645676) (lf 1117018060370149476)) (node (lf 6107603027) (lf 125351036813323) (lf 9150548929844295155764) (lf 855766396733407252)) (node (lf 15101313240) (lf 864791188308672540) (lf 123151745351738) (lf 101158828113946))))) (node (node (node (node (node (lf 106507) (lf 828753594659684378) (lf 106507) (lf 106507)) (lf 1876069) (lf 105557411708956) (lf 1008918473160097850)) (node (node (lf 24741897609229) (lf 891813886658396216) (lf 24741897609229) (lf 24741897609229)) (lf 16779215084) (lf 123151745237032) (lf 123153758814280)) (node (lf 1414164371814629402) (lf 3178833) (lf 105561572507692) (lf 16844488716)) (node (lf 1744981) (lf 981883680853491723) (lf 981883683269722164) (lf 108856348983316))) (node (node (node (lf 1753239) (lf 118753161723940) (lf 1753239) (lf 1753239)) (lf 2040037) (lf 1117009263874179100) (lf 1008911876090298432)) (node (lf 3959857203) (lf 3162383) (lf 123151745351720) (lf 112158642618444)) (node (lf 5033730115) (lf 3539291) (lf 1117018059967332396) (lf 108856348934156)) (node (lf 118211661586583) (lf 1035940071326973963) (lf 1116992771199549494) (lf 118753161674772))) (node (node (node (lf 18143888236565) (lf 828753594659766310) (lf 18143888236565) (lf 18143888236565)) (lf 811091) (lf 136347898544156) (lf 8486466149786613104704)) (node (lf 105015777091751) (lf 3309863) (lf 1117012562409111592) (lf 8412697199984778100822)) (node (lf 48933703852103) (lf 3285391) (lf 8043645206227906461748) (lf 101158828113932)) (node (lf 136903762043093) (lf 1117019159478976523) (lf 8265096208204882935862) (lf 891817184522125332))) (node (node (node (lf 55528357437477) (lf 104457765781546) (lf 55528357437477) (lf 55528357437477)) (lf 8121147447) (lf 1026919677798285352) (lf 1035933475868033088)) (node (lf 66524816023605) (lf 3359031) (lf 1116991671687872556) (lf 1117012562409242714)) (node (lf 7449747535) (lf 136347495137287) (lf 918833288486420532) (lf 104457765781516)) (node (lf 123710025195735) (lf 116553870049308) (lf 1116992771602710582) (lf 891795194289455126)))) (node (node (node (node (lf 42334217805837) (lf 4563796000) (lf 42334217805837) (lf 42334217805837)) (lf 195719848296484) (lf 981890277923356700) (lf 1117012562409111610)) (node (node (lf 1351104630041640972) (lf 8781623057767711047736) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1040481) (lf 954868679756480552) (lf 126452293746760)) (node (lf 69823350956087) (lf 3375445) (lf 1035940071326973996) (lf 138001057775652)) (node (lf 1531270608053633044) (lf 98964502642699) (lf 9150593965840568942644) (lf 104457765650452))) (node (node (node (lf 3825393685) (lf 855785088431357988) (lf 3825393685) (lf 3825393685)) (lf 1630363545428901930) (lf 1035945568885194780) (lf 1116998268757803072)) (node (lf 1387139475112869924) (lf 3293455) (lf 8456306728) (lf 981901275455766612)) (node (lf 55531042054213) (lf 3375461) (lf 8456585260) (lf 122052099080204)) (node (lf 48934106603593) (lf 116556688949259) (lf 7896071254737473241142) (lf 91264028819476))) (node (node (node (lf 1279039888305635348) (lf 828753596270444582) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 2007251) (lf 4832198696) (lf 8412697187890150195264)) (node (lf 9076653869361651826838) (lf 3375405) (lf 123153758814248) (lf 1035945569153761366)) (node (lf 14631403723) (lf 3408249) (lf 9150449850652492824628) (lf 5368971276)) (node (lf 1558297154224275530) (lf 2953117724) (lf 8486466144289054965814) (lf 999917870841004052))) (node (node (node (lf 88858040197222780681601030) (lf 972878680487821360) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7986798647) (lf 864791188308672552) (lf 1117004865827602504)) (node (lf 4362543145) (lf 3522875) (lf 1026920777309929516) (lf 1117015860944126048)) (node (lf 53331750395977) (lf 105557411561483) (lf 8486457135990288580660) (lf 972878680487821324)) (node (lf 15034212566) (lf 98960878764060) (lf 1026926274868150330) (lf 7305739397988488773654)))) (node (node (node (node (lf 9961593105864873558022) (lf 855785088431357984) (lf 9961593105864873558022) (lf 9961593105864873558022)) (lf 13208400242012121219110) (lf 126450682888220) (lf 1117015860944044090)) (node (node (lf 7449485359) (lf 891817185193279550) (lf 7449485359) (lf 7449485359)) (lf 794689) (lf 1026926274868150312) (lf 9150539935839179931724)) (node (lf 1573055) (lf 3490133) (lf 116556688949292) (lf 2147647500)) (node (lf 16376332501) (lf 8456192011) (lf 1026919679543509044) (lf 118753161642004))) (node (node (node (lf 3825475605) (lf 999900278654697508) (lf 3825475605) (lf 3825475605)) (lf 1941709) (lf 119855223881756) (lf 7896161332227578953792)) (node (lf 1387139475112755220) (lf 3522841) (lf 1008922871206674472) (lf 1008922873220038740)) (node (lf 98530627489893313900199942) (lf 3506533) (lf 8043600170231632674868) (lf 82466593488908)) (node (lf 5973401673) (lf 1008926169741606923) (lf 864791191127326774) (lf 3221569556))) (node (node (node (lf 2214846487) (lf 855775193229410342) (lf 2214846487) (lf 2214846487)) (lf 9224480056518695862450) (lf 136347495268392) (lf 9150593972437638709312)) (node (lf 35737953558569) (lf 3178801) (lf 136347495776296) (lf 117656200757334)) (node (lf 44535388921869) (lf 3187075) (lf 963869282075738164) (lf 118753161674764)) (node (lf 137453853434066) (lf 4832165916) (lf 8412697182392592056374) (lf 82466593603606))) (node (node (node (lf 15436529831) (lf 972881979022753840) (lf 15436529831) (lf 15436529831)) (lf 16712130743) (lf 963870381587218472) (lf 1117009263874179144)) (node (lf 106115288719541) (lf 3227973) (lf 136347495383084) (lf 1035953267077333092)) (node (lf 1513262256791076936) (lf 98959536521227) (lf 8043744285419708792884) (lf 972881979022753804)) (node (lf 53332287299617) (lf 1116991671687872540) (lf 105561572507706) (lf 855766397941694486)))) (node (node (node (node (lf 5704687637) (lf 999917870841004064) (lf 5704687637) (lf 5704687637)) (lf 15503777959) (lf 981901273039798300) (lf 1117019159478976570)) (node (lf 11215908654132681343016) (lf 3195149) (lf 105561572507688) (lf 1008918475173527628)) (node (lf 35737953509409) (lf 3424599) (lf 119855223881772) (lf 3221389324)) (node (lf 103367511432038939215151126) (lf 117653516124167) (lf 98964503085108) (lf 101158828146708))) (node (node (node (lf 1261056277933637652) (lf 972881979022753828) (lf 1261056277933637652) (lf 1261056277933637652)) (lf 1949932) (lf 1117018059967332380) (lf 9150539929242110165056)) (node (lf 1499191) (lf 3522845) (lf 1026938369496236072) (lf 1035944470984310868)) (node (lf 1884359) (lf 3441003) (lf 98964502691892) (lf 4563615756)) (node (lf 8120901717) (lf 1035953265466703883) (lf 963870381587365942) (lf 101159633616916))) (node (node (node (lf 4362346525) (lf 972868784883269670) (lf 4362346525) (lf 4362346525)) (lf 2007221) (lf 98960878764072) (lf 9150611986836148224064)) (node (lf 66524279136297) (lf 3424565) (lf 864790088797028396) (lf 9150612001129799385178)) (node (lf 1933517) (lf 98959536390155) (lf 1116991671688036404) (lf 101158828195852)) (node (lf 69825498701915) (lf 123151745089564) (lf 1026920779055136822) (lf 7010510428015306260502))) (node (node (node (lf 1333096279248805924) (lf 7969849224932702535736) (lf 1333096279248805924) (lf 1333096279248805924)) (lf 1121531563521802424) (lf 1116992771199516712) (lf 1117010363385823304)) (node (lf 105565532897460) (lf 3490121) (lf 954868679756480556) (lf 1117019159479009382)) (node (lf 6107619411) (lf 8456077323) (lf 963869284760207412) (lf 972859988789870612)) (node (lf 1843416) (lf 100060390408220) (lf 125351037042746) (lf 104457765650458))))))
set_option maxRecDepth 524288 in
private def p12390 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16742cf46b58c320a3430b44a1851a18fa1f9c28d0cc10fa614b828f0aa10f8635a828d0d6d0f3e146843c878f0a342c843a9851a15421b6c7970f050dae07988d0833f05ec0cf412782c2049a167c2cf000e00341b68755046a0daa167c36d059e0df60a9815086d70dac034806506f90dce004800b11610dae1b9806b06d50e96111822e86f701ac04742cf846a0b3c11b83a4859f08dc003800b06f601ac1d4808f059e22821c5c01f078d0dde0e5827e86db0ddc11a83890716228419f82f30406082c033836c80fb019c03e830305930cc4164415582620d0a0a6c131025e1282093c12702aa0532184c21b027d0bee17d830907ca01a41f4430980ca019c1f942fb879e0f8403583d085eb05240ad8163024a0c2446982fb05720bd41858133037605c2184c14902b606c40d98133061205c246dc04d002107a60be818a823b018c08e4195839a07a2009c04d002506060c08194849f093c0ca401581120052037c06300dd236617280b6900701ac05b874d915e083a08ec079023908e612d82388e831d04401804b0e991d0602680470e811d0e12d874291af01a4453420984020822459c069061f22cc18142c1803e22a41718317078d06b60bd81ad061e0b020d6c01f03590476049811c91ab069401348d3824a051409b409980c6026403848d181de0394235456d86760b6a210c2e506aa09ea106c20d0036007c210420d87e600742b640b3825e064418a8319066a0b9410682490165233e09788cd84060822465c12d04112326101820b116722cc19c48c7803a0f1a462c067041d230e0e4827491830c5c0c547818f1a1e040248720917f082c457c33505c1227e052889e9057029405847ff838a22e208cc11902411e5e04380830ecd1e0e3a9808510551d2603383ac8e8708d4143473d8406020411644b1838e22e21e4c0610f2d0f1e0bd81b10319067e1388023036200740cf830f03190f1605882e506310efe19a82088777019c18143ad8406082a1d3c3ad074e1e3c0258748875b0eb43ff427584ea09fa1dcc04d008e1d0a1d6c783009a1cf21d3c04700921c8a1d1c4b9096204b4251434384060832157c15702aa1c92151c2af0546004a195c1a102810c0e100820a835b05ec0d6818c83af0cac1974185830a075a117c30307920eec45783c706860ee4004800d039608bc1d64343850222bc1e38259001a001c1438235078a08dc1df8343074e0c140ae812d07450eee14783ba917b0a04143422f845e0fea459c2e5015d0c0e45783c711660eb412c800d001208bc1fd83b905020a1c1d188b3075a00340038237074e04ac0ae830306760f12459c193045e22ca123c31106620824123818a9177060c0ca48b98302064a167c33b059d22de18988a883a7077c0e948b3801200340bc8183116522d6004800d07f605f419182b503190c2617a8308845f08bc19248b383aa0ee2458c0a702112286006800b114122be14683c8845f0cf411783c5801a002c11a83bf078a22861018230845f0cf4006800b047e08ec11783c487f705f40ea435d853e0bea1acc15b00290d5e0b282a683ef07dc0b84351824a04da1a5c237050d0d260538104868f056c009434184fa040a199c259050d0cb60cc81e885ef093416d4251854e0fea067c125027103360668251019d047600182f6812b025408e406f800601ba00ac0070029011600480448273001409c4137800a04da09dc005027501c60018070829b00340a64013800e004a18fc351063d0bce1a88332854f0d5c15342ef85e60bba172c2f305c90b5617982d4859b0bcc16642bf85e60afa15bc2f3056d0c5e1968316860b0cb418242ff865a0bfa15ec32d05790cf61a48340866b0d2419a424d86ba093219dc35d06790cae1ae833a85e30bc4195430d85e20c32194c34706510bd61ac82f4849b0d2c126464d84ea228205dc25f0175075e14081d683b30a040ec421184b608420cbc25d032d064e12e8192832b09740ca40bd84be02f213fc25904fd101e17082d186920b4211cc239050d0fee18381748023001c0448010855b1b74148864c802f0ab400b434d87f6043c203430186b20c02158c2b1002d05de0fa8176854f0a9c00b42f7853201c208ec11d0145068e0d1802685bb0d3417b42a985ba229a12ac2a9002d05de00b817704aa0a9a456c2930d0d0d6e0bf81dd03a10bae1ad82ea91570c3417882a4884b006c00f842485970d2416546f18de21c0a188c35b062122a605380b0914f029c057459d851a1672378c2930de1229614a870291470fb414683ea820f029c0834669852a141a162c34d0589041e0578313020d0ba61ae82e885fb19a416bc28d0cd50a7e1ac829e858f0b5c050429d802e004c153835705390aae155801685730d3417e42af868e0ae2064c0c900490a66163801705320aba16bc01705ae0d5c153431386260ba2450c25d038e09fa16ec34f04db0d6c16e40b984be02e20cec26d026a067205cc0ab01710c8613b825901f609fa173c35d05cd0c4e1ae82da8187008c06142b586a20c4a14dc29b05690c6e1ae8320861f0c3c1ae831a913f006c05842df86a20b7a44ec17f03a10b0613881b30046067a0d7c1af04af05ec0c5421d81420b041ab82d6843304fc10c821d04ad0be617c825586ae0c1a127c255049e0a1a198c35b0661073e0ee817f039d) (ReplayFast.packedGroup 6 0x1cb2062c13d004a069c062821881471c94092814302c61e040028027033204dc15c82ab0143002438a409982c6050c06740978e2e049c394816301461c9415c814306160df40b940958e4e025c04a871b042a1c6404c82c505b2028438e4095812a0b6415c80a382c61c940a1812500e6084c09c40958e2e028c04a811b023e1c8c39080c706810b1e0e681f083cb06640e681e484ab1c7c10982550e3201e4039871a84ab1c5c27987190f02058c002871d0016020c163411d8e2e13cc08e8718843f050c1a84177806a1c5a0b0c0350e5904a610f813e824f1ccc0028161001a1c7c3c0812709e60aaa093c161000a00343c081270e5e01640bb412789e61e04002800d02c2095418082a7060e0ae409381610e5a0abc0fb412782c2003438c811d0e4e1e1c0f987250286049c09481cd065904761958213043e04723c3c161060e1c94157814302e11e06048871c8e67050c39240a1810601e4050452580f21c62279c0550e2913b61f086f100420f3a235c46b0f0113ae27584ed09e6044428344eb89d613c408584f88a47148c14684e385261492211c423010e020c39b44238e6602143eb43e588460f9c00f83e48847006c00e84e287eb108c00f83f48f0b007c00e83f88e970a5c147849e8b931724305810b0c81117622e844d092d1a1e2b082910a81189e3138631052e1a1a313c291051e189a3a0c17d11d9148604380850f39101e1b58407011513be3a084ee89970a34325445588ca162403384e4884f115429080650995092612480ae80e3024c03843f7884e007c1fb474785221b62084c0810211085e13782168e7f01a406980a5119106860d0813c818301b405480c0820b0444054810488d71cfc235804b0ff90876044821c8e7f0134235473b8e76012c023874a8e771cfc026880089df13bc39345398f0a01243c844ef8f2601243c3446b8e8e011c39d445789a211ac035845689bb01940338594887310e429c806509dd10e6034806709b9100e20183df00da10e20fbc14703ed2096010882a9047237c0c84189856e0c620b4c0f7017104a60b48129026d04ce0928145031204ca3b4c0a70499028e04b80a288431084454476382fe010c0e841f983b607e2237c0f501c211ba3b0c28d052a070c318408b8102022a0c2c1e7030915b6040836b0ada08b23afc865104602243af436d86da219c3b0808910491d5e3ab88690ed2021c41647578eae020c04487628eaf1d5c042882689d7043c08684ea905f0204082476f906a1dbc044886e8cd721ac3b58089105d18de04e807e8bef0a3407680f508d916de236828d08d5129e14784a68b6b17dc040866a86d7019445340e781ce0a341b542438486062a2a8c5b7047a16d22a7c6371229039e2a780e711c616822a7c66d01da1542073c0e711f90dae2a7836b01d2127206cc91f01b203bc23f491f8b72037424e491d8bd604442d6491b91f6116c06c845c84d709841354919814e02942d24917837a1a0a48ac9150c7d18de0df81b90c6d24560d886488ceb06fc0e186749197080c46549138a5601ac2cd491180d601a422b490f84f21282486c34f04f519be098866e920f0a4428640b3803e02ca455c17f120d05d645581748f2f141414885308c5f1a54148862e83d31e5c0f4490784e2241a2e8c32305e60eb2135c26904d61742483c203120d19be097866e921704b44624343868602ba471c8e30cd9153e1b5854e921308dc0af48e980d623a2460c0a501aa23821a1c8af06851e5e3cb8342865304c40bd88c102a9005e00b832903c9241e03580a5049a0cbc1d648e991d213a247dc0e511f52416101822c92070b5419c490180d6232203ec06d00f90ace13682b2842f01b410b48ff844e0f8246ec0a500ca2372470c01f11c123be15a88ee835b07840d648fd8aa203c423648fb81aa03a42374333846a0cca0c9c065015d05e60bc81928b3f09e4223458d8b3e1632027c061009d1156035845491f318d4007850691ef22fc05b407b859201ea47ac237066520c613e883091e71ac428a83bb096d23c611d823e9183230419b444d80d601a422648ef803e063246ec0d3015d226646e83f88de30f1c44c42478262091a223c6f1051a111a476c01d03190f161e28190823b047438d48eb803e1bbe377833691d301a422c45658ace0a342b248e785c20cd4181443b814a02ba1e7c3cf0875239610188be91c7038c26d48e1878a0e2a46fc319056e010246ec28d07ed148e298828f0a45234e097867088ab01a422a48d18522165a0aec00f02b90f1e14983c6914b0a342cb43cf85260f3a34ec69d051e1aa2208c4110f070a543c1418f866e0ce41728317031e02d244dc069093d063e125818e8ddf0c5c0c843e187c20a3c14986c2888f0a3c3774411888e0a4420846338c660a44354443b888e0a3c21d48998b420a3c2c7489580d20c0a12bc13104ad1bce44d889902862252329c6f305220a3432946f38caa0a5437544a18de60a4425046f38c820a5436142fd85fa0a4445246578cae0a4c14a828d0cb1195e32b8291052e1bca32bc66d051e195a458c8b107530a541d448b18b420a442a74797862e0cda3c1c28d08251d562fb828f0bd90c4e4588313114d1ade14882970d6d08ce102823d0465190e325828f0c850fa61f48591052215220d7c12f035d167e147859e8b3b)) (q (ReplayFast.packedGroup 6 0x4c40df81a7036a144c082834f05261a7c121833905ca02bc122827b0ffe06e434d4243875a1a9a0dac1bf06ba0a340d381b509c60a4c1fa824306720b9445386188487242c1a641b5856205a41ae828d026206fc0d38243020a0d3c0da833905ca02bc122827b0ffe0cea0dac3ad041609043ff81b504f5090e0d383ed04860ce4172843c8487133410741bf856205a413c86f1051a0ac40b4835d026206fc19a83530ac2070c13d82650ffe15fa0dfc46d04c60eb40bb41318486069c0988699037e0ce4172801f016d06fe469820e8263090c0d38131020a0d3c123833905ca02bc122846f04f504c628b8131037e083a123c20f048e04c425e424789662312121c46d0aea13a42b38131118a06fe19b8317037e04c4121824686bb08441588169051a0d742208597003600ea266c12d0a1912ce098812d0cf10efe05d83be836b0a3436b81b50d250cee0dc833a84a70a343344235851a1902108c23504b608441298286893f0a043a142b1817609e4158446f838606fc33c40bb88de02ae05580ba81eb0a34070c0f501c21202237c11901b50c0614884da81e703cc23742af86020eb2095c12b055d123624686f884331cec29c803a806f09843cd40338ffe1282017c219005e00dc019877c805f1e3c01787d2891b186c0408526828b1bcc0a28893028e22420a2c1450292225a23fc17d0d81115633282910e0104ae22a812b0d71043e14886fc821b172448e810d021e168a233c2910c5104ae095812f0d411156096812f0d2d031634e828d01890fde14786ec842b0fdc10a432d865a1a2a1f9c3f308fd04660b48118889f218442f814310c510ee257828d0959108e23a80230969106600e824d825e1bbc4674217840a08f410b4179840605e412642d7837e243a06dc761052a036c16b42eb80d210ea06dc0db08450646057824504f5036e14a80db04420d4413c810301c201d414684270cce01b442240db852a099c13c819101b609ec1a782eb083219820c8c29504ce038413d834f06620eb44848191089e232c03384fc889f1234465848a889b113422e806709bd10f600d80b6885b0a3431a4429803a007c1f741db84ca076a1d1c0d5113d0536049814c86af01641ab41f782c607da084c28d074502a60548108884f16d42834423852a0a342dd442180420f1220cc5010cba025c2f7441385221a02202c4a7095d0fde14683f58526133a1f9c28d09010efe13c80e687470a5447c878286fb0a541f9435d888214a400786a281db09e407a80ec86a30a3414a849e8677070c3404315851a1102188c2e90691064618a828d06760644456831103721ffc34043118d1a099c286890d066212bc3a48692832319e434681bf083219e4133890d04da0c44412856104be1d0400e868303220a04098834b0ce10d3614688ac86830a3414a863086770a342e1432d851a1a32195c1b904ca0c7600d8420807b01840d9803c862b038407a847086030cbc19d890485e3019403385588567029c480415582aa117a158c10102450556035844e8117022c0aa4247848e2432045c08b06710abe33b866f0d1503b626880ed08cd0aae053830e8553202441b81f510650a8e06881228093109c22a4047808e012c0248794808f00ec023874e83cb10cc21681e30879022e16a808a8107020c3a840f184ca079206dc0db0bba11f407885b281b7036c26880d70cbd036e06f80db092d087e0d7835d06b1042e10f810b08190a5e154827a84e3069c236826380ce01a427442618a4200ea12bc7f1005a206a12ac06911ce038c46b425183820102124c7850852006c2ba421f869a042e085841302220ff210ec3f7003a006c2b9410b821a042c202421b8eaa0a4414b86188147029c05141e783ce152c074849684331ef440b802d0fd9085626d828f0999079e07780e508cd079613382610ba5076e13582710bcd05ce0b38172835f058c10f41a7815a23a2060c26f018105de0bb858c831706f43e6417782ee07ea0bdc13102f6095a0bbc59d02ee07240c588b90ae1062e0bb855d044a1664113859303ce160c0be812f040205ec0de818a82f70efc18a4177844a15ec0ff81cb0ae205ec2ae81ab03b616640ce831d0622089c0d7859282c301ac181414d80f2087208fc11f08461cd201ec023007904e605380b4826f241c27d412782c605ca082c06b066209b4124820a81d703ac08284b2823f108c3ea80890fc10216042875e823b03bc06e85aa8237154c0988554820b0e8c075812b095103ae0a683a2819f0fd400e801b0add00f600d80d5007a0acc41540c780d223da062c2930d3d011602482a30089028613d82610142098c37286e9044209842c386e1018a03ac26440c584c2132412280a380d22322050c26704c2176c13c80a101ee194a050c2790246194a04cc099083e006c2b44099803a007c1f840978102041204ac1b904f5015e10d814080770254398803b06121c9a01dc71f0f021cac38b803b0e26015c00081630e4a028415582b904aa026204ac71f0e2e00ec38980a302c21c9c39580970e36149404a40a381421cac0b3871f00761c4c051872f02ee047439640a38e56059c01d871300021c7c3c0871700ae0ac417881f504a2054c0518729027a07940a740a3855e1caa01dc72b0e2e13cc38f87070e0a028c39380c50e421c5c01381a50076) (ReplayFast.packedGroup 6 0x6640b882f9035d005e0e68807109e056c405804500321eaa002c1a100030004427885303ea202a000c8530002212c3ad880b000e00144278165002a005c1ab80588003000400bc091108d00063ad884f10a6059400a8007002e1f74000805d054e0166183817102b6212200bc80b002e066409e401790a60164003884f02ca005409382a7002e0c1c0e6817102a6055c07b4127802a0e7c1d081a503f90056427801510a2052442440f7829e213200ac0f706120052048c0911089005642a8849024e214c4278167108e1d6c405815b002a07d40ba4127834203de427884b0286212200ac015104101ee03d83ba81830f6400d84608153115412180f70bc204642cd80a501521bd448986ff024e0ac406041278dfe046405486f50a5603dc2f0859b0ffe1b4445588bb0dc502a637f849f0dc603dc2f081190b36110c295861f008602a417682df11ba135207bc61f088603dc35281190b36029c0a2812905c60af409380430dc602e4380828f0dda061436888e10d7a060c0a881d8828b110c08c801b0b3504a6295861f0232166c05380b90326135207bc61f0dfe14ac22180f70b3604a405c84d5010201942b683130406010c37a86e3050208e2094c6ff0a561c0430f80b9010204a445382db05120c42094c06509a903de07b825f0dfe187c05c852b01021c441a5412780a6003c2954103823218ba080c10107de00742aa41018852006c20a40f98042063a079c1b7033900de130803681d3115c06a84dd1222139a06ac4d109ba149a065c0b901d2035423840c191ca02d2031c0630aae04642098624813f03e4089409382220302031c6810126018a038c09d00e1024e04982270cf5024e04980690949024e04985fb013e0aac33e40938126129204fc681051a089433f40938172034c2df407180ca101a031c28d0cfd00be148868c802715844538604802302e447d4003805e03cc05f8013002201c401680630ea61dd43b887390196068c46a875d0ef21dcc001809300f201bc02c816d02860dc414c406380e200bc0798013002202fc0268063013e032c0138199020620f441c883b02b604041a341038112236c15082c500de216c42c821f10ad01be049807900dd027e017801301e60044038802d00c60bd419587f50fee236c0ad810080c704a446a813f06820cac109806280e300bc0798013002200ec3d087c50f9202240ad835902021f1c094813f0426053446a8340802302fc17d833b019601c4049807900de0b0c162829f05b200443bb803900750046044801100be027a080c2a5061a049a009c01310ee00e43dc401390ea1d9c43887b902b600b400987e30542009c46a82b9033206bc43940f3805e05140808119020500be01780b90601036605c80f301b100be3b5837710fa21e4017866b06a505160a2834d06ba0dde43f80390f790d761a6814510f221f4335876b005e0d4e01388d50332087c43d434d81720514180c025005d0bd63f9802d0f8905160a2821304fa0c0417d80cb00e2053401c82f50eee018c41f414d80761ee403187a080e3217401c87ac80c7018c0a6807900e1051613e814486831eb401687de828b0c0409f83210289077e078845d0a9601942804145828a077a19dc83f00721e82195c7a1005a1f62180c02505f70bec01680350f950bee3be80390ff10bd613e8877007220320aac35d02a90bae148848a824f050c09341e783ce1f9c3f4873705ea1f920f3c03503cd08660d881b3096d079e4098745101e0bd4408411383ce046409e8113020609f4023810b0289079e08c810304fa04640efc1ff0c4d04c63e187bf02861f0205cc2eb0171011e10c84ef0286011c402804707721e22084c1310439039e0ef810881730a8c05c822701cd02e615180b903cd09de13b837681cb039425640b985d602e2159c3010939063e0c7820e85631af40108442817302e4157c2a301cd0396074855e8173034405c80e50562034413b827f03960a8c1a982af025e08940d588c30566231419b82ff01de03a417d837d0699039606882770562230c13f81cb044a02e40d5812301ca0cec195812f04120cdc17f834106fb04d40a542af81de0aba1aec06900ce13821a9c0e906a50396072846086570cac24c40e581ca123a1aac8eb04110d4e077854286830d04231434d81de15121a0c0e509210cee24580e508bd0cae072846885f703a42a642b185620bae06880b885630a8c15880e907d10ac63a582b0856703bc07484de85630ac407780e90a910ac623280e509290abe074854084c300ec13080890f6d0a5e00d83ea84c704bc2b1424786620c0a122c7470c91090e1fb8700837f0efc08c85f681e3081c22640e1851a038406d8119048603c414681bf09e20acc2d4424381ea03c414684e9046e14fc040846d04c623c415741db80920aba0dfc0a50e7e240422c40f18b3e076c0bb828d03fe06ac0e280f1037e09ec1a7810509f20cac28d41db851a05dc21285e504ce20ac17283550cea09ea0dfc3ed07f21034078806b052d06d623582fa8213078421540f581ea08441be810901ea0a54216410981ea09e40da82fd119a0ce416a80f506a20a3414a8109084e141c0dcc067011d06d6096834081eb03d405781690bed03d607a80ae834f034c17540558332076a022c055008904c61468248815f0ac40b4835d051a))) (q (q (ReplayFast.packedGroup 6 0xa441bf400d801a013c0148119039600841c1801506ca006c0608390804300a408c81c9035600841af80290356072408c8021002a007c06083608043014c15d82df056a01d4010818d049600540584075918e0e12029c009000e014a02ac007001606e2027c3cb02320e3410883c111420d1417783730729003602a807900ea046404480c901d60034004804f039e074c1da8029038e0eba027c009064e0afc177804f06e60d82075c02900120e0c0e38385070205fc0ee835b06460c7c0798225045d0326004800d00160fec192833d019205dc450838f071208cc1d240c9801a002409483fa811300a41c3801501120ec40e383ab003e0e4c060c8b706e5022600a838701120eac167824e81130b041c9407980aa0ef41db8079076605fc004800d0232075402d832705de0dcc06c4079805206ac08c81c700b6001400f88b480ab015408c8259059e22f203ac28f079901561e6828f0779014e00e8052807b02e413d8191048222fa008c0d10246004200ac0d1024602e400a4035841a0f9403380c080630a5c273402b84d6015436c4029844e048c07e803103fe065c01a8321033200a4015802302ae1f6a015c12301fa00c40ff8197006a0c840cc8029005610e409e87db108607bc0cd803c80b306640f281e1029500f63e787fb005a207a01ac1b103660012015c197024600c407e8321005600d41e983d107be0f640d683e2806b00ac0188123043203f40608321006a00f41e4847a807b00f44608004806b0f2402d402b824603f40188199064200d4015805908b60f440fc819e80b30c8409180fd0062066401a802b01821c34068807511820f4c463831905ca02dc11c805880eb0c8409180fd0062066401a802b01a20b041ea80310642048c07e8199006a00ac1c5831905ca0304068882b08e600ec007844a80570304211802b0efd00d601881b7019500c60918031006a01d425a84c301fa118c00f832108ee034424288a905b60ba42298097098901d609180350062089c25f832108ee0894260826f01a203f423183db003620ac16d80a502f2130a01ac031006a089c09180fd064222e406080d1044a01d425d8475097220ac170833502c2114203ac12301fa01d445c80c104b2032c0de82370e1a0a1a03ac22700ea048c07e80d1064212c4060822508ea12e407584bb02aa20aa03ac187003e089c06580eb031500d6018812301fa0c8406588b901820894012803b02b204fc2248089028900c61128163006a048c03c812301fa22e41f287570062047a01ac32100ea056c09f8321006901e60648120806b00940a280790f161e9c01a877a82b704fc3d4803b02b602243cc416380c6058c09180fd064205940b3806d028200a403b844f007200c43e841678a6a006c200416582c60c840ff8063028200a403b814502ca01b403c85cd03821e9a0b2c7b30f6a05243d741638246034407e83210b9e065c2bc842f07460b8c14d801b00c61ab40de804100c207fc365415b8f6600ec3d8821f0f5d05663d187a702921e920abc049051e01120aac8af0411054e14786ca82a30a3c02d414f842208a20a6c2910c8d052e0ee843680f701b403d414583ce20543f5802d0f7504ce14780d880f70274033807a81c701d400040c18182007400f83d080e3038c038411d8172047206bc1bd0831013e00d804e819712bc175843b0232117c06b8133094610140e4806301960b04241413381ae12bc21d81cb094d035e21d832108e2046422f83d707460b8419a8211044a00bc255820102aa082a069c2910b5500be01780b90b82035c069855881af00bc05c85c1023212a406b862881a7034c254402f805e17fa094c32302fa06ec477402f8d1a00bc2ac811908cd00be19681290b8200bc31480fb024504a6056813305b604a44534133817e0b9c196868d0b8212a404982250d1104a628482f10951026e07d864c80b7016c2c583c7044a163a02dc3c70b1e016c113858880b7081c0bb84e50b2208f402d80d881030eec0eb821680b702040ed404b80d6080c0538081114e0c4c1a182e105b60b4419e82e906f608b411883490096056404d816b00b60a72093c0a700d6229c17082db067a0ba439e8289105d036635a82270d6a036409981290c26049c29d848700d203ec05c870f11e9036624381330a7603642d285fd0c26051430340d981b2185c2fe86130c0e04b4099853b0172121c034820f066e0bfc112861504360c8407d81ab016600140a5864d026a18320a2c12d00d21d340d34127824e04cc29d4127890e038430b8225024e1852099c119025317b41488618824f169448c80d3116503de034824681b30a3430c40918172135c0bb80d30bc50196102856c80bb144411e850e80b310e422d844b00d611f2026c1df0522011613884d30a5201942cb4019855e046406c4017817216ec0778480802b23ec48d80dd01de14ca002c51507c223fc25b80050ad600542e380b9044a1824359836b115e23ca00ac8ff0d6212dc002856b00ce23741708335044a0c0c35940058d6e046431c40018eb6202c000804d0f5500063ad884f1092056c00b884b000a21444058001002a0d1c152830d02e6215401a805703521f7200bc00510a22124405875b109e056c0fb830b05ba04cc3d5400580020014425875b1092213c0b1815b002a005c0f681f103e6) (ReplayFast.packedGroup 6 0x4a006c0ab02250016009800d000a194a006c04103fe0032020c041001a014c00281ab0396014402a805f010a124c02782270c9d015600681cb0356010402983dd083e013c041405180a6005400681cb008201f413e878c8083014c006800507e2151c02f80510aee01540e5804080ab014c0288577000a151c1f8805f032e01062b480410312231a028c00d000a014c2a383f100be005410885810ffe15a404c812f037a208a020c0150ad202640de8040801b0144002c00500f20032002c05300b2015400280fb0172089c03e81b50f3d016602a8081000a03ec05c809b044e0164009801b00c101660f5805907ba10d4034883680ab0204029805500b502060028013005207240e580fb0172014c04c806080fb006c00f841e80c304f4098400d8a3a014c2c280050172003430782110dbe049c373403f81f2008e0978012800b01e41088023000a176436f84c70e7e1b9a011c053000a01e42c2400580a600a40d580050396072403083f10a6e15a42bb8099118e008c00a8319056e00fa030c029000a07240e580130356014c03085cb08561aac0528015044e108409786c680c3018401480130356014c46082270bae11e4027c069009d01860148005039606ac029841f0b8a026403e4005802600a40d5805300c2071c02a805b0866175400280a5002a108409782270db5018603080810019020e113843480c3004c02985770b961b1421583a300c2006c00a82e305360942040c28f005206ac029805b0866175400d807d802a0e8c01182e3053600fa029c11900a6194a03dc01700ce18da029c1190422003403d807d0232004c029840f010a035c328407d815602f413e88b9022501ee148864e80f30a34006406380f2096c12c825d04be08740314079850a057c07a40718292004a031c0e90e1100be02580e8802701e4017811900260894059402f80f600bc053807100f2020401480150392018c0e5807d03e6004c08088a905b60b8c1738317011a024c07d8083015e231c20b409380e201e40e48063039616f446383fe811b09a408880c2805f01c403c80810052072c08080150392018c03d80130c0210242fc88c701960c6401788d88103020c040402f80f201a4017408180fa004c058407d8026020c347407b8026020c2ad402f844600ba038c079044a004c054868e802701e4113802f0026032c00b8119015601c431885c300f61432038c02f0026032c00b811901560a442d5807106060cbc1738093010101c6065811900ce13ea009c02f040201c403e80130ac202340a84013819600bc034802f0142032c00b889506720b9445380d9051e004a050c07900fa00a401781c90396018c00a80cb112a0cdc19c831705ca0e2c45385f880fb00bc343807d0c62032c01782550c0901f603e829106060ce417280cb002e229c2f4407180e2057a040c1190bd101c605080c100e2020409b407180e202ac05080d30b85030604180a101671a3c058c2910c550206065801700f2089c01780a100f618b403880cb00f202ac0418227005e028431885ab010218aa041c22500f101c6050868700f20a0c04180b1014218c42868693019601c430240b18142032c00b82910c5a13ec09385e8815f01e434282770ce5023603c80290392072c046806281530a3c34240a180f20256014827d0245023603c8029035604642a9817b0aa9020e199802e80f30844017808301c208440418079005d020e28586030206157c0728211005e1a54093869080171d7c00580830ec9022626d80670df9016602c81e501ce10c2043c6d3029a1b4c3678153023215e404480290356072c3568063003e0934043408981520a34369408784221b32042c085002e123a042c2110c7613fc0438543010a18f424783bb06720b941b585ea810f084427f863b010a18f42478641002e0eec19782e7015616b404985ea810b089411a863e80970a34022403d851a0a5414980850cb2021405c803d052a0a34025403d810a00f43ff82d6807b0a5414680850422198413c803c810b02e448480ae8097012c325403d815622c444d803c8097099404a4007800e012a03cc0ab00f20a342b0807d80d2032a03cc0ab051a158405c86931192029c302407586a20aca00bc0dd002d011e08d812d04c5005e00a80170232047200bc0150032005c06888c3023202e409e804701de0ff200bc01500ea046400b407585460a3c05c80ef0b610156147800c80a70a440064051801a0a3c156404f802a02ca010c1cb00510036341800d09920084375805101420d3c13682110dc2014c2c38069009d014e01086eb02320a5432a405180421bac26480b901be176a010c2250042147a027c8a70c21008611386e109921b9403383bb06720b3417280210bb602e403f809d0caa04642c3836b0c21008606e807c801b245c0e081b70d5e1b743ff86c880171d7c04280871051002637384450c421d8c36a4007800e0a5400680070012002c02780b9051a0e3c1ba8211004201a41898396809f08440278006801b046400640218042001a027c0e100430a341e1400d800e0a341ce4007809e001c006836f06f208441128399045e015448183ba800f0084003829106e9001e003800b013a014c028808c80a7017c029405180a60b4c15e8009000e0142029c00d06c60a441b4404f801a0e6c14883cc8043)) (q (ReplayFast.packedGroup 6 0x844148804080030a441088013000a00cc000802b00ca010a009c011002600fc14880050026005400884bc802b004401f82550c15004e002802301820d52002c00505220064108801311a20012009c011002615d4011800509d22314164807a80270a44002c005042200ea002c011007e008c02880c1000a2102008c005032d0006000801104260a440274011847a02ac0bb8213042200a414880108003000c000823d02ed000605680bf000100460108054801f0084029400d80420f12005c0211005002601080b6800300e40004005806e00060038001000a060405c8008800b00040398027007a0332000c025000a000c0058181002a001c02f8195042201dc235800108060044154400b8006005400380098016003a002c007000600540028141001200bc001800f0492001400680130fdd002e001800b07c9004e0168818801b033c05d80168013012c01081ff001a0074061807100122202006c00d008e00d2006c00d00ae007444480131109003644782110006007411f82370ede20d4024805b00190046008804c805300440144055802201aa029c0110165014600880f0809f00442a8400591860012025c2750009011e13980048087004432e40418022125a01fc011010900f60088116807700442a54039802203fa01bc27d000900d613f800480670044280403180221982017c1cb000900ae00885ee8043000c00a401d800600543b6881b0f86220c419886d0072095c46d888b004a23540d18027054202fc443888d03320ae4162812502da04ec037821300e6000200dc2e1059601fa00cc005044e000c23684d30912029c056801508b2240426c401780aa004604a8004801f1efc3e18013027e1f02006c05d0a25000e05e80050156046408a800d0302003c1d3836d07ce000c060827d1039003e086810b09d6007401b4009800a089413a8140800f0894002c21100320014058800500ea001401e806700120eb419c82cd000e01ec0404007801200f40028067075a0cbc1748291000e02ac01a808c800f00142088009007a22c400d8058800b001402f800e800b00440bf8031002e020c1348119007e01a4108803d000a04640048203005e1da4003401780620464108803d002205fc0028009005e005c03080911132078c02185d11139005e108803d0406003c0c08021017200ac03182f7002d0086108805900790046018800f0302012c00781810232026c108803d000a00440104031829e04641108009007a085437880a30061003e4848041006613b4019803b0a460f3c00780c4806708440208033005e001402382370e160142023c211008200cc017800501521e8a020c1190067242403a803300fa0204041806d00f20274108803d0112022c00440358132021c04b8008806702c401980af052202842508211001200f42a78067065100ce01980c6806304cc03c4017816e02d400b80a507e500a637d82910cb9008602c8008800f0b6c09c4005823200140038109002a00a4108803500a6083408488310046011c020801b0835001600280070232042401481c9058e07ea003c21102320084017803d1212024c0208031009e083c19b8339060a0b540108211007a01040048007001e0574047822b0eb1024e2b2801b0125013e08c804f0036001a027c021001208ec108803d007e024439e833f05e61d242db40078232008444c80211146027c108803d00120064003804e80ab0a4402a40c7842200f2009c1430025030e0a38012818306f400940bb826a004a002c2810009019600b80648147005c051407f802e01fa059c4990a9a196c2f880a30cc501ae24d85030cc617cc44a88af06d5018e05380a500c5016603588e500b100ce00480bb000a00cc0ff8656806700cc0598657035607140f484a08177061432b40338cae004c0978032816702c4033c06700e9016e0b780128013002417e403d807a016a044c03d011100c601e8030805700f401540b1807a1e5a057c03d048902a601e812a814300f4319409f807a0d9a04dc03d0af9026601e85f4812700f420e4091807a14f2046c03d0b71021e01e8504810700f42984081807a19b203ec03d0d5101e601e862280db00f43614069807a13da031c03d0b4d018601e85a0809f00f4205404b807a146201fc03d09cd00260048005117600f4296811902ee084402d806b088a00fc3604009807a04640bb852d0422016c03586210096229c16d831b088e111438181cd0086041c145800903a21ffc23f404b807a0464048403d8422012c18a828d009e00f41a7826d017606fc0258045087a165a02fc8bb0009012e146804b0a5e02ec070804b017200f41a7810502ed012e02f80e1007a0d3c1988207075a05a4025405f84a602ec02f80e1017204141d4405f869e00f4070405b8a4e016c05680150c3610fc00d88a905c20b4406a89090d42003c246808e80b7043c32f81190b29016603580b680ab0164321805b00aa151405585af09220894043806d013e038a02ac05f00aa089402d405f844e016e265864880ab01542484059802e124202ac64500d2005c04380550c920c3c05285af007a03dc1a740558c8a015404281cb032d01560438201002e007c063405380c60d2a028c063050d013e06d801303860a3407085df04ce0464076804f0c3a0c74220404f823203844524041825a) (ReplayFast.packedGroup 2 0x18211000e002400080050522003a002c01100460014060801f0016029c006400b8002001400584f48023000437b82910011003e00886be8013001c00780018022004c00280010032084429486bb0062011400f809d00360022000c0130002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12390 : (runProg 6 (evenMask 217) (s12390,get4 s12390 0) p12390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  intro h12 h64 h68 h76 h80 h84 h93 h94 h100 h110 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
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
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u66 := (R (R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84) u100 100)
  have u72 := (R (R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84) u100 100)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u104 := (R u72 (R u71 (R u68 Z367 68) 71) 72)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u78 := (R (R (R (R (R Z704 u70 70) u74 74) u80 80) u94 94) u110 110)
  have u85 := (R (R (R (R (R Z1075 u69 69) u81 81) u87 87) u93 93) u117 117)
  have u86 := (R (R (R (R (R Z1123 u70 70) u82 82) u85 85) u88 88) u94 94)
  have u77 := (R (R (R (R (R Z646 u69 69) u73 73) u78 78) u79 79) u93 93)
  have good : Claims4 f s12390 := ⟨⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z7299 u77 77) u80 80) u98 98),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z2509 57),(R Z4957 u78 78),(R (R Z5527 u93 93) u100 100)⟩,⟨⟨Z1032,(R Z7741 u98 98),Z1032,Z1032⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5101 u84 84) u127 127),(R (R Z5679 u100 100) u127 127)⟩,⟨(R (R Z1444 u76 76) u84 84),Z3663,(R Z5241 u86 86),(R Z5868 u127 127)⟩,⟨(R u121 Z2112 121),(R Z4267 u100 100),Z5391,(R (R Z7058 u74 74) u77 77)⟩⟩,⟨⟨⟨Z459,(R Z7491 u82 82),Z459,Z459⟩,(R u120 (R u116 Z2693 116) 120),(R Z5015 u78 78),(R (R Z5582 u93 93) u117 117)⟩,⟨(R (R Z1205 u8 8) u56 56),Z3375,(R (R Z5127 u84 84) u100 100),Z5741⟩,⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),Z3733,(R Z5292 u86 86),(R (R Z6891 u70 70) u74 74)⟩,⟨Z2220,(R Z4485 u100 100),(R Z5417 u127 127),(R (R Z7086 u74 74) u82 82)⟩⟩,⟨⟨⟨(R u12 (R Z572 u4 4) 12),(R (R Z7542 u82 82) u98 98),(R u12 (R Z572 u4 4) 12),(R u12 (R Z572 u4 4) 12)⟩,(R u57 Z2939 57),(R (R Z5046 u78 78) u127 127),(R Z5616 u127 127)⟩,⟨Z1363,Z3498,(R Z5160 u84 84),(R Z5784 u117 117)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z3806,(R Z5340 u100 100),(R (R Z6925 u70 70) u77 77)⟩,⟨(R u12 Z2260 12),Z4687,(R Z5448 u100 100),(R Z7130 u74 74)⟩⟩,⟨⟨⟨(R u12 Z771 12),Z7614,(R u12 Z771 12),(R u12 Z771 12)⟩,(R u57 Z3019 57),(R Z5078 u84 84),(R Z5642 u127 127)⟩,⟨(R u12 Z1404 12),Z3568,(R (R Z5196 u86 86) u100 100),(R Z5827 u127 127)⟩,⟨(R u7 Z1981 7),(R (R Z4067 u78 78) u93 93),(R (R Z5362 u100 100) u127 127),(R (R Z6973 u70 70) u85 85)⟩,⟨Z2407,(R (R Z4915 u78 78) u84 84),Z5501,(R (R Z7227 u85 85) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z7401 u80 80) u82 82),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z4967 u78 78) u93 93) u100 100),(R Z5544 u93 93)⟩,⟨⟨Z1088,Z7750,Z1088,Z1088⟩,(R u64 Z3220 64),(R (R (R Z5114 u84 84) u93 93) u127 127),(R Z5693 u100 100)⟩,⟨(R (R Z1472 u30 30) u61 61),Z3690,(R (R Z5252 u86 86) u100 100),(R (R Z6114 u74 74) u82 82)⟩,⟨Z2151,Z4291,Z5397,(R (R (R Z7063 u74 74) u77 77) u104 104)⟩⟩,⟨⟨⟨(R (R (R Z543 u67 67) u73 73) u76 76),(R (R Z7512 u82 82) u88 88),(R (R (R Z543 u67 67) u73 73) u76 76),(R (R (R Z543 u67 67) u73 73) u76 76)⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z5020 u78 78) u127 127),(R Z5592 u100 100)⟩,⟨(R u57 Z1248 57),Z3384,(R (R Z5132 u84 84) u100 100),(R Z5752 u127 127)⟩,⟨(R u1 Z1672 1),Z3754,(R (R Z5302 u86 86) u127 127),(R (R Z6895 u70 70) u74 74)⟩,⟨Z2233,(R Z4539 u117 117),(R (R Z5430 u93 93) u127 127),(R (R Z7096 u74 74) u88 88)⟩⟩,⟨⟨⟨Z654,(R Z7589 u98 98),Z654,Z654⟩,(R u57 Z2946 57),(R (R Z5057 u84 84) u86 86),Z5623⟩,⟨Z1373,Z3509,(R (R Z5171 u84 84) u127 127),(R Z5795 u127 127)⟩,⟨Z1829,Z3830,Z5345,(R (R Z6937 u70 70) u80 80)⟩,⟨Z2274,(R Z4707 u127 127),(R Z5472 u127 127),(R (R Z7140 u74 74) u104 104)⟩⟩,⟨⟨⟨Z879,(R (R Z7639 u85 85) u88 88),Z879,Z879⟩,(R u57 Z3030 57),(R Z5083 u84 84),(R Z5648 u117 117)⟩,⟨(R u12 Z1408 12),Z3589,(R (R Z5207 u86 86) u127 127),(R (R Z5834 u117 117) u127 127)⟩,⟨(R u7 Z1990 7),(R (R Z4119 u78 78) u127 127),Z5374,(R (R Z6988 u70 70) u88 88)⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z4931 u78 78) u86 86),(R (R Z5509 u93 93) u100 100),(R (R Z7243 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u8 8),(R (R Z7437 u80 80) u88 88),(R (R Z268 u2 2) u8 8),(R (R Z268 u2 2) u8 8)⟩,(R (R Z2611 u82 82) u98 98),(R Z4989 u78 78),(R (R Z5565 u93 93) u127 127)⟩,⟨⟨(R u7 Z1132 7),(R Z7769 u98 98),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u64 (R u62 Z3268 62) 64),(R Z5118 u84 84),(R (R Z5703 u100 100) u117 117)⟩,⟨Z1566,Z3708,(R (R Z5264 u86 86) u117 117),(R Z6456 u85 85)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z4383 u93 93),(R Z5402 u127 127),(R (R (R Z7074 u74 74) u80 80) u98 98)⟩⟩,⟨⟨⟨(R u12 Z550 12),(R (R Z7523 u82 82) u98 98),(R u12 Z550 12),(R u12 Z550 12)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z5028 u78 78) u127 127),(R (R Z5597 u100 100) u127 127)⟩,⟨(R (R Z1311 u30 30) u58 58),Z3390,(R Z5138 u84 84),Z5768⟩,⟨Z1729,Z3776,(R (R Z5312 u86 86) u127 127),(R (R Z6900 u70 70) u74 74)⟩,⟨(R u12 Z2246 12),Z4591,Z5436,(R Z7100 u74 74)⟩⟩,⟨⟨⟨(R (R Z676 u30 30) u46 46),Z7593,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u121 Z2957 121),(R (R Z5063 u84 84) u86 86),(R Z5628 u117 117)⟩,⟨Z1394,Z3531,(R Z5181 u84 84),Z5809⟩,⟨(R (R (R (R Z1920 u69 69) u97 97) u103 103) u117 117),Z3861,(R Z5351 u127 127),(R (R Z6949 u70 70) u82 82)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z4905 u78 78) u84 84),Z5479,(R Z7189 u80 80)⟩⟩,⟨⟨⟨Z940,(R (R Z7697 u88 88) u98 98),Z940,Z940⟩,(R u57 Z3034 57),(R (R Z5090 u84 84) u100 100),(R (R Z5662 u100 100) u127 127)⟩,⟨Z1412,Z3613,(R (R Z5221 u86 86) u127 127),(R (R Z5849 u117 117) u127 127)⟩,⟨(R Z2052 u8 8),(R (R Z4143 u84 84) u100 100),(R Z5378 u117 117),(R (R Z7001 u70 70) u98 98)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u127 127),(R Z4944 u78 78),(R Z5516 u93 93),(R Z7252 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z392 1),(R Z7446 u80 80),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u116 Z2642 116),(R (R (R Z5001 u78 78) u100 100) u127 127),(R (R Z5571 u93 93) u127 127)⟩,⟨⟨(R u7 Z1148 7),Z7778,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z3326,(R Z5122 u84 84),(R Z5716 u127 127)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),Z3715,(R Z5283 u86 86),(R (R (R Z6887 u70 70) u74 74) u82 82)⟩,⟨Z2189,Z4447,(R Z5408 u117 117),(R (R Z7082 u74 74) u82 82)⟩⟩,⟨⟨⟨(R u12 Z559 12),(R (R Z7531 u82 82) u98 98),(R u12 Z559 12),(R u12 Z559 12)⟩,(R u126 Z2815 126),(R Z5037 u78 78),Z5610⟩,⟨(R (R Z1337 u74 74) u94 94),Z3446,(R Z5151 u84 84),Z5777⟩,⟨Z1788,Z3783,Z5321,(R Z6908 u70 70)⟩,⟨(R u12 Z2252 12),Z4631,Z5441,(R (R Z7119 u74 74) u88 88)⟩⟩,⟨⟨⟨(R u7 Z714 7),Z7598,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R Z5072 u84 84) u86 86) u127 127),(R Z5637 u127 127)⟩,⟨(R u12 Z1400 12),Z3547,(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z5816 u127 127)⟩,⟨Z1931,Z3868,(R Z5357 u100 100),(R (R Z6958 u70 70) u82 82)⟩,⟨(R (R Z2346 u77 77) u110 110),(R (R Z4911 u78 78) u84 84),Z5486,(R Z7206 u82 82)⟩⟩,⟨⟨⟨Z971,(R Z7733 u98 98),Z971,Z971⟩,Z3071,(R Z5094 u84 84),(R (R Z5671 u100 100) u127 127)⟩,⟨Z1424,Z3642,(R (R (R Z5234 u86 86) u93 93) u127 127),(R Z5858 u117 117)⟩,⟨Z2083,(R Z4203 u86 86),Z5385,(R Z7006 u70 70)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R Z4951 u78 78) u127 127),(R (R Z5522 u93 93) u100 100),Z7261⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z7300 u77 77) u80 80),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z2512 57),(R Z4959 u78 78),(R (R Z5530 u93 93) u100 100)⟩,⟨⟨Z1077,(R (R Z7743 u98 98) u104 104),Z1077,Z1077⟩,(R u126 Z3197 126),(R (R (R Z5103 u84 84) u93 93) u100 100),(R (R Z5686 u100 100) u127 127)⟩,⟨(R (R Z1445 u76 76) u84 84),Z3671,(R (R Z5243 u86 86) u117 117),(R (R Z5871 u117 117) u127 127)⟩,⟨(R u121 Z2115 121),Z4275,(R Z5393 u117 117),(R (R Z7059 u74 74) u77 77)⟩⟩,⟨⟨⟨(R u12 Z503 12),(R (R Z7502 u82 82) u85 85),(R u12 Z503 12),(R u12 Z503 12)⟩,(R u116 Z2694 116),(R Z5016 u78 78),(R (R Z5586 u93 93) u127 127)⟩,⟨(R (R Z1207 u8 8) u56 56),Z3376,(R (R Z5128 u84 84) u100 100),(R Z5742 u127 127)⟩,⟨(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),Z3737,(R Z5296 u86 86),(R (R Z6892 u70 70) u74 74)⟩,⟨Z2222,(R Z4495 u100 100),(R Z5421 u93 93),(R (R (R Z7087 u74 74) u82 82) u98 98)⟩⟩,⟨⟨⟨Z609,(R Z7548 u82 82),Z609,Z609⟩,(R u57 Z2940 57),(R Z5049 u78 78),Z5618⟩,⟨Z1364,Z3500,(R (R Z5161 u84 84) u117 117),(R Z5788 u127 127)⟩,⟨Z1819,Z3808,Z5342,(R (R (R Z6927 u70 70) u77 77) u104 104)⟩,⟨(R u12 Z2262 12),(R Z4691 u127 127),(R (R Z5453 u100 100) u127 127),(R (R Z7132 u74 74) u104 104)⟩⟩,⟨⟨⟨(R u1 Z814 1),(R Z7623 u104 104),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u57 Z3020 57),(R Z5079 u84 84),(R Z5643 u117 117)⟩,⟨Z1405,Z3569,(R Z5198 u86 86),Z5830⟩,⟨(R u7 Z1984 7),(R Z4071 u78 78),Z5363,(R (R Z6978 u70 70) u85 85)⟩,⟨Z2413,(R (R (R Z4920 u78 78) u84 84) u127 127),(R Z5504 u117 117),(R Z7239 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7413 u80 80),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4977 u78 78) u93 93),(R (R Z5550 u93 93) u127 127)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z7759 u104 104),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u64 Z3221 64),(R (R Z5115 u84 84) u100 100),(R Z5696 u100 100)⟩,⟨Z1554,Z3691,(R (R Z5256 u86 86) u100 100),(R (R Z6116 u74 74) u82 82)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z4299 u117 117),Z5398,(R (R (R Z7068 u74 74) u80 80) u82 82)⟩⟩,⟨⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R Z7513 u82 82) u88 88),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,Z2735,(R Z5021 u78 78),(R Z5593 u100 100)⟩,⟨(R u121 Z1265 121),Z3385,(R (R Z5133 u84 84) u100 100),Z5753⟩,⟨Z1723,Z3757,(R Z5305 u86 86),(R (R (R Z6896 u70 70) u74 74) u104 104)⟩,⟨Z2242,Z4559,(R Z5431 u100 100),(R Z7097 u74 74)⟩⟩,⟨⟨⟨Z657,Z7590,Z657,Z657⟩,(R u57 Z2947 57),(R (R Z5058 u84 84) u86 86),(R Z5624 u127 127)⟩,⟨Z1375,Z3512,(R Z5172 u84 84),Z5797⟩,⟨(R (R Z1842 u4 4) u52 52),Z3833,Z5346,(R (R (R Z6938 u70 70) u80 80) u98 98)⟩,⟨Z2280,(R Z4715 u117 117),Z5473,(R Z7141 u74 74)⟩⟩,⟨⟨⟨Z882,(R Z7688 u88 88),Z882,Z882⟩,(R u57 Z3031 57),(R Z5086 u84 84),(R (R Z5649 u117 117) u127 127)⟩,⟨Z1409,Z3591,(R (R Z5208 u86 86) u93 93),(R Z5837 u127 127)⟩,⟨(R u7 Z1993 7),(R (R Z4123 u84 84) u86 86),Z5375,(R Z6992 u70 70)⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z4935 u78 78) u86 86),(R Z5511 u93 93),(R Z7244 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u8 8),(R (R (R Z7439 u80 80) u88 88) u104 104),(R (R Z269 u2 2) u8 8),(R (R Z269 u2 2) u8 8)⟩,Z2613,(R (R Z4990 u78 78) u127 127),(R Z5566 u93 93)⟩,⟨⟨(R u7 Z1135 7),(R (R Z7771 u98 98) u104 104),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u64 (R u62 Z3276 62) 64),(R Z5119 u84 84),(R (R (R Z5704 u100 100) u117 117) u127 127)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),Z3710,(R (R Z5267 u86 86) u127 127),(R (R Z6884 u70 70) u74 74)⟩,⟨(R (R Z2183 u98 98) u110 110),(R Z4391 u93 93),(R Z5404 u117 117),(R (R Z7075 u74 74) u80 80)⟩⟩,⟨⟨⟨(R u12 Z552 12),(R (R Z7526 u82 82) u104 104),(R u12 Z552 12),(R u12 Z552 12)⟩,(R Z2745 u61 61),(R Z5029 u78 78),Z5606⟩,⟨(R Z1312 u58 58),Z3433,(R Z5142 u84 84),Z5769⟩,⟨(R Z1734 u2 2),Z3778,Z5314,(R (R Z6903 u70 70) u82 82)⟩,⟨(R u12 Z2249 12),Z4595,Z5437,(R (R Z7102 u74 74) u104 104)⟩⟩,⟨⟨⟨(R (R Z677 u30 30) u46 46),Z7594,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u121 Z2958 121),(R (R Z5064 u84 84) u86 86),Z5630⟩,⟨Z1396,Z3533,(R (R Z5182 u84 84) u127 127),(R Z5810 u127 127)⟩,⟨Z1924,Z3862,(R Z5352 u100 100),(R (R Z6950 u70 70) u82 82)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z4906 u78 78) u84 84),(R Z5480 u127 127),(R Z7193 u80 80)⟩⟩,⟨⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R Z7698 u88 88),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,(R u121 Z3046 121),(R Z5091 u84 84),(R Z5667 u100 100)⟩,⟨(R u12 Z1413 12),Z3620,(R (R Z5222 u86 86) u93 93),(R Z5852 u127 127)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z4167 u84 84),Z5380,(R Z7002 u70 70)⟩,⟨Z2454,(R Z4946 u78 78),(R (R Z5517 u93 93) u117 117),(R Z7257 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u12 Z452 12),(R (R Z7448 u80 80) u104 104),(R u12 Z452 12),(R u12 Z452 12)⟩,(R u116 Z2645 116),(R Z5002 u78 78),(R Z5575 u93 93)⟩,⟨⟨(R u7 Z1149 7),(R Z7787 u104 104),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z3337,(R (R Z5123 u84 84) u117 117),(R Z5724 u127 127)⟩,⟨Z1606,Z3716,(R (R Z5284 u86 86) u127 127),(R (R Z6888 u70 70) u74 74)⟩,⟨Z2207,Z4463,Z5410,(R (R (R Z7083 u74 74) u82 82) u85 85)⟩⟩,⟨⟨⟨(R u12 Z565 12),(R Z7532 u82 82),(R u12 Z565 12),(R u12 Z565 12)⟩,Z2825,(R Z5040 u78 78),Z5611⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),Z3454,(R Z5152 u84 84),(R Z5778 u127 127)⟩,⟨Z1791,Z3784,(R Z5333 u93 93),(R (R Z6922 u70 70) u77 77)⟩,⟨(R u12 Z2255 12),Z4655,(R Z5442 u127 127),(R (R Z7124 u74 74) u88 88)⟩⟩,⟨⟨⟨(R u7 Z719 7),(R Z7600 u104 104),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u126 (R u121 Z2996 121) 126),(R Z5073 u84 84),Z5638⟩,⟨Z1401,Z3563,(R (R Z5192 u84 84) u127 127),Z5817⟩,⟨Z1937,Z3875,(R Z5358 u100 100),(R Z6961 u70 70)⟩,⟨Z2401,(R (R Z4912 u78 78) u84 84),(R Z5487 u127 127),(R Z7211 u82 82)⟩⟩,⟨⟨⟨(R Z992 u52 52),Z7734,(R Z992 u52 52),(R Z992 u52 52)⟩,(R (R Z3095 u52 52) u58 58),(R Z5095 u84 84),(R Z5674 u100 100)⟩,⟨Z1427,Z3644,(R (R Z5235 u86 86) u100 100),(R (R Z5859 u117 117) u127 127)⟩,⟨(R u57 Z2086 57),(R Z4211 u86 86),(R Z5386 u117 117),(R (R Z7039 u74 74) u82 82)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R Z4952 u78 78) u93 93),(R (R Z5523 u93 93) u100 100),Z7287⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z7302 u77 77) u80 80) u104 104),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z2518 57),(R (R Z4965 u78 78) u127 127),(R (R (R Z5531 u93 93) u100 100) u127 127)⟩,⟨⟨Z1079,(R Z7744 u98 98),Z1079,Z1079⟩,(R u126 Z3204 126),(R (R Z5106 u84 84) u93 93),(R Z5688 u100 100)⟩,⟨(R (R Z1469 u30 30) u61 61),Z3677,(R Z5245 u86 86),(R (R Z6030 u70 70) u74 74)⟩,⟨(R u121 Z2121 121),Z4279,Z5395,(R (R (R Z7060 u74 74) u77 77) u98 98)⟩⟩,⟨⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R Z7503 u82 82) u85 85),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79)⟩,(R u120 (R u116 Z2697 116) 120),(R (R Z5017 u78 78) u117 117),(R Z5589 u100 100)⟩,⟨(R u57 Z1239 57),Z3380,(R (R Z5129 u84 84) u100 100),Z5745⟩,⟨(R u1 Z1663 1),Z3738,(R (R Z5297 u86 86) u127 127),(R (R (R Z6893 u70 70) u74 74) u98 98)⟩,⟨Z2224,Z4531,(R Z5424 u93 93),(R (R (R Z7090 u74 74) u82 82) u104 104)⟩⟩,⟨⟨⟨Z621,(R Z7568 u85 85),Z621,Z621⟩,(R u57 Z2941 57),(R (R Z5052 u78 78) u117 117),Z5619⟩,⟨Z1370,Z3501,(R (R Z5164 u84 84) u127 127),Z5789⟩,⟨Z1820,Z3809,Z5343,(R (R (R Z6935 u70 70) u80 80) u88 88)⟩,⟨Z2269,(R Z4695 u117 117),Z5465,(R (R Z7137 u74 74) u98 98)⟩⟩,⟨⟨⟨Z875,(R (R Z7633 u85 85) u88 88),Z875,Z875⟩,(R u57 Z3021 57),(R Z5081 u84 84),Z5645⟩,⟨(R u12 Z1406 12),Z3570,(R Z5201 u86 86),(R Z5831 u127 127)⟩,⟨(R u7 Z1986 7),(R Z4083 u78 78),Z5371,(R (R Z6982 u70 70) u88 88)⟩,⟨Z2423,(R (R Z4921 u78 78) u86 86),(R (R Z5505 u117 117) u127 127),(R (R Z7240 u88 88) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z7435 u80 80) u88 88),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R Z2585 u54 54) u58 58),(R (R (R Z4978 u78 78) u93 93) u127 127),(R Z5552 u93 93)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z7760 u104 104),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u64 (R u62 Z3265 62) 64),(R Z5116 u84 84),(R (R Z5697 u100 100) u127 127)⟩,⟨Z1557,Z3696,(R (R (R Z5257 u86 86) u100 100) u127 127),(R Z6156 u74 74)⟩,⟨(R (R Z2159 u46 46) u58 58),Z4307,(R Z5399 u117 117),(R (R Z7072 u74 74) u80 80)⟩⟩,⟨⟨⟨(R u12 Z547 12),(R (R Z7518 u82 82) u88 88),(R u12 Z547 12),(R u12 Z547 12)⟩,(R (R Z2741 u54 54) u61 61),(R Z5022 u78 78),(R (R Z5594 u100 100) u117 117)⟩,⟨Z1288,Z3386,(R (R Z5136 u84 84) u100 100),Z5756⟩,⟨Z1724,Z3763,(R (R Z5308 u86 86) u117 117),(R (R Z6897 u70 70) u74 74)⟩,⟨Z2243,Z4571,Z5433,(R Z7098 u74 74)⟩⟩,⟨⟨⟨Z663,Z7591,Z663,Z663⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5060 u84 84) u86 86),Z5625⟩,⟨Z1388,Z3515,(R Z5176 u84 84),Z5802⟩,⟨Z1893,Z3854,Z5347,(R (R Z6939 u70 70) u80 80)⟩,⟨Z2295,(R Z4731 u127 127),Z5474,(R (R Z7148 u74 74) u98 98)⟩⟩,⟨⟨⟨Z926,(R (R Z7692 u88 88) u104 104),Z926,Z926⟩,(R u57 Z3032 57),(R (R Z5087 u84 84) u127 127),(R Z5652 u127 127)⟩,⟨(R u12 Z1410 12),Z3593,(R Z5209 u86 86),Z5845⟩,⟨(R u7 Z1995 7),(R Z4127 u84 84),Z5376,(R (R Z6996 u70 70) u104 104)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z4936 u78 78) u86 86) u127 127),(R Z5514 u93 93),Z7248⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u8 8),(R (R Z7440 u80 80) u88 88),(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,Z2632,(R (R Z4992 u78 78) u100 100),(R Z5567 u93 93)⟩,⟨⟨(R u7 Z1137 7),(R Z7772 u98 98),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u64 (R u62 Z3277 62) 64),(R Z5120 u84 84),(R (R Z5707 u100 100) u127 127)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z3712,(R Z5270 u86 86),(R (R (R Z6885 u70 70) u74 74) u77 77)⟩,⟨(R (R (R Z2187 u74 74) u98 98) u110 110),(R Z4415 u93 93),Z5406,(R (R (R Z7077 u74 74) u80 80) u104 104)⟩⟩,⟨⟨⟨(R u12 Z553 12),(R Z7527 u82 82),(R u12 Z553 12),(R u12 Z553 12)⟩,(R u126 (R u120 Z2809 120) 126),(R Z5030 u78 78),(R Z5607 u127 127)⟩,⟨(R (R Z1313 u30 30) u58 58),Z3437,(R Z5148 u84 84),Z5772⟩,⟨Z1773,Z3780,Z5318,(R (R Z6905 u70 70) u85 85)⟩,⟨Z2250,(R Z4619 u127 127),Z5438,(R Z7103 u74 74)⟩⟩,⟨⟨⟨(R u7 Z707 7),Z7596,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u121 Z2959 121),(R (R Z5066 u84 84) u86 86),(R Z5631 u127 127)⟩,⟨(R u12 Z1397 12),Z3534,(R Z5185 u84 84),(R Z5812 u117 117)⟩,⟨Z1925,Z3864,(R Z5353 u100 100),(R (R Z6953 u70 70) u82 82)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R (R Z4907 u78 78) u84 84) u93 93),Z5481,(R (R Z7203 u82 82) u85 85)⟩⟩,⟨⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R (R Z7700 u88 88) u104 104),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,(R u121 Z3047 121),(R Z5092 u84 84),(R (R Z5668 u100 100) u117 117)⟩,⟨(R u12 Z1414 12),Z3633,(R (R Z5230 u86 86) u93 93),Z5855⟩,⟨(R (R Z2054 u8 8) u56 56),(R (R Z4187 u84 84) u127 127),(R Z5381 u127 127),(R (R Z7004 u70 70) u104 104)⟩,⟨Z2463,(R Z4947 u78 78),(R Z5519 u93 93),Z7258⟩⟩⟩,⟨⟨⟨⟨(R u12 Z453 12),(R Z7457 u80 80),(R u12 Z453 12),(R u12 Z453 12)⟩,(R u116 Z2647 116),(R Z5010 u78 78),(R (R Z5576 u93 93) u127 127)⟩,⟨Z1193,Z3372,(R Z5125 u84 84),Z5736⟩,⟨Z1614,Z3718,(R Z5290 u86 86),(R (R (R Z6889 u70 70) u74 74) u85 85)⟩,⟨Z2210,(R Z4467 u127 127),(R Z5413 u117 117),(R (R (R Z7084 u74 74) u82 82) u88 88)⟩⟩,⟨⟨⟨(R u12 Z569 12),(R (R Z7534 u82 82) u104 104),(R u12 Z569 12),(R u12 Z569 12)⟩,Z2836,(R (R Z5041 u78 78) u127 127),Z5612⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),Z3456,(R (R Z5156 u84 84) u127 127),Z5781⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3801,(R Z5338 u93 93),(R (R Z6923 u70 70) u77 77)⟩,⟨(R u12 Z2257 12),Z4667,(R Z5444 u100 100),(R Z7128 u74 74)⟩⟩,⟨⟨⟨(R u7 Z723 7),Z7601,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u126 (R u121 Z2997 121) 126),(R Z5075 u84 84),(R Z5639 u117 117)⟩,⟨(R u12 Z1402 12),Z3564,(R Z5193 u86 86),(R Z5822 u127 127)⟩,⟨(R (R Z1949 u46 46) u54 54),Z3881,(R (R Z5359 u100 100) u117 117),(R Z6962 u70 70)⟩,⟨Z2402,(R (R Z4913 u78 78) u84 84),Z5497,Z7217⟩⟩,⟨⟨⟨(R (R Z994 u4 4) u52 52),(R Z7736 u104 104),(R (R Z994 u4 4) u52 52),(R (R Z994 u4 4) u52 52)⟩,(R u116 Z3117 116),(R Z5096 u84 84),(R Z5675 u100 100)⟩,⟨Z1433,Z3645,(R Z5236 u86 86),(R Z5862 u127 127)⟩,⟨(R u57 Z2089 57),(R Z4231 u86 86),Z5388,(R Z7044 u74 74)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z4953 u78 78),(R (R Z5525 u93 93) u100 100),(R (R Z7297 u77 77) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7322 u77 77),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z2560,(R (R Z4966 u78 78) u93 93),(R Z5535 u93 93)⟩,⟨⟨Z1082,(R Z7749 u104 104),Z1082,Z1082⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R Z5108 u84 84) u93 93),(R (R Z5692 u100 100) u127 127)⟩,⟨(R (R Z1470 u30 30) u61 61),Z3689,(R (R Z5246 u86 86) u127 127),(R (R Z6032 u70 70) u74 74)⟩,⟨Z2136,Z4283,(R Z5396 u127 127),(R (R Z7061 u74 74) u77 77)⟩⟩,⟨⟨⟨(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R (R Z7508 u82 82) u85 85),(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79)⟩,(R u120 (R u116 Z2703 116) 120),(R Z5019 u78 78),(R Z5591 u100 100)⟩,⟨(R u57 Z1242 57),Z3382,(R (R Z5131 u84 84) u100 100),(R (R Z5749 u117 117) u127 127)⟩,⟨(R u1 Z1666 1),Z3741,(R Z5301 u86 86),(R (R Z6894 u70 70) u74 74)⟩,⟨Z2230,Z4535,(R Z5429 u93 93),(R (R Z7091 u74 74) u82 82)⟩⟩,⟨⟨⟨Z653,(R Z7578 u88 88),Z653,Z653⟩,(R u57 Z2945 57),(R (R Z5056 u78 78) u127 127),Z5620⟩,⟨Z1372,Z3505,(R Z5170 u84 84),Z5790⟩,⟨Z1823,Z3823,Z5344,(R (R Z6936 u70 70) u80 80)⟩,⟨Z2271,Z4703,Z5466,(R Z7138 u74 74)⟩⟩,⟨⟨⟨Z877,(R (R Z7634 u85 85) u88 88),Z877,Z877⟩,(R u57 Z3022 57),(R Z5082 u84 84),(R Z5646 u127 127)⟩,⟨Z1407,Z3572,(R Z5206 u86 86),(R Z5833 u117 117)⟩,⟨(R u7 Z1987 7),(R Z4113 u78 78),(R Z5372 u127 127),(R (R Z6983 u70 70) u88 88)⟩,⟨Z2428,(R (R Z4927 u78 78) u86 86),(R Z5508 u127 127),(R Z7241 u88 88)⟩⟩⟩,⟨⟨⟨⟨Z267,(R (R (R Z7436 u80 80) u88 88) u98 98),Z267,Z267⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4983 u78 78),(R Z5564 u93 93)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z7765,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u64 (R u62 Z3267 62) 64),(R Z5117 u84 84),(R (R Z5701 u100 100) u127 127)⟩,⟨Z1560,Z3707,(R Z5263 u86 86),(R Z6364 u82 82)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z4311 u127 127),Z5401,(R (R Z7073 u74 74) u80 80)⟩⟩,⟨⟨⟨(R u12 Z549 12),(R Z7522 u82 82),(R u12 Z549 12),(R u12 Z549 12)⟩,(R (R Z2743 u54 54) u61 61),(R Z5024 u78 78),(R Z5596 u100 100)⟩,⟨(R (R Z1310 u30 30) u58 58),Z3388,(R (R (R Z5137 u84 84) u100 100) u127 127),(R Z5767 u127 127)⟩,⟨Z1726,Z3775,(R (R (R Z5309 u86 86) u117 117) u127 127),(R (R Z6898 u70 70) u74 74)⟩,⟨Z2244,(R Z4587 u127 127),Z5434,(R (R Z7099 u74 74) u98 98)⟩⟩,⟨⟨⟨(R (R Z675 u30 30) u46 46),(R Z7592 u104 104),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u121 Z2952 121),(R (R (R Z5061 u84 84) u86 86) u100 100),Z5626⟩,⟨Z1392,Z3527,(R (R Z5177 u84 84) u127 127),(R Z5807 u117 117)⟩,⟨(R (R (R Z1919 u69 69) u97 97) u103 103),Z3859,Z5350,(R (R (R Z6941 u70 70) u80 80) u104 104)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z4904 u78 78) u84 84) u86 86),Z5476,(R Z7167 u74 74)⟩⟩,⟨⟨⟨Z938,(R Z7693 u88 88),Z938,Z938⟩,(R u57 Z3033 57),(R Z5089 u84 84),(R Z5661 u100 100)⟩,⟨(R u12 Z1411 12),Z3596,(R Z5216 u86 86),(R Z5848 u117 117)⟩,⟨Z2041,(R Z4139 u84 84),Z5377,(R Z6997 u70 70)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R Z4940 u78 78) u100 100),(R Z5515 u93 93),Z7250⟩⟩⟩,⟨⟨⟨⟨(R (R u7 Z317 7) u8 8),(R Z7444 u80 80),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,(R Z2635 u52 52),(R (R Z4997 u78 78) u100 100),(R Z5570 u93 93)⟩,⟨⟨(R u7 Z1139 7),(R Z7777 u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u64 (R u62 Z3280 62) 64),(R Z5121 u84 84),Z5715⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),Z3713,(R (R Z5276 u86 86) u127 127),(R (R (R Z6886 u70 70) u74 74) u80 80)⟩,⟨(R (R (R Z2188 u74 74) u98 98) u110 110),(R (R Z4419 u93 93) u127 127),(R Z5407 u127 127),(R (R Z7078 u74 74) u80 80)⟩⟩,⟨⟨⟨(R u12 Z558 12),(R Z7528 u82 82),(R u12 Z558 12),(R u12 Z558 12)⟩,(R u126 (R u120 Z2812 120) 126),(R (R Z5035 u78 78) u127 127),Z5608⟩,⟨(R (R Z1314 u30 30) u58 58),Z3439,(R Z5150 u84 84),(R Z5773 u127 127)⟩,⟨Z1787,Z3782,Z5319,(R (R Z6906 u70 70) u88 88)⟩,⟨(R u12 Z2251 12),Z4623,(R Z5439 u117 117),(R (R (R Z7107 u74 74) u85 85) u88 88)⟩⟩,⟨⟨⟨(R u7 Z710 7),(R Z7597 u98 98),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u121 Z2964 121),(R (R Z5071 u84 84) u86 86),Z5636⟩,⟨Z1399,Z3545,(R (R Z5188 u84 84) u117 117),(R (R Z5813 u117 117) u127 127)⟩,⟨Z1928,Z3866,(R Z5354 u100 100),(R (R Z6955 u70 70) u82 82)⟩,⟨(R (R Z2344 u77 77) u110 110),(R (R (R Z4909 u78 78) u84 84) u100 100),Z5482,(R (R Z7204 u82 82) u88 88)⟩⟩,⟨⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z7701 u88 88),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,(R u121 Z3048 121),(R Z5093 u84 84),(R Z5670 u100 100)⟩,⟨Z1421,Z3635,(R (R Z5233 u86 86) u93 93),(R Z5856 u127 127)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z4191 u86 86),Z5382,(R Z7005 u70 70)⟩,⟨Z2472,(R Z4950 u78 78),(R (R Z5520 u93 93) u127 127),(R Z7260 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u12 Z456 12),(R Z7483 u80 80),(R u12 Z456 12),(R u12 Z456 12)⟩,(R u116 Z2649 116),(R Z5013 u78 78),(R Z5579 u93 93)⟩,⟨(R Z1203 u8 8),Z3373,(R (R Z5126 u84 84) u127 127),(R Z5737 u127 127)⟩,⟨Z1623,Z3719,(R (R Z5291 u86 86) u127 127),(R (R (R Z6890 u70 70) u74 74) u88 88)⟩,⟨Z2212,(R Z4477 u100 100),(R (R Z5414 u117 117) u127 127),(R (R Z7085 u74 74) u82 82)⟩⟩,⟨⟨⟨(R u12 (R Z570 u4 4) 12),(R Z7535 u82 82),(R u12 (R Z570 u4 4) 12),(R u12 (R Z570 u4 4) 12)⟩,(R (R u120 (R (R Z2928 u88 88) u104 104) 120) u128 128),(R Z5045 u78 78),Z5615⟩,⟨Z1341,Z3458,(R Z5159 u84 84),(R Z5782 u127 127)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3805,(R (R Z5339 u93 93) u127 127),(R (R (R Z6924 u70 70) u77 77) u98 98)⟩,⟨(R u12 Z2258 12),Z4675,(R Z5445 u100 100),(R (R Z7129 u74 74) u98 98)⟩⟩,⟨⟨⟨(R u12 Z770 12),(R Z7608 u98 98),(R u12 Z770 12),(R u12 Z770 12)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z5076 u84 84) u100 100),Z5641⟩,⟨Z1403,Z3566,(R Z5195 u86 86),Z5826⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u104 104) u110 110),(R Z4059 u78 78),(R Z5361 u100 100),(R (R Z6972 u70 70) u85 85)⟩,⟨Z2404,(R (R Z4914 u78 78) u84 84),(R Z5498 u127 127),Z7218⟩⟩,⟨⟨⟨(R (R Z996 u4 4) u52 52),Z7737,(R (R Z996 u4 4) u52 52),(R (R Z996 u4 4) u52 52)⟩,(R Z3120 u128 128),(R Z5100 u84 84),(R Z5678 u100 100)⟩,⟨(R (R Z1441 u76 76) u84 84),Z3658,(R Z5237 u86 86),(R Z5864 u117 117)⟩,⟨(R u57 Z2095 57),(R (R Z4251 u86 86) u127 127),(R Z5389 u127 127),(R Z7049 u74 74)⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R Z4954 u78 78) u100 100),(R (R Z5526 u93 93) u100 100),(R (R Z7298 u77 77) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12390 ok12390)
