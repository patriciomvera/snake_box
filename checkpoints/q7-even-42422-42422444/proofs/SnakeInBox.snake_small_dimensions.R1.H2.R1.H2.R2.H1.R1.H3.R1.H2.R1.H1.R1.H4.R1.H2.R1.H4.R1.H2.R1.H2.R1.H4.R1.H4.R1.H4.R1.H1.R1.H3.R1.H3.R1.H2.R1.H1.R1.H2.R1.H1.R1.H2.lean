import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s16682 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125359358771296) (lf 90117) (lf 90117)) (node (lf 16040468655) (lf 91264834388006) (lf 16040468655) (lf 16040468655)) (lf 122610245099727) (lf 112159246352395)) (node (node (lf 42333143932933) (lf 8191102041038283653128) (lf 42333143932933) (lf 42333143932933)) (lf 1613893) (lf 7584161865) (lf 15436144742)) (node (node (lf 12282224791) (lf 738667309400621068) (lf 12282224791) (lf 12282224791)) (lf 981897982156300426) (lf 3195139) (lf 1117002666804314164)) (node (node (lf 55528894275619) (lf 8191102050933888303130) (lf 55528894275619) (lf 55528894275619)) (lf 1761367) (lf 3342661) (lf 8265105225299742343240))) (node (node (node (lf 1204363) (lf 630578716770140168) (lf 1204363) (lf 1204363)) (node (lf 12282388627) (lf 828759095439196208) (lf 12282388627) (lf 12282388627)) (lf 1843422) (lf 123154631229492)) (node (node (lf 1695889) (lf 828737103596027912) (lf 1695889) (lf 1695889)) (lf 125907840311429) (lf 1974385) (lf 12214255644)) (node (node (lf 972878684649324680) (lf 76972793921548) (lf 972878684649324680) (lf 972878684649324680)) (lf 1695823) (lf 3260687) (lf 868404)) (node (node (lf 1035927981061849222) (lf 6979895328) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1777753) (lf 3342673) (lf 136352864600136))) (node (node (node (lf 10000343173) (lf 675614716265152520) (lf 10000343173) (lf 10000343173)) (node (lf 9076653869361651826838) (lf 1071957873766760504) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1603336999258325028) (lf 136348502523962)) (node (node (lf 3288473609) (lf 909801898499457032) (lf 3288473609) (lf 3288473609)) (lf 57729259987013) (lf 1666396739890462770) (lf 15301640220)) (node (node (lf 2214846491) (lf 81368558338068) (lf 2214846491) (lf 2214846491)) (lf 53331750363153) (lf 3440925) (lf 119858981978166)) (node (node (lf 3825508361) (lf 792723699068698660) (lf 3825508361) (lf 3825508361)) (lf 123709622509769) (lf 3342687) (lf 8412724220483030745172))) (node (node (node (lf 1368199) (lf 6493992579054663139336) (lf 1368199) (lf 1368199)) (node (lf 34638576148511) (lf 118754235842640) (lf 34638576148511) (lf 34638576148511)) (lf 108203214755541699262988326) (lf 1117010364392734806)) (node (node (lf 10403111059) (lf 6272586616372495335436) (lf 10403111059) (lf 10403111059)) (lf 99135754527527676485877828) (lf 16577781943) (lf 14362001452)) (node (node (lf 10625756950164884652048) (lf 7231952421693516349462) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 14698569923) (lf 3473717) (lf 1117010363385823290)) (node (node (lf 24741897609229) (lf 7969786164642314584102) (lf 24741897609229) (lf 24741897609229)) (lf 1558297154224275482) (lf 3359091) (lf 9150593984532266614870)))) (node (node (node (node (lf 155659) (lf 136354475212896) (lf 155659) (lf 155659)) (node (lf 16040452263) (lf 8781559997477323096102) (lf 16040452263) (lf 16040452263)) (lf 1008928926708973726) (lf 123154631229468)) (node (node (lf 81000834017446539126980612) (lf 6789167505832317108232) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 55531042086981) (lf 1630363545429098538) (lf 16107044875)) (node (node (lf 10134659209) (lf 7969741114352389636108) (lf 10134659209) (lf 10134659209)) (lf 44535388921925) (lf 3211529) (lf 1117009263874179124)) (node (node (lf 55528894341157) (lf 7969822186842263846938) (lf 55528894341157) (lf 55528894341157)) (lf 47834326425623) (lf 3260743) (lf 119860189937736))) (node (node (node (lf 1597587) (lf 630578719320277000) (lf 1597587) (lf 1597587)) (node (lf 1387137825643986964) (lf 882806686732550200) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 6913040483) (lf 136348770959412)) (node (node (lf 1302663) (lf 855758700689211400) (lf 1302663) (lf 1302663)) (lf 8412634141899923931268) (lf 62129454063665) (lf 13422362652)) (node (node (lf 50031738724379) (lf 6051225691885624573972) (lf 50031738724379) (lf 50031738724379)) (lf 7449747535) (lf 3227925) (lf 1116992771199549494)) (node (node (lf 3825524773) (lf 6494001601647080685604) (lf 3825524773) (lf 3825524773)) (lf 53332287348809) (lf 3490133) (lf 8412724216084984234060))) (node (node (node (lf 11074117765) (lf 693629114103578632) (lf 11074117765) (lf 11074117765)) (node (lf 66524279136309) (lf 999906876395864132) (lf 66524279136309) (lf 66524279136309)) (lf 15369781412) (lf 1138746)) (node (node (lf 5436219409) (lf 8191327221019652587528) (lf 5436219409) (lf 5436219409)) (lf 44535120453641) (lf 1859795) (lf 16643981340)) (node (node (lf 2080595991) (lf 747678908983590932) (lf 2080595991) (lf 2080595991)) (lf 101553901350691461298454544) (lf 3244321) (lf 8486529194683838267446)) (node (node (lf 7046897713) (lf 828752498369429540) (lf 7046897713) (lf 7046897713)) (lf 16711885015) (lf 3424613) (lf 123159530176596))) (node (node (node (lf 13490069641) (lf 738665110377365512) (lf 13490069641) (lf 13490069641)) (lf 1564849) (lf 135255434215590) (lf 14630838362)) (node (node (lf 46732801187861) (lf 693631313126834188) (lf 46732801187861) (lf 46732801187861)) (lf 14497161412) (lf 8121032793) (lf 15301640236)) (node (node (lf 1297089471455658000) (lf 738675003700281370) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 46734814781461) (lf 3424567) (lf 1117018059967332410)) (node (node (lf 1351104630041640972) (lf 7010591501604692099110) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 122060489244874) (lf 3539315) (lf 126458199326806)))) (node (node (node (node (lf 1106053) (lf 136354743648356) (lf 1106053) (lf 1106053)) (node (lf 16174686353) (lf 999890383721447462) (lf 16174686353) (lf 16174686353)) (lf 1843297) (lf 100064886702124)) (node (node (lf 112159649513604) (lf 792708306576998408) (lf 112159649513604) (lf 112159649513604)) (lf 125907571876035) (lf 62129856897071) (lf 3490021404)) (node (node (lf 14563860617) (lf 765688909446594572) (lf 14563860617) (lf 14563860617)) (lf 1495239061920104516) (lf 3178765) (lf 1117012562409111604)) (node (node (lf 125355399856260) (lf 765702099425329184) (lf 125355399856260) (lf 125355399856260)) (lf 103367511432038939215151126) (lf 3162443) (lf 8855464086054305038408))) (node (node (node (lf 872488965) (lf 5682263782215928414216) (lf 872488965) (lf 872488965)) (node (lf 34638307581975) (lf 972878680487936056) (lf 34638307581975) (lf 34638307581975)) (lf 7181459491) (lf 954863185889493046)) (node (node (lf 1695919) (lf 7969876220142187741192) (lf 1695919) (lf 1695919)) (lf 47834058006599) (lf 16175186096) (lf 1008923970718318620)) (node (node (lf 119857170497674) (lf 7010456383720266088468) (lf 119857170497674) (lf 119857170497674)) (lf 7449731143) (lf 3211543) (lf 8265096208204882935862)) (node (node (lf 3288653833) (lf 7969741127546529169444) (lf 3288653833) (lf 3288653833)) (lf 66526963769429) (lf 3277145) (lf 9150666036628746534988))) (node (node (node (lf 13221798021) (lf 792708304429383688) (lf 13221798021) (lf 13221798021)) (node (lf 16711622839) (lf 6979977286) (lf 16711622839) (lf 16711622839)) (lf 1892455) (lf 1117004867103031372)) (node (node (lf 1543675923) (lf 6051198665889813790732) (lf 1543675923) (lf 1543675923)) (lf 48933703852101) (lf 8121147495) (lf 136347495383084)) (node (node (lf 6375858207) (lf 81370840350740) (lf 6375858207) (lf 6375858207)) (lf 6107619411) (lf 3375405) (lf 12214681654)) (node (node (lf 58827831877675) (lf 8191327236412815376420) (lf 58827831877675) (lf 58827831877675)) (lf 16711885013) (lf 3408231) (lf 126458065109076))) (node (node (node (lf 352267) (lf 6272640657369000624136) (lf 352267) (lf 352267)) (lf 1597507) (lf 62129454243913) (lf 1117015861950873696)) (node (node (lf 14295408787) (lf 765688905285763084) (lf 14295408787) (lf 14295408787)) (lf 1663051) (lf 16712122584) (lf 963870381587218484)) (node (node (lf 12013838499) (lf 855768595756744730) (lf 12013838499) (lf 12013838499)) (lf 1531270608053633044) (lf 3506491) (lf 16643981370)) (node (node (lf 3288719399) (lf 828753596270444582) (lf 3288719399) (lf 3288719399)) (lf 1826911) (lf 3449251) (lf 8412724223781565628506)))) (node (node (node (node (lf 1597573) (lf 16107044970) (lf 1597573) (lf 1597573)) (node (lf 3959857203) (lf 828755796904312874) (lf 3959857203) (lf 3959857203)) (lf 6510338081) (lf 136348770959404)) (node (node (lf 1187979) (lf 7010591485112017682440) (lf 1187979) (lf 1187979)) (lf 125907840344261) (lf 131957436235950) (lf 125351036878876)) (node (node (lf 14564139157) (lf 76972793839628) (lf 14564139157) (lf 14564139157)) (lf 13758972100) (lf 3326221) (lf 1117018059967332404)) (node (node (lf 127005875298467) (lf 828753594659684384) (lf 127005875298467) (lf 127005875298467)) (lf 1108007568621101266) (lf 3178833) (lf 1117002666804592712))) (node (node (node (lf 2483134469) (lf 666607517010395144) (lf 2483134469) (lf 2483134469)) (node (lf 7010591510958326464662) (lf 972878680488017976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1876069) (lf 1008906381418037302)) (node (node (lf 2214731789) (lf 972852292208869384) (lf 2214731789) (lf 2214731789)) (lf 98531217785703672605851654) (lf 974899) (lf 1026943867054456860)) (node (node (lf 15944730714125) (lf 747678904554356756) (lf 15944730714125) (lf 15944730714125)) (lf 16040845519) (lf 3162395) (lf 8855401025763917086774)) (node (node (lf 7046750217) (lf 7010528450110397169700) (lf 7046750217) (lf 7046750217)) (lf 12691900407449987498056) (lf 3440987) (lf 963886875604074580))) (node (node (node (lf 319495) (lf 74772159660040) (lf 319495) (lf 319495)) (node (lf 1414164371814629402) (lf 1071978764487606342) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 61029808365639) (lf 14228185172)) (node (node (lf 1812127763) (lf 7010429357724455305228) (lf 1812127763) (lf 1812127763)) (lf 57730333810761) (lf 16712130791) (lf 13690830892)) (node (node (lf 12819095703) (lf 8191048005539336503318) (lf 12819095703) (lf 12819095703)) (lf 14430150867) (lf 3522861) (lf 13422362682)) (node (node (lf 11678343306) (lf 765703203097755686) (lf 11678343306) (lf 11678343306)) (lf 9150593986187843240136) (lf 3457387) (lf 136353669906516))) (node (node (node (lf 1400971) (lf 747672309632122888) (lf 1400971) (lf 1400971)) (lf 13624713411) (lf 7584161893) (lf 1117018061242564708)) (node (node (lf 10256632915856606773254) (lf 6125057699778824273932) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 113813212455107) (lf 991345) (lf 12214255668)) (node (node (lf 12013887651) (lf 6493992588950267789338) (lf 12013887651) (lf 12013887651)) (lf 118761551708308) (lf 3178821) (lf 8265096218100487585864)) (node (node (lf 4228243495) (lf 8781478932684030279718) (lf 4228243495) (lf 4228243495)) (lf 12913153249393488019486) (lf 3187075) (lf 126458467762266))))) (node (node (node (node (node (lf 155653) (lf 126458870415456) (lf 155653) (lf 155653)) (node (lf 12819226795) (lf 999890383050162214) (lf 12819226795) (lf 12819226795)) (lf 122610245099679) (lf 9328558108)) (node (node (lf 42334217805837) (lf 747672311913824264) (lf 42334217805837) (lf 42334217805837)) (lf 46734412161093) (lf 8121032777) (lf 136348770959466)) (node (node (lf 14429708439) (lf 738667311682322444) (lf 14429708439) (lf 14429708439)) (lf 981896882577490058) (lf 3219847) (lf 13422362676)) (node (node (lf 3557138469) (lf 6494019610548032061466) (lf 3557138469) (lf 3557138469)) (lf 52232775721031) (lf 3162439) (lf 963880278534307912))) (node (node (node (lf 1335435) (lf 6124949611188743929864) (lf 1335435) (lf 1335435)) (node (lf 1387139475112869924) (lf 8781478938181588418608) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 15101313240) (lf 125353654517812)) (node (node (lf 1302667) (lf 7969822176946659196936) (lf 1302667) (lf 1302667)) (lf 125908377182341) (lf 62129856913489) (lf 475164)) (node (node (lf 118759605059720) (lf 972854492306014220) (lf 118759605059720) (lf 118759605059720)) (lf 5436465227) (lf 3326223) (lf 16107044916)) (node (node (lf 1035927981531652230) (lf 118754235842592) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 53332287348821) (lf 3375445) (lf 9150539935839179931724))) (node (node (node (lf 11074084997) (lf 675614717875765256) (lf 11074084997) (lf 11074084997)) (node (lf 9076653868811560468630) (lf 107757508804676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1603338648727093284) (lf 136348770959418)) (node (node (lf 5435957257) (lf 972852292208951304) (lf 5435957257) (lf 5435957257)) (lf 40136939708425) (lf 2023651) (lf 15435874332)) (node (node (lf 2214846487) (lf 6272631656766815633428) (lf 2214846487) (lf 2214846487)) (lf 101553310987325458780586000) (lf 3490077) (lf 8486511180285328752694)) (node (node (lf 7046897701) (lf 7969786163542802956324) (lf 7046897701) (lf 7046897701)) (lf 15101272279) (lf 3514795) (lf 8486511196778003169364))) (node (node (node (lf 1122313) (lf 6789140484234552836104) (lf 1122313) (lf 1122313)) (node (lf 12819292319) (lf 130849266532432) (lf 12819292319) (lf 12819292319)) (lf 135255904018658) (lf 14362402902)) (node (node (lf 12013723795) (lf 6493947545257412608012) (lf 12013723795) (lf 12013723795)) (lf 99135754527523827993837576) (lf 16577650871) (lf 14630469676)) (node (node (lf 1297089471455674396) (lf 8191183113528157863958) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 14698569875) (lf 3506485) (lf 14362001466)) (node (node (lf 26941055082509) (lf 8191147093527231856678) (lf 26941055082509) (lf 26941055082509)) (lf 1558297154224209946) (lf 3391859) (lf 123159664394326)))) (node (node (node (node (lf 548875) (lf 8855473108646722584676) (lf 548875) (lf 548875)) (node (lf 16040583343) (lf 91266445082662) (lf 16040583343) (lf 16040583343)) (lf 1008928926708908190) (lf 136348770959388)) (node (node (lf 79174300680324) (lf 6789194527430081380360) (lf 79174300680324) (lf 79174300680324)) (lf 97926090784102505085681668) (lf 1630361895557480490) (lf 16644104312)) (node (node (lf 12416376981) (lf 747674510937079820) (lf 12416376981) (lf 12416376981)) (lf 44535388921869) (lf 3227913) (lf 14227767348)) (node (node (lf 11074289796) (lf 8191183115727181119514) (lf 11074289796) (lf 11074289796)) (lf 52232641372183) (lf 3424585) (lf 1008916274808094792))) (node (node (node (lf 1597603) (lf 630578719991365640) (lf 1597603) (lf 1597603)) (node (lf 1387139475112755220) (lf 882806687403638840) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 7181475939) (lf 1105972)) (node (node (lf 1695879) (lf 855758701360300040) (lf 1695879) (lf 1695879)) (lf 8412670170696942895236) (lf 1974510) (lf 13690830876)) (node (node (lf 85231410240267290920763402) (lf 6125012668180596998164) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 5302214727) (lf 3277077) (lf 9150485880549023481910)) (node (node (lf 2617548809) (lf 6789149506826970382372) (lf 2617548809) (lf 2617548809)) (lf 66526963769431) (lf 3539285) (lf 123158993305676))) (node (node (node (lf 13221601413) (lf 693629116385280008) (lf 13221601413) (lf 13221601413)) (node (lf 8120639543) (lf 111057654333510) (lf 8120639543) (lf 8120639543)) (lf 125909249589412) (lf 1026930675532202056)) (node (node (lf 9731940489) (lf 972852293282758664) (lf 9731940489) (lf 9731940489)) (lf 57730333745223) (lf 1859763) (lf 136347495333932)) (node (node (lf 4228112411) (lf 6789167512429386874900) (lf 4228112411) (lf 4228112411)) (lf 1728595) (lf 3277089) (lf 125356540198966)) (node (node (lf 7046832137) (lf 882795693897973796) (lf 7046832137) (lf 7046832137)) (lf 123709622493385) (lf 3457381) (lf 8486529211176512684116))) (node (node (node (lf 900799099506311300) (lf 738665111048454152) (lf 900799099506311300) (lf 900799099506311300)) (lf 12819308721) (lf 135255904018598) (lf 14630871130)) (node (node (lf 10182836931262867980292) (lf 7969687071156861091852) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 13490487432) (lf 8121032761) (lf 868396)) (node (node (lf 1335331) (lf 747682203089240090) (lf 1335331) (lf 1335331)) (lf 48933972254741) (lf 3359035) (lf 15301640250)) (node (node (lf 1351106279510409228) (lf 7231952430489609371686) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 122060489244826) (lf 3252619) (lf 1117010363385987158)))) (node (node (node (node (lf 1138821) (lf 9150666050922397696102) (lf 1138821) (lf 1138821)) (node (lf 131953275027600) (lf 6789194546121779052586) (lf 131953275027600) (lf 131953275027600)) (lf 53332690018385) (lf 125353654517804)) (node (node (lf 253969) (lf 7969786148149640167432) (lf 253969) (lf 253969)) (lf 125907840311491) (lf 132507192058063) (lf 125351036813340)) (node (node (lf 14564139159) (lf 792710507210866700) (lf 14564139159) (lf 14564139159)) (lf 1495237412451287052) (lf 3195149) (lf 14630469684)) (node (node (lf 15302172804) (lf 792723697592205344) (lf 15302172804) (lf 15302172804)) (lf 122610110882003) (lf 3195211) (lf 9150611991234194735176))) (node (node (node (lf 1409359877) (lf 6272559592575707807752) (lf 1409359877) (lf 1409359877)) (node (lf 93696104730989123407855638) (lf 999900278654812216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15504023779) (lf 963870384875814966)) (node (node (lf 7600842271574581133446) (lf 882780300735184904) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 56630151028807) (lf 1974448) (lf 1117010363385823260)) (node (node (lf 981871590588432522) (lf 693635711173345300) (lf 981871590588432522) (lf 981871590588432522)) (lf 7449862223) (lf 3227927) (lf 9150539923744552026166)) (node (node (lf 7046832167) (lf 8191102056431446442020) (lf 7046832167) (lf 7046832167)) (lf 66526426865737) (lf 3342681) (lf 131955086458956))) (node (node (node (lf 1105927) (lf 828737101985218568) (lf 1105927) (lf 1105927)) (node (lf 16711622839) (lf 130849266335814) (lf 16711622839) (lf 16711622839)) (lf 61029942616135) (lf 13691347020)) (node (node (lf 1812111379) (lf 6124985642184786214924) (lf 1812111379) (lf 1812111379)) (lf 57729796874309) (lf 8121147479) (lf 1117002666804314156)) (node (node (lf 10671579287) (lf 81370840432660) (lf 10671579287) (lf 10671579287)) (lf 5839151123) (lf 3391789) (lf 131953610063926)) (node (node (lf 58827831894059) (lf 999889284209819684) (lf 58827831894059) (lf 58827831894059)) (lf 15101272265) (lf 3424615) (lf 1117009263874359380))) (node (node (node (lf 614411) (lf 6494001586253917896712) (lf 614411) (lf 614411)) (lf 4765294659) (lf 7584161895) (lf 15033491552)) (node (node (lf 14295408773) (lf 828739301008474124) (lf 14295408773) (lf 14295408773)) (lf 58829979623499) (lf 16712122552) (lf 1008906378532012084)) (node (node (lf 15235063971) (lf 84667093221402) (lf 15235063971) (lf 15235063971)) (lf 1531272257522401300) (lf 3522875) (lf 9150503904843137646664)) (node (node (lf 4228259887) (lf 7969822193439333613606) (lf 4228259887) (lf 4228259887)) (lf 53332690034775) (lf 3473785) (lf 123159932829786)))) (node (node (node (node (lf 1204359) (lf 16643981418) (lf 1204359) (lf 1204359)) (node (lf 3557187619) (lf 8191327239711350259754) (lf 3557187619) (lf 3557187619)) (lf 53332287299617) (lf 1138732)) (node (node (lf 1187975) (lf 7231952413996934955016) (lf 1187975) (lf 1187975)) (lf 125908377215173) (lf 131957436039342) (lf 126450682724380)) (node (node (lf 101165137297544) (lf 1071933684510670860) (lf 101165137297544) (lf 101165137297544)) (lf 13758972044) (lf 3162383) (lf 15301640244)) (node (node (lf 127005875364007) (lf 91264834125856) (lf 127005875364007) (lf 127005875364007)) (lf 999917878962176150) (lf 3211601) (lf 13422641224))) (node (node (node (lf 4630618117) (lf 666607518621007880) (lf 4630618117) (lf 4630618117)) (node (lf 9076653869361651925158) (lf 101162049732664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 57731139018789) (lf 12214919222)) (node (node (lf 3288473613) (lf 999873890375745544) (lf 3288473613) (lf 3288473613)) (lf 1646665) (lf 811091) (lf 15033171996)) (node (node (lf 18143888187405) (lf 765693303332274196) (lf 18143888187405) (lf 18143888187405)) (lf 53331750412361) (lf 3195163) (lf 9150548930943806783542)) (node (node (lf 3825606693) (lf 765702103586127908) (lf 3825606693) (lf 3825606693)) (lf 119311441764553) (lf 3490139) (lf 9150548947436481200212))) (node (node (node (lf 581639) (lf 999873890375434248) (lf 581639) (lf 581639)) (node (lf 1414162721943142426) (lf 130849266532422) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 56631493189671) (lf 14227767307)) (node (node (lf 10134659219) (lf 666609715362562060) (lf 10134659219) (lf 10134659219)) (lf 48933703852041) (lf 16712130775) (lf 1117009263874179116)) (node (node (lf 14966579351) (lf 6272631657866327261206) (lf 14966579351) (lf 14966579351)) (lf 14698586323) (lf 3375413) (lf 1117004865827602490)) (node (node (lf 11476942986) (lf 6789194543922755797030) (lf 11476942986) (lf 11476942986)) (lf 1794139) (lf 3539307) (lf 119861129461846))) (node (node (node (lf 1663115) (lf 7453232278088559411208) (lf 1663115) (lf 1663115)) (lf 14161584323) (lf 8121032805) (lf 15301640203)) (node (node (lf 10256777031044682629126) (lf 6272631652368769122316) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 120410416455883) (lf 991329) (lf 136347495383092)) (node (node (lf 15235113123) (lf 6789140494130157486106) (lf 15235113123) (lf 15235113123)) (lf 972894631594852500) (lf 3195205) (lf 954873079279550536)) (node (node (lf 7449600047) (lf 882796791127900198) (lf 7449600047) (lf 7449600047)) (lf 123710025195735) (lf 3219847) (lf 131956025983066))))) (node (node (node (node (node (lf 548869) (lf 15033253984) (lf 548869) (lf 548869)) (node (lf 16040452267) (lf 91266445000742) (lf 16040452267) (lf 16040452267)) (lf 1008928926708973774) (lf 100064886702108)) (node (node (lf 80999653353768227677749252) (lf 8781397851398063046664) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 55530505183301) (lf 61030076604459) (lf 868363)) (node (node (lf 14429905047) (lf 6789149493632830849036) (lf 14429905047) (lf 14429905047)) (lf 981897982089117834) (lf 3227907) (lf 13690830900)) (node (node (lf 6778363941) (lf 6789167515727921758234) (lf 6778363941) (lf 6778363941)) (lf 52232775720983) (lf 3211591) (lf 9150548940839411433544))) (node (node (node (lf 1597579) (lf 6493884492663606050824) (lf 1597579) (lf 1597579)) (node (lf 1387139475112869908) (lf 999895881279586352) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 1843416) (lf 126453166161972)) (node (node (lf 1433739) (lf 828737105206640648) (lf 1433739) (lf 1433739)) (lf 8412670172896167502018) (lf 7584211025) (lf 1035937872303685660)) (node (node (lf 118759605043336) (lf 1071933684510949388) (lf 118759605043336) (lf 118759605043336)) (lf 5436465223) (lf 3178773) (lf 16643981364)) (node (node (lf 8486322024707295297670) (lf 130849266532384) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 48934106603593) (lf 3391829) (lf 116561923440716))) (node (node (node (lf 13221568645) (lf 693629111553441800) (lf 13221568645) (lf 13221568645)) (node (lf 1515577) (lf 972885277557702724) (lf 1515577) (lf 1515577)) (lf 125909316706469) (lf 1105978)) (node (node (lf 3288604689) (lf 999873890375827464) (lf 3288604689) (lf 3288604689)) (lf 48933703852103) (lf 2023635) (lf 136347495776284)) (node (node (lf 4228128799) (lf 6789140490831622602772) (lf 4228128799) (lf 4228128799)) (lf 101553901283135817486237712) (lf 3178785) (lf 9150593966940080570422)) (node (node (lf 7046733833) (lf 792723701350400036) (lf 7046733833) (lf 7046733833)) (lf 136903762043081) (lf 3375461) (lf 1008922871877861460))) (node (node (node (lf 9740205138888510980100) (lf 7010501413119470108680) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105015575691422) (lf 999917871512141912) (lf 105015575691422) (lf 105015575691422)) (lf 1108016365720846502) (lf 14362435670)) (node (node (lf 12013756563) (lf 6789095450437302304780) (lf 12013756563) (lf 12013756563)) (lf 99135754527527676485877768) (lf 2039929) (lf 15033172012)) (node (node (lf 10625756950164884652048) (lf 828744801788035094) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 1744981) (lf 3522869) (lf 14630469690)) (node (node (lf 1351106279510458404) (lf 792724800862027814) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1558295504352788506) (lf 3424627) (lf 9150611998930776129622)))) (node (node (node (node (lf 548883) (lf 9150621013826612281444) (lf 548883) (lf 548883)) (node (lf 1450033) (lf 1071947978161913894) (lf 1450033) (lf 1450033)) (lf 1008928926440472734) (lf 229387)) (node (node (lf 918813498284261508) (lf 792708305905909768) (lf 918813498284261508) (lf 918813498284261508)) (lf 97926681079912863791333380) (lf 1957999) (lf 16643981323)) (node (node (lf 14563860629) (lf 8781397853597086302220) (lf 14563860629) (lf 14563860629)) (lf 42336231399437) (lf 3260681) (lf 1117010363385823284)) (node (node (lf 15302172834) (lf 828747000811290650) (lf 15302172834) (lf 15302172834)) (lf 65427317907479) (lf 3457353) (lf 9150593976835685220424))) (node (node (node (lf 7158066364012550996100) (lf 8190984947447971807240) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34638441930791) (lf 882806689014251576) (lf 34638441930791) (lf 34638441930791)) (lf 7181492323) (lf 425995)) (node (node (lf 1433759) (lf 882780298453483528) (lf 1433759) (lf 1433759)) (lf 8412670172896167501956) (lf 16175186096) (lf 1117009263874179100)) (node (node (lf 85232590831888008332066826) (lf 6272586620770541846548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 6375989323) (lf 3326229) (lf 109963377180726)) (node (node (lf 7046750245) (lf 7010510435711887654948) (lf 7046750245) (lf 7046750245)) (lf 66526426882121) (lf 3490135) (lf 9150611993433217990732))) (node (node (node (lf 11074183301) (lf 738665108095631368) (lf 11074183301) (lf 11074183301)) (node (lf 8120639541) (lf 1071967769371164742) (lf 8120639541) (lf 8120639541)) (lf 125909249589412) (lf 13422878792)) (node (node (lf 11879456909) (lf 999873891047030792) (lf 11879456909) (lf 11879456909)) (lf 48933166964745) (lf 1728691) (lf 426028)) (node (node (lf 4228112407) (lf 828743702276407316) (lf 4228112407) (lf 4228112407)) (lf 5839167571) (lf 3326241) (lf 126456051843126)) (node (node (lf 7046897673) (lf 90166933372964) (lf 7046897673) (lf 7046897673)) (lf 15101272277) (lf 3506533) (lf 9150611997831264501844))) (node (node (node (lf 106507) (lf 7969732104954111623176) (lf 106507) (lf 106507)) (lf 1515697) (lf 62129454243941) (lf 1026943867054456839)) (node (node (lf 10182981046450943836164) (lf 738667307118886924) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 14497161352) (lf 13872496543862660726840) (lf 16107044908)) (node (node (lf 11208532131) (lf 765696601867157530) (lf 11208532131) (lf 11208532131)) (lf 1531272257522516036) (lf 3440955) (lf 136347495776314)) (node (node (lf 1433647) (lf 828753595599355942) (lf 1433647) (lf 1433647)) (lf 120410617757850) (lf 3408249) (lf 131955757547606)))) (node (node (node (node (lf 1204357) (lf 131956831289446) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 792726999885283370) (lf 1466419) (lf 1466419)) (lf 53332690018337) (lf 126453166161964)) (node (node (lf 647215) (lf 792708308187611144) (lf 647215) (lf 647215)) (lf 125908377182403) (lf 132507192058031) (lf 136347495268380)) (node (node (lf 12416360585) (lf 828739304229896204) (lf 12416360585) (lf 12416360585)) (lf 1495239061920055308) (lf 3244301) (lf 1117015860944044084)) (node (node (lf 6912663591) (lf 828752495148040224) (lf 6912663591) (lf 6912663591)) (lf 135804653084887) (lf 3440973) (lf 125357748158536))) (node (node (node (lf 4630585349) (lf 6789068426640514777096) (lf 4630585349) (lf 4630585349)) (node (lf 105015642841239) (lf 101162049650744) (lf 105015642841239) (lf 105015642841239)) (lf 15369789635) (lf 981884783653765174)) (node (node (lf 1187857) (lf 909801896486158344) (lf 1187857) (lf 1187857)) (lf 56630687899719) (lf 974947) (lf 14362001436)) (node (node (lf 18143888236565) (lf 7969687075554907602964) (lf 18143888236565) (lf 18143888236565)) (lf 14966972619) (lf 3277079) (lf 116560447045686)) (node (node (lf 3825524745) (lf 747687705076613156) (lf 3825524745) (lf 3825524745)) (lf 66526963769417) (lf 3359067) (lf 136353133035596))) (node (node (node (lf 73735) (lf 74771488571400) (lf 73735) (lf 73735)) (node (lf 2039993) (lf 118754235842630) (lf 2039993) (lf 2039993)) (lf 61029942616103) (lf 1008922874092453972)) (node (node (lf 3422724115) (lf 6272559594774731063308) (lf 3422724115) (lf 3422724115)) (lf 44535120437257) (lf 8121147447) (lf 13422362668)) (node (node (lf 12819095707) (lf 8191327227616722354196) (lf 12819095707) (lf 12819095707)) (lf 6107586627) (lf 3440941) (lf 136351656640566)) (node (node (lf 58827831861283) (lf 6494019617145101828134) (lf 58827831861283) (lf 58827831861283)) (lf 16711950553) (lf 3359083) (lf 14227947604))) (node (node (node (lf 1155211) (lf 6789149491433807593480) (lf 1155211) (lf 1155211)) (lf 5033730115) (lf 8121032807) (lf 15033171979)) (node (node (lf 116558232961156) (lf 855760899175350284) (lf 116558232961156) (lf 116558232961156)) (lf 99739700883462732043010058) (lf 136905708208312) (lf 1026920777309929524)) (node (node (lf 12013854883) (lf 972862187813208090) (lf 12013854883) (lf 12013854883)) (lf 119311307415701) (lf 3350935) (lf 112163608428616)) (node (node (lf 7449485359) (lf 8191183122324250886182) (lf 7449485359) (lf 7449485359)) (lf 12913153249393756520526) (lf 3506553) (lf 125358956118106)))) (node (node (node (node (lf 1335431) (lf 136355548954736) (lf 1335431) (lf 1335431)) (node (lf 3959873587) (lf 999892582744703018) (lf 3959873587) (lf 3959873587)) (lf 6510223393) (lf 100064886702132)) (node (node (lf 1302673) (lf 828737102924939272) (lf 1302673) (lf 1302673)) (lf 125907571875973) (lf 1080995317645164718) (lf 426012)) (node (node (lf 118757323341960) (lf 8191264172823892541452) (lf 118757323341960) (lf 118757323341960)) (lf 112713499443340) (lf 3211535) (lf 15435874356)) (node (node (lf 819750800901554310) (lf 91266444738592) (lf 819750800901554310) (lf 819750800901554310)) (lf 1108004270019068054) (lf 3244369) (lf 9150666034429723279432))) (node (node (node (lf 4630683653) (lf 6789077433839769534472) (lf 4630683653) (lf 4630683653)) (node (lf 9076653869361651925142) (lf 972878681561825336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1603338648727339076) (lf 12214951990)) (node (node (lf 5435957261) (lf 74773770584072) (lf 5435957261) (lf 5435957261)) (lf 44535120453701) (lf 811059) (lf 1035953265466703900)) (node (node (lf 1279039888305635348) (lf 828743699054985236) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 53331750395977) (lf 3244315) (lf 117659958689846)) (node (node (lf 3288637449) (lf 6789194542823244169252) (lf 3288637449) (lf 3288637449)) (lf 136903762043093) (lf 3162463) (lf 117661971955796))) (node (node (node (lf 1122439) (lf 74773770272776) (lf 1122439) (lf 1122439)) (node (lf 1564735) (lf 999910174930747466) (lf 1564735) (lf 1564735)) (lf 61029808136231) (lf 1008923973335646294)) (node (node (lf 10403094675) (lf 6051225687487578062860) (lf 10403094675) (lf 10403094675)) (lf 57729796874249) (lf 16712130743) (lf 14227767340)) (node (node (lf 14966841503) (lf 6789140491931134230550) (lf 14966841503) (lf 14966841503)) (lf 14698602707) (lf 3391797) (lf 1117009263874179130)) (node (node (lf 26941055131685) (lf 792724798580326438) (lf 26941055131685) (lf 26941055131685)) (lf 52232909840411) (lf 3285391) (lf 8412724221582542372950))) (node (node (node (lf 1155085) (lf 747672310303211528) (lf 1155085) (lf 1155085)) (lf 15235326147) (lf 7047258185) (lf 15301959780)) (node (node (lf 10256777044239291965446) (lf 6789140486433576091660) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 8043708269824413548682) (lf 925793) (lf 475188)) (node (node (lf 1351717) (lf 6272640667264605274138) (lf 1351717) (lf 1351717)) (lf 117112082825364) (lf 3227973) (lf 9150539933640156676168)) (node (node (lf 11879702699) (lf 882796791798988838) (lf 11879702699) (lf 11879702699)) (lf 123710025195727) (lf 3416479) (lf 136354072559706))))) (node (node (node (node (node (lf 155655) (lf 131956428636256) (lf 155655) (lf 155655)) (node (lf 12819226791) (lf 909818391173873702) (lf 12819226791) (lf 12819226791)) (lf 8265145767599913156766) (lf 116557561364508)) (node (node (lf 81000833945388945089052676) (lf 6494019600652427411464) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 55531042054213) (lf 1630363545429098570) (lf 1138794)) (node (node (lf 7896026205551422750854) (lf 7453232280287582666764) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1679437) (lf 3178761) (lf 1008922871206674484)) (node (node (lf 6778429477) (lf 7010528444612839030810) (lf 6778429477) (lf 6778429477)) (lf 48934106488855) (lf 3227975) (lf 117661166649416))) (node (node (node (lf 1335443) (lf 6789032397843495747592) (lf 1335443) (lf 1335443)) (node (lf 11363446580124630417428) (lf 7969849224932702535736) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1859683) (lf 136348502523956)) (node (node (lf 1695883) (lf 8781478916191355863048) (lf 1695883) (lf 1695883)) (lf 7822338331541218279556) (lf 62129856716849) (lf 1117002666804314140)) (node (node (lf 1269787) (lf 693635708623208468) (lf 1269787) (lf 1269787)) (lf 6376005711) (lf 3195157) (lf 1080963973643714614)) (node (node (lf 3288653861) (lf 6272640672762163413028) (lf 3288653861) (lf 3288653861)) (lf 66526426882133) (lf 3473749) (lf 117661435084876))) (node (node (node (lf 10000375941) (lf 6789095448238279049224) (lf 10000375941) (lf 10000375941)) (node (lf 3825655861) (lf 972885277557784644) (lf 3825655861) (lf 3825655861)) (lf 15369781444) (lf 475147)) (node (node (lf 5436088337) (lf 74773770665992) (lf 5436088337) (lf 5436088337)) (lf 57729796874311) (lf 2023603) (lf 16107044892)) (node (node (lf 6375612447) (lf 6789149498030877360148) (lf 6375612447) (lf 6375612447)) (lf 101553901350691461298487312) (lf 3211553) (lf 123157516910646)) (node (node (lf 3825606665) (lf 8191183121224739258404) (lf 3825606665) (lf 3825606665)) (lf 14564384969) (lf 3391845) (lf 9150593983432754987092))) (node (node (node (lf 9731907717) (lf 7231862342004387381256) (lf 9731907717) (lf 9731907717)) (node (lf 1564857) (lf 1071978764487688286) (lf 1564857) (lf 1564857)) (lf 130857387704486) (lf 1008926172627337306)) (node (node (lf 1220629) (lf 7010456379322219577356) (lf 1220629) (lf 1220629)) (lf 119310502109321) (lf 8121147481) (lf 1117018059967332396)) (node (node (lf 1297089471455674384) (lf 999881586957139990) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 48933972369477) (lf 3359031) (lf 15033172026)) (node (node (lf 1351106279510458380) (lf 8781442903887011250214) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 122610245001371) (lf 3506547) (lf 125358687682646)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150666049822886068324) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174686383) (lf 8191327237512327004198) (lf 16174686383) (lf 16174686383)) (lf 1004422578034032798) (lf 1138716)) (node (node (lf 112159850864778) (lf 7453277314084833198088) (lf 112159850864778) (lf 112159850864778)) (lf 97926681115943860034904068) (lf 62129856929895) (lf 16644137080)) (node (node (lf 12416376969) (lf 8191120057635816423436) (lf 12416376969) (lf 12416376969)) (lf 44535388872717) (lf 3326217) (lf 14362001460)) (node (node (lf 125355399856260) (lf 747687700647411744) (lf 125355399856260) (lf 125355399856260)) (lf 65426780905495) (lf 3490121) (lf 123158724870216))) (node (node (node (lf 1089541) (lf 630578721601978376) (lf 1089541) (lf 1089541)) (node (lf 31339772698647) (lf 101160439038008) (lf 31339772698647) (lf 31339772698647)) (lf 6913024035) (lf 918834388870463542)) (node (node (lf 1695903) (lf 882780299124572168) (lf 1695903) (lf 1695903)) (lf 47833655337027) (lf 16175186096) (lf 14227767324)) (node (node (lf 86871821664394) (lf 6789095454835348815892) (lf 86871821664394) (lf 86871821664394)) (lf 6375989319) (lf 3162391) (lf 112162400469046)) (node (node (lf 3825606695) (lf 747687702794911780) (lf 3825606695) (lf 3825606695)) (lf 53332287332425) (lf 3227993) (lf 1117004865827848268))) (node (node (node (lf 13221666949) (lf 747672307484590088) (lf 13221666949) (lf 13221666949)) (node (lf 1515703) (lf 118753162035270) (lf 1515703) (lf 1515703)) (lf 15369535652) (lf 1008918476045942860)) (node (node (lf 11879456905) (lf 5682263784414951669772) (lf 11879456905) (lf 11879456905)) (lf 57729259986953) (lf 135255098540210) (lf 12214255660)) (node (node (lf 6375596055) (lf 81369229738004) (lf 6375596055) (lf 6375596055)) (lf 6107603027) (lf 3457321) (lf 1116992771199942710)) (node (node (lf 10920940896786177097736) (lf 90166933454884) (lf 10920940896786177097736) (lf 10920940896786177097736)) (lf 14564368585) (lf 3539301) (lf 125358553464916))) (node (node (node (lf 221195) (lf 738665112659066888) (lf 221195) (lf 221195)) (lf 12752191664) (lf 7047274597) (lf 1035951068658057312)) (node (node (lf 10182981059645083369476) (lf 747674506507845644) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 118760746287240) (lf 136905775325369) (lf 16643981356)) (node (node (lf 11476967587) (lf 828746997589868570) (lf 11476967587) (lf 11476967587)) (lf 1531272257522515988) (lf 3473723) (lf 16107044922)) (node (node (lf 3288719403) (lf 7453313359374526644262) (lf 3288719403) (lf 3288719403)) (lf 999919527894007962) (lf 3424633) (lf 136353804124246)))) (node (node (node (node (lf 1335429) (lf 136354877866086) (lf 1335429) (lf 1335429)) (node (lf 3691421747) (lf 7969822195638356869162) (lf 3691421747) (lf 3691421747)) (lf 53332689952801) (lf 136348502523948)) (node (node (lf 81605370723245044590002182) (lf 8781442887394336833544) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 117111747322053) (lf 131957436235982) (lf 360476)) (node (node (lf 14563844233) (lf 76971183226892) (lf 14563844233) (lf 14563844233)) (lf 112713566560397) (lf 3260685) (lf 15033172020)) (node (node (lf 30239724199971) (lf 792724797103849504) (lf 30239724199971) (lf 30239724199971)) (lf 122610110881943) (lf 3457357) (lf 126457259802696))) (node (node (node (lf 1409392645) (lf 666607516339306504) (lf 1409392645) (lf 1409392645)) (node (lf 135802505322647) (lf 1071957873766481976) (lf 135802505322647) (lf 135802505322647)) (lf 15369789603) (lf 1008906381149601846)) (node (node (lf 1140957193) (lf 74772159971336) (lf 1140957193) (lf 1140957193)) (lf 98530627489893313900199942) (lf 974931) (lf 14630469660)) (node (node (lf 18143888236557) (lf 738671705165398036) (lf 18143888236557) (lf 18143888236557)) (lf 16040714443) (lf 3326231) (lf 8265105215404137693238)) (node (node (lf 7046897703) (lf 6789167521225479897124) (lf 7046897703) (lf 7046897703)) (lf 12691792317210438565960) (lf 3391835) (lf 8265105231896812109908))) (node (node (node (lf 188423) (lf 909801896485847048) (lf 188423) (lf 188423)) (node (lf 34638576050203) (lf 122052770775110) (lf 34638576050203) (lf 34638576050203)) (lf 57731273252903) (lf 1117009264881107028)) (node (node (lf 5570207763) (lf 6789068428839538032652) (lf 5570207763) (lf 5570207763)) (lf 48933166948361) (lf 7986798679) (lf 1117004865827602476)) (node (node (lf 14966579355) (lf 1071938082557460500) (lf 14966579355) (lf 14966579355)) (lf 6107586579) (lf 3457325) (lf 1117002666804314170)) (node (node (lf 95668988559498) (lf 6789167522324991524902) (lf 95668988559498) (lf 95668988559498)) (lf 16711885001) (lf 3441003) (lf 131955623329876))) (node (node (node (lf 1269899) (lf 7231871349203642138632) (lf 1269899) (lf 1269899)) (lf 5033746499) (lf 7047274569) (lf 15033524320)) (node (node (lf 1237015) (lf 76970511826956) (lf 1237015) (lf 1237015)) (lf 99740291179273090748661770) (lf 16711876792) (lf 1116992771199516724)) (node (node (lf 15235080355) (lf 6272631660065350516762) (lf 15235080355) (lf 15235080355)) (lf 118761551708356) (lf 3547567) (lf 7896161336625625464904)) (node (node (lf 4228243499) (lf 828753597881057318) (lf 4228243499) (lf 4228243499)) (lf 12913153249393756454942) (lf 3539321) (lf 9150621008329054142554)))) (node (node (node (node (lf 1597575) (lf 5682227753418909384712) (lf 1597575) (lf 1597575)) (node (lf 12282388643) (lf 7453313364872084783152) (lf 12282388643) (lf 12282388643)) (lf 15101313240) (lf 119856096297012)) (node (node (lf 1433745) (lf 7453313342881852227592) (lf 1433745) (lf 1433745)) (lf 125908377247941) (lf 131407076245678) (lf 1116992771199516700)) (node (node (lf 118759605059732) (lf 909804097522712588) (lf 118759605059732) (lf 118759605059732)) (lf 13758922892) (lf 3244303) (lf 136347495776308)) (node (node (lf 1035923583015338118) (lf 101162049536032) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1108007568621101206) (lf 3260753) (lf 131954818023496))) (node (node (node (lf 9463472261) (lf 675614715594063880) (lf 9463472261) (lf 9463472261)) (node (lf 9076626847213796245654) (lf 999900279326097464) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1603338648727339044) (lf 126453166161978)) (node (node (lf 2214731785) (lf 909801896888844296) (lf 2214731785) (lf 2214731785)) (lf 48933166964805) (lf 679987) (lf 1117018059967332380)) (node (node (lf 1279038238836817932) (lf 855765297221861396) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 62128917192781) (lf 3277083) (lf 9150566945342316298294)) (node (node (lf 7046832165) (lf 7010555471708161441828) (lf 7046832165) (lf 7046832165)) (lf 14564384981) (lf 3244383) (lf 119860995244116))) (node (node (node (lf 1237127) (lf 6125057697579801018376) (lf 1237127) (lf 1237127)) (node (lf 34638576148527) (lf 1071967769371410506) (lf 34638576148527) (lf 34638576148527)) (lf 108203214782563847118798918) (lf 1035945571099918422)) (node (node (lf 12013707411) (lf 6125012663782550487052) (lf 12013707411) (lf 12013707411)) (lf 57730333745161) (lf 16577781975) (lf 1117010363385823276)) (node (node (lf 1297054836638056464) (lf 6789149499130388987926) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 14430134419) (lf 3424565) (lf 14227767354)) (node (node (lf 26941055131661) (lf 7453277330577507614758) (lf 26941055131661) (lf 26941055131661)) (lf 1558297154224275530) (lf 3482023) (lf 1008923971389489238))) (node (node (node (lf 42333143965709) (lf 7969741112153366380552) (lf 42333143965709) (lf 42333143965709)) (lf 15235375299) (lf 8121098345) (lf 126453166194790)) (node (node (lf 14429642899) (lf 7010501415318493364236) (lf 14429642899) (lf 14429642899)) (lf 927853687049044106) (lf 3162371) (lf 1008916274136809524)) (node (node (lf 6778298403) (lf 6789149501329412243482) (lf 6778298403) (lf 6778298403)) (lf 118761551593620) (lf 3260741) (lf 116561655005256)) (node (node (lf 11879702695) (lf 909818389160575014) (lf 11879702695) (lf 11879702695)) (lf 123710025195679) (lf 3383707) (lf 8486529217773582450784))))))
set_option maxRecDepth 524288 in
private def p16682 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x22565a08895036a27925a1c915006e25325a0c1c9035e071c4414b3f89f2205259ec4f90f3d2cee02f839a967310ac2204afb95f60ada59bc0310616021a1eec3dd05e92cd629f8517010d17ae01e85ea954f015c5534b3389c2133a598c33108a60ae2554c15301c2041a07ec143155203f2597c429087d2cb61a683a306dd2ace2148ab2965713742794b2981ba04ba2ebc35b06ed16be19c849c855b16bc2eb42a5854a00641564b2780960c5c13c82a6964b15941114b2387f6107a590c35b06f12c7e2d285c7087a12ec1b64b1d853e0df258dc4e304792c6614d835906f509ee2648449088e014413d82a6962f0d641bc45c18b82154258ac29f08992c4e5418abe962310dc21a802c961f03a409f4b0d8432096a585c16f03ad2c260398071091710ac2454b07802a062a582c04b01192c0e180830504f20c7a580c5130b092bfe09d808495fb00d416182b915f72b9c0324af9807e0232200c40106ba0fa257bc15301c204ba2a3c0850a8e05820a6c14d04622aaa56fc3270a352b6e01882d5061e0194564cac9010d2b5e2818084841705741054a8d87760d645464acb88360d0a557c273056d2a9606d810694f301441534a6f82c2021c2a3c5130a8d17fe13e82aa8417082c53745fd8a5214522fdc30f010d17e620d81608be3146c56d45eb86d603b229ec0fb0a7a04b22d6c2730571159e2d685e082bf057c032427d84fa09ec26742418ace156a11cc239098e09022f4c0b9155d179e0618ade8bbf0c9c552452781a6149a2eec06d159503e60a180f88bb3050c56b45d3809a062a2e4c2db14f1019602a8064811301b4044412d80de04b215cc05b05710216036808485ef01cc17b42b780b60ada07dc05701f503f602b80fc85eb01cc17a408780da021a2e1c5f10ba5162e2f8858a8ad317c42b445af8be217222a9c5fd0aa5003e2f5800e8b2317ac2d745298bd614a228dc5f90a3513fe2fc84fe8aef17e42c845738aee15ca2b2c5770ac915662bb85588b5b170c2d645a98b8616a22c7c5c30b1d150e2e185428bab177c2ec45978bbe165a2c6c5df0b19172e2ef85ca8a0b17fc28245c18bfe17522bac5750b8116ce2ba85b28b4315d42d045818aea16022d8c5dd0b61152e2ee854a8af717ec2bd44c18bd213022f0c5e7098114162f084c0801f141400744ff89fe003a095c14102550bf603d82fc812301d4048419d80c2067217fc07b05fd0c0e03d8302834b01840d241a180c206820cfc061033d068e03081a283af01e40eb41d980f207620edc07903b5041e02f8106811b01d4046408b80ea022a047c075011d01ae02e806a825f01dc097413180ee04c257ac04314d904ae03780d3026a04aa579c1e90ac2155e2ef8556878b0f14578c4db09e1223e0d781b5111d14e62fc853881f3034407c4aef8836059a290c05d008601aa04bc521012d2bb61e9842495d713e43fd452b8bba14aa574c4a706892b9e2c185068bc70f4c20f45d18702103a22fc45f0bc61742561cac302cd2b962c285938bf6164a180c07b06012b8e02a8ae2954f025c55380fa95c7019400282b695c30f0c21243c187821092182c07b06092b7e16a834295bb2ad40b34adb8b320d12291c523012d2b66208816695af015407d439f882e0e7a56ac50b0b39146e28d80968bc717f42f184c0954b105c1a44a9f812e2a7c0b3453d8a6614f2280c00f012e2a942804ad38402127a2bec5eb0af92a265448ab895a305bc0c5451d8a3a025a1cfc09706920e7c28d4acf840212aa293c03300aa02fc09a80650a4e03aa0afcab502bd2b360b6818a9597015405b808500ca2b262858514958f13ec3c74ac586a20fcc1f04a9380c22a4a561c5330a912b062d085750a312ac603a80cd1561153e2ef854e95432adc40d416595420592549c1ff152516de2fe85b68bdf17c42f745a58bfa169255fc21904492af610c8258957713e440c4ab98432088a55bc4fb1009149e29385fb0a112ab60658aac956b1524285c5eb0a1515ae2ff856a8a2717ec2894ab3887e2a662608a990b892ac6024808a955f050409b8097010e146c2fc8510955b01d401f808a8a3f147c04b45878bd6161a555c05701f12aa655380968a6717ac2994aa78a6617ac28f452f8bf214ba54bc097152e141a29fc5dd0a7d14ee2fd853a8a07144c281854702bd160e2fc8582954b17ec28e4aa38a8a0582550c097153f2a5c2a24a9d8a8e2a6e2fd8526953317fc2f0419380f2064a539c07b14e5064e10181d8831b063400b8192826701dc0708132952f17e428d4a95813a027c1324a9382da0672548c0190056062a547c07702652a3614b837695072a0c2b5417582ea05dc2674a8b820a08fa09ec12902792a262f6855d8bfa1572543c4dd04a213d2542ca750059159e2ff8566950717fc2ad45e587aa10922ddc5bb0b8615c22dac5ff0b6916e626085b90be217922a0c5410abf17c42af4a818422083c0594a7f874a29f61a6836c94f7005401482a685970b2c46182c711710b2e53c88c7059622da53cc2d9058a22f253bc5890a6b177429a4a7582e205cc2674a73866a0c12538c4ab09660804537c339016516f62fc85bc94db0174067806a94d70d0c204c583073f17e42cc439b873e13141cd4405881202bc20245c78bfa171a534c2f307c90f7e1a883de85c30ea419e82b505c1) (q (ReplayFast.packedGroup 6 0x46a19dc13b0bf909ae1358973027223da135c13b026a23a2118c26b02920b740308011003a28140d5818b139903f611881f901f909ae0a4805d04d6106c42a426b8292017445d882106760d0405580a91172046441b885504d60e04206426b80ba017c41f814301a2018443c8aa703f207c4454826b1119208602e807300de22d442483e71041052616482c706760cf405580a900ba232445289590702102c16382c900ba0b144658119107619bc464863702860f6c068814901f6212c29883e70b262304422c27705e92086054801b151d207e40f88210272211240fc13b026a207a413c189088517f604385fd01d9180602e806d00e618044138317113d217649f889c9087017441d82c7106d19be02f805d10860b1c41f463780ba2174163885489eb19bc31b88d6845f095411784f492b302ac054840c927f0b2416a8a28927b017c02e811a9277103445d49359602021a478c34309fa0d12475c4dd04a3094427948c980ba232452b82dd1175232616482c7119913d647884f500c201744648a0f0372299227ac4f5048a18ce02f805d024513d6030805f150e2bc412a88eb13ea13d4519896309b20e1c319492f84e62bf2496c06100ba21e4493c9af037a2772449c1a70356224a478c8ff015602a402f840d11e2102a47fc0ab0152136c20648f58af60a2a31bc637032a19ba32fc4dd09e918ce32f81950c6523c61ae839c91d702ac054893108191a063408a5708aa2962340c45708ba299a117cb2b0c7602a405583c9081a08bc27984d90cc6239c15a868091cf0f5c326422f80c2017c5198967045e280a471c569157d238650581ab139d23660d881ab1379235e0308477056a281246ac06111a310cc23448cf8a1a16241648ae290cb09cc15f82b69063028404f849e8cd70c5c332c27905f914f604d809904f2013c01641498292036409a853c8ca7032c035464985e2121a08ec05f00ba047231ec061033e008c0594639850e18d6215843c8adf12dc25c856e8c630a1c58f462f8866111a148c291053a00b230fc04b0121186e4eb89ef090a27e2308c42b087e2c942e7460f87ae13da132c3d109e908ce50c891503be28820d2c48513cd063e324863d034a08cc30d860f031e187c05280a30c2204a4132863100f201dc4c2897d045a261a308c18f0cd601ec03b8610846708cc34741a584661a3c0c78b49034918860c28442834b069433243ef89b213ca0d2c3810c7a063c07b80a7014a028c011807707de101c31784d9034a188431a866b0252183a31ac98b12b208bc4c0462f831e13ca310c67707e619aa30fc0a5004606721f7c18f070213cc05380a300f601dc262840d07dd18461f684c504b30f5427a4233831e186c30f860f046601d403b86870ca6020c308825911c9187e30d860f0042004c07a86388c2304a433545e18bc218262d4836c8c0f24f4497813711ad063e0c7861a8c0b18bc2b14603887e09862e5856084af085c112418f831e1922124c4df0739087649b813711a1063e07b807500f201dc1368249031e098403a807703c20774471418f84ce09b430181290c0e08740c7424984ce09b430180130046062c12481290c42181c10ec2570439180e0098023031602940ce807500f2181430181830492182412b88ff03be26fa303c0130046062c1368267014a06743038115046618d4308861e8d0f01ec03a831a8ccf061432ac42b087d18e60c7863183a21a1a0c7c079031e18c409b8139127518c60c7807500f2235409a88f08c4301d403c88fb026e264230ec4fb0ced184603c81830492182412b89ad10ca06c44df46099372256c11889a6846701ec03b82328c0f008400980f48adf0dbc2b6c2250ad315942d5426191c2078c4c1424980ea01e403b88dd12ee077c4bc423386b60fb207bc0f70042028c083823307921a3a119c0a30042041c07b82328483074412d84890baa15ba119caf10d1d063e03a807900ee23844b6813b1259044e011818e821708cc08540f78042028c07b81070786289c32480f7021a044c120812904920966125824d0c39090601080a301ee041c1e18a170c2103de07b80a30042041c50b866a843b01d410e823391b224fc09c88f4843b01d403b810a81ef109407b410b91ce25c207bc0a30042041c0858b170c9203dc3028631025208ca07bc0a30042041c58b80f700ea01dc10e810f144e04a411984fb0caa18841d980e9119e20c41208927006202dc032826115b908ce03a80770cce24d210ec21d04ba08cc12c8607049618e212cc1290496092603a807712de239409d892e846701dc30486550c4204a40748249125d087626a821d09f6182409482590ada15a412582328ccf25d409d88ea8217028c0528265021518be2d4836e821700840518107142e042c335461189f6199a085c0210146042c324810700262624302812901ea18741ac8377049a184403a801300f2008c03b88e5130a020c0f08b4b0c5d2626324860f0252042c324807704962624274898c969725ec14f8190944f13ec3044a1780f601dc1ae83ec8c730ec44c4424189aa08741248225048208ca318c631076218e24c4c07900ee262450b8257144d24c626d84f491cf24c409d88e691b304d409b88d89693136c1e484f4968f07fc5a3417b82f205ec2674b4782da067a5a2c415083623125a0c0cd0119) (ReplayFast.packedGroup 6 0x177e26a86f88a8f02e42a340ef807a03ba00dc0b90035177606188ce811300e404445c9836a23622c7c0bd0bf515d601b8afe8a6f02f456d4531818e177a27ac0310bb902c619180b089df055c4244499806e15d224bc03f0ca5120612a8b4888d701bc0388b0c86830d6c1a0440b867208140594347831207a21a0c3cf06ed0b8e0b6819c85bf0f1c1cd42cb83fe068a077c36b01dd0b060b681a08563010c5664125954a0492157c33902ba102a154c04d01e908c626b84d3102d07c6270843308c5053e0a782ca832f053c46385c91195053e44c82de829b120423f87928293032c57c411d86b60faa07cc157165102c613a830905e9026e49381b105c5025604a8691030e1a4a04ac183030a1a62029c4970162126200ec04b0115004602f801100ba00743378840803f0d3c1b6401b806e11aa008c14d046217f408e801d0582006c02982c700c2017444182bb0582007c008811d012a0f34153801b09de0c6a04ac14d046217f408e801d0582006c029832501a20aec00f8011012a0e041df83c9054e0c1c31b8143018e13d407d86710a6e168427c8346812b053411885fd023a0074160801b00a60c94068805d012a215c039809b02920d040a7838b154e07c41368850813700740a6805d015602a432e838b01350256118814d0bfa047400e82c10036014c27a867280a70aec02e801f0022025415582a9079a0efc18380f9117e216402980c5055d014e068805d055e050c13b832b00e602ac054805d00a607c429882b10716164c462858f05e903e6030805d10f9026e206885a812b034415d806100ba014c00f8011013601b401b88bf10fa21641958277028604ec05c8095060e0a9c1b283cd07a203b441e85250a5e13fc0cb80f8812b00dc03680d1028602e404a85748b1f0f6c203409b80ba2164415809b055f09b4448409b8576050c02e88bf065601cc030887d01a2014c06281f10a62211c1c0838b15b2026c008822f07b20a7c046401b8156007c17f85fd04da006a04ac5150a2614cc15880fb012a0abc41d401b85820c5c00e814d00ba006c036882b058e20ba00dc01d00ba006c31b885880370b0418b8307003a08c4068814d0152018402e80530036050c2c7882b1046209419280c709ea07c4298884707160584416881f10930f9c547458f8286007411880d1029a018402e8053006e04ec05c858f08d6144c27a82b110fa07c444845318286031455342b18a620ac428e483d81a22a9c28d83810a4a20f2423c5490a8a14cc28d82b1856203ea160c01d058120fe09d80b915ad20f641e80ec803b053400e82cf05920184470483d86ca0f6208ec23101ce047241dc03700da03440a18575017214542888533001e146c0cb8aaa9073053c1c580fa906f0d9415344f5882220da0a6c5fd029a007413684f48bfb17f411848218152006c09744f5904224b4171c1ab1381053602e8231113a215417188b708220532171c05d00be20fc11882e310aa050c06880fb0a66152445b80c7106e13d40b04837882e052241ac1a7111915d609d85748b1f00dc2bac0b9010d0b8e118805d113a0b8c2088855116e0536063805d00be20fc0a180d100c221e42ba81610a9214cc0a68267115115d602e84f5827620a4277c09b0022022a235c13b14dd0076008801d03150cee01b80b906750e36223838589920df2171c05d113a017c41f83851172215415d801f002222dc235841705c613bc1e8825305820aac46a84f485c7017445b805f107e0e1442a846b082e0e3433882e305020b02171c48305c511ae02e8381015602a449d42e389da163c1714385870a0ea41d6822f0ce10b0602e82c1115a22dc16988bc85830b0445982bd118d0b0616382c08113078c0444231846222d408c857508d6232402e88388aeb11ac02e82c9058e20ea235c46b129e017445d883688d708c408c88b487f316ac2b2822a84630174424823110962282118c46b10920174164883510a6105c02e805f107a0e2c0a7832f0462211c06c80fb0a6e15d41fc4849945e017442448b588d60fc421188b511ad23de1648a38916b017444c82cb116a0b144634899859a226246bc2df07e22cec02f805d10aa22e45a2883f070a197245ac05d0596232a44cc2c9059e2982421c22b04c2110a410c20d036224b2235c46b084a23da300c14302cd11ae42188f7104222d4235806100ba235c08c83cd10ea214c30081f903e22264134888a8c030af402e889b0576007c00882a7060e1804063805f107a050c1928053153d235e421882100ba235a45ac82112a2210a410c843023222d4164882092a3017408c889c91ef11ac33942df85be0b6c16e8a5485bf293c16f8a50908701744218837129e22ee16e89509087210c16488c890870174421883888d70174208814908d622ec41c40098b12161c29a851f001203ea45dc411045e22ec47b42c1858222ba47bc14908d623dc02e88a091ef11ac0a4805d0232230a474c433089117d626484c30739163e2c785f491af046445045e980de17a245dc3b50d1511ae23588bb0292235c528811905be293a46bc2cd117611ac08c82cf02922982235c14908d62326167895288d705244a7446788d6130c23348c1858628aa45dc149116b28bc425c2cf147508c60548b28829301740a4823110932274410c2dd146917f602f805d01ce))) (q (q (ReplayFast.packedGroup 6 0x5140638522836724ac0d988f31442069c4fb41b3836606fc0d689da836726f40d989aa925724ac0e481c3036e26a2495c8f3035206ec4f248f3938a26d40d789c891cb23945038a4b08ba297a472c8e513fe114c50448e588ae115452648db91e6236a469c8e511a523ce4a0813712652396495813712712036479813511c9202e405880c9027060c0c28718901711d423d847f1015203e0218958901b204c40784731019204e237847910252bf623e880e95f713e43634af9866a0f9c3324af1866a1992574c387076d2b760188064904320840b34acb82ae04ba0c8c445032116062c08518958b010c0c545f9818e17e255ac2c5159529fe13c896c927b08240d148e787fa107a432c0e904ad19a6082812289e30c8c1a2419180a206421dec3bd09e1198e0cc818a84ff13241f583ed04fe25b232cc33505f91916127826e8c77117422a8a348b470324574453b8066034c09a80bf025a14ec03244ef865e21921c8c325070e219212ec32b04ee0ada117c0d3028204b2093c0e109dd02ae13982bf06d60a2a054c2570ad22cb2030c67309f6198c56e839111ce046407380ab0152103411786730cd21a2c31583d707a2193432c8011165a168c2b5863b00c2017c11c823f04ba13341f58645024e2af2473c391127a091400888e70d150e46117867309f613c4345435381a20d4c1c8422f8ce613ec11748ff82522b120afc0bf02bd208655a8064845f1a2c53f822f11fe19a4262882107d52b8e14d84468c77091c31d4add845e1a2a53fc4db0bbb1a2c27d86728aeb0a6c31740bb82f6075a044c0bb0111096605c857481fb1374129825880b3016407e400980ae00222ecc14314fd14d616a803500c9000e2ee82c90a6a1764006800315f52a160218a8491670f1c1764541809e0a9a09ec13d0a822afa21ac8b309550c7603a807b06390a5621a8295088d2b6e3f787a1074a1f6253aca75089d14ee29d850895b310dc22449cf8462273a56bc18b02da279a569c1d103c92b3e4e4891503c22862566c2b50fdd2aee2b285f709d92a2e03d8a8a83fb131423441d983fa0762552c81f05fd163e01d858e92f305bc0ed4171899605c44bc4a9f83a21a4a54ec027160d2a4e0288446951709e40164a83860610d413c844c8f8706543e14a7f81a203ea188c7d91012206c3d087b506221ff253ac2a7086a112238fc71f0d9526b604e89ac94df04144f38b1b14cf081c0cf43a987520fb251cca390ddd29864b683ec94b300cc032488b88ea1e5a2e4c88b10c617244d54a5583062ae238fc6fb03a21c7a51cc81b03a21dc216ec2c705ba2272513c3cd0849283e10f8a0e942f20c42574a0382b6048a445ca031115283e110802c896f08240cf436d896e0db2501c1bd034e21d2334c6730cd20fcc33149dd914a28840d889f68bf7138c1af8221099d0ebe1d789dd0bf5279e2718a8a875f1e843ec83af101127761d983b10f1d222e4ed85c91115225644a81cd039206dc43947b98f72276c0dc888a939f13443f447b98366072c43a478383fa084a17cc31b16060be4539477b8ef60ecc1d387828ef71dec1d687b8939b0e8421249c189a61fb24dfc4d50ea526e62f684ec935f0d3c3fd477385121dca4d6c0a1081d1dce143877293470a1c4d149a7850a268e23e8620930f261c1114991874e1f8a4c6cac10685262e2b4837087c30f842ad49898312260a4c3c261167126161de8b169307061c366425189b20942244c42b0911101e19a84069303062445e497d9046110a4bcc44700a2062a4bbc0a1081925d619c840692e70cd418043e18b6a0f82467c2170306233a4b8c291088d25b619a82fe8fc30a0c53f47c78866212a3ddc43308950c461a782f3075e0a0c19e836d0622165c2d347b7802e00ac153478188662cca2fdc7c9076a1dfa1d4c3350819065e3c085fb032e0ea23c6ca611346105c53247818f6e1e043c647b78f6e1f1c1d687788f030e9c1d987808f1b1e341d287e087531eec1d4877c92cf1c4c1f9870e92c703b454e816092b709e417f495994ea062a4a9c047011525461e884f784aa13da4a7c3ab076a1e0a49dc74707e61cf2496c1ff0959249e02380cd011523861d687dc91b3137c26748bb91762ce231cc35b00a201341be4609850e18e430485cc91af204446ac4fb1001233e12382229197223439248c985122c7a463c3c705d1211e45a8846918b0954307456d8ada0dca45fc4d904aa13ca302c34d0c0922f610b82229177098411548b5959e12ca459cad3096522a630282569133216c364489180920242258c34d06dd07c64748467096207c4549431381060c4a446c4fb0e2d216e27d86ba90b3098411448578f9213ec3ec4855830e2cba429c28914f9212e26f8462908f0cdc24f47df876a0eb43ef45bb8b76096a41ec7d709f21f6241dc7d709fa1f22403c83b100e13e4404483b89fa13ec40e482d8e2e13f43914825820a0b7a1ccc4df0731208e2d485cc903f09fc13c84468c6f07f431b47858992130c1cc4153853218ba099c153026508962f6855d0b4a089425f836e8eef10cc26c8462832f0eac1da8776829f053c0cb4125824a048a34cc4fb0ee11a4e5868a8315711a461438a7e8ce32aec40d466f89f21c8a32ec7230ca713e439243f987f20dca31bc205095917f606e80f48bf70ebc1d883a30f09) (ReplayFast.packedGroup 6 0x17760088a808b57004453840b3802202ca016c011005905a604780cd095d058e46489b881531df43b9879281270b0c4fe406184e60a2a02fc0e9015101760b4809302c5004602e80110902018202ec5dd002318ac00882450ce6185c31983a10c9a195c02e805f0236039c1e18661069a0dbc2d585650c82189c0c1823c8c570044126862a8d17083404181ea8ce70f54319464d879a18ca008c64d0d1613ec33989670021193612a801100be01741eb81228023004432649a1864a0ada4b3c3d300ba0bb243fc14702c121860d78860837b06f443f45c58b8a173c2b585590aca096a101c20314e523b614f838c91bb0f3c55e47b3886e05b4224479d808201aa300c3c308450876300821c8f23121450f460191da04ec09a88dc89bb259c38b4209820a047a0e2c9150276267a0a6c1c508f605342418790838b071457e879c838b11e40a6400b8a8a1802004c1c5001600220cec20903390dee522837a86c713e43d94361899e0d8c1b0802c889b00dc09d8934881f0ce420742a9934a268422e899c84cb0aa444a844c84a7094c26e826485a70cdc17f40c981920b4c526440b80f2102a0aac1550cfd260e54484ec8f1b104c3c6441f883e201a0c2c18513051a063408a1080e301c40f7851e86332114572825c803b12cc18d80cd0636007418c492b866e1992334c92b09922c521bbc359077e0dda1afc3c7020a047c334802706be037c3dc8a6e92c31aec1d886ae92bb1abc1d986a88cd3041408f8669008203d21f0c129069e0f8455f46a38dfa1a8c074875e887725944ae843b12c11846265817483f3086430841f783f207dc4eb45698ad208a2542c3fb084129ce26384cd017505660718158949713ec3f14a4581e203cc01648af828222ba3dcc4df0f7114ee0a0853a91df031c47745a38652168a0fec4c903f92116195884494870c9454c419180f6292a0b9c1730321282605b8adc91e70efc47944ef870613ba117c135045d273e1dd8b18916f13944e748b180ba2a12203c3e7080d22be05c8a08915b0c5c0a4485d87ce29ca102c205161507c624981f0868f0d1c45882cd058a0afc4574347868e217416b82d1116d217652182db11590d1e1a38a44840f217451741a3840e068a26dc82314f90ef626d83bc8eef067c5a38ad889b3084425942e389b21ddc46888e904120b8a57fc55703d52b5e14f862e940b11dc0ca8a04949f12ac503c3390869269e2d385cb134d0d1e1a38a4e937b10fc130823c93771fec09486c6891f205c40e848f1035265e14c84469327013c503498f953a0aa246cc43311b108f610c822882eb08f411f820702e904860828a910242283c56b4581864a0d1201dc03b0516160404341ad8312171c2ae89bd087d06ae0d681aa89370ce424d497189ca201a001c325000521be0a181608443132c110821f12e10fe614c844e826304bc098815707d10f7607483f8865b0cb41ee485181ba2a3a023c0470119213e23d8794909b13ec3d547b9878e0e720d6c1ad036e1ee20d5c1ad0f7206d40d4886e834f21340d388510356265a0d3c1bd034e213a426c993109a06c44c74913807602e409b8b350259244627d891109d9048602680430241244648887f28c23061c308491189a62b843ed41dd9376244c48181dd1221101e0ab840691731314266823c868f22c416a88b884b708640c4825b03a20d1c09c822895cf0d6449548e3877e2c5a1b9c0e911c60dca56fc29706fd2af614d837b0992111a50ac52901d9214e1d38852900311ec400423b8996130c11d49c5818a2af24ddc9bb142a07844e249bb83c6077c4dd4acb818e2b7a545c04b151505d60ba819e957b07d428f4a4b866e080452545ad864a0af42d64aa787ce103a1cfc147073d002600482b695330af45574a5f8a92059a0acc159020d293625484f0873f0c9c1cf4a4b80ba033c0594a47828a07cc28d49dd80e207dc28f4969819212a41a448c396262af2458c8c311620b2452348c3857a0b0c461480d919603a444c4607901a181a49bc6ef125313ec37248ef864a106c1628348912b013c07a44f1861213c2441c0c305b60d2456a806490c72b041a241c5954e00240dcc00d056d06b60d689c913ee06ac45241ad838a06e40d68862838b26ac0e288748f731ee44da81cd10bd1ee60e081c311051a3e44a87b913b919fe072812e8cfb033c31fc04500d518961ea83c90809184e33e818f049e23bc347801300f2008c0c588e90c2619fc312863f030609340e889b691df11d434742418252090233ec68f08f619f246dc0a7014a127a30ac34d074e0dba1e5c3cb08490c7614f831c8c271a3c23d84750c2623a430a41138026044a18ac08306291a3e46d868e843b087449448ed91da25a409c893691b723ac0c74885827223ba135c26b11b521c643884851109282609b8160940f0dd41554385853e0e1458a49ff87da2b2c1f446f389f61bca4f2c24d04961bca4dec4bd044525be05f8064812b04ec04a496395ce097221eca99087925062898498927b160c2bc4935817a097418589348a6b030c29a44ad892a12b2055c03d0155090e270824284b708640e8825a927324f416584ac9267061c12382170c210246023809092570a7c1bb48f386b2138c082839c91bf03440a18962901b237c406813912dd237e09d880c8a4704ec09a88de837f)) (q (ReplayFast.packedGroup 6 0x68426a84ed0bda169404787050d9a1c0c38e87e10106065438783c3121112561d984270e050d3e1a784d50732007424a84ed0bda1574432885a892b0ec400e84d9089e2c1442d844b8dca1eac041818312050d3e1cc81cf003a0d3c26a84ed0bda1574432854f0d2d0d3e1a7895d084f23a424a434f874e0e8410b84d510ca156c47484490956109c282834f086a0ce447387850fb50e6627c8753039e112c27c872309f2206427c89710d8e007426a88650aca17dc27683a101d2158c2d48615042e0e6437988150ff610b41a784c08de70e8459187ec87331eec14086f3135e0e643f646f381d2262c4324597832a060c04188f8839f13ac0e7454f89aa2aec46741cf944e073c18ac24d04961bca0e7ca2709f61b945138ac7144e13ec3d58743109a007451384fb09ca0c140c188cf0ac2153c2cb889911d20c540e7819510050c5616b82db06291d0e513892911d2289c00e884d09f61d0c27685ed0aba233c182474389a213543a1484d944e223241aca2712e1200612587c9849a1be23e3c60702d32bdc08d408f811e20c40b441e78376079a0bbc1770c4e02940cf427f84fe27fc09780af05fd1ef604d883510f11eb615a8a048f4702bc097479b832a07444ec4283959a1e8200bc017011502a614180a88f231b6c3d180830d59049650181248d271a4c40142838f221f3414182870f591e4614282870f451dee42687b487530ea41f546938ff20fcc3f4461b90121ff41f987ee890b010453641a5890a069430d81c70d251dde37686ee8d53082c25741bd837a21d222ac6a90eed114e229845508ae28da229c9ed08a627e20daca3f119a06d450841bd93da0b244f841b1837a224c43681b1138506f64f081bd1361137e56387a083c326ac48281e113ad121624281af0362137a242c48514261e445114485836a12123b9c77b0fd61f4c1d287988127024c3b946ed89f21bb23bec1c7038206d44d4477790d221ac15e88668ee721f443b82bd10f112164478897090a221a354c1b50127024c16a82c913f5024e0498a00834b27540d289de8d2721c443d4691817e059a167c2cf0d25081e103869111822282349c8a514760b2451a4691927e0af444d468b946e27e422b8a408cc30a1c4be869087330fec1ae839888c306d42304657863a0e1458a80f181e203cc313464d89760dc231ac7cf074e1f9a26fc89f114e1214444443d885610f208ec35b14c204721b3c3670c6912e60c388bc8447088c25c84ec88c7137c2314575818e15d2001c0bf0005056611a81588297052c28141ff83fe1dda062c0c5148d178e0a38aca8aeb0c9455a456d9492295c16188cc8a471dcc17f80af16522002233c4e5107a0e9c3f6436186c21e1c1d3877e86c30eb41d987bc860310cc1808361066e119a16ec47f033a1f1a00ec2dd15da007216ec4e505ba201a275c29b089d090e12183b1132112b64698523110a25aa16ec01d15da0b7224aca4f0bc51196024897685bb0b7423243dd8e8e0ec439a42dd803a19842ba81530c5e23a4140829d02fa062c0b6847f04420f74367824b0d9a1b7434b821705b90f7624a824b09d20f7434e87050e161c3c259808314fa083457f85a687bb233c2b085630aae16a41ee86af14fa1ad21eec3dd0f4a1a2c2594495844213ac27487350d420f7437c447f89be23421b9c29705d10b7627480e90ad900764458483003a2cf20fec7731641007611084830c9a007456b862f11d205f439684ab09262a94151824b03162a740b681fd0eb21aa436a879b0e061e240e881290d250b3e16e88a1059e28ba00ec01d09062cf200ec4830efe120c00e83a1076210943c7401d8c9a10cc4748a9112ce18bc255849305020dcc3be83ff003911d610c836e86e7139427d84eb1196216c1b98766860b13ec3a3401d85260c1400e444b89ca20f2110c48308fe112c1108aed0f3d112e110897086c3195c225422184422bb41108a2706c10ffe1ff842086c3198444588e9152218bc474805108661384309846912ce185c0cc84ab096600741b0849315622c0a110c22108cb13ec23a88028757067c25b892c86f70a6c1e7837a8473093c13181010471088642782210cc1066e270849503361192121c7c907561ef2110c62f053a07c4474861304421364256818b04c604043d9824292ef022c5588a1692cf111c53c84488c6f18dc0eb437b852a184c22384c9086e0dea0b8c4cb02e21122319c613052a0a7c4768447086e18ca4a7c3bf15cd23263d989e6909f213c445c4831115213e33186608f0305c43c046638c5e23a4028843309c2198c23446498956192400e42ef8c3e052417748478956211c00e4649891a1922400c11d066a1dca330c66115da19322eec5dd09651e2e4a7878a8efb184c25584b3092617723b9c35b13fe03741f644ad8c26177425680b28ce702744bb466189f6200232bc2b105d5118e26484628c9b120c42745bb82ba02ca2b4c339040202ca0fec1fd13fd0dbe1a680e90ad20dba23dc7a108f6092c396447b958e1cb426a87590f2a273423d8703030e260a0bdc17b03b50f961798351025216ec1f2448b83a2122a320c617047d102e066808e80230044205436180220d821bdc01106f518ce0088a4482430044090422180220882315c0111515189e0088b108c2f0044507429180220a42105c0110415) (ReplayFast.packedGroup 6 0x5ee126871682db05b447582ee82eb093438d416d91d6202447588cb080605b40e7835d02ea1e04474417591d6100c0b681cf11e609141ae84e3020a07740ba85fb042a09940bd81db03061b2451c87d901d208a44a18561101e155c41981c703c9076e47586ee839f23ac0e782bb032e1bbc0c186c90fde1f640ecc4750ee1073e475840302da09140ed86ef03b206941d086c90fde1ed440b8a391036135c15a833d010611dc21681cf0aaa162c2e1846105c9076647681d916520ea20edc4e107ba23a20ecc26304de08e45a381d882db23ac46588eb07ca05b415d831082db0aec25c840307ca0d04122816d0c5e096c474416d8682138c122810503b62a44090898f02da0a4c08d425b8542096c464818a83b709140ed434191d6065c1ec84050c3610ac21389d10682263c4bc84b714360744351442b838612521f2c8f311d6100c30d8405085622643fe8aa10f6a1fbc3b88a3904320f92215c2bb053e18cc225856c884f1b6c36f869508ea1b42201c8eb0152235a1eec35b0c722562149c0430222190210ec21d035212b2049c1a90125096e14982a10c2d08f618f81af924e12ca0b6c16d07b905360d78a248153118c4758725047a23ac2318403029a2bb457081870872289c1a0842b084e1924054844104b6173a213c5db04b711f412d414d91d610e4576814c88072b845768187144e100c1a0c7730681100e32a85cf04b6109c20184670eb9100e21589bd08060702213c6b3090a1ab21a0c76d0d8a1fac23a87d2847b23ac465824508c623ac25783410479096e2b985650ab21a9c369879904b61d5a1a0c4d508fa109c3d0423d88c623ac257889910122a8437781870ee21fbc51c847d039217140f287a1167215542a882810abe16d411e88ff01d21ff41a0885689ab11bc40b44af91d6118c25744c1880a274a25cc8eb100d070636d80e90d2906ee0dd877d10c2217a0ddc1bb0352070443944b7880a186c4aa44af8dde206c364872508061dc224ac4050c362992201c189080512161a683a50c11119e330876085070a0c40b43a986b60ea2231c40b15da289c5708221049a1c2c3878703030a1982225c497063d109e08287b9104a0d7445c82af08c50f7625b8b47095d02b605680af093d0406080811a83cf20040f343679216117448c4217841a12ca0f3c01d03ce085c1b3893306090d9e4468217944e0d9c0f384e5084e215c1ee821710b5109e446836786ce109c0f389330e690d9e21381e706ce24cc35043678896085e10b84d50856219411285610ab6172c1b3850487bb1a841ee82250e69079e55b8a27156e109c3a886eb09aa06b42f681e688971cd41428aed0e59109e2ef89cd0e1613b42f6863115da1c0a201c5c50ca90dc6144837082c7058c201840b849a2232201c163144e0934047871b15c22bb438786cd0e0a1c2c38189a710a50b7e126824b0de9040e08182de8757091c25c439f87e21e321b6c0c7073d0d7e0a08912850b0ecc112416386da0d7c14282211312058c27d83ab0b9e15941d8cab90ecd0eae27289890caa2a821b6c4e51196058e142835f144e058a0f3c9cd09d9058e0b1822106da1e94355822507660e9c3ba81e70f4d0db6110898906da0ec42b085cb07550ec655c86a304550eae310866705121f521b6c6dd0d2e0a24074884282c7088438586cd0e0a0a2427d86210e2e17342d489cd05120db40b1435f811e0a14374871b0306088412789c8850b0074047828511aa13ec38b874712662012152c4d50e8d09861308826850b289c04783ab030a0ec4576808f054a0d7c14289ca87631b3c36c86dd09aa058c1d98aed0da90eae38d874b0dd227342a7435f8e5e1c143d287750766153a142c289050a1dfa16fc40305bd0b861d9883c84772624381419f8fbe1e2a04dc09b0f7a21a2047c08f04d2067a0eec4c90c21067e0cf81dc811f23a40cf84e5011e093c403844915b20eac11d419f944e023c0cf82e1084e079c1a7c4f908cd0b86513819f003a109c13fc209041d079e127835e834b07f459085d704f2148a0cfc19f03ce023c0d288f30731079e51381a5833e0e8404784e5034a065c08285f5089106960cf808f034a0d8412781e6833f23a40cf420f89ca0b82104c4e5049a19720f3c10504120f0c242812283b311240ff823a833f067c51384e5100e023c0d2819f144e0074227824f0422102c31f828111e607641ba827f0f8e216a0ecc27f1462228c47b8ac6833f113c0f3819f034a0764205801d09ca1974376824d159d067e0f387b7034a0844107863f033e06aa170c4f90cba20f411286c6834b23a42598835034909fe45b834f0be6163412682e083bb12cc4b841db95b229bc2658448834b113c259808f003a09fc54187b703b6187c53a81dd008a093c3228a6700a60694375427f94f629d4224827b003209fa104c3c304110e6627d8ac7075a1f8a1a7c4e509da0bbe12688ca85c31c0c38e870f0e0a0b8438b41e7849e023a0d0ca27100d023e0d087c9011d073e0f381e88343092c047c1cf05de1cd417781cf069e0e644748ad90342023c3d286af0dba165c3e8434f839e1c2c177c4c107620ecc1d08495039e0d3c1cc801d0e5a109c177844b12c1130624a834f003a1a84112c0e90ade089427644958df20d3e1a7888d069e1a7400e8399069e2b6424a842711d2)))) (q (q (ReplayFast.packedGroup 6 0x2ee00284c7099a027c0ef80ba800327c4000832513d902ee05d89d6818321d41558a0901b100061c089f1000227cc1cb895f018221d40898998818327b400282ab016a027c06789db1332050c00481ef14e6275a000c0010742001426384cd073a001411a8a94800326644f4800110ea033c1374001828a000448282ab13e202d4018811301ba27ca000c2ab13e202d406580cd10ea276c4cc8145022627cc06e80010181044e19489ec81bb106c41040c180aa051406280c0800b00141a040d985ca241204bc32313dd022606e8946800b27b40658905133202244f9811313e202d404b89eb000a0c1c18589ef04f22bc409c83db12fe04dc0a0823f045e04b44a380d9050508fe20d8539154500164f883251332032c482808913e6044c15585750b3a166c2c385930a2612644a3823f000a0adc148c387050704244af423f819624144cc8499128e02d404e8087057e04dc1ed81cb90a225fa04bc999019624144f8830f0aea16742c3857d072202ac4af8109128d022608989ed039624141a0808913d627c41878999019e276c155809713f20d842d1409780b627c4192830f047e27a415580b5012e0abc4d6841107020d0c2048a42847f266406789db00da03142888290812f27c418782ab07b6025c4bf83e713de0c641c0836c812f27c4187899906be034c14140898682266406789db039624144f889ed022602d4050804505ce0224183830b13de09e409c82a712fe0dd40a08947012e0b4c4fc40898682033c4ed81cb120a27c44f68325055602d411f89ab011214642d082df068908fe1a081cb120a27b408982ab047e0db64cc89f1064a0aac05a867308220d0c1b0c59b0a260a4211fc2e7008a0e541cb839304fa08fc26784450bfe264c4c2847a8683044c4f681cb13320946482887513e20c9415580b504a215242ce832d13d60d041a188af060e0c2c1aec97f15f227ba1a0c41d13e10afe05a809d0932021c42282be865b0c9418788f08397032c06688750396276a194c381072e000c4af4311920a032c172c0cd0d1d08261948208840b1044339411393e227d408984171331044e4fa89ed040a24144cc806d00b627c419382ab016a051c089836d0a3e094443a80cf13b60b7e25489f68227044c4f8832705560b7c43a80cf13b607bc4eb82e50b3a166c2c385930a260c444f782770616097419682f5071625fc1ed83318266257a188c9f1013e0b4c0448b0b13550b4e183830f05a609e44f542df828e27c419382ab016a0284128859d0b7e0d0c183830b061e27bc4f583110cc9044e4f88327055602d44fc82df13b6033c43a8113065f27bc18583310685044e4fc82df13b6033c43a899900b60aac4f8832f022614c4198c2510b39044e16f89db1332051c067887513e20c9c15580b50142124408989eb04a216742df834307ee0c1c1ed866484a30aac128432f90ea266403689f10556178c2838a0885bf01b402d89f1055607d4253836d133108164fa80cd13b627c419382ab040a0b7a177c00512dd08164cc80cb10ea27c415580b505de03344ed81ef13ae07d44fc80cb040a066a188c3db07ed072e0e589f685df01542ce85990a16178c000806485cb0aac4f882df92d227da16cc9f3058f0b644fb42bf928e03744f742ab93e227b416389f6854314740a182938222257a148c4990507045c4a340dd826e25fc06e8848833b1ecc0ce40c18a8a03045774265804a079c16f4263888216a4326425b804a1d52129c0bf02c909462858a0884731a7c0748732842b0e0c10a4231849a1bc2114c24704961c3210ac2bf09de16242d883b882730f9c32c4097827200dc069806f00b60cc40fa80970a3a14fc289812d010e0f6c18382fc8413128c1a241ff8c4e111a0f8c3db080907060e086ca83cb079440981870d95079640986e683bb15842e5846f087d076601281d883b71c0c55c875883b31cac1238700839f181c44c41bb90021b220dcc05b00e60cac28f419b837617220ccc7f7032a1cfa0bac1d115a617042444113861e29ac2d6410586c22b6a080c3230612179a07ec2bd0b0102a6297858307160cbc0dc8838814f00d40328535017e266a052c657011d028e1c2808e81272bec364402581fa009403a801300f2008c1228b2b03161a1c04786510c8618a4341860b0c32020c0e8818311f5009607e80a7014a028c04c8025002602a43118113049a19e4543825307ae0aac325806b04a218f4049845481fb0414576817501fa073c047810503320914513898f0cc6066c57a8101042207620cdca170335073e0ba81990cc6211a0ccc20901f905d607e80a902e903f60cc8663020a2b8407e81050332073c0cd81ff047207662d584208337066c32241cf81fa05b61088a1681fb04145768105144e03f40b6419b8d5210820ccc10515c204145768105015203f438c86e7030602a43b482190f261f9451386bf0f9a0e941b740fd81fa04120b6c48f103a1e8439287ef102e1f643b8881b050608c4238834d043210b422f4105820a05ec27d81058972066c271816d048a04141e38121080606640ee8448833705b44758403101203c40e7419989b207c4474862f08662a740cd82910166066411c41cf91961bbc44c885703061fbc1d181d8838f08643b840f195c603c446e416d82da071c27d824d0dfd071e0b688eb0f41) (q (ReplayFast.packedGroup 6 0x251c01b8325019627ac071c30f057a00ea065c0cb00020b9c31f40cb894227c405e8047128e00dc43a853713d606f450480610a0e143c183830b0a7216844f7800313da0c941a48411019627d420380df95e225fc1ed822f1331032e2988998813b189c22440038702027415d82e713da21d400189f0813b27c40658875077e0272065c0cb13da0e04001c00312be0e5c4fa8999008e251c09d84170061000e0018998813b2c9c48280cb04f227b41928381008e251c02282a7060e02744f9899909322b042ba409d808e251c088899912be12640a1809d0a21032e13c838113da011c4a382bb058a06f44f98045115a0efc153890513320444183849912be145429985d881770e0c1c5829313e502de2598af50891025e023894702b6055c4af899912fe04d4437404f8a6a2b540804035806a25ba023c047084a013a023c04f022e21d420889ed012e27c40de83250186011c4f58375016e0c1c1a180c50b3902de02389eb0186013c2088001160a15044828279065d025e1e9804e808f013c20880470a6a2b542f34071860e0c5c04b8342806302dc50480310a1a27d42a5887e80c3282405b8ac8809f27c402789f30196013c4f989f100c20aec4cc80c700e204244f6895f070e0c94005c143001602762c1852f056e003407d4031818e00c450485090a1a144c2a58087166e22bc183835c80e3013c176806080c7051c05d859e809f27b44cc810d12be050c08b887500aa27c40638061078e0aec1928003071627d4031804f13ee184c038897f00de03142a4851f01ba276c04e8905083a22ba06ec001138a07cc4fc820b13d1027608b809c818b031443a407193ee21d403082bb080e055c4f78071018b142c50489050d1e027655881aa80e3184c000859d037207b4059833913f208240fa83070616276c5a0890480c7045c1758060808f0004183830f008e2412030c99900c6000408b887500c227ac4f880c512a627ac4f885350a1e168405f8905065a27b2031c06113d627cc04e887505ae137c03089eb0002018c49889f10f3a10141ed88750a6a141c2bb80b113de0cd4501840c80c727d427289f3133201844f58415042a27b2030c001009e27b403180dd13e601844fa838300e1018606e806100c627cc0cb89ed13e20b143c382910cbe049206ec11710ea01840318999021a257c1ec89ed13e206f4001838b13ea03643cf89f70952128c4ed89f90402126a06cc4ab06720fbc21a406393da0e04031811710ea04344cc80d912bd018e1c089ed13e6037443a8063060e27c44cc8325059a15d42ce85870a160bbc15b406393da0184000854104f227bc0318b0512090376027800100d5036600189f080e31e1c1668070819b032c4f9409d80021e72030c9ed00c227cc4f882c5013a266420d878e8197106c4cc409d80c2032c4f88001151a011c48280bd12620d644fb82bb13e60d944f682e905da0c9414d81091332257c3dc841b10162ba425085910139032e4fb82bb00c227cc4f88365000227b417482ed064a0a5c14d8b05021224144cc895f017a106c1c38ae90fba164423c809d8b3a0d22030c061060e0272030c9f106ea27ac0628365022e21d401a85350a1215ec03089ec818b0b5408b88748183152c20e8160813b27b41ba89eb13e20d9400082bd04e6045c0238875120a00d429a830f11ea1422038c06b10e9018e1668963141100ee05e8863010d0016187803a80030c4400089f51332051c4f88417064e0aac05a80630686167c2a5816100e2251c4cc8005013a04dc0e5406393e20c3c03189ea80e327c400089f51332105c19382ab016a00dc09d807113d6018c4c6808680c700144f880a1060e0c2c33289ee800b000400284cd07b6018c1f540bb8a961a42031c00502aa27a400089f502a227c405a8999082e018c0b34071861e26342c74063800227d40a389f1082e0c9c2a280398b7a0fda000c005055600044cc8089007227ac0318875006a057c188803913d60aac0318875014e141c2bb8999000a27c404e813700e225fc4f780e5151e0f6c058406380722664002809d019624140318137027625fc4a380e5151e010407a81170bad018e01c89eb000a00044cc808913e202d406589050a06163a01cc99900c621d402280cb120a00e44f980bb05ce001426584c7055627dc23486a51062114a05dc137027625fc4a383750bf900e60318875019624140028999013a00e409b867f12fd00e60318875019624140028001133202244f885f90a9a168405d803904f227b44f7830b0ae902ee4f88999000a0004044841b00c621d40658905019e276c05d854681330c2c13c89ee811305140a189e902b2257a01cc0cb120a001426384cd013200e401b89ab128e037c458407182760222031c99901b2257c0a1806300aa00144f880b513da0c9412880cd13b60304285807113ae05e4062807300de27bc4bf80e50c5503160028063133227b412880cd13b6015406c895f028627c419280b50182142c03889d7018a080c4f440c180c60302062c063133227b412880cd13b627c419280d912be050c02a8001018a1514102869081b3018c02a89990002001415589f1016a02740ac80e3020e27a410f80d9128e00cc03289ed0a0e0c9412880cd0c56276c4f78073018903660028001013a038c083821f021a14f444a81fd1359) (ReplayFast.packedGroup 6 0x160c15c8453041627a40a289dd13ae004420e8096801307c4058400593d6000c4f789f10612031c15d89ed13ee00144bf8157001203f42ce859b0b0e164c2d680b108a60f6c4ba40098c26000425484a313b615a44fc400593e2031c0238947000a04d40a080c70182167a002c00313de0c2400080fd0192082425080048007011c4a389990012000c482400993da266400689f1060e011c4a3801913d600244bf806f028204d401c8037002a01ec00081ed016605744f481f7002e075a01cc2bd064a016c06385f109fa0592004c015000201ec01b8157016607b41f389f1003227ac15e83251332031c093895f028617440044037801a27c400c89eb057a0c944cc80c7060e27d420b83430b3a018c2c3803b10e9005600689f1003227ac15e83251332031c1838047128e0cd417d89f5007e051c20b8161068604d42cc897f01520cc2006c999003227ac0238947000227c4063800d015e0c8419a89f5007e051c20b8161026a0524046897f10ea005429a8a8f0a0e0f6c01c400d93e2266400c89eb001a011c4a38045006e0e041cb89ed12be0c9415e8aaf009329dc2ec403793da00dc0a48874806f27c4192801913d609cc02d8037008a0fc44cc80c7008e251c01e82f10a6a24bc28385830a72290c26b80490822101c4bf806f01a6050409a8527025a04ac27f83df06a2086421785b8809327c400c89eb0a6a14342a5832500b601144cc80c700f6011c4a38001012e02cc0f68049154e25fa024c06f028204d41294045933227c406389f5028e105c0b3803f93da00644f585490a1614d443a858713ea00ee05d8a42806f00644f582bd13d900c61838b408033011c4a38019006e241200cc04b00020c5c046400d80762414006803f003227d44f98047128e00044f68383011a0c1c18b89f113d6290c49e80aa801b00644fa82f1001a27c200cc047128e00ec4828019062e27ac4f88307006225fc06980010116011c4a389f306d600f4168803f009221d44d585350a1215ec54d828f030e03ba00cc047128e29fc4f58335006225fc01d890513e6011400c803f05fa21d41ed82d70a762662022c03b120a000404640318076241401889f513320f9c19a866b13d627c44f98045060e21741688047128e0dac01e8271051627b42be859d0ae9011601889f507ce25ca018c03b120a0bc44f8800d13e6104c1938149060e0c5c4f582d1008a0d0c2ce8587006101164f880c71331003643a80c3001900ee0238947006f000c4cc401b808e251c001c13b000500364f989ef008e251c43a803313e20b6c209832700ca220c2838583003600344f5803189de27b200dc9ef066e12944fc400d93e627c4209887505b60c9c02389470066019428785a106860c1c33283db10ea27cc4f882db008e251c01980650a0e16f4209832713da0e0c1fa40038036032c4f8800113ee000c25184a9000b27e44ed82010425000e4f880050002000c0288047128e01ac4f6832505ce27cc4cc82bb006e039404c803a8007032c03e80011356000c0f081e30f06276a001c9f1017a011c4a38037010a14542c389f7000a00c4022800301a625fc03b800d000201ac15d82e7133227cc4f6841b0a8e0c9415c8145028e114c4f4820b13e900c606580cd10ea06f427a4003800a032c4f88047128e00dc00189f3006209e4163808710ea018450484f5060e142454d80ed06ca033402882ed054d033603e800103361e0c0f0408793e2001400189f300620b1c0238947006e27b40438307019a03b4292852d0a7216cc06f89f50706104c1db40df84f2011c4a3813901bd0336043830713da001400189f3006209e4066838312da27d2066c9f1000600c40028279010e0c1c0228365054e03344fb80e3094612a44fc89db1256064408183ff0d61038e4f889ed064a000c4f982c7017a0d242ce859109d20ee2043c9f113da000c4f980bd008e251c01b80870a3216842ba89988063000c4f9800513e202f40238947006e00044f7830b010e145429480ed006221d407182bb0c7d038e0238947006e27c44f989ef061602f404385190b420c8c1a183a3126a27b2018c2db00c1000e001801b90ea06f44cc89f1000a107401840038742001414089f1017a011c4a3804505ce2664088895f13da0c9407189ef04f2006c00180ea8037050c01b801b11be0c1c41b40eb80f6032c4f880bd0822105c4fa8335080e25fc075833d067e1e7a075c057008e251c01b8001010e17a40a581ed0b7627a2071c32500ae02f401b806d061609dc043833b0a2a14442948533001e15dc07585d904360bdc1c4838f08621782002c9f1017a27ac29b858f10ea145c2a5800505a227cc088899912be1074437400593e227ac2c785150a5214dc43a8047128e00dc07d89f3000a0da408080eb13da163c28a857d0b0e1444187806d00b6038c1398a430b5a0a3427f84d7030211b410d8ab28203011c4a380d1052500162c785150a5202f401b8005001a03b207dc58f0a2a14a405e836b0bd6003400240cb93e202f40238947006e032c4f980fb13d60b441b5858f000a14540068a1481f7032c4f984a113e2011c4a3803713da0b14192803b061627bc13c899901cb0c940238947006e0b1401d830b13de0c1c05e841b11de167c2a58161115e051c4bf813913e9038e19280e2819727b425089f1008e))) (q (q (ReplayFast.packedGroup 6 0x88c25a860280cb2a54137404f809e1c5a025c04b0d75018e130898080c3061c14482270ac2158c2e5826280af0e9425840558fd21d343e88797069a0e9412388a880a70bfc4ff40518d8603a43e840398072289c01440398052139457681048053090c01481e711aa18740788a4b075a00fa014c39907420dcc2728aa109f61c5c012802901ce058c0be822b0ac2172c00e865500a2156c2b583a1034a1d9c23580390c3a03c201cc66d0d7200e43f840518f52193c07840298742007427d84e70e2e1d9c10c805315be0dfc4768379033e0a04014805080a7058c1cc88dd031901464708794809f2afc3b3404b87e61ada024c4fd0e71008e01282310e75004e01180130315011e21483ab030e0772022c669011d010e0a98300807f2cf40138ac6807b0a14002403b88fa198201cc2f3025204f44618abf028a15842ad85630baa16d42b5854314d20f8c586813f09760d541ab81d303aa020403f84870666140201bc48d095500d61238195000100c616581a304dd00a61a5843c804f2bb40188027006e00d401c802913fd00e60188027006e00d41f483fd086a23a43178051144e0a9a01ac81f006900de1ad827a806b009c4b68420806300c4210403395261122018c4ab15c226b420780ad11d200c4576852080632b8420780ad144e12cc0ad88e904da263c08d4027804e23a4423402d84721bda013c4210d0e009c18d82f9066a0ffc2ee4027956212ca010c16f0c6d006e0c280198dd2060c38d401583ca2722006c4fd0ea50026264844506f9001e49c89b4800b20ec42b800511d61cc2002c0050f8223143bc847d0e0e24cc3e240058e0e215c002885711d61cc412387c312720954000400591d60b8a001c8b30006113c224829d05ce17d400280ff0c4d0016001844f053a0b9c22485f511d20fe404783c500ee01e401080750c2605dc0848619021e2b3c10e860a80070ac423f800711b6001c0028003056211fc02183c50c4e111c4cb82e709b212cc004800d15da22d424680ad093e16ac0c8839b021209a400a40178e2a091c3a24015829204bc2008015062a205c0dd826b095a1bbc085845b033208b439486f70e9e086412040158292073a006c10f140e0e6a004c24f0241001e2558005918e0a6c14c8003056211fc1e2801705760f1c0348005003a0ac459f800d00120e6c41284230d02043c1cf89e5000d00260048011804a2002004c2b114fe239400e800d160a0e040038115002900165828043056203d42478817070200144728a7f083d0016008800500120c2c48d84571219005e158847f00a50056008836706160d8a008c2a9001a296c4ab844d1249001e0038000801b282c531845d14a10026506845714a5001e31d868a800b11cc3d84003804e2b12000c9990012257c00089f113da000c0de82c50009000e00189ef04ee142c2c389f1018e011c4a389a1000e296443a4001800227c420b80c7028e297a004c00113e2105c06381471586011c4a380d1000220e44f6400781760002002c11113e5000600189ef00020c8c4f84001800e27e400489e9000a27d40238001002e006400681f7002a004200cc05b13d900560ad811e801b00244f48145000a27cc00189ef00e6146c2a28167083627c2003c00700362412003c005000e0b644f84007800e27ac00489e903f600144f989ed00b627c400189ef00e60004063841b037e16840388b04800f00244f481fb028a00144f9800313de01cc023894706d6003443a801500ae001c4af802d120a0064018830913e100c600189ef04ea011c4a3803d051615e42bf85770a560bd407683db026a04cc4bf402d861a0cea00ac00313de01cc00289f3001227a40a281fb001a21d40238947002a006448280b9061a250428e40198576125a00ac00513e600244f48015002f031c4f84015800627bc039814503f6003443a8275008e251c1b5803d0a3e15f41458307061a0524482400d80aa0b5c05f8a970069002600289f313e200044fa801b120a01d410589f905b227b400189ef04ee27dc2518b310b0e1674477400593ea0014004801b037a125c4824009808e251c4fa801510ea00cc05f80650a1e168428385390a5e142c004800313de27b4195805b00e627c400d8905009600344af80d102862aac28d801702ae05744bf89e904be04aa006c9f50012006c482804b00ea27c4002800d0f0e27b400189ef065609dc0238947002a21d401980bf00ca141c2c182b909ae143c2d0850b00b60e84039800102b6005c0a08089028a25fc4f480e11552082c11b89f904fa1164016816b09fe035406b856706a5005e03a800313de0cac13b85830572016c03980010a3607b406e80b313b60ce44fc849100620d1200ac009000a000431f4009800627bc4f6832b04ee00344f580170012166c28480150572016c03989f1014e031c27888750542128422881ed092216bc4fc401793d6000c4f789ed0656011c4a3841113e2031c184804f068621d42cd851309322ab44824015801a000c4f789ed065616142c3859d001210444f880c706120d0a004c00313de27c42c98008801b27b400189ef008e00544a3400593da000c4f78047128e0aec00683d3000a00561c0839704ba01244af400d8576000c4f789ed04ee0cac02d8047128e000417389f110ea27dc063803300ca184c06285070a92) (ReplayFast.packedGroup 6 0x1bb433885530d8e020c0f481d10edd00ae0078075011e224401384e50dda13e41b186710d8e1d4c179808300562cfc1608195120e2a44181402b80ea009c00e808f0dda003c27c86c706c6020c272867105e62244021802b0606247a021c00f00ea009c00e800709ca13e41b186710d8e0bcc04180790b2a0c4c1408043007e019c03040438086247a03cc9bf00ea007400385ef09da0b7401c402980da0d6c58e829f000e112c014407580fe007403a8081010a1b0403d83c100f1021603a87ce8103001c00e803900ea1b043e782250e3501ee03a803f00f61c6a03fca2700f101ee003828480f3139403a88d68023016400840778d3a1bf447f870e80eb01d437581e700ea088401280030bda06b4390407583ce000c2f685c7044210e400d8654807b00f401f40578ac616a45768057007d01ce0c4822a80e3071c392406d852e0f3c1744029853e00a401f40698f66062a033c0111069018627282e1041d00f627284fb119600f442d405189da13ec15240118022007401f84b304da014202ec287007d016e23e803e80b30fe40a9829908ca0c7a01fc03f117e1e5c01f80590002016c3cf4059800e1c0c3ca80730b9e159402c405b807e13dc27e83d50f1d016611d81da807f00fc3ca87a103ce00fc3d086d5000617b411080250f2a06b4381403f807e1e8200ac18d0029014e1d8871680a3002c167402381ce008a025c35b15222a7402987a30239008e27d804e8003095406c800700b223ac2408aa912a2231412a84f30986112454e8447112a12cc558802305c624e401380010c0e012c03a80510d3501664a888c504aa13cc2618449153a111c44a84b300b2046a025c04b0d69015632b83d880a3014402a405995ea19f42274045886e174a014c3470232081a001c4e50006201c00184f9044200945138ae113820d3c2764003800600a41e18425000700a427d84e50cee1b9403888d700b20e840228003075d011612781210089016627284fb04420094372807111ae016427684d1100623a44bc8aa103a2093c50c402989f60884012805b0fc6134c01484ec80b70094110805b007213b426986e10e1e0624034405b804e1f9c26984ed0c6a0eb41e5879480b31bf427d876709f21dbc013876b00b2016c3b183ad074e1d641e5875e80b713ec570876680b3061c034404180da016201dc7af0dae07443ad402f8512061c0038061097a12fc220882306e100360c18a9e800f016c0068007003f007c27b40178796232a003c02f001a092c122800707de1c92003c02f001a005c1258025048a00ec3078719102e11bc0ca818d03ca001a01dc025127200bc0068017048a06340d981ab042201ac02084970e3a065401d846f08ee1e5201dc18d136a242c4a480951339005e01d8017048a016c4a8802280b7019c017403b804e003446288ca805f009437c800d802201e44628247004a0914006848112a200bc011874b0e6a1cb439e81870075008e1f784f3098a130c224844700662a4454e82a713fe0bec21a400d8046091c012800c805f231400b402389ee091c01283d50e8d005e00b84f700ce005c27b80250eaa005c27b802309f60172011c0170849007e1ea882c802f0e8402d8265005e07640f280230e321b2c23e8077002e0efc38482871346208c00f4077879a0f0c03b87088047016c132802f00f1005e0128265002e07940c6800f00460fcc260402f801e0094122848107aa0fbc312802f09ba091c49d402f804a0914018802e80ef1984011405b80b60f241e1840b00ee01e6123825a80ef016c1e483c308161c9202dc05b049a102c013866e80b701dc02d825a80ef016c033c24704961c9202ec02502f61d1202dc00f004a09141ea83ef0c4a016c017869309ba00d449d402f80ba06dc0d4802f13a5017650881c3039a07244d9888115ea278a02dc24509e6130c1f7802505821122017c245036a284457a814c801f00bc3fe800f118a1e22017c02f0dc6003c3c48aed00e1003e007805b0ffa120c02e89110bda157403b87f50e26061c033407780ba016c3fe8483001e1c4c03b808f0d6e089432b87be80ef1c4c02d87fd0906003c02e89110bda15740be806795721d9202ec05b0ffa0094125874080b722fc3fc805b0ff623ac24089390e821eb43ed405b89fa17943f9400f80b61ff41d983b5075a1efc3f987db001e23cc0f3405b874213da017c02f0fe9003e00787f4805f13ec3f9800f804e2baa005ca35001e28ec192899f019e02d424b806700b628f420d82c5005e04244b28387001500be4cf841b122a253401781c504b2145c2a5805c80b7003c033899f019e125c0888965028601dc017ca21122a078c1198ad11391003e51a849700d6010400781c51299003e51d806d0c7e28b4139805b00d601044a68521139200bc24b8915061e163c15e851501f615f451e828d022210ec0bf80d1001d01de24b8117122a2d0c41f894c80a72a4454e805280eb28fc22b8a32804708a4011407388de215200fc709003e1c42036c0750cf601b400e807700e61a1203bc077030e18b203bc67b00eb01dc013807500d901de03684f90d1101d627d867480e719541568b0880df060c579406d8d1a191c27b806f00da18b4306846b0ae2150c1e88b0f0cb501c627d81e70442201433385cf0aca009438b8a550ecd01a6110802509da)) (q (ReplayFast.packedGroup 6 0xe8401a87e9002a00143028256802f003400880308003000c24080010091005627e8003001e004c00085e5001200542b185a9165a20ea00ac003001a003c0098001000e002c55f82570e4d003e00180150bca1aec00984fd0006000400740158006004c00080090bca002c074883a8027000c00385e5118a1204008800b0012005447580190026025405687e90d7a1f2c02f87fe802b000c00388c50016016c0c38013831a2722008c3ef0005003e00580090fae03a4363400d91d6000a005c00300160034000871a8017003c008800300ba002c27b83a10e1e29f42d385cb0d9a017402d862080230024385400f918a000a006c01f0005002e240800280132544001c015144e201c004801500162b5c03680230006016c46580850095002e005801b000624dc3bd88cb000e008c01e8699010208640e88561130e01142ea830d0915002e004801511d2005c010862f0c3e10cc0198069153a234425584c50926256c01f80ab03e2003a004c00d002a00240088013003a001c00583750232045c016400b801a0054008801300120074003802500fa04540054011801a00440138015002e13ac01480550cd100a6008800d002a13ac00b8009004e01d40488043011a24dc465818300522402007c0290046243c01d891c8013003c0068011002a00bc14d82a3089210dc0b6863700d60022007c011001a0054017829b054605cc56880b7001300440068025096600544768295004e00ac004800f04da05a2015c023002a005c015402f871a0052015c08b015607c452e803b1439009603a801506f60252008c1a1002900360128075000600440064025804a000c011807b08de01d200ac02b0ca60052015c04b000e00542508039100e024c0158047008618041f883e1010d00a649b889901061dea00ac04f008200540c68015009e263c0138857101a001c4bc80591295005600a88cb002a00a40c189368053013c00a800710ae22644068945035e23f44ca813712f603e44e3841900790056011804d009e009c00d8007002a251401780290006014c0338037136e08340c9826e805f013c013801b00060054003802f004622ec0288281047a1b62028c04f004e001c00a800300e601fa026c04f004e006c0038015128a000c3858051004601cc0d7807911f9011e00a8057157d00de01b8174808b01bc040403f82620222016c047005a226c0518a28805b02a404b889c801f02244b6800e805700ac01c4017877a00b4001801700b600fa020c26d096500fe1de802d00060ddc471828101ce289c465803f088601c442c403f9196062449b402d877e2c5c1ac83bd002e00fc4a78041112205c40228521013e028446c849d00ea018404a802d1249011601f8359077a005c4a7804102e222441df88d900ea0254016882f1246023c4904041802e0ddc01f8445016e0efc03e403f877a005c0318045077e195c1bb861f11d203cc03a88f30702019408a826d04ce24e40d381b1013601340538099007e02e4420887d008222aa032c1230cfa0194035404581e60112031c3bd0341011647980f701b6027200bc017139e2b8c02284ea802f0eec58b801706b20eec124810905d9005e1de807511e6000c0088016809b0134414808f122d013605380991055011e51588a1014a28ba01dc2f3007500460238010805b024c3bb8083009900ae00680e9005500565768a270bca00b403180e9002a20f2031c5e5002a1972016c5e5012600562f280270006016c21280070bca009c00d801507860e842f28a2700ee009c001824f005a018c02e803880c7018c221870b09b61c3a056c09500b61d22055c03d07e6010a01fc2b3007d02a615e803e814f0b1401f40a5858600fa051c2c9007d0266166803e812f0b5401f409588ee00fa047c2db007d023615a803e81170f6c181400f87d6003a044c3ed001d021e1fd800e810b001c0fc4081800e295203ec14f007d01ce0c488bb00e60a042b0831f0aae01f410b81ea80ff0134006802f007101ee02581f90019000e001881080e3000c03840158006005201dc003007501e60018790805b000c01640778006070203ac003102d019e001871e80c3000c2474059800628e2029c0030df5014600186da809f000c40e404d80061ed2025c0030ee1010e00187ee807b000c404403980061f62015c0030d9100a600186ca8047000c40d401180061d52006c0030e4900261ad800e800700440158009000617b42ae800d00ea001c0148023014500a600880750052012a015c00d0012000c2f6855d00ea001c015800d001e002400185ed0b6e15740088075000e23b432b894f01ce05f4027822b00ed002603a801100ce01b4047829b031e111c004801d8536010a008c075002210cc01e800d0c5e0a0400e884b033a11fa00ec01d000e139401c80510bda13ec42b85a514fa1f8a008c04d001a01d42728011100d013601e800d00ea023c160897909f61d9c401801d09ca1b94182879b154100f600684e5100e01d4006801d000e013402c803c809b000c2f6855d000e00ae047817d09f6014a006c02b00ea0034052829f11da0c74021c04d153a07fa006c075004e007400384e509f21bb4338876f0cba083c00683a100722c8c4dd402b80562a1401c802b00ea023c013801d009609fa015c075011e05f401384e50056000c2f684f906c6) (ReplayFast.packedGroup 1 0x6095400185e50902004c0068005000e000439b40078006001400685e5002a1d1a002c003002e003c00380090bca1204008800b09ee)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16682 : (runProg 6 (evenMask 217) (s16682,get4 s16682 0) p16682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h63 h64 h76 h80 h84 h94 h96 h99 h104 h110 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s16682 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5842 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z1165 71),(R (R Z7613 u99 99) u104 104),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2438,Z3931⟩,⟨⟨Z265,Z6815,Z265,Z265⟩,Z1712,(R u20 Z2685 20),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R u76 Z525 76),(R Z6952 u99 99),(R u76 Z525 76),(R u76 Z525 76)⟩,(R Z1921 u117 117),Z3319,(R Z5361 u90 90)⟩,⟨⟨Z873,Z7329,Z873,Z873⟩,Z2189,Z3641,Z5673⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z6716 u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1277 121),(R Z7695 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R Z4288 u90 90)⟩,⟨⟨(R u71 Z322 71),(R Z6843 u104 104),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1757,Z2878,(R (R (R Z4965 u63 63) u78 78) u127 127)⟩,⟨⟨(R u76 Z596 76),(R (R Z7029 u104 104) u116 116),(R u76 Z596 76),(R u76 Z596 76)⟩,Z1977,Z3386,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127)⟩,⟨⟨(R Z967 u84 84),(R (R (R Z7472 u80 80) u99 99) u116 116),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2242,Z3696,(R (R Z5707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6759 u104 104),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1392,(R Z7768 u116 116),Z1392,Z1392⟩,(R (R Z2585 u54 54) u58 58),(R Z4414 u93 93)⟩,⟨⟨(R u7 Z340 7),(R Z6872 u116 116),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1821,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z5046 u63 63) u78 78) u127 127)⟩,⟨⟨(R u7 Z707 7),(R (R Z7075 u80 80) u99 99),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2048,Z3454,(R (R Z5487 u63 63) u127 127)⟩,⟨⟨(R u20 Z984 20),(R Z7515 u99 99),(R u20 Z984 20),(R u20 Z984 20)⟩,Z2273,Z3757,Z5768⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6795,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1565,(R (R Z7844 u104 104) u116 116),Z1565,Z1565⟩,Z2637,Z4614⟩,⟨⟨(R u65 Z424 65),Z6920,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1839,(R u121 Z3059 121),(R (R (R Z5284 u63 63) u86 86) u127 127)⟩,⟨⟨(R Z780 u12 12),Z7249,(R Z780 u12 12),(R Z780 u12 12)⟩,(R u121 Z2126 121),Z3568,(R Z5557 u93 93)⟩,⟨⟨Z1082,Z7584,Z1082,Z1082⟩,(R (R Z2318 u46 46) u61 61),Z3833,Z5800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5852 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1174 71),Z7622,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2450 u127 127),(R Z4096 u78 78)⟩,⟨⟨Z270,Z6819,Z270,Z270⟩,Z1729,(R (R Z2741 u54 54) u61 61),(R (R Z4727 u63 63) u127 127)⟩,⟨⟨(R u76 Z574 76),Z6967,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1925,Z3352,(R Z5380 u90 90)⟩,⟨⟨Z882,Z7358,Z882,Z882⟩,Z2204,Z3647,(R (R Z5686 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6724 u99 99),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z7741 u99 99),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u57 Z2509 57),(R Z4308 u90 90)⟩,⟨⟨(R u71 Z327 71),(R Z6849 u99 99),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1761,Z2897,(R (R (R Z5001 u63 63) u78 78) u127 127)⟩,⟨⟨Z609,Z7054,Z609,Z609⟩,(R u7 Z1987 7),Z3415,(R Z5429 u93 93)⟩,⟨⟨(R u20 Z972 20),Z7490,(R u20 Z972 20),(R u20 Z972 20)⟩,Z2247,Z3713,Z5732⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6772 u99 99),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1398,(R Z7815 u116 116),Z1398,Z1398⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z4420 u63 63) u93 93) u127 127)⟩,⟨⟨(R u7 Z344 7),Z6878,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1825,(R u121 Z2961 121),(R (R (R Z5056 u63 63) u78 78) u127 127)⟩,⟨⟨(R u7 Z716 7),(R Z7105 u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2055,Z3471,Z5494⟩,⟨⟨(R u20 Z988 20),(R Z7529 u116 116),(R u20 Z988 20),(R u20 Z988 20)⟩,(R u76 Z2278 76),Z3778,(R (R Z5773 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z6799 u99 99),(R u76 Z185 76),(R u76 Z185 76)⟩,(R u96 (R u94 Z1634 94) 96),(R (R Z2663 u99 99) u116 116),(R (R Z4646 u63 63) u127 127)⟩,⟨⟨Z459,(R Z6925 u99 99),Z459,Z459⟩,(R (R (R Z1865 u99 99) u104 104) u116 116),(R u64 Z3088 64),(R (R (R Z5302 u63 63) u86 86) u127 127)⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z7293 u80 80),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,Z2145,Z3575,(R Z5575 u93 93)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z7588,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R Z2342 u110 110) u125 125),Z3841,(R (R Z5810 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5862 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z1228 96),(R Z7630 u116 116),(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2454,(R Z4196 u86 86)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z6834 u104 104),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,Z1741,Z2832,(R (R (R Z4921 u78 78) u86 86) u90 90)⟩,⟨⟨(R u76 Z581 76),(R Z6980 u116 116),(R u76 Z581 76),(R u76 Z581 76)⟩,(R (R Z1945 u46 46) u54 54),Z3372,(R Z5395 u90 90)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z7399 u80 80),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,Z2212,Z3661,Z5695⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6732,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1358,(R Z7750 u99 99),Z1358,Z1358⟩,(R u57 Z2525 57),Z4332⟩,⟨⟨(R u71 Z332 71),Z6859,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1770,(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z5022 u78 78)⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z7059,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,(R u7 Z1996 7),Z3424,Z5466⟩,⟨⟨(R u20 Z976 20),Z7497,(R u20 Z976 20),(R u20 Z976 20)⟩,Z2254,Z3729,Z5750⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6782 u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1427 96),(R (R (R Z7825 u99 99) u104 104) u116 116),(R u96 Z1427 96),(R u96 Z1427 96)⟩,Z2613,Z4548⟩,⟨⟨(R u1 Z389 1),Z6887,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1829,(R u57 Z3020 57),(R (R Z5233 u86 86) u93 93)⟩,⟨⟨(R u7 Z725 7),(R (R Z7156 u99 99) u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u57 Z2095 57),Z3527,(R (R (R Z5505 u63 63) u117 117) u127 127)⟩,⟨⟨Z1032,Z7561,Z1032,Z1032⟩,(R u76 Z2284 76),Z3786,(R (R Z5782 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6806,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1659,Z2672,Z4666⟩,⟨⟨(R u76 Z470 76),(R Z6934 u80 80),(R u76 Z470 76),(R u76 Z470 76)⟩,Z1871,(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z5318 u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z7298 u80 80),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z2161 u46 46) u58 58),Z3595,(R (R (R Z5586 u63 63) u93 93) u127 127)⟩,⟨⟨(R u7 Z1135 7),(R Z7592 u104 104),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2401,Z3861,Z5817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1242 57),(R Z7650 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u64 Z2464 64),(R Z4248 u86 86)⟩,⟨⟨(R u71 Z318 71),Z6839,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1750,(R (R Z2873 u117 117) u127 127),(R (R Z4946 u78 78) u90 90)⟩,⟨⟨(R u76 Z588 76),(R (R Z7020 u99 99) u116 116),(R u76 Z588 76),(R u76 Z588 76)⟩,(R (R (R Z1971 u104 104) u110 110) u118 118),Z3380,(R Z5406 u90 90)⟩,⟨⟨Z958,(R Z7413 u80 80),Z958,Z958⟩,(R Z2236 u99 99),Z3689,(R Z5703 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6743 u104 104),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1388,(R Z7759 u104 104),Z1388,Z1388⟩,Z2560,Z4344⟩,⟨⟨(R u7 Z336 7),(R Z6865 u99 99),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1788,(R u57 Z2941 57),(R Z5036 u78 78)⟩,⟨⟨Z657,(R Z7069 u80 80),Z657,Z657⟩,(R u71 Z2023 71),Z3441,Z5478⟩,⟨⟨(R u20 Z980 20),Z7503,(R u20 Z980 20),(R u20 Z980 20)⟩,(R Z2267 u12 12),Z3737,(R Z5757 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z6788 u80 80) u104 104),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7831 u99 99),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2625,(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R u1 Z398 1),Z6892,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1835,(R u121 Z3046 121),(R (R (R Z5267 u63 63) u86 86) u127 127)⟩,⟨⟨(R u71 Z748 71),Z7185,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u121 Z2112 121),Z3534,(R (R (R Z5531 u63 63) u93 93) u127 127)⟩,⟨⟨(R (R (R Z1073 u86 86) u93 93) u117 117),(R Z7576 u116 116),(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,Z2289,Z3806,(R (R Z5788 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6811 u99 99),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u65 Z1692 65),(R u20 Z2679 20),Z4688⟩,⟨⟨(R Z514 u12 12),Z6946,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1898,(R u64 (R u62 Z3275 62) 64),(R (R (R Z5326 u63 63) u90 90) u127 127)⟩,⟨⟨(R u65 Z854 65),Z7309,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2185 u110 110) u122 122),Z3632,Z5665⟩,⟨⟨(R u7 Z1146 7),Z7596,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2426 u63 63),Z3866,(R (R Z5831 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5846 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1169 71),(R Z7615 u99 99),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2440,(R (R Z4060 u78 78) u90 90)⟩,⟨⟨Z267,(R Z6816 u116 116),Z267,Z267⟩,Z1723,(R u20 Z2686 20),(R Z4716 u117 117)⟩,⟨⟨(R u76 Z526 76),(R Z6957 u116 116),(R u76 Z526 76),(R u76 Z526 76)⟩,(R Z1922 u117 117),Z3320,(R (R (R Z5362 u63 63) u90 90) u127 127)⟩,⟨⟨(R u20 Z875 20),Z7332,(R u20 Z875 20),(R u20 Z875 20)⟩,Z2194,Z3642,(R Z5676 u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z6718,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1310 u30 30) u58 58),Z7696,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z4292 u90 90)⟩,⟨⟨(R u71 Z324 71),Z6844,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1758,Z2884,(R (R (R (R Z4978 u63 63) u78 78) u93 93) u127 127)⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z7032 u116 116),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,(R u7 Z1981 7),Z3390,(R (R (R Z5416 u63 63) u90 90) u127 127)⟩,⟨⟨(R Z968 u84 84),(R (R Z7484 u80 80) u116 116),(R Z968 u84 84),(R Z968 u84 84)⟩,Z2243,Z3707,Z5715⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6762 u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1393,(R (R Z7798 u99 99) u104 104),Z1393,Z1393⟩,(R (R Z2586 u54 54) u58 58),(R Z4416 u93 93)⟩,⟨⟨(R u7 Z341 7),(R Z6874 u104 104),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1822,(R u121 Z2955 121),(R (R (R Z5050 u63 63) u78 78) u127 127)⟩,⟨⟨(R u7 Z710 7),Z7083,(R u7 Z710 7),(R u7 Z710 7)⟩,Z2052,Z3456,Z5489⟩,⟨⟨(R u20 Z985 20),Z7518,(R u20 Z985 20),(R u20 Z985 20)⟩,(R u76 Z2275 76),Z3763,Z5769⟩⟩,⟨⟨⟨Z141,Z6796,Z141,Z141⟩,⟨(R u96 Z1585 96),(R (R Z7848 u104 104) u116 116),(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R (R Z2660 u99 99) u116 116),(R (R Z4618 u63 63) u127 127)⟩,⟨⟨(R u65 Z427 65),Z6921,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1842,(R u121 Z3060 121),(R (R (R Z5291 u63 63) u86 86) u127 127)⟩,⟨⟨(R (R Z781 u12 12) u32 32),Z7254,(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,(R u121 Z2128 121),Z3569,(R (R (R Z5558 u63 63) u93 93) u127 127)⟩,⟨⟨Z1088,Z7585,Z1088,Z1088⟩,(R (R Z2319 u46 46) u61 61),Z3835,(R (R Z5801 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5854,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1175 71),(R (R Z7625 u104 104) u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2451 u127 127),(R Z4116 u78 78)⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z6829,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,Z1734,(R (R Z2744 u54 54) u61 61),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R u76 Z575 76),(R Z6969 u116 116),(R u76 Z575 76),(R u76 Z575 76)⟩,Z1928,Z3353,(R (R (R Z5381 u63 63) u90 90) u127 127)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z7359,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,Z2207,Z3654,(R Z5689 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6726 u104 104),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z7743 u104 104),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u57 Z2512 57),(R (R (R Z4310 u63 63) u90 90) u127 127)⟩,⟨⟨(R u71 Z329 71),(R Z6851 u104 104),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1762,(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R Z5011 u63 63) u78 78) u127 127)⟩,⟨⟨Z620,Z7055,Z620,Z620⟩,(R u7 Z1990 7),Z3417,Z5452⟩,⟨⟨(R u20 Z973 20),Z7491,(R u20 Z973 20),(R u20 Z973 20)⟩,Z2248,Z3715,(R (R Z5737 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6777 u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1403 20),(R (R Z7821 u99 99) u116 116),(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R (R Z2610 u116 116) u122 122),Z4492⟩,⟨⟨(R u71 Z361 71),(R Z6879 u116 116),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1826,(R u121 Z2962 121),(R (R Z5206 u86 86) u90 90)⟩,⟨⟨(R u7 Z719 7),Z7108,(R u7 Z719 7),(R u7 Z719 7)⟩,Z2083,Z3472,(R (R Z5498 u63 63) u127 127)⟩,⟨⟨(R u20 Z989 20),(R Z7544 u116 116),(R u20 Z989 20),(R u20 Z989 20)⟩,Z2279,Z3780,Z5774⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z6801 u104 104),(R Z190 u84 84),(R Z190 u84 84)⟩,(R u96 Z1637 96),(R (R Z2664 u99 99) u116 116),(R (R Z4648 u63 63) u127 127)⟩,⟨⟨(R Z461 u12 12),Z6928,(R Z461 u12 12),(R Z461 u12 12)⟩,(R (R (R Z1867 u99 99) u104 104) u116 116),(R u64 Z3089 64),(R (R (R (R Z5309 u63 63) u86 86) u117 117) u127 127)⟩,⟨⟨Z811,(R Z7294 u80 80),Z811,Z811⟩,Z2151,Z3589,(R (R (R Z5576 u63 63) u93 93) u127 127)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z7589,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R (R Z2344 u110 110) u125 125),Z3854,(R Z5812 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1231 u84 84) u86 86),Z7633,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,Z2459,(R Z4232 u86 86)⟩,⟨⟨(R u7 Z304 7),Z6835,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1744,Z2857,(R (R Z4931 u78 78) u86 86)⟩,⟨⟨(R u76 Z582 76),(R Z6990 u116 116),(R u76 Z582 76),(R u76 Z582 76)⟩,(R (R Z1949 u46 46) u54 54),Z3373,(R (R (R Z5396 u63 63) u90 90) u127 127)⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z7400 u80 80),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,Z2216,Z3663,Z5696⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6736,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1364,(R Z7751 u99 99),Z1364,Z1364⟩,(R u121 Z2535 121),Z4334⟩,⟨⟨(R u71 Z333 71),(R Z6861 u116 116),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1771,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R Z5027 u78 78)⟩,⟨⟨(R Z651 u93 93),(R Z7061 u99 99),(R Z651 u93 93),(R Z651 u93 93)⟩,(R u7 Z1997 7),Z3425,Z5471⟩,⟨⟨(R u20 Z977 20),Z7498,(R u20 Z977 20),(R u20 Z977 20)⟩,Z2256,Z3732,(R (R Z5751 u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z6783 u80 80),Z88,Z88⟩,⟨(R u76 Z1430 76),(R (R Z7826 u99 99) u104 104),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2619,(R (R Z4552 u63 63) u127 127)⟩,⟨⟨(R u1 Z392 1),Z6888,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1830,(R u57 Z3021 57),(R Z5256 u86 86)⟩,⟨⟨(R u71 Z742 71),(R (R Z7165 u104 104) u116 116),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u57 Z2099 57),Z3528,(R (R Z5507 u63 63) u127 127)⟩,⟨⟨Z1038,(R Z7564 u116 116),Z1038,Z1038⟩,(R u76 Z2286 76),Z3787,(R Z5784 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6807,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u1 Z1663 1),(R u20 Z2673 20),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u76 Z481 76),(R Z6936 u80 80),(R u76 Z481 76),(R u76 Z481 76)⟩,Z1879,(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z5320 u90 90)⟩,⟨⟨(R u65 Z847 65),(R (R Z7300 u80 80) u99 99),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z2162 u46 46) u58 58),Z3596,Z5661⟩,⟨⟨(R u7 Z1137 7),Z7593,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2402,Z3862,(R (R Z5822 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 Z1244 57),Z7682,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2472,(R (R (R Z4252 u63 63) u86 86) u127 127)⟩,⟨⟨(R u71 Z319 71),Z6840,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1752,(R (R Z2875 u117 117) u127 127),(R (R Z4947 u78 78) u90 90)⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z7021 u99 99),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,(R (R (R Z1974 u104 104) u110 110) u118 118),Z3382,(R (R (R Z5407 u63 63) u90 90) u127 127)⟩,⟨⟨Z961,(R (R Z7418 u80 80) u104 104),Z961,Z961⟩,(R Z2237 u99 99),Z3690,(R (R (R Z5704 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6746 u116 116),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1389,(R (R Z7761 u104 104) u116 116),Z1389,Z1389⟩,Z2576,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u7 Z337 7),(R Z6866 u99 99),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1818,(R u57 Z2945 57),(R (R (R Z5041 u63 63) u78 78) u127 127)⟩,⟨⟨Z663,(R Z7070 u80 80),Z663,Z663⟩,Z2035,Z3443,Z5479⟩,⟨⟨(R u20 Z981 20),(R Z7510 u116 116),(R u20 Z981 20),(R u20 Z981 20)⟩,Z2270,Z3739,Z5759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6790 u80 80),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z7832 u99 99) u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2629,(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R u65 Z415 65),(R Z6894 u99 99),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1836,(R u121 Z3047 121),(R Z5275 u86 86)⟩,⟨⟨(R u71 Z749 71),Z7203,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u121 Z2115 121),Z3563,(R Z5540 u93 93)⟩,⟨⟨(R (R (R Z1074 u86 86) u93 93) u117 117),Z7578,(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,Z2295,Z3809,(R (R Z5795 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6812,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u65 Z1694 65),(R u20 Z2681 20),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨(R Z515 u12 12),Z6947,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1899,(R u64 (R u62 Z3276 62) 64),(R (R Z5338 u90 90) u93 93)⟩,⟨⟨(R u65 Z856 65),Z7310,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2186 u122 122),Z3633,(R Z5668 u117 117)⟩,⟨⟨(R u7 Z1149 7),(R Z7605 u99 99),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2428,Z3868,(R (R Z5836 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1171 71),(R (R Z7616 u99 99) u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2448 u127 127),(R Z4064 u78 78)⟩,⟨⟨Z268,Z6817,Z268,Z268⟩,Z1724,Z2735,(R (R (R Z4719 u63 63) u117 117) u127 127)⟩,⟨⟨(R u76 Z529 76),Z6961,(R u76 Z529 76),(R u76 Z529 76)⟩,(R Z1923 u117 117),Z3321,(R (R (R Z5372 u63 63) u90 90) u127 127)⟩,⟨⟨(R u20 Z877 20),Z7333,(R u20 Z877 20),(R u20 Z877 20)⟩,Z2196,Z3644,Z5678⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6720,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z7730 u116 116),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R Z4296 u90 90)⟩,⟨⟨(R u71 Z325 71),(R Z6846 u116 116),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1759,(R u64 Z2886 64),(R Z4997 u78 78)⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z7036 u116 116),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,(R u7 Z1984 7),Z3412,(R (R (R Z5417 u63 63) u90 90) u127 127)⟩,⟨⟨Z969,(R (R Z7488 u80 80) u116 116),Z969,Z969⟩,Z2244,Z3708,(R (R Z5716 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6764 u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1394,(R Z7799 u99 99),Z1394,Z1394⟩,Z2596,(R (R (R Z4418 u63 63) u93 93) u127 127)⟩,⟨⟨(R u7 Z342 7),(R Z6875 u104 104),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1823,(R u121 Z2956 121),(R (R Z5052 u78 78) u117 117)⟩,⟨⟨(R u7 Z713 7),Z7085,(R u7 Z713 7),(R u7 Z713 7)⟩,Z2053,Z3469,Z5492⟩,⟨⟨(R u20 Z986 20),(R Z7520 u116 116),(R u20 Z986 20),(R u20 Z986 20)⟩,Z2276,Z3775,(R Z5770 u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6797,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z7849 u116 116),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R Z2661 u116 116),(R (R Z4620 u63 63) u127 127)⟩,⟨⟨(R u65 Z430 65),Z6922,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1843,Z3071,(R (R (R Z5297 u63 63) u86 86) u127 127)⟩,⟨⟨(R Z782 u32 32),(R Z7255 u116 116),(R Z782 u32 32),(R Z782 u32 32)⟩,Z2136,Z3570,(R (R (R Z5565 u63 63) u93 93) u127 127)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z7586 u116 116),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R (R Z2320 u46 46) u61 61),Z3837,Z5805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5855,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1182,(R Z7626 u104 104),Z1182,Z1182⟩,(R Z2452 u127 127),(R (R (R Z4119 u63 63) u78 78) u127 127)⟩,⟨⟨(R Z295 u78 78),(R Z6832 u99 99),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1735,Z2825,(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R u76 Z576 76),Z6970,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1931,Z3355,(R Z5388 u90 90)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z7360 u116 116),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,Z2208,Z3656,Z5691⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6728,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1346,(R Z7746 u116 116),Z1346,Z1346⟩,(R u57 Z2518 57),(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨(R u71 Z330 71),(R Z6856 u99 99),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1764,(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z5019 u78 78)⟩,⟨⟨Z621,Z7056,Z621,Z621⟩,(R u7 Z1992 7),Z3420,(R (R Z5453 u63 63) u127 127)⟩,⟨⟨(R u20 Z974 20),Z7492,(R u20 Z974 20),(R u20 Z974 20)⟩,Z2250,Z3722,Z5741⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6779 u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1409 20),(R Z7822 u99 99),(R u20 Z1409 20),(R u20 Z1409 20)⟩,(R (R Z2611 u118 118) u122 122),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R u71 Z363 71),(R Z6881 u116 116),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1827,(R u121 Z2963 121),(R (R (R (R Z5207 u63 63) u86 86) u90 90) u127 127)⟩,⟨⟨(R u7 Z722 7),(R Z7135 u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u57 Z2086 57),Z3475,(R (R Z5502 u63 63) u127 127)⟩,⟨⟨(R u20 Z990 20),(R (R Z7550 u99 99) u116 116),(R u20 Z990 20),(R u20 Z990 20)⟩,(R u76 Z2281 76),Z3782,Z5777⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6802,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u96 (R u94 Z1643 94) 96),Z2667,Z4649⟩,⟨⟨(R Z462 u12 12),(R Z6932 u80 80),(R Z462 u12 12),(R Z462 u12 12)⟩,(R (R (R Z1869 u99 99) u104 104) u116 116),(R Z3095 u58 58),(R (R (R Z5311 u63 63) u86 86) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z7295 u80 80),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z2157 u46 46) u58 58),Z3593,(R (R Z5582 u93 93) u117 117)⟩,⟨⟨Z1129,(R Z7590 u99 99),Z1129,Z1129⟩,(R (R Z2346 u110 110) u125 125),Z3859,(R (R Z5815 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5867 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1235,(R Z7641 u116 116),Z1235,Z1235⟩,Z2461,(R Z4236 u86 86)⟩,⟨⟨(R u7 Z316 7),(R Z6837 u116 116),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1746,Z2858,(R (R Z4935 u78 78) u86 86)⟩,⟨⟨(R u76 Z586 76),(R Z6999 u116 116),(R u76 Z586 76),(R u76 Z586 76)⟩,(R (R Z1950 u46 46) u54 54),Z3375,(R Z5401 u90 90)⟩,⟨⟨(R u20 Z926 20),(R Z7401 u80 80),(R u20 Z926 20),(R u20 Z926 20)⟩,Z2221,Z3674,(R (R Z5697 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6738,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1379,(R (R Z7752 u99 99) u116 116),Z1379,Z1379⟩,(R u121 Z2541 121),Z4340⟩,⟨⟨Z334,(R Z6863 u99 99),Z334,Z334⟩,Z1773,(R u57 Z2939 57),(R (R (R Z5028 u63 63) u78 78) u127 127)⟩,⟨⟨Z653,Z7064,Z653,Z653⟩,(R u71 Z2018 71),Z3427,(R (R Z5472 u63 63) u127 127)⟩,⟨⟨(R u20 Z978 20),(R Z7499 u116 116),(R u20 Z978 20),(R u20 Z978 20)⟩,Z2259,Z3733,(R (R Z5752 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z6786 u80 80) u99 99),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R Z7828 u99 99) u116 116),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,Z2620,Z4564⟩,⟨⟨(R u1 Z395 1),Z6889,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1831,(R u57 Z3022 57),(R (R (R Z5257 u63 63) u86 86) u127 127)⟩,⟨⟨(R u71 Z745 71),Z7167,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u57 Z2100 57),Z3530,(R (R Z5508 u63 63) u127 127)⟩,⟨⟨Z1041,Z7567,Z1041,Z1041⟩,(R u76 Z2287 76),Z3801,(R (R (R Z5785 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6808,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u1 Z1666 1),(R u20 Z2675 20),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z6937 u80 80),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,Z1893,(R (R Z3120 u122 122) u128 128),(R Z5321 u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z7303 u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2177,Z3613,(R (R Z5662 u63 63) u127 127)⟩,⟨⟨(R u7 Z1139 7),Z7594,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2422 u63 63),Z3863,(R (R Z5827 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5872 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1248 57),(R Z7685 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u64 Z2474 64),(R Z4256 u90 90)⟩,⟨⟨(R u71 Z320 71),(R Z6841 u99 99),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1754,(R Z2876 u127 127),(R (R (R (R Z4951 u63 63) u78 78) u90 90) u127 127)⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z7024,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,(R (R Z1975 u110 110) u118 118),Z3384,(R (R (R Z5411 u63 63) u90 90) u127 127)⟩,⟨⟨(R Z964 u84 84),(R (R Z7421 u80 80) u116 116),(R Z964 u84 84),(R Z964 u84 84)⟩,(R Z2239 u99 99),Z3691,Z5705⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6754,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1390,(R Z7764 u116 116),Z1390,Z1390⟩,(R (R Z2581 u54 54) u58 58),(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R u7 Z338 7),(R (R Z6867 u99 99) u116 116),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1819,(R u57 Z2946 57),(R Z5042 u78 78)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z7072 u80 80),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z2041,Z3445,(R (R Z5480 u63 63) u127 127)⟩,⟨⟨(R u20 Z982 20),Z7512,(R u20 Z982 20),(R u20 Z982 20)⟩,Z2271,Z3750,(R (R Z5760 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z6791 u80 80) u116 116),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1553,(R Z7840 u116 116),Z1553,Z1553⟩,Z2632,Z4594⟩,⟨⟨(R u65 Z418 65),Z6918,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1837,(R u121 Z3048 121),(R (R (R Z5276 u63 63) u86 86) u127 127)⟩,⟨⟨(R u71 Z751 71),Z7205,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u121 Z2121 121),Z3564,(R Z5549 u93 93)⟩,⟨⟨Z1077,(R Z7581 u99 99),Z1077,Z1077⟩,Z2310,Z3823,Z5796⟩⟩,⟨⟨⟨Z247,(R Z6813 u104 104),Z247,Z247⟩,(R u65 Z1695 65),(R u20 Z2682 20),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨(R Z518 u12 12),Z6949,(R Z518 u12 12),(R Z518 u12 12)⟩,Z1919,(R u64 (R u62 Z3278 62) 64),(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127)⟩,⟨⟨Z864,Z7320,Z864,Z864⟩,(R (R Z2187 u110 110) u122 122),Z3635,Z5670⟩,⟨⟨(R u71 Z1158 71),(R Z7607 u104 104),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2429,Z3875,(R (R Z5837 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5851 u63 63) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z1172 71),(R Z7621 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2449,(R Z4084 u78 78)⟩,⟨⟨Z269,Z6818,Z269,Z269⟩,Z1726,(R (R Z2740 u54 54) u61 61),(R (R (R Z4720 u63 63) u117 117) u127 127)⟩,⟨⟨Z545,Z6965,Z545,Z545⟩,Z1924,Z3351,(R Z5375 u90 90)⟩,⟨⟨(R u20 Z879 20),Z7334,(R u20 Z879 20),(R u20 Z879 20)⟩,Z2198,Z3645,(R (R Z5679 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6721,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1312 u58 58),Z7737,(R Z1312 u58 58),(R Z1312 u58 58)⟩,Z2507,(R Z4306 u90 90)⟩,⟨⟨(R u71 Z326 71),Z6847,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1760,Z2888,(R Z5000 u78 78)⟩,⟨⟨Z599,(R Z7053 u80 80),Z599,Z599⟩,(R u7 Z1986 7),Z3413,(R Z5428 u93 93)⟩,⟨⟨(R u20 Z971 20),Z7489,(R u20 Z971 20),(R u20 Z971 20)⟩,Z2245,Z3712,(R (R Z5724 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6769,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1396 20),(R Z7808 u104 104),(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z4419 u63 63) u93 93) u127 127)⟩,⟨⟨(R u7 Z343 7),(R (R Z6876 u104 104) u116 116),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1824,(R u121 Z2957 121),(R (R (R Z5055 u63 63) u78 78) u127 127)⟩,⟨⟨(R u7 Z714 7),Z7097,(R u7 Z714 7),(R u7 Z714 7)⟩,Z2054,Z3470,(R (R Z5493 u63 63) u127 127)⟩,⟨⟨(R u20 Z987 20),Z7528,(R u20 Z987 20),(R u20 Z987 20)⟩,(R u76 Z2277 76),Z3776,Z5772⟩⟩,⟨⟨⟨(R u76 Z178 76),Z6798,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z7852 u116 116),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,(R (R Z2662 u99 99) u116 116),Z4624⟩,⟨⟨Z440,Z6923,Z440,Z440⟩,Z1859,(R u64 Z3077 64),(R Z5301 u86 86)⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z7275 u99 99),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,Z2138,Z3572,(R (R (R Z5571 u63 63) u93 93) u127 127)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z7587,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2336,Z3840,(R (R Z5806 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z1217 96),Z7627,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R Z2453 u127 127),(R (R (R Z4120 u63 63) u78 78) u127 127)⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z6833,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,Z1738,Z2826,(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R u76 Z580 76),Z6979,(R u76 Z580 76),(R u76 Z580 76)⟩,Z1937,Z3359,(R (R (R Z5389 u63 63) u90 90) u127 127)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z7398 u80 80),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,Z2209,Z3658,(R (R Z5692 u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,(R Z6729 u116 116),Z35,Z35⟩,⟨Z1349,(R (R Z7749 u99 99) u104 104),Z1349,Z1349⟩,(R u57 Z2522 57),Z4328⟩,⟨⟨(R u71 Z331 71),(R Z6858 u104 104),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1767,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z5020 u63 63) u78 78) u127 127)⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z7058,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,(R u7 Z1995 7),Z3422,(R (R Z5463 u63 63) u127 127)⟩,⟨⟨(R u20 Z975 20),(R Z7494 u99 99),(R u20 Z975 20),(R u20 Z975 20)⟩,Z2253,Z3727,(R Z5748 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6780 u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R Z7823 u99 99) u104 104),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z4528⟩,⟨⟨(R u71 Z366 71),Z6885,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1828,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z5221 u63 63) u86 86) u127 127)⟩,⟨⟨(R u7 Z723 7),(R (R Z7153 u99 99) u104 104),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u57 Z2089 57),Z3512,(R Z5504 u117 117)⟩,⟨⟨(R u20 Z994 20),(R (R Z7559 u104 104) u116 116),(R u20 Z994 20),(R u20 Z994 20)⟩,(R u76 Z2283 76),Z3783,(R (R Z5778 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6804 u116 116),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R u20 Z2670 20),Z4654⟩,⟨⟨(R Z464 u12 12),(R Z6933 u80 80),(R Z464 u12 12),(R Z464 u12 12)⟩,(R (R Z1870 u104 104) u116 116),Z3107,(R (R (R Z5312 u63 63) u86 86) u127 127)⟩,⟨⟨(R u65 Z843 65),(R Z7297 u80 80),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2159 u46 46) u58 58),Z3594,(R (R (R Z5585 u63 63) u93 93) u127 127)⟩,⟨⟨(R u7 Z1132 7),Z7591,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2347 u125 125),Z3860,(R (R Z5816 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5868 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1239 57),Z7648,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2463,(R Z4246 u86 86)⟩,⟨⟨(R u7 Z317 7),Z6838,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1749,(R (R Z2872 u117 117) u127 127),(R (R (R (R Z4936 u63 63) u78 78) u86 86) u127 127)⟩,⟨⟨(R u76 Z587 76),(R (R Z7017 u99 99) u104 104),(R u76 Z587 76),(R u76 Z587 76)⟩,Z1957,Z3376,(R (R (R Z5402 u63 63) u90 90) u127 127)⟩,⟨⟨Z928,(R Z7412 u80 80),Z928,Z928⟩,Z2222,Z3675,(R (R Z5701 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6741 u99 99),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1386,(R Z7753 u99 99),Z1386,Z1386⟩,(R u121 Z2542 121),Z4342⟩,⟨⟨(R u7 Z335 7),(R (R Z6864 u99 99) u104 104),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1787,(R u57 Z2940 57),(R (R (R Z5035 u63 63) u78 78) u127 127)⟩,⟨⟨Z654,(R Z7068 u80 80),Z654,Z654⟩,(R u71 Z2019 71),Z3430,Z5474⟩,⟨⟨(R u20 Z979 20),Z7502,(R u20 Z979 20),(R u20 Z979 20)⟩,(R Z2264 u12 12),Z3735,Z5754⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6787 u80 80),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1461,(R (R Z7830 u99 99) u116 116),Z1461,Z1461⟩,Z2623,Z4582⟩,⟨⟨(R u1 Z396 1),Z6891,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1833,(R u57 Z3032 57),(R Z5266 u86 86)⟩,⟨⟨(R u71 Z746 71),(R Z7172 u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u57 Z2102 57),Z3531,(R Z5530 u93 93)⟩,⟨⟨(R (R Z1072 u86 86) u117 117),Z7568,(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,(R u76 Z2288 76),Z3805,(R (R Z5787 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6810,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u1 Z1672 1),(R u20 Z2676 20),(R (R Z4672 u63 63) u127 127)⟩,⟨⟨Z493,(R (R Z6939 u80 80) u99 99),Z493,Z493⟩,Z1894,(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z5325 u90 90)⟩,⟨⟨(R u65 Z853 65),Z7308,(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z2183 u110 110) u122 122),Z3620,Z5663⟩,⟨⟨(R u7 Z1143 7),(R Z7595 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2425 u63 63),Z3864,Z5830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6715,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1276 121),Z7691,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z4284 u90 90)⟩,⟨⟨(R u71 Z321 71),Z6842,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1755,(R (R Z2877 u117 117) u127 127),(R Z4964 u78 78)⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z7025 u116 116),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,(R (R (R Z1976 u104 104) u110 110) u118 118),Z3385,(R (R Z5413 u90 90) u117 117)⟩,⟨⟨(R Z966 u84 84),(R (R Z7451 u80 80) u116 116),(R Z966 u84 84),(R Z966 u84 84)⟩,(R Z2240 u99 99),Z3692,(R (R Z5706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6757 u99 99),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1391,(R Z7766 u116 116),Z1391,Z1391⟩,(R (R Z2582 u54 54) u58 58),(R Z4404 u93 93)⟩,⟨⟨(R u7 Z339 7),(R Z6869 u104 104),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1820,(R u57 Z2947 57),(R Z5045 u78 78)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z7073 u80 80),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z2044,Z3446,Z5486⟩,⟨⟨(R u20 Z983 20),Z7513,(R u20 Z983 20),(R u20 Z983 20)⟩,(R u76 Z2272 76),Z3753,(R (R Z5767 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6793,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1564,(R Z7842 u116 116),Z1564,Z1564⟩,Z2634,Z4602⟩,⟨⟨(R u65 Z421 65),Z6919,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1838,(R u121 Z3058 121),(R Z5283 u86 86)⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z7217,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,(R u121 Z2125 121),Z3566,(R (R (R Z5550 u63 63) u93 93) u127 127)⟩,⟨⟨Z1079,Z7582,Z1079,Z1079⟩,(R (R Z2316 u46 46) u61 61),Z3830,(R Z5798 u117 117)⟩⟩,⟨⟨⟨Z262,Z6814,Z262,Z262⟩,(R u65 Z1704 65),(R u20 Z2684 20),(R Z4696 u117 117)⟩,⟨⟨(R u76 Z523 76),Z6950,(R u76 Z523 76),(R u76 Z523 76)⟩,(R Z1920 u117 117),Z3317,(R Z5356 u90 90)⟩,⟨⟨(R u20 Z868 20),Z7322,(R u20 Z868 20),(R u20 Z868 20)⟩,(R (R Z2188 u110 110) u122 122),Z3637,(R (R Z5671 u63 63) u127 127)⟩,⟨⟨(R u71 Z1161 71),(R Z7612 u99 99),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2431,Z3881,Z5838⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16682 ok16682)
