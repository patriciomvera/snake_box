import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s41608 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277089) (lf 972891881070067792) (lf 57349)) (node (lf 11476983971) (lf 131950455947336) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 136354475212896) (lf 15503777987) (lf 15503777987)) (node (lf 1603336999258325028) (lf 104465953783870) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1269899) (lf 3424597) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 15301640216) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 1117019159478976584) (lf 14966972615) (lf 14966972615)) (node (lf 136905372803303) (lf 8191048000041778364428) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 1026915279751708712) (lf 12282388643) (lf 12282388643)) (node (lf 14967005383) (lf 1103472079396962336) (lf 14967005383) (lf 14967005383)) (node (lf 9372022478413690945710) (lf 8560262109091584475156) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 86322065875085) (lf 1026915279751708683) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114341567) (lf 954857684640268332) (lf 17114341567) (lf 17114341567)) (node (lf 69825364451407) (lf 882787999464062998) (lf 69825364451407) (lf 69825364451407)) (node (lf 136905775325369) (lf 882806693040783396) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1204359) (lf 3260715) (lf 8560226106682844512324) (lf 1204359)) (node (lf 125355869642914) (lf 1035951068658057312) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 139654620758136) (lf 1663051) (lf 1663051)) (node (lf 65427854647335) (lf 909834885995774020) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 6346382602072256233604) (lf 3375457) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 139646433034264) (lf 3288719399) (lf 3288719399)) (node (lf 16174948559) (lf 9372026976508780085344) (lf 16174948559) (lf 16174948559)) (node (lf 13355938164155175485482) (lf 7969786150348663422988) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 117108525670533) (lf 105562176487448) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 981890277923356712) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972287513) (lf 134703329247300) (lf 48933972287513) (lf 48933972287513)) (node (lf 132507124957360) (lf 936849887629803542) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 4228112407) (lf 14227767307) (lf 4228112407) (lf 4228112407)) (node (lf 4362592289) (lf 12214403126) (lf 4362592289) (lf 4362592289)) (node (lf 140202699612367) (lf 747685508200841248) (lf 140202699612367) (lf 140202699612367)) (node (lf 140204310257855) (lf 882806693175001126) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 4630814725) (lf 3309887) (lf 8781695128555888640080) (lf 4630814725)) (node (lf 127005875298467) (lf 1117021359777448042) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027415693) (lf 9371981917422762115126) (lf 14027415693) (lf 14027415693)) (node (lf 135805726941351) (lf 999913475613114448) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433739) (lf 3457383) (lf 1433739) (lf 1433739)) (node (lf 12819226791) (lf 100066027552796) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 134701315588134) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574799) (lf 8191075026037589147668) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12282224791) (lf 1008892087498440732) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 1144030862041055272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224209946) (lf 693631317556019212) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 2023603) (lf 828753601639006240) (lf 2023603) (lf 2023603))) (node (node (lf 53328528793625) (lf 15704612970) (lf 53328528793625) (lf 53328528793625)) (node (lf 5033746499) (lf 128655746220096) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212065) (lf 882795696045457444) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178765) (lf 8560262118987189125158) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122439) (lf 3424585) (lf 1122439) (lf 1122439)) (node (lf 10994736874783047434250) (lf 131948911853592) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436465223) (lf 9371972915721065496640) (lf 5436465223) (lf 5436465223)) (node (lf 62129454243881) (lf 7010429357724455305228) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9731940489) (lf 3359091) (lf 9731940489) (lf 9731940489)) (node (lf 106114751783085) (lf 8633941003393546321948) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307415701) (lf 1103503963892465676) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192058063) (lf 7969741118750436147220) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14698111123) (lf 125353386082344) (lf 14698111123) (lf 14698111123)) (node (lf 104465551409306) (lf 116559775957036) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101305051) (lf 101165002981396) (lf 15101305051) (lf 15101305051)) (node (lf 16712130791) (lf 8191237162221244547104) (lf 16712130791) (lf 16712130791))) (node (node (lf 123708011454609) (lf 1035927978913873974) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042021381) (lf 126458065109076) (lf 55531042021381) (lf 55531042021381)) (node (lf 7181492323) (lf 1044926382142717990) (lf 7181492323) (lf 7181492323)) (node (lf 3211543) (lf 7969885249331675054128) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286731) (lf 3162407) (lf 999917876880851032) (lf 286731)) (node (lf 15235113123) (lf 1026937269984591883) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 131956697071716) (lf 48933166964805) (lf 48933166964805)) (node (lf 125909316706469) (lf 114361558433872) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 80999653353768227677749252) (lf 3227993) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068262641749675245580) (lf 16643981336) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1712209) (lf 1117024657037197384) (lf 1712209) (lf 1712209)) (node (lf 131957033582820) (lf 7969714092754625363980) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10403111059) (lf 3506559) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 589864) (lf 1499191) (lf 1499191)) (node (lf 14966907031) (lf 1103486373316771876) (lf 14966907031) (lf 14966907031)) (node (lf 62129856716849) (lf 7674566193072293806102) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 720662262378037388) (lf 1144008871808172043) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140200686117039) (lf 1116987273641525292) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321435) (lf 999881589775908886) (lf 15101321435) (lf 15101321435)) (node (lf 1121531563521802424) (lf 7674701308757696561188) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1335435) (lf 3211569) (lf 8191264204709729747014) (lf 1335435)) (node (lf 125355869642884) (lf 1144037459110920203) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291233317385788735498) (lf 1008906378532159542) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108608643271) (lf 1044942874817134660) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 253963) (lf 3490145) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 1053965465221333016) (lf 4228243499) (lf 4228243499)) (node (lf 16174948497) (lf 9150666049822886068324) (lf 16174948497) (lf 16174948497)) (node (lf 129207851638955) (lf 1044936278015803404) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 116558232961156) (lf 123154362794008) (lf 116558232961156) (lf 116558232961156)) (node (lf 135802102669479) (lf 1144019866924613672) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769369) (lf 134706147819630) (lf 66526963769369) (lf 66526963769369)) (node (lf 974947) (lf 828750302701420570) (lf 974947) (lf 974947))) (node (node (lf 10805829783) (lf 14630871130) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389105) (lf 125356540198966) (lf 106115691389105) (lf 106115691389105)) (node (lf 9371954918371161129118) (lf 882793497022201888) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140204243140798) (lf 972878685722574886) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 85764591550488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832771269) (lf 954868679756546112) (lf 14832771269) (lf 14832771269)) (node (lf 9076870068535266394278) (lf 1044953869933412440) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695879) (lf 3457387) (lf 1695879) (lf 1695879)) (node (lf 35737416622125) (lf 119857237147676) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 134702926200894) (lf 1744981) (lf 1744981)) (node (lf 69826438324271) (lf 6272631656766815633428) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 48930482233367) (lf 327687) (lf 48930482233367) (lf 48930482233367)) (node (lf 136352328261814) (lf 1035953265466703912) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350171) (lf 792710509358350348) (lf 122610379350171) (lf 122610379350171)) (node (lf 1108019663920054450) (lf 7305703374689027883040) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 53330676293661) (lf 16107266160) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 14227767368) (lf 15235326147) (lf 15235326147)) (node (lf 123709890961617) (lf 999889286357303332) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326221) (lf 8781695105466144456742) (lf 3326221) (lf 3326221)))) (node (node (node (lf 79174032212100) (lf 3195211) (lf 79174032212100) (lf 79174032212100)) (node (lf 11611234467) (lf 94562832187416) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 1035944469373550664) (lf 6375989323) (lf 6375989323)) (node (lf 66528037642341) (lf 7674512144379207122956) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805715081) (lf 3252619) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607917) (lf 1008892084880998428) (lf 132504104607917) (lf 132504104607917)) (node (lf 9002984002601856041108) (lf 134702523645972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203773485287) (lf 882806691967041556) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 18143888236557) (lf 126453166161960) (lf 18143888236557) (lf 18143888236557)) (node (lf 173727132516380) (lf 126455380754476) (lf 173727132516380) (lf 173727132516380)) (node (lf 15101305045) (lf 909808497716707348) (lf 15101305045) (lf 15101305045)) (node (lf 2089207) (lf 8781695102167609573408) (lf 2089207) (lf 2089207))) (node (node (lf 8265006124671624773776) (lf 1116992772475125814) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377182403) (lf 139652204838996) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789603) (lf 882798994580340778) (lf 15369789603) (lf 15369789603)) (node (lf 3326231) (lf 8781623053369664536624) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548899) (lf 3309863) (lf 1071984267011932264) (lf 548899)) (node (lf 55528357437477) (lf 1080980466318344203) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745223) (lf 131956831289446) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003056068993060733092) (lf 130854232850542) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9731940485) (lf 3473755) (lf 9731940485) (lf 9731940485)) (node (lf 97318390243469) (lf 1053947873035026456) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750363153) (lf 9371972926716181774420) (lf 53331750363153) (lf 53331750363153)) (node (lf 1925227) (lf 8781388846397831544844) (lf 1925227) (lf 1925227))) (node (node (lf 14161240211) (lf 9060286475) (lf 14161240211) (lf 14161240211)) (node (lf 65424633159703) (lf 15301640232) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108004269683425430) (lf 1103478676869480486) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1657386792661942320) (lf 8191093041535610290198) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 990879889489035404) (lf 12885426183) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 17114325175) (lf 9371900847131911159852) (lf 17114325175) (lf 17114325175)) (node (lf 15101321423) (lf 747682209665957914) (lf 15101321423) (lf 15101321423)) (node (lf 2089087) (lf 8191291207615796346916) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597603) (lf 3359031) (lf 8560262136579375169606) (lf 1597603)) (node (lf 56628003282983) (lf 1080989262411497483) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698504387) (lf 1080963973643829302) (lf 14698504387) (lf 14698504387)) (node (lf 131407277777063) (lf 972886380290703430) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 647215) (lf 3391845) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 864776894657396764) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 9150666053121420951658) (lf 6107603027) (lf 6107603027)) (node (lf 129207784521898) (lf 8560262104693537964044) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 30238247673875) (lf 136348502523928) (lf 30238247673875) (lf 30238247673875)) (node (lf 100617327796375) (lf 126450682888232) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885013) (lf 1103509465611436106) (lf 16711885013) (lf 16711885013)) (node (lf 811059) (lf 1071957876719599642) (lf 811059) (lf 811059))) (node (node (lf 12819095707) (lf 15033524320) (lf 12819095707) (lf 12819095707)) (node (lf 869299194036617376) (lf 136351656640566) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332689952801) (lf 999887087334047776) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227907) (lf 7305766428382346068006) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241189) (lf 1026906483658555416) (lf 57727112241189) (lf 57727112241189)) (node (lf 120960239354052) (lf 1144019866924679232) (lf 120960239354052) (lf 120960239354052)) (node (lf 9076870067985174806694) (lf 5534689831825006821388) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600842271574581133446) (lf 3309935) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695672361) (lf 128653330300956) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544182333624451366932) (lf 134704134160464) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 110621361578709332567638062) (lf 7674584206371291693076) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1269787) (lf 100059182333963) (lf 1269787) (lf 1269787)) (node (lf 12819259563) (lf 1117019159478976552) (lf 12819259563) (lf 12819259563)) (node (lf 122610245066907) (lf 972854494453497868) (lf 122610245066907) (lf 122610245066907)) (node (lf 2023543) (lf 855785095008075808) (lf 2023543) (lf 2023543))) (node (node (lf 87046200935750735069642768) (lf 16644137080) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161633475) (lf 15435874376) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714764496) (lf 792724803009511462) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260687) (lf 972878685991010346) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9664798854) (lf 3178833) (lf 9664798854) (lf 9664798854)) (node (lf 15772016811) (lf 1116987273641295896) (lf 15772016811) (lf 15772016811)) (node (lf 7449862223) (lf 1144034160575987784) (lf 7449862223) (lf 7449862223)) (node (lf 66527500738601) (lf 8781316788803793485836) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14027071633) (lf 3449251) (lf 14027071633) (lf 14027071633)) (node (lf 1080969475564880044) (lf 8486511165991677591580) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14564352199) (lf 1103503964429336596) (lf 14564352199) (lf 14564352199)) (node (lf 140203773485231) (lf 1044936278552674324) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 18143888187405) (lf 136348502523944) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956063) (lf 139649520484396) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832803997) (lf 1044916486538067988) (lf 14832803997) (lf 14832803997)) (node (lf 2023607) (lf 828755800930730020) (lf 2023607) (lf 2023607))) (node (node (lf 2617548835) (lf 1026926277217255488) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 128657491050586) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442819) (lf 101166882029616) (lf 15772442819) (lf 15772442819)) (node (lf 3522841) (lf 936856486981271620) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204357) (lf 3457321) (lf 7969885260326791331908) (lf 1204357)) (node (lf 10773348923200854310916) (lf 1053962166686400523) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333810761) (lf 136355146301546) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616135) (lf 972881982244192318) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95118293049477) (lf 3244383) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119165653132) (lf 123151745351704) (lf 95119165653132) (lf 95119165653132)) (node (lf 12396716465226540187664) (lf 8855473106447699329120) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1630363545429098570) (lf 828755799320117260) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10182728842672787832836) (lf 85770966892568) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11437512780695877238806) (lf 16643981352) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287332425) (lf 1103509463463952426) (lf 53332287332425) (lf 53332287332425)) (node (lf 132507192074417) (lf 7231916392896497319958) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 4228128799) (lf 1105992) (lf 4228128799) (lf 4228128799)) (node (lf 140200551833759) (lf 9371972904725949218860) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862815) (lf 891797397742075930) (lf 140202833862815) (lf 140202833862815)) (node (lf 1720444884563509310) (lf 828759099599880230) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 8560262138778398425162) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 1080990363735162982) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314768067) (lf 9150539923744552026166) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407143526599) (lf 936859782294929482) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302673) (lf 3539301) (lf 1302673) (lf 1302673)) (node (lf 16040468655) (lf 1035913683047612444) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 134700107628564) (lf 6107586579) (lf 6107586579)) (node (lf 69826572574827) (lf 6051252713483388846100) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10256632915856673923078) (lf 10470088732) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076653869361651925158) (lf 1026937269984591912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909905995) (lf 1103509466953613406) (lf 52232909905995) (lf 52232909905995)) (node (lf 2007251) (lf 7010501426313609642016) (lf 2007251) (lf 2007251))) (node (node (lf 14966841503) (lf 15435874315) (lf 14966841503) (lf 14966841503)) (node (lf 106115221553312) (lf 119859653066816) (lf 106115221553312) (lf 106115221553312)) (node (lf 12986944728738332016672) (lf 765702105733611556) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3482023) (lf 8191246172719034187814) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 3260743) (lf 1105927) (lf 1105927)) (node (lf 1333122667058085924) (lf 94560953106456) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 120959836651660) (lf 8486511185782886891584) (lf 120959836651660) (lf 120959836651660)) (node (lf 57731273498697) (lf 6124985642184786214924) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957261) (lf 3441009) (lf 5435957261) (lf 5435957261)) (node (lf 91880723694654925561987088) (lf 8264961085922410414108) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307530389) (lf 134706147426414) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203907735787) (lf 828753600833699860) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10537361555) (lf 116553870016519) (lf 10537361555) (lf 10537361555)) (node (lf 12752142506) (lf 1144046255204073512) (lf 12752142506) (lf 12752142506)) (node (lf 999920078253867162) (lf 720657313366802452) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 8523800679) (lf 1044936279357980704) (lf 8523800679) (lf 8523800679))) (node (node (lf 123708011454623) (lf 954863185621057590) (lf 123708011454623) (lf 123708011454623)) (node (lf 46734143692867) (lf 17046683720) (lf 46734143692867) (lf 46734143692867)) (node (lf 1013430876934635680) (lf 909818393321357350) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3195157) (lf 972878686393663536) (lf 3195157) (lf 3195157)))) (node (node (node (lf 221195) (lf 3293521) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 589848) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 1035953265466703944) (lf 16040730831) (lf 16040730831)) (node (lf 62129453998121) (lf 5903651734897633214476) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 11543085096) (lf 1466419) (lf 1466419)) (node (lf 14967054487) (lf 1103473178237517846) (lf 14967054487) (lf 14967054487)) (node (lf 9372026984762366017710) (lf 8191291198819703324692) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10477894764999764770828) (lf 11543830572) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11732696719070564040734) (lf 7822284272944942678060) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825498701915) (lf 738672811387944982) (lf 69825498701915) (lf 69825498701915)) (node (lf 206716307161176) (lf 7674638258362913259556) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11208532131) (lf 123154362794056) (lf 11208532131) (lf 11208532131)) (node (lf 12027628456416746422278) (lf 125359358771296) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731139018789) (lf 936845488643768368) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293467) (lf 1044943977549987910) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 548869) (lf 3326241) (lf 999913478834339920) (lf 548869)) (node (lf 12013854883) (lf 139647037456456) (lf 12013854883) (lf 12013854883)) (node (lf 15503843527) (lf 139653010145376) (lf 15503843527) (lf 15503843527)) (node (lf 1603338648727093284) (lf 107764488667204) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1400971) (lf 3473749) (lf 1400971) (lf 1400971)) (node (lf 3288703013) (lf 15435874328) (lf 3288703013) (lf 3288703013)) (node (lf 16040714439) (lf 1144040757645852744) (lf 16040714439) (lf 16040714439)) (node (lf 136905372803301) (lf 6493974566855176880140) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 1144008871808172072) (lf 12282388627) (lf 12282388627)) (node (lf 14967005335) (lf 134702523744288) (lf 14967005335) (lf 14967005335)) (node (lf 1974385) (lf 8781650059574266019860) (lf 1974385) (lf 1974385))) (node (node (lf 88521223348365) (lf 1035922481624170540) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691372719) (lf 981879282807144492) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913153249393756454942) (lf 891795198718820374) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 136904835801273) (lf 891813892295540772) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1335431) (lf 3309867) (lf 8191327254005001420868) (lf 1335431)) (node (lf 1026915284114751620) (lf 1080987063388209163) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 864791188845625398) (lf 58829979639883) (lf 58829979639883)) (node (lf 108203214782563847118798918) (lf 936856483760046148) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 139275) (lf 3408225) (lf 139275) (lf 139275)) (node (lf 4228259887) (lf 1008922871206674456) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353743) (lf 8855473108646722584676) (lf 132506252353743) (lf 132506252353743)) (node (lf 131407411962059) (lf 8560081960708442816524) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 85771907383428) (lf 9060286488) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015777091751) (lf 1008911876090232872) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865689) (lf 134704671424600) (lf 66526426865689) (lf 66526426865689)) (node (lf 132507124760752) (lf 1044936278686892054) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 6375596055) (lf 14228217940) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 116560447045686) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612319) (lf 792721504474628128) (lf 140202699612319) (lf 140202699612319)) (node (lf 140203773386943) (lf 891813892429758502) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 9463472261) (lf 3326271) (lf 8781695132953935151192) (lf 9463472261)) (node (lf 127005875364007) (lf 1117024658043895920) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832722117) (lf 9150639002936354357302) (lf 14832722117) (lf 14832722117)) (node (lf 131407143297191) (lf 1044949471886901328) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695883) (lf 3359083) (lf 1695883) (lf 1695883)) (node (lf 16040452263) (lf 105563585773596) (lf 16040452263) (lf 16040452263)) (node (lf 1794259) (lf 134701584023594) (lf 1794259) (lf 1794259)) (node (lf 69826572574767) (lf 8560009907512451268628) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 819742003734659206) (lf 1035913685531148316) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136902151184567) (lf 1080983764853276712) (lf 136902151184567) (lf 136902151184567)) (node (lf 1558295504352788506) (lf 720652915320291340) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1859795) (lf 7969741125347505913888) (lf 1859795) (lf 1859795))) (node (node (lf 35736342732825) (lf 16107044871) (lf 35736342732825) (lf 35736342732825)) (node (lf 13356277955) (lf 131954281152576) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179345) (lf 891802895300214820) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195149) (lf 8781623047872106397734) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1237127) (lf 3457353) (lf 1237127) (lf 1237127)) (node (lf 96218878664867) (lf 11543085080) (lf 96218878664867) (lf 96218878664867)) (node (lf 6376005711) (lf 9372026958916594040896) (lf 6376005711) (lf 6376005711)) (node (lf 66527500755017) (lf 7231790286609372577804) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10805715085) (lf 3391859) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849709) (lf 8855301932278463594524) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510330671253) (lf 1103509461450686476) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192058031) (lf 6494019607249497178132) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 8043492070650799079562) (lf 125351036780555) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 532525) (lf 119858310889516) (lf 532525) (lf 532525)) (node (lf 14832853205) (lf 855765302188163092) (lf 14832853205) (lf 14832853205)) (node (lf 2040055) (lf 7969930276531855818784) (lf 2040055) (lf 2040055))) (node (node (lf 864779649745649808) (lf 1080963975187660854) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 11953868501719538221060) (lf 128657088397396) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504023779) (lf 1071947979906990118) (lf 15504023779) (lf 15504023779)) (node (lf 3227927) (lf 7969930285327948841008) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548875) (lf 3211559) (lf 1044953873154637912) (lf 548875)) (node (lf 8338730055520019054755) (lf 1035944471588290644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259987013) (lf 136354743648356) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108474179749) (lf 118759604944984) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9887580933094851559428) (lf 3359067) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318390292645) (lf 17046683672) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412361) (lf 1144046255204073544) (lf 53331750412361) (lf 53331750412361)) (node (lf 136355080093924) (lf 828752500785184780) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 12013723795) (lf 9059893259) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680295) (lf 14227767336) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568621060294) (lf 1103503965503078436) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 62129454063665) (lf 6272631657866327261206) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 990879889489084564) (lf 1144008872681259052) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 140200686117023) (lf 1144008871808401452) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025195727) (lf 1044917586049695766) (lf 123710025195727) (lf 123710025195727)) (node (lf 1121530463204868280) (lf 8191210142822503530532) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1597579) (lf 3244337) (lf 7969930297422576746566) (lf 1597579)) (node (lf 1368103) (lf 1035953267681312868) (lf 1368103) (lf 1368103)) (node (lf 13893198019) (lf 1026920777310076982) (lf 13893198019) (lf 13893198019)) (node (lf 128108608643239) (lf 1071964472581406788) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 385035) (lf 3514795) (lf 385035) (lf 385035)) (node (lf 7449468971) (lf 1080987063388209176) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353681) (lf 9150639029324633423974) (lf 132506252353681) (lf 132506252353681)) (node (lf 130857656139978) (lf 7969930265536739541004) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 954848892909928580) (lf 125353386082328) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669463) (lf 116553870278696) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426767385) (lf 1103509464806129726) (lf 66526426767385) (lf 66526426767385)) (node (lf 974931) (lf 7674566195271317061658) (lf 974931) (lf 974931))) (node (node (lf 12819112095) (lf 15033171975) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389089) (lf 126456051843126) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 891800696276959264) (lf 1843297) (lf 1843297)) (node (lf 140203706269886) (lf 999900283486847014) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652230) (lf 10469212184) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027366541) (lf 1008911876090298432) (lf 14027366541) (lf 14027366541)) (node (lf 8781695141208057757862) (lf 1071975467697684568) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1433759) (lf 3506539) (lf 1433759) (lf 1433759)) (node (lf 62125695688745) (lf 123155772080156) (lf 62125695688745) (lf 62125695688745)) (node (lf 48933972254741) (lf 134703328854084) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438291535) (lf 6493992585651732906004) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 48930482233365) (lf 1105960) (lf 48930482233365) (lf 48930482233365)) (node (lf 16644513974) (lf 1080989262411497512) (lf 16644513974) (lf 16644513974)) (node (lf 121510733439131) (lf 101164466110476) (lf 121510733439131) (lf 121510733439131)) (node (lf 2040053) (lf 7674638256163890004000) (lf 2040053) (lf 2040053))) (node (node (lf 35736342700049) (lf 16643981319) (lf 35736342700049) (lf 35736342700049)) (node (lf 13624729795) (lf 14630469704) (lf 13624729795) (lf 13624729795)) (node (lf 123709890961569) (lf 1044925282631090212) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162383) (lf 828759099868315690) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79174032212100) (lf 3244363) (lf 79174032212100) (lf 79174032212100)) (node (lf 129204227498147) (lf 954857684640038936) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 1144030862041055304) (lf 7449731147) (lf 7449731147)) (node (lf 62129454227529) (lf 7969660049559096819724) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11879456905) (lf 3375481) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833297) (lf 1144000075715379228) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002017000365523092) (lf 1103486372243030036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 131407411994831) (lf 891813891221798932) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 2214830107) (lf 131948911853575) (lf 2214830107) (lf 2214830107)) (node (lf 1564735) (lf 128654404042796) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 936830095480979476) (lf 1843421) (lf 1843421)) (node (lf 17114783927) (lf 6494001601647080685604) (lf 17114783927) (lf 17114783927))) (node (node (lf 1008911880453079184) (lf 1144014369366392843) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15369674949) (lf 123159932829786) (lf 15369674949) (lf 15369674949)) (node (lf 15772475619) (lf 891806193835098154) (lf 15772475619) (lf 15772475619)) (node (lf 3408153) (lf 8781695110963702595632) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 8560181067388035842110) (lf 77978150488493595035746308)) (node (lf 10773096719422698307588) (lf 1117009264881107028) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 48933703852101) (lf 136354877866086) (lf 48933703852101) (lf 48933703852101)) (node (lf 1099004218327990436) (lf 882809989696618558) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 95118293082253) (lf 3490139) (lf 95118293082253) (lf 95118293082253)) (node (lf 792728653582860428) (lf 1080969471201902616) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843385361) (lf 9371981933915436531796) (lf 62127843385361) (lf 62127843385361)) (node (lf 61030076801099) (lf 828753600296828940) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 7748434236364146507923) (lf 123154362793995) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437260579116744491030) (lf 15435874344) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1108007568620961942) (lf 134702523793446) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 13577312605488242360368) (lf 8781388851895389683734) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1302559) (lf 12886007872) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 8855419034664868462636) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 792718205939744794) (lf 17114603743) (lf 17114603743)) (node (lf 69826438225983) (lf 8560226089090658467876) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 8560289158177139441734) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 1144039658134208523) (lf 56628540153895) (lf 56628540153895)) (node (lf 15772246211) (lf 1116992771199664182) (lf 15772246211) (lf 15772246211)) (node (lf 135805324288199) (lf 999907978054975558) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 81605370723245044590002182) (lf 3424613) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 85766739132444) (lf 11879702699) (lf 11879702699)) (node (lf 5704933443) (lf 9372063010803357253738) (lf 5704933443) (lf 5704933443)) (node (lf 1071985919098699946) (lf 6051207677487115059220) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 30238650343447) (lf 139647037456408) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642742935) (lf 131948912115752) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 1103509466014089296) (lf 16711950553) (lf 16711950553)) (node (lf 1666396739890462770) (lf 8560262112390119358490) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14966579355) (lf 15301640203) (lf 14966579355) (lf 14966579355)) (node (lf 106115624272048) (lf 139650191573046) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332287299617) (lf 1044923083607834656) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260675) (lf 7969849215037097885734) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 1035913683047514136) (lf 57727649128487) (lf 57727649128487)) (node (lf 990906280788394124) (lf 8265096213702441074752) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1908841) (lf 5682263784414951669772) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 3342703) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 131951865233436) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531270608053633044) (lf 134704671031384) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 110621361578709332299202606) (lf 7969732111551181389844) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10404098780955983101962) (lf 9060286504) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819259547) (lf 1144040757645852712) (lf 12819259547) (lf 12819259547)) (node (lf 122610245001371) (lf 1044912088491556876) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523817079) (lf 936849888300892192) (lf 8523817079) (lf 8523817079))) (node (node (lf 87046201075363972919820304) (lf 17046683659) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235375299) (lf 15704342600) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976714764448) (lf 101166210940966) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293455) (lf 1044936280029069354) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9664798852) (lf 3211601) (lf 9664798852) (lf 9664798852)) (node (lf 15771984035) (lf 1144008871808172056) (lf 15771984035) (lf 15771984035)) (node (lf 14027448523) (lf 1026943867054456904) (lf 14027448523) (lf 14027448523)) (node (lf 57731139051561) (lf 6051207673089068548108) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 14027202705) (lf 3473785) (lf 14027202705) (lf 14027202705)) (node (lf 1080961229026328720) (lf 8634085118581622439964) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564352151) (lf 1103509461987557396) (lf 14564352151) (lf 14564352151)) (node (lf 140203773452495) (lf 7969876226739257507860) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214830101) (lf 136348770959400) (lf 2214830101) (lf 2214830101)) (node (lf 69823216672815) (lf 819749695013699628) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810589) (lf 1071938084302340116) (lf 1810589) (lf 1810589)) (node (lf 2039929) (lf 7969759141945038684196) (lf 2039929) (lf 2039929))) (node (node (lf 2885984291) (lf 1035933476472012864) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276495052932) (lf 131956025983066) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772442787) (lf 855780695350951984) (lf 15772442787) (lf 15772442787)) (node (lf 3162395) (lf 1044942878038360132) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1335429) (lf 3522857) (lf 8560181070686570725444) (lf 1335429)) (node (lf 125905692565667) (lf 1080983766396960858) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101532535098123534404) (lf 139653681234026) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 61029942616103) (lf 999903580008464446) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10537246853) (lf 3277151) (lf 10537246853) (lf 10537246853)) (node (lf 96768634421388) (lf 125351037042712) (lf 96768634421388) (lf 96768634421388)) (node (lf 12396716473473078771728) (lf 9150621011627589025888) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1630363545429098538) (lf 7969759128750899150860) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 83418980732527781374738436) (lf 94560952975371) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512784544503480342) (lf 17046683688) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526963769429) (lf 1103489672657010736) (lf 66526963769429) (lf 66526963769429)) (node (lf 132507191877809) (lf 7305703369191469744150) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6375612447) (lf 589835) (lf 6375612447) (lf 6375612447)) (node (lf 9371810785588483047582) (lf 8855491092258906521644) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14967070927) (lf 936833394015862810) (lf 14967070927) (lf 14967070927)) (node (lf 1720444884026638398) (lf 7674638259462424887334) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 4630618117) (lf 3309885) (lf 8560262142076933308496) (lf 4630618117)) (node (lf 88859811120685952419553286) (lf 1117019160485757030) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634058124478159274122) (lf 9150566945342316298294) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407143526567) (lf 972888579313958986) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433745) (lf 3359079) (lf 1433745) (lf 1433745)) (node (lf 11745452199) (lf 1080949679992406044) (lf 11745452199) (lf 11745452199)) (node (lf 1745107) (lf 134700241846294) (lf 1745107) (lf 1745107)) (node (lf 69826572574823) (lf 828750302298767380) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10256632915856606773254) (lf 10469212171) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 1035944469373550632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 1103512766159634536) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007219) (lf 8560027928508030550048) (lf 2007219) (lf 2007219))) (node (node (lf 8191210140627843104918) (lf 15704342535) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1597507) (lf 123158187999296) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 792723703497883684) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3514795) (lf 7969930279830390702118) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 3293511) (lf 188423) (lf 188423)) (node (lf 1333122667527872548) (lf 327704) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 120960239304844) (lf 8634085138372831739968) (lf 120960239304844) (lf 120960239304844)) (node (lf 57731273498665) (lf 6272559594774731063308) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288604689) (lf 3457393) (lf 3288604689) (lf 3288604689)) (node (lf 91882494582086001678942224) (lf 9150404801462079504412) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 117112149942421) (lf 1103463281961631756) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192090831) (lf 7231871355800711905300) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14698127515) (lf 116557292929064) (lf 14698127515) (lf 14698127515)) (node (lf 12752142490) (lf 100067101294636) (lf 12752142490) (lf 12752142490)) (node (lf 999920078253801626) (lf 738671711876317204) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 8523800631) (lf 1071957877122252832) (lf 8523800631) (lf 8523800631))) (node (node (lf 106113677893777) (lf 1008906381149601846) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042021443) (lf 119860995244116) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859683) (lf 936839991085629478) (lf 1859683) (lf 1859683)) (node (lf 3227925) (lf 1044936280431722544) (lf 3227925) (lf 3227925)))) (node (node (node (lf 352267) (lf 3342673) (lf 352267) (lf 352267)) (node (lf 3288703019) (lf 14227767320) (lf 3288703019) (lf 3288703019)) (node (lf 13893198023) (lf 1117018059967332424) (lf 13893198023) (lf 13893198023)) (node (lf 66527500509225) (lf 828747003226963980) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (node (lf 3691405347) (lf 94562832187432) (lf 3691405347) (lf 3691405347)) (node (lf 16577667271) (lf 134702523662358) (lf 16577667271) (lf 16577667271)) (node (lf 8855513644349823500462) (lf 8560226080294565445652) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88521223397525) (lf 11543085067) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575607) (lf 8043645201829859950636) (lf 12953575607) (lf 12953575607)) (node (lf 53332690034719) (lf 747680010642702358) (lf 53332690034719) (lf 53332690034719)) (node (lf 206716307046488) (lf 7969786163542802956324) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 11476967587) (lf 125353386082376) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 126458870415456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603338648727339076) (lf 972874285662797872) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3391773) (lf 1071965575314260038) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 286727) (lf 3195173) (lf 1044949475108126800) (lf 286727)) (node (lf 15235080355) (lf 139646433034251) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 126459138850916) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108474425541) (lf 108864000294982) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1663115) (lf 3490133) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 15704342552) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1080992560946430024) (lf 16040845519) (lf 16040845519)) (node (lf 1117024664621465828) (lf 828750301761896460) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 12013707411) (lf 3441023) (lf 12013707411) (lf 12013707411)) (node (lf 1466531) (lf 12214255656) (lf 1466531) (lf 1466531)) (node (lf 14161600663) (lf 1103509462792863776) (lf 14161600663) (lf 14161600663)) (node (lf 62129856913489) (lf 8781695095570539806740) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 121506840682645) (lf 1053936880133685292) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691372703) (lf 1053936877918814252) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913288357932668928030) (lf 936831194992607254) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 1121531563521933528) (lf 936849888569327652) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1597575) (lf 3391789) (lf 8560262135479863541828) (lf 1597575)) (node (lf 125355399856260) (lf 1117015861950873696) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175256455500754599946) (lf 9150449851752004452406) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 108203214782563847118798886) (lf 972885280779075652) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 253969) (lf 3440993) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 1026943867054456856) (lf 7449485359) (lf 7449485359)) (node (lf 16175079633) (lf 9150621013826612281444) (lf 16175079633) (lf 16175079633)) (node (lf 131407411962027) (lf 936849886958714892) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 954848892909928580) (lf 116557292929048) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091735) (lf 1026926274868150312) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769417) (lf 134705074077790) (lf 66526963769417) (lf 66526963769417)) (node (lf 1085498367650955440) (lf 8191291199919214952470) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 6375858207) (lf 14630838362) (lf 6375858207) (lf 6375858207)) (node (lf 4362477601) (lf 119858981978166) (lf 4362477601) (lf 4362477601)) (node (lf 17114587343) (lf 101165808287776) (lf 17114587343) (lf 17114587343)) (node (lf 140204243271902) (lf 909828290939273254) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 8781695136252470034526) (lf 10000343173)) (node (lf 819750800901554310) (lf 1144046255808168048) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13624713357) (lf 9371999931821271629878) (lf 13624713357) (lf 13624713357)) (node (lf 135805189808295) (lf 1071971069651173456) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302663) (lf 3391851) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 10469572636) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 134701986676784) (lf 1728707) (lf 1728707)) (node (lf 69826438324327) (lf 8781370836397368541204) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 18143619768341) (lf 94560953106443) (lf 18143619768341) (lf 18143619768341)) (node (lf 12886417590) (lf 1080987063388209192) (lf 12886417590) (lf 12886417590)) (node (lf 12765570287405265141786) (lf 738667313829806092) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1859763) (lf 8560036935707285307424) (lf 1859763) (lf 1859763))) (node (node (lf 53328528777241) (lf 16107233392) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 136352327729216) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 936838891574001700) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244301) (lf 8560289140584953397286) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1368199) (lf 3490121) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 819749693805658136) (lf 11745468587) (lf 11745468587)) (node (lf 7449747535) (lf 1008922871206674504) (lf 7449747535) (lf 7449747535)) (node (lf 66527500754985) (lf 7305577262904345001996) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11879456909) (lf 3424627) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607919) (lf 954848888547246108) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002018649834406084) (lf 1103512759985618956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203907735759) (lf 7969786154746709934100) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1286173) (lf 125353654517800) (lf 1286173) (lf 1286173)) (node (lf 532509) (lf 123156845821996) (lf 532509) (lf 532509)) (node (lf 1810651) (lf 882786899952435220) (lf 1810651) (lf 1810651)) (node (lf 16712130743) (lf 8191291205416773091360) (lf 16712130743) (lf 16712130743))) (node (node (lf 1008894837821505680) (lf 1080963973643681803) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14295802051) (lf 131955623329876) (lf 14295802051) (lf 14295802051)) (node (lf 15772459235) (lf 792727002032767018) (lf 15772459235) (lf 15772459235)) (node (lf 3277079) (lf 8560226095687728234544) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286739) (lf 3227943) (lf 1071975470918910040) (lf 286739)) (node (lf 1351717) (lf 1053958868151468043) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 139653278580836) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099005867797004484) (lf 122058139828318) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 9887652990688889487364) (lf 3391835) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292621) (lf 1026926274868150296) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434569) (lf 1144050653250650184) (lf 62127843434569) (lf 62127843434569)) (node (lf 136355549880550) (lf 7969732107153134878732) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 14161207443) (lf 9060024331) (lf 14161207443) (lf 14161207443)) (node (lf 34638307680279) (lf 14630469672) (lf 34638307680279) (lf 34638307680279)) (node (lf 999917878626533526) (lf 1103509463061299236) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1657386792662138960) (lf 6493992586751244533782) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 990879889489084556) (lf 12214919222) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819292335) (lf 8855392013067104190508) (lf 12819292335) (lf 12819292335)) (node (lf 140202833862875) (lf 1071939183813967894) (lf 140202833862875) (lf 140202833862875)) (node (lf 2007261) (lf 8560172045895129923620) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1335443) (lf 3309873) (lf 8560226107782356140102) (lf 1335443)) (node (lf 30239321546787) (lf 1035953267949748324) (lf 30239321546787) (lf 30239321546787)) (node (lf 14698537163) (lf 1035927976699035702) (lf 14698537163) (lf 14698537163)) (node (lf 135805726957799) (lf 909835985507401798) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 647179) (lf 3539297) (lf 647179) (lf 647179)) (node (lf 4228243495) (lf 1080990361923141656) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898670224) (lf 9150666050922397696102) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 130857656139946) (lf 8560226075896518934540) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 116558702747780) (lf 126452897726488) (lf 116558702747780) (lf 116558702747780)) (node (lf 105015642841255) (lf 123151745351720) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691792317210304249880) (lf 1103509465208782916) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 974899) (lf 7969714100451206758426) (lf 974899) (lf 974899))) (node (node (lf 14966595743) (lf 15033491552) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 128655075131446) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690018385) (lf 936836692550746144) (lf 53332690018385) (lf 53332690018385)) (node (lf 1148553160883421374) (lf 1044936279760633894) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 819740897712504856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832771213) (lf 1026926274868215872) (lf 14832771213) (lf 14832771213)) (node (lf 9076843046387410583718) (lf 1044957168468295774) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1695903) (lf 3244399) (lf 1695903) (lf 1695903)) (node (lf 62126769446959) (lf 125354795368476) (lf 62126769446959) (lf 62126769446959)) (node (lf 1531272257522516036) (lf 134703463071814) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 69826438291503) (lf 7010501419716539875348) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1261056276323049494) (lf 327691) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 136352328261814) (lf 1117018059967332392) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733373595) (lf 882782501905924108) (lf 121510733373595) (lf 121510733373595)) (node (lf 2007269) (lf 7969786161343779700768) (lf 2007269) (lf 2007269))) (node (node (lf 53328528744465) (lf 16644104312) (lf 53328528744465) (lf 53328528744465)) (node (lf 14161600707) (lf 15033172040) (lf 14161600707) (lf 14161600707)) (node (lf 123709890896033) (lf 1071946880395362340) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211535) (lf 7969786166841337839658) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79174032212100) (lf 3293515) (lf 79174032212100) (lf 79174032212100)) (node (lf 15772000427) (lf 1053936877918584856) (lf 15772000427) (lf 15772000427)) (node (lf 6375989319) (lf 1008926169741606984) (lf 6375989319) (lf 6375989319)) (node (lf 62129454227497) (lf 8191020978444014092300) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 14026940553) (lf 3408249) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607889) (lf 8412670146501176623132) (lf 132504104607889) (lf 132504104607889)) (node (lf 9003002018649834291348) (lf 1103496267847827476) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 131407411994799) (lf 936849887495585812) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 15944730714125) (lf 131950455947304) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956087) (lf 131952938975276) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101304989) (lf 972858892500008980) (lf 15101304989) (lf 15101304989)) (node (lf 2023655) (lf 828753601907441700) (lf 2023655) (lf 2023655))) (node (node (lf 1008911880453062800) (lf 105562176553024) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14295801989) (lf 125358956118106) (lf 14295801989) (lf 14295801989)) (node (lf 15504007363) (lf 936842190108885034) (lf 15504007363) (lf 15504007363)) (node (lf 3424537) (lf 936853188446388286) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1106053) (lf 3408169) (lf 8560262132181328658494) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 1144030862041055243) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 139653412798566) (lf 57729796874309) (lf 57729796874309)) (node (lf 1099005867796758692) (lf 891817188951375934) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 10537279629) (lf 3162463) (lf 10537279629) (lf 10537279629)) (node (lf 96768634470564) (lf 116553870278680) (lf 96768634470564) (lf 96768634470564)) (node (lf 62128917192721) (lf 9150666044325327929434) (lf 62128917192721) (lf 62128917192721)) (node (lf 61030076604459) (lf 7453232280287582666764) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1220629) (lf 126452897726475) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 15704342568) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568218308758) (lf 1103503965637296166) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1657386792259289136) (lf 828753600967917590) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 2214846491) (lf 12885426187) (lf 2214846491) (lf 2214846491)) (node (lf 17114325151) (lf 9371927868729675431980) (lf 17114325151) (lf 17114325151)) (node (lf 15101321375) (lf 101165405634586) (lf 15101321375) (lf 15101321375)) (node (lf 1720444884563640414) (lf 8560262117887677497380) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1089541) (lf 3424567) (lf 8781650087062056714310) (lf 1089541)) (node (lf 30239724199971) (lf 1053968765970890854) (lf 30239724199971) (lf 30239724199971)) (node (lf 15772377291) (lf 1144014369366540342) (lf 15772377291) (lf 15772377291)) (node (lf 135805324288167) (lf 1044943974328762438) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1187979) (lf 3457381) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 954848888546983964) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 9372063014101892137072) (lf 5704933395) (lf 5704933395)) (node (lf 1957999) (lf 828747003763834900) (lf 1957999) (lf 1957999))) (node (node (lf 84022336846697872777953286) (lf 85764591550471) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322663) (lf 136347495497768) (lf 135802505322663) (lf 135802505322663)) (node (lf 136354476007636) (lf 1103503968992739416) (lf 136354476007636) (lf 136354476007636)) (node (lf 2023669) (lf 6125057710773940551712) (lf 2023669) (lf 2023669))) (node (node (lf 12819095703) (lf 15301959780) (lf 12819095703) (lf 12819095703)) (node (lf 106115624272032) (lf 12885491776) (lf 106115624272032) (lf 106115624272032)) (node (lf 1585320401457315920) (lf 1071944681372106784) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3318163) (lf 8560145025396877279270) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128485) (lf 1053928081825431576) (lf 57727649128485) (lf 57727649128485)) (node (lf 114362766885004) (lf 9150539929242110165056) (lf 114362766885004) (lf 114362766885004)) (node (lf 62129454243941) (lf 5903624713299868942348) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214731789) (lf 3375473) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446953) (lf 136349911810076) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531272257522401300) (lf 134705073684574) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 110621361574202983892762670) (lf 8781388850795878055956) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 85232590831888008332066826) (lf 4832165899) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819194011) (lf 1144042956669141032) (lf 12819194011) (lf 12819194011)) (node (lf 120410684874907) (lf 675621317093015572) (lf 120410684874907) (lf 120410684874907)) (node (lf 8121147495) (lf 972878685319921696) (lf 8121147495) (lf 8121147495))) (node (node (lf 106113677910173) (lf 17046790270) (lf 106113677910173) (lf 106113677910173)) (node (lf 8338874188302428700867) (lf 16107044936) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714698912) (lf 882796795557085222) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326223) (lf 8560262121186212380714) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1138699) (lf 3244369) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 12214255640) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448519) (lf 1035951066443415624) (lf 14027448519) (lf 14027448519)) (node (lf 66528037642313) (lf 6272568601973985820684) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7674638256168252833928) (lf 3506553) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1080969475564880016) (lf 8855446047466539712540) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14967054535) (lf 1103512760522489876) (lf 14967054535) (lf 14967054535)) (node (lf 140203773452463) (lf 8560172037099036901396) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2214830093) (lf 139646432772107) (lf 2214830093) (lf 2214830093)) (node (lf 11732417495893667069982) (lf 7822239236948668891180) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1826911) (lf 693636815114158102) (lf 1826911) (lf 1826911)) (node (lf 1693419988264484952) (lf 8560054952304818077732) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2886000675) (lf 116557292929096) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 136354072559706) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 882802293115224112) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244315) (lf 936857586492899398) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 7969930296323065118788) (lf 1597573)) (node (lf 125905692565637) (lf 1080983764853276683) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532535098593321030) (lf 136355548954736) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 57731273252903) (lf 1044939576282251326) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11610988677) (lf 3318163) (lf 11610988677) (lf 11610988677)) (node (lf 1433647) (lf 126450682888216) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 9371981940512506298464) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1630363545428901930) (lf 8560054939110678544396) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10182981046450943836164) (lf 1105944) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015777091763) (lf 105557948629032) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287332377) (lf 1103509463866605616) (lf 53332287332377) (lf 53332287332377)) (node (lf 132506789224625) (lf 7674638250666331865110) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080595991) (lf 1138760) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 9372026947921477763116) (lf 1581121) (lf 1581121)) (node (lf 17114587355) (lf 1044919785072951322) (lf 17114587355) (lf 17114587355)) (node (lf 140204310388959) (lf 7969786164642314584102) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 2483200005) (lf 3244351) (lf 8781623070961850581072) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 1117019160754192486) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027415749) (lf 9150593966940080570422) (lf 14027415749) (lf 14027415749)) (node (lf 127008828350631) (lf 1044946173352017994) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695889) (lf 3408231) (lf 1695889) (lf 1695889)) (node (lf 12819226795) (lf 1116978477548240924) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 134700912934944) (lf 14698586323) (lf 14698586323)) (node (lf 62129856897103) (lf 7674566191972782178324) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10671546515) (lf 10470121500) (lf 10671546515) (lf 10671546515)) (node (lf 9076626847213796245654) (lf 1080980466318344232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224275530) (lf 666609719791747084) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2023651) (lf 8781388857392947822624) (lf 2023651) (lf 2023651))) (node (node (lf 1318945) (lf 15704580202) (lf 1318945) (lf 1318945)) (node (lf 4765294659) (lf 125357211287616) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212121) (lf 101166076723236) (lf 123710025212121) (lf 123710025212121)) (node (lf 3547567) (lf 8560226090190170095654) (lf 3547567) (lf 3547567)))) (node (node (node (lf 319495) (lf 3342663) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 105557411561496) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 8855446067257749012544) (lf 1695823) (lf 1695823)) (node (lf 66528037642343) (lf 6493920523659648335884) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436088337) (lf 3482023) (lf 5436088337) (lf 5436088337)) (node (lf 91882494649641645491191824) (lf 8412580074508629049372) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121510599237829) (lf 1103486371706159116) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192090799) (lf 7305658332095684329492) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671579283) (lf 123154362794024) (lf 10671579283) (lf 10671579283)) (node (lf 12752076954) (lf 105564659515436) (lf 12752076954) (lf 12752076954)) (node (lf 990912328639266970) (lf 747678911131074580) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 7986798647) (lf 7674728328156437577760) (lf 7986798647) (lf 7986798647))) (node (node (lf 123705863938193) (lf 1026920779659116598) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042054213) (lf 123159530176596) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 972868788104658982) (lf 6913040483) (lf 6913040483)) (node (lf 3277077) (lf 7969876242132420296752) (lf 3277077) (lf 3277077)))) (node (node (node (lf 614411) (lf 3375445) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 14630469656) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 1053968763756265544) (lf 14966972619) (lf 14966972619)) (node (lf 132506789404901) (lf 7674539165976971395084) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 3691405331) (lf 954857684640038952) (lf 3691405331) (lf 3691405331)) (node (lf 14564253847) (lf 1103509462121775126) (lf 14564253847) (lf 14564253847)) (node (lf 9372026984762365821102) (lf 8781587009179482718228) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 88521223397517) (lf 94562832187403) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575599) (lf 8855301941074556616748) (lf 12953575599) (lf 12953575599)) (node (lf 69825498701903) (lf 792716006916489238) (lf 69825498701903) (lf 69825498701903)) (node (lf 136905775456473) (lf 8560081973902582349860) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013838499) (lf 126452897726536) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106405347334) (lf 128657893703776) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1603338648727339044) (lf 999895883427070000) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3178785) (lf 972888582535184458) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 155659) (lf 3227941) (lf 1071971072872398928) (lf 155659)) (node (lf 12013887651) (lf 1008922873824018516) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 128658162139236) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474425509) (lf 111063023550538) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1155085) (lf 3539285) (lf 1155085) (lf 1155085)) (node (lf 3288702989) (lf 16107044888) (lf 3288702989) (lf 3288702989)) (node (lf 8781650092566125297862) (lf 1144042956669141064) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1117024664621465828) (lf 7674566187574735667212) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14161191059) (lf 3473791) (lf 14161191059) (lf 14161191059)) (node (lf 1466515) (lf 12885426216) (lf 1466515) (lf 1466515)) (node (lf 16577716423) (lf 134702523777060) (lf 16577716423) (lf 16577716423)) (node (lf 62129856913457) (lf 828750302432985110) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 121506840682637) (lf 1116987274916986924) (lf 121506840682637) (lf 121506840682637)) (node (lf 140200686117047) (lf 1080958476085690412) (lf 140200686117047) (lf 140200686117047)) (node (lf 12913288357382577569822) (lf 972859992011636758) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 1121531563521933496) (lf 1044936279626416164) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1204363) (lf 3178801) (lf 7674755370644922777670) (lf 1204363)) (node (lf 1026915284114751620) (lf 1144037459715145824) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175328513094792527882) (lf 954863182198407222) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407277777123) (lf 999906878543347780) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 647185) (lf 3473761) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 1035951066443415576) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 9371981942711529554020) (lf 15101206673) (lf 15101206673)) (node (lf 131407411765419) (lf 972878683977744396) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 116558702747794) (lf 119855827861528) (lf 116558702747794) (lf 116558702747794)) (node (lf 101717107859607) (lf 1116998268757737512) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287234073) (lf 134705745166440) (lf 53332287234073) (lf 53332287234073)) (node (lf 132506722107568) (lf 8560262110191096102934) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 10805829787) (lf 14630469643) (lf 10805829787) (lf 10805829787)) (node (lf 1441187619047604256) (lf 123157516910646) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17114587295) (lf 855771899257929760) (lf 17114587295) (lf 17114587295)) (node (lf 140204243271870) (lf 936849888703545382) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 1144046255204073483) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832722061) (lf 9372062982216054931510) (lf 14832722061) (lf 14832722061)) (node (lf 9076870068535266394310) (lf 999917873659625560) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433735) (lf 3441003) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 116558702215196) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 16443179144) (lf 1728659) (lf 1728659)) (node (lf 69826438324303) (lf 6125057704176870785044) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 48929945346069) (lf 94567328481320) (lf 48929945346069) (lf 48929945346069)) (node (lf 136352328261814) (lf 1117015860944044072) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350219) (lf 765688911594078220) (lf 122610379350219) (lf 122610379350219)) (node (lf 1728691) (lf 7231916398394055458848) (lf 1728691) (lf 1728691))) (node (node (lf 53328528777233) (lf 16107044875) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161584323) (lf 139650862661696) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 972867688593031204) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260685) (lf 8781650069469870669862) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1630343) (lf 3162443) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 864785690750451736) (lf 129204361732267) (lf 129204361732267)) (node (lf 5302214727) (lf 1026937269984591944) (lf 5302214727) (lf 5302214727)) (node (lf 57731273269289) (lf 7453151215494289850380) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 14026940557) (lf 3473779) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 981870486714122268) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834406036) (lf 1103472078591655956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203907735727) (lf 8560081965106489327636) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 18143888236565) (lf 126452897726504) (lf 18143888236565) (lf 18143888236565)) (node (lf 368669) (lf 125355869110316) (lf 368669) (lf 368669)) (node (lf 14832853149) (lf 891794099207192596) (lf 14832853149) (lf 14832853149)) (node (lf 17114783975) (lf 8560226086891635212320) (lf 17114783975) (lf 17114783975))) (node (node (lf 1008911880453079196) (lf 1116992772206690358) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15369543875) (lf 136353669906516) (lf 15369543875) (lf 15369543875)) (node (lf 15369789635) (lf 101166479376426) (lf 15369789635) (lf 15369789635)) (node (lf 3293463) (lf 8560262124484747264048) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548883) (lf 3260711) (lf 1044957171689521246) (lf 548883)) (node (lf 55528357404707) (lf 1080980467862077524) (lf 55528357404707) (lf 55528357404707)) (node (lf 57729796874311) (lf 128658296356966) (lf 57729796874311) (lf 57729796874311)) (node (lf 1099005867797004452) (lf 127555697967208) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 9887652997286160605194) (lf 3440987) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 95119232770189) (lf 1035933474257109016) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192777) (lf 8855464092651374805076) (lf 62128917192777) (lf 62128917192777)) (node (lf 136355549880548) (lf 8560027917512914272268) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 12013756563) (lf 100064618266635) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 15033172008) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568621060246) (lf 1103512761596231716) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1657386792662138928) (lf 7010501420816051503126) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 990878240020267148) (lf 12214255627) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 9150539918246993887276) (lf 12819292319) (lf 12819292319)) (node (lf 123710025195679) (lf 720660611901685786) (lf 123710025195679) (lf 123710025195679)) (node (lf 1999068) (lf 7969930278730879074340) (lf 1999068) (lf 1999068)))) (node (node (node (lf 1597587) (lf 3326257) (lf 8781587036667273412678) (lf 1597587)) (node (lf 56627600613411) (lf 1053967664244621323) (lf 56627600613411) (lf 56627600613411)) (node (lf 15772278987) (lf 1053942375476953142) (lf 15772278987) (lf 15772278987)) (node (lf 131407277777095) (lf 936857583271673926) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647199) (lf 3375461) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 10469310492) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 9372063008604333998182) (lf 1728595) (lf 1728595)) (node (lf 130857655943338) (lf 8781587004781436207116) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1237015) (lf 131950455947288) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 125351037042728) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272277) (lf 1103509465343000646) (lf 15101272277) (lf 15101272277)) (node (lf 811091) (lf 828753601236353050) (lf 811091) (lf 811091))) (node (node (lf 10671579287) (lf 15033171979) (lf 10671579287) (lf 10671579287)) (node (lf 106115288670369) (lf 131953610063926) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690018337) (lf 972865489569775648) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195139) (lf 1071957877524906022) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 85766739034136) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832672909) (lf 1116998268757803072) (lf 14832672909) (lf 14832672909)) (node (lf 9076870068535266164902) (lf 1071984263790706792) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695919) (lf 3285391) (lf 1695919) (lf 1695919)) (node (lf 35737416605737) (lf 126454307012636) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531272257522515988) (lf 134703731507274) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 110620845065368920025317422) (lf 7231862348601457147924) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1261056276323049492) (lf 1138728) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 16644571321) (lf 1080990361923141672) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066955) (lf 891789701160681484) (lf 122610245066955) (lf 122610245066955)) (node (lf 2007253) (lf 8560081971703559094304) (lf 2007253) (lf 2007253))) (node (node (lf 53330676293657) (lf 16643981323) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235342531) (lf 15301640264) (lf 15235342531) (lf 15235342531)) (node (lf 123709622460577) (lf 765703205245239334) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244303) (lf 8560081977201117233194) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9195012228) (lf 3342667) (lf 9195012228) (lf 9195012228)) (node (lf 11745452195) (lf 1080958476085461016) (lf 11745452195) (lf 11745452195)) (node (lf 7449731143) (lf 1117012562409111624) (lf 7449731143) (lf 7449731143)) (node (lf 66527500738633) (lf 8559955859918876213260) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879587985) (lf 3424633) (lf 11879587985) (lf 11879587985)) (node (lf 864788446912544912) (lf 8412724189696705167388) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967054547) (lf 1103500665894404116) (lf 14967054547) (lf 14967054547)) (node (lf 140203773485263) (lf 972878684514615316) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1946378261) (lf 131948911853579) (lf 1946378261) (lf 1946378261)) (node (lf 69823350956079) (lf 136350985551916) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810645) (lf 999880490264281108) (lf 1810645) (lf 1810645)) (node (lf 16577781943) (lf 8560036937906308562980) (lf 16577781943) (lf 16577781943))) (node (node (lf 1335331) (lf 1008911878707740736) (lf 1335331) (lf 1335331)) (node (lf 15369543813) (lf 126458467762266) (lf 15369543813) (lf 15369543813)) (node (lf 15504007331) (lf 972870987127914538) (lf 15504007331) (lf 15504007331)) (node (lf 3490073) (lf 972881985465417790) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138821) (lf 3424553) (lf 7674737355146901635140) (lf 1138821)) (node (lf 10773348921001831055364) (lf 1026940568519524363) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57730333745221) (lf 131957099724906) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892455) (lf 936853185225162814) (lf 1892455) (lf 1892455))) (node (node (lf 11611021453) (lf 3211615) (lf 11611021453) (lf 11611021453)) (node (lf 96768634470540) (lf 119852807815192) (lf 96768634470540) (lf 96768634470540)) (node (lf 12396644407632502259728) (lf 9372063002007264231514) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 58830516477995) (lf 7969741114352389636108) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 46731190542357) (lf 131950455947275) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578646) (lf 16107044904) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1777753) (lf 1103509463195516966) (lf 1777753) (lf 1777753)) (node (lf 132507192074449) (lf 6494019608349008805910) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214846487) (lf 12886040640) (lf 2214846487) (lf 2214846487)) (node (lf 140200551833775) (lf 8486529189186280128556) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862863) (lf 882790198487318554) (lf 140202833862863) (lf 140202833862863)) (node (lf 1720444884563640382) (lf 828755801064947750) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1409392645) (lf 3473719) (lf 8191291228506517274698) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 1080990363466727526) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314800843) (lf 8265096208204882935862) (lf 129207314800843) (lf 129207314800843)) (node (lf 128108608413863) (lf 1071965572093034566) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187975) (lf 3506533) (lf 1187975) (lf 1187975)) (node (lf 12819243183) (lf 1008892084880736284) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 134699570757644) (lf 6107586627) (lf 6107586627)) (node (lf 62129856929895) (lf 7969687075554907602964) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10256524826167014998022) (lf 10469212167) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7010591510958326464662) (lf 139646433034280) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 1103509466550960216) (lf 1794139) (lf 1794139)) (node (lf 2007267) (lf 6493992592248802672672) (lf 2007267) (lf 2007267))) (node (node (lf 14966579351) (lf 15436144742) (lf 14966579351) (lf 14966579351)) (node (lf 106115624206496) (lf 116561118134336) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401457315872) (lf 747687707224096804) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3350935) (lf 7674737338654227218470) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10920940892388331929636) (lf 1080949679992307736) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 120960239353996) (lf 8412724209487914467392) (lf 120960239353996) (lf 120960239353996)) (node (lf 66527500755045) (lf 6051198665889813790732) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473613) (lf 3408241) (lf 3288473613) (lf 3288473613)) (node (lf 62125695639569) (lf 139648446742556) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311307530437) (lf 134705744773224) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192090855) (lf 6494001592850987663380) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10671595675) (lf 9328721960) (lf 10671595675) (lf 10671595675)) (node (lf 12013887643) (lf 1117024657037197352) (lf 12013887643) (lf 12013887643)) (node (lf 999920078253867210) (lf 693635715602530324) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 8121147447) (lf 999900283084193824) (lf 8121147447) (lf 8121147447))) (node (node (lf 123705863954589) (lf 100064618414134) (lf 123705863954589) (lf 123705863954589)) (node (lf 1613893) (lf 16643981384) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 891803994811842598) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178773) (lf 936849889374634032) (lf 3178773) (lf 3178773)))) (node (node (node (lf 106507) (lf 3260753) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 12885426200) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 1144037459110920264) (lf 14966989007) (lf 14966989007)) (node (lf 66528037642281) (lf 6493929530858903093260) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1204243) (lf 3539321) (lf 1204243) (lf 1204243)) (node (lf 1080969475564863632) (lf 8855473069064303984668) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16577716441) (lf 1103472078725873686) (lf 16577716441) (lf 16577716441)) (node (lf 9372026984762366017742) (lf 7969930269934786052116) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1946329101) (lf 11543085063) (lf 1946329101) (lf 1946329101)) (node (lf 11732696719620923899950) (lf 864785691287486508) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 53332690034767) (lf 720658412878430230) (lf 53332690034767) (lf 53332690034767)) (node (lf 206716307161192) (lf 828759099465662500) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3422904355) (lf 123151745351687) (lf 3422904355) (lf 3422904355)) (node (lf 56630151028807) (lf 139652607492186) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876069) (lf 891809492369981488) (lf 1876069) (lf 1876069)) (node (lf 3277083) (lf 972886383511928902) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1138823) (lf 3244331) (lf 8191291225207982391364) (lf 1138823)) (node (lf 94569074278532) (lf 1026943869403299936) (lf 94569074278532) (lf 94569074278532)) (node (lf 12101532535098593321028) (lf 139654083887216) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 61029808136231) (lf 891820487486259268) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11611119757) (lf 3342687) (lf 11611119757) (lf 11611119757)) (node (lf 3288719403) (lf 128649974579224) (lf 3288719403) (lf 3288719403)) (node (lf 15101206735) (lf 8855491120846208843872) (lf 15101206735) (lf 15101206735)) (node (lf 1630361895557480490) (lf 828759097855049740) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 117108525670547) (lf 1138712) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 954868679756480552) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 134702926594110) (lf 66526426865737) (lf 66526426865737)) (node (lf 132507124957392) (lf 7969786155846221561878) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 4228112411) (lf 14228185172) (lf 4228112411) (lf 4228112411)) (node (lf 4362592305) (lf 105565330604086) (lf 4362592305) (lf 4362592305)) (node (lf 14967070879) (lf 738678308946083872) (lf 14967070879) (lf 14967070879)) (node (lf 140204310388927) (lf 855785095410728998) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630683653) (lf 3277119) (lf 8781650092559614853200) (lf 4630683653)) (node (lf 100617059360931) (lf 1080992560946429963) (lf 100617059360931) (lf 100617059360931)) (node (lf 14832771275) (lf 9371972910223507357750) (lf 14832771275) (lf 14832771275)) (node (lf 135805726941383) (lf 972891877848842320) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1302667) (lf 3424615) (lf 1302667) (lf 1302667)) (node (lf 16040452267) (lf 94568469331996) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 134701181370404) (lf 14295916739) (lf 14295916739)) (node (lf 62129856897071) (lf 7969714097152671875092) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12282159251) (lf 864776899422322716) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 1117009263874179112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275482) (lf 675616919046504460) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 2023635) (lf 6494001599448057430048) (lf 2023635) (lf 2023635))) (node (node (lf 53328528793629) (lf 15704342539) (lf 53328528793629) (lf 53328528793629)) (node (lf 5033730115) (lf 126456722931776) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212113) (lf 855774098281185316) (lf 123710025212113) (lf 123710025212113)) (node (lf 3383707) (lf 8781587019075087368230) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 3408201) (lf 581639) (lf 581639)) (node (lf 10994466657705893576714) (lf 123151745089560) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465227) (lf 9150593972437638709312) (lf 5436465227) (lf 5436465227)) (node (lf 62129454243913) (lf 828743704692031500) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5436219409) (lf 3506545) (lf 5436219409) (lf 5436219409)) (node (lf 91882494649641645491159056) (lf 8486367050803601473564) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 121510599237781) (lf 1103489670241091596) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203907735783) (lf 7674593213570546450452) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14698143899) (lf 123151745089547) (lf 14698143899) (lf 14698143899)) (node (lf 11946770586) (lf 11543314476) (lf 11946770586) (lf 11946770586)) (node (lf 999919527894007962) (lf 792714907404861460) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17114800375) (lf 7969876233336327274528) (lf 17114800375) (lf 17114800375))) (node (node (lf 123708011454621) (lf 1026920777309929483) (lf 123708011454621) (lf 123708011454621)) (node (lf 46734143692805) (lf 125358553464916) (lf 46734143692805) (lf 46734143692805)) (node (lf 7181475939) (lf 999890385868931110) (lf 7181475939) (lf 7181475939)) (node (lf 3162391) (lf 8560172052492199690288) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1155211) (lf 3391829) (lf 1155211) (lf 1155211)) (node (lf 3020251173) (lf 15033171992) (lf 3020251173) (lf 3020251173)) (node (lf 16040714443) (lf 1080990361923141704) (lf 16040714443) (lf 16040714443)) (node (lf 136904835916005) (lf 7969687071156861091852) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5570224147) (lf 3359103) (lf 5570224147) (lf 5570224147)) (node (lf 1499315) (lf 1008900880973791272) (lf 1499315) (lf 1499315)) (node (lf 16577667223) (lf 134702523695130) (lf 16577667223) (lf 16577667223)) (node (lf 9372026984762097385646) (lf 8191327227616722354196) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 121506840682651) (lf 1008900880973791243) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575583) (lf 9371810775139363586092) (lf 12953575583) (lf 12953575583)) (node (lf 69825498701855) (lf 101165137199126) (lf 69825498701855) (lf 69825498701855)) (node (lf 136905775456441) (lf 855785095276511268) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15235063971) (lf 126453166161992) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106338197510) (lf 131956428636256) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13134550210374361710628) (lf 1044931879700856880) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3244321) (lf 1044946176573243466) (lf 3244321) (lf 3244321)))))))
set_option maxRecDepth 524288 in
private def p41608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x474e0d685c503c91fde3fb8260a2fb16a4261855c8fef45f43fb4841913a2102437c84510dd1fce47c87f2a3a303e40a28134a39f01940d48327028547360d480d0a283103c8a0510f857e1c023e8c04700d502ce3e880b28087010c030910ea397011c84351c9808e41fa038c0b9018a01c28e3c0f308ea03428e2c0f3238711dc06851c181d601a6011801b00d146fe8a4808ca37b03ac8ddc06100e101ce02480728fbb233c3ee51b98e1212628dbc8e31179448e1539122a36b2154434c8fb10d146ce04182b301a146c617580d0a26f02cc89b81368877021421d51af80ca0ad406851ad833e01e407e830f22ad46ae05e82f4a34f469c21d51a990e212628d3c02501a144a689480b2a34b12a406847d58faa02ca8d1c79306f146862708534a0e716c483947cb8f9602ca114c2290471467e3c1834891c723f44718732a33b1c7417a519b87460b7a8ccc5b1093920fe467883ea32f1f8c3fa4823913a208a8cac2b90e01464e06784aca317067c03c918aa32307ec14b518f8e3241e242ec84510b946361d4871905e9462e1ba81530ff3210444e87f8a29345240595189809a0a3c8c3c1fb043d1f363e680b2a0e702cc24e90730f95461615c871ea3070ea41a0513383f244ca8c0c7730695446e032911aa2ff12c4266425f80f6097a8bec8cf104141f6030804520f945ee174821ea2f31e0c1a7517790f621143e4514f80fe0394148914e8f6f1edc43d5175950a2f8c08b8ad0a2e70ad4122481991ba206289dc0b9018a44ea882c4b10a4644123ddc7bb1109446e15a911aa2e342fc2db516f8ea61dda8b6c903111b23f4446516b8b6e45a685f877891df23c447747d38fa602ca43fc8fd10fd459e0ef83b6a2cb129439151638cae417a47fc90111fe43f28b0c0172169457e23c80d0a2bb12142d4514581c24512892c063036a44928adc0472169456603080ed00e12036474880c80df0184022806ea2af016c05991370275455607885cf03d51f0e47d87c2a2a7447c16d5151a09e22ba895c5fd0e6644ac457514f809a028240ec8fb103945360ef83b8a27f017489f514b832a05a4059808b22931f2c47c87c0a28f035c14282daa28b01fc02180a0a28721743dbc0b30f6e1f523e7c7cf0165450605983fb0f9e215e4748856a27f07d411c513d808e41ea414c7c311f620a289dc04500d144e623980d0905b20b405947e391d21f8a89bc7e311d21f3a416c7d1213a04d23dac7b5105944d63628b688fbf23e43ef5133858201941918244a263233c3fb485391f2214a3fec7fd03a144a689487d2a25f02e4177512d8202050a3f2c7e5119e203a3ecc8fb0fb144ae48088e0a12f021484b5129846e20463da8810a24f240c462c8fd1189449619281428453204405987b50fa50886110801b0451448e0fa8236a2430b6488fc0b3104e23e43e5511d80ca0b0488dc1f904894466270812891b7241c38787b98f72236a88bc7530f2e44568288774a2270074018821ea2230124035510f81c201b2886c50f0a221204835510b8a5629ca82ac75320a9430e36f87a690731494247867521851ef63de8838a2131d3c2988788a20f080c1028748a19f15cc8675105899e22143bc87bb8f7623d23dfc7bf11fd440e0e285b6a203025422d50ff8eaa198c3ba50fd8ea61e623dfc7bf11d61de287dc7650e960d0c3c450df8e96437a87cc7530ef143de84c8032a1eb220426750f38eb61e62878c8a10b6d20c64808830a1df16d4876c87f11fa228a875c4b1099d43a62b2878e91cb239439950e789521c8a440c8f1110143963af87a68fdf1eec3f750e390fa222e480888aa1c3222c48088eaa1bf1a043c250dd81de0bba86dc1df0bb143661ad835d060a09d286bc3b721ab0bb417280d0a1a715cc04a81dd0319434610482bf04e9433e0ed80950319433639b9060a1970aec13a50c98ade0fac22850c78aca10d422850c58f2a1c3447f890111a9430e3ba90c18b6a42fe47788f1114942f63ad836d062942ee0fe81fb06bd42e61ad835f010607ec15e8274a16f0e041ad50b18ad242c285ac06100dd42ce2b590b183ce07940d583b2a15f041409150ad810a11ec1e5843aa157040409150a9a15238fc2078e30a153428472184111c5d429e091802d0449202640488f9104d429605c80bd0b521da428850a3817a03340f250a18832103471a509f80ce1db4202509d919e1f92319c4050c5218cc3a4509b81860324019509983fa07fc3a4509788fa10ea84ac7630f09424e3c18534a1231c7c39382b9211f1214068508d8ad6115a845c73d0e86143a844c1a903c9421e074907a912b23e444a41ed8ad6116a0f3c1ed0172079a3c5c74b0f1542163a5875f0f11420e17a9081819607a283fc06120fb03ac036507b80c201b283cc0ef075e0bd283bc49720eb214c839c8f910e1144e15c86fe8a1b144c39f850c8b9b17343c745bf8b7e1e3a838c1ad03ca17043c7506f8a1e14343b6906d88ea41ae03383c3080941a60d685c720cf11dc2d4506580c211d4202406b80c203b403550638e7241862b9878ea0bf1ddc2fe905d91da22c647e88b0a0b71ce482cc56b0f1d415e3a9864d0ca2194c35a90558eee414e3cb905191d6413e48088fea09b04440b1504b8cf614943bd50498eae1de2260c4bf098200ca823c2010576093212bc23304ad) (q (ReplayFast.packedGroup 6 0x19b460552f18cee19a458852ef983a2c5c3388c08a5db121428952eb90fa4ba68278794a5cf17742fe52e58c4a227c457512b8bba44aa971c5b711522422970c88112094b7e3388774a5bb15a427252db8ea64412096c4c30ab1049e0968019024d4b6635c8796a5af0af41cd52d587961012969c5fb25a3222446352cf8d0649ea966c5790b6d4b2e2b184bd09cd4b2621a91d8a58f21fc45885fb0e5e1332962c4bd09d54a3e04f928ea5871ad43ca52c187d613aa95fc5250ef14af63b88514a5771dc419d44e9897613a295cc8c30d3d4ade25d84e6a56b0fac30952b384da0d7a958c6b90d394abe2f286aaa55b1cec3c752ab83be0ed2954c565086a155a953c8a30b694a962f48032a54715e42a052a180f201f493284b121eb43d4447529f8aca4a763a6878ea537056c2ac5299839e16ea94bc12109d54a562f485e700654a4e24485b4a523146c26784cd022a0f5c947c19108b606f424485baa51b01f403d869ca3630b8c8d8528b8f4a4a2639a878ea50f1b9c37280d1250612ac2ea52858dce0342941c1dd03ae0342940c8ef209149fe17483b6a4fb09b4356527b8bca183a93cc26d06b149de1748722a4eb07ec13a527380fa01ec933527187021ea43d38359057e121437d526f91de231a936c1bd076d49ae44788ef0ef149a61c087a6a4cf177c34f52658962150a931c05d10b6215c40887cf001208e2930c07d08d61f2a92fc07f01c6034292ec019043d496e2b2855ca36f46dc312525988760f140f6525780a2089292ac7c310a9470e0d680f12385494e3ef87c0a4a30a8c1d18374a49f1d34112524d8bd61aaa925c56d0321467615b83a92339492604085970b1a03440108162a48f166c922c4c30aad490e2a8904ca4831c1430c86cea47f1da43d3523d81d601ca91dc1af028548e60d0830f0269476626185610b12155a10bc0d90076023208ec7db100e1ec410b811c8b97172c3c750378b921e3a814c5f323b1409e814846308da409a814d03708c240a231fc6390c7e1d2291bc71b05e948d62b792338e9e1e3a918c5710f1d48be021818886570c8419583cd879e0f343a4522d8ad61142915c475080948a637287a4a44f0adc07783ad05dd48964068236a4470ae43d3519d81e64672910c4630f95487e03181b501a148762e381eaa4371da42c987a8a43301448555217836e050a3fec7df0ff948562f2860ca4271b64357521185721c6417951cd80c64732907c19f02a548361cd920b85fe0d7a904c37f01a1481e15b81b9238948160dc908ea4071bfc37e92018bd61ac28ffc5b3092d47f61de83f8a3f71b6c06851dd836a018c8ee51f9878e0fca8fbc23900220fea8f8c48523e1423e162908ea3eb1794358421787b6085a8f9c7e5047547c63d191e2a3df1f8c09b51ed8ade139a8f5c5b303a147a600183f8a3cf1d2c3c751e5826e1f7c3eb51a98f9646a28f1c2c50dfd47862b7878ea3a3120c83548fd91fa207a8e3c3bd07f546fe3b487a4a35b177482f519b90e2125a8ccc7a3058a0e6a8a5c60b07e542ce226878ea1630f0c1f943c9879200ca854c0f103c9061e0c3878e878f0f241e38748a14f1da42c987a4a12b011483d433f82da0cfa841c8a90b6924060948571031923f640691228fef1dc419c433f81f61fda19bc3370e820cfa410c821107e0dd247dc077237d08a602e822891f303548a5463380ce18ca3fbc2a90fed23c6231919891d30a8c8cd48e7855a46b2472c74b2129238632990a891bb15cc85948d38ae242c2468c051214d233e07790829193065c8e8406d80ce01b245fc067238d054e03c8152846f017411b408d80ee02320aac07902a90fee02f83fa811301dc044442780fa109a1fcc05f07f10ffe02f83fe87fb017c1fe423d80ba08f211cc05d047108ee02e823a8277016c09d413780b604da09cc05b027104d602d8134884b01f4212408b80ee022a047c077011d098603d8260885301f421448b391e22392455c8f1117d21864788860906b23c441a481791e2205a3f6c8f10fd9222647888b2904b23f441247fb91fa1fea3d8c8e90f61219e4748888900f23a440347db91d21f6a3e5c8f90f95213647c886690972134425481b909a206a3f8c84d0fe122a645588a8912722ac449488591562212432c8ab10c9230e46e88c891832374460486391ba218a45ac8dd11691ece48087b291772404461489f920222ea422c84511a52276422889e90f7211443d4851908a21421b4c89d06d1226e44e88d0909f233c44d4801919e20023d7c8fb0f5d20ee47d884e900b23ec402473391ce1cca3d9c8e10e650da641d836880271ecc00947b18f62004a3d7c7af0025448e02e9122a2e701948b951098ec64422868c08321a1432e04190caa3bf0144857460f8e9a183a122c06504890936032824c84930194124424780ca091a125c065049509d604182748f0b1d2c3c244e78e9e139a202c0670809050e0318142814301fc050460d8e9a183230ac74d0c2918463a686108c271d3430944ed8e9e13b2274c74f09d113963a784e489d71d3c27547878e961e1a3c4c74b0f114136040904c82c702040b150df8ec2437a843c049210d411e0329046a3bb0b148af51db835244b6031912ca3b317c401951d780c606a40a142d98546036c1d182d88fef01ec0cf87f702a54756010802f0809) (ReplayFast.packedGroup 6 0x3f1e0a28d6e9c37018c0308d89061e386a7e2c06500c2377a7dcd0331f8a3ee430c8fc6a0674114819861b2069411630e861f20894ba697488a0a2131d8c3c350838eca1e1a6fec799210624224f9c24f1bfd27b64fc8923039e27b24f8c06700ca1b7c327493f9296442428b8783127e0d0c3af89f1019202dc25694190e421b7c3a58dfd13e626626fec0c5016e018472687a30f1e0edc6f9c57303c927ce033806500c2199c4f089f31bae102c4a08dd493e7018c03082531bfa35f43d1830f1be527c6033806500c200540119429044a087ca128e2f1c86376c30e825313fa37e433c82e9146d2506224878e927f1d2c4a589f1127e250449481c920c224624f7d425125525060e781c320c2250249fc9ef12420714830893e93e3031405b81eb0ebe0324033806500c250bc256943f287a27b46d58da11b66187433989f3284a27c2a1ed42f0b7222b4425943ca87f019c032806113f236ac6d08db30c3a19cc5109425143d50f60308db300ca01846d082531b460e9c38d836b21c950ee6d082531b4548de06380b7246d50e61c083b6a7c34f8448e54378ace1e3aa1ac0611ab150ce0328063072250c617f8340a85f01846d6517b802a008c8bd8344a8530184a148dc500ca01841288ddaa85301847215109a21250a2a16c06700c23812a14c0611c121d7c3c393a728524392a15cdbd049e37c2a14c381016e03140f58021002a04a403180611afe36946b081451239509e4eb823313f9509603380652847178c3265421802a507e0118224a83b187c6fb52a7a7824a9aa0dc68304494e9e06480b7274d506638d871d21ca1d7c1d48786a82f41ec00d8244a4a306649285415854208a2a09c2ff06b550461de840907f1503e0f882af0471503602490b4a817426c202540989061012a03c0cd017a07aaa02c6eb0bd6191aa01c76b0f4d5006883824490db109c367889b10d94ffe83080a0a347069415891a2a7fb067407e813aa7f7016c0d187d2a7f3038c0be80a0a7ef13141e98748a7eb02dc05a83c500a600ca9f9c2a70479491e2b2842d248d4fc642286cea7df0fc40288612a7db078425385d4a743497c92c536b8b26429c90d852f27164dac9d085d123b60cbc25d874f0a16139483686390e914fae25393e9a5064f2a9f3c8c311214f9692c908ca7c72a04566811717bd4f8649c8117133d4f7e0328247005203429eec8ed116217ea9edc6df27b31d9c3d253d78eaa1dd29eac4bb27a71dc43a453d18eca1a243c253cf87ba4f362ef85faa79715b42ea53c98ed60e1c3d453c78986155c96a8514a78b06ac98c52f78af24bdc397872b0d32449c3ca52f78af24bdc9dc53c38ea61dd29e0c5190cd64efe1ee92c6a77b10d422c53bb8ee2142a969c6b90bbe4b4c34c53b98af214f29dbc5df115e22ec34c53b58d6e178434c53b3813e0a5a900c085010648029d8c2c70e1d4ebe3448786a75b222446c50c38ece430a74cc2851d314eae1088602a36f08cc8db53a98ec21e1a9d3c71709594e960148244a74714cc9b153858ad64e129d0c4bb0b261da42875395810a020c8fa807f0056005c9ca539f910a13329cec07f004e005c040939b8252063a9ccc57308ad4e5e35a87969d6b3aec75a81691cbd4e062b09380a72b0fcc22c539380fe005c0418029044a0a629c8c67120bd4e3e03f8083052d4e3603f808305d20a5a9bec07f01024df29c5c5690a5e4ada9c4c6d311361f4a9c3c56103c94e16042807f094a115a9c1c5df0bf94e0604280810b1a156a9bfc6770eed4df62b681df03194dee28e90eaa6ef0214040856326ed4de649e891f022e268a480c07f004e005c040890103114dde25e855ca6eb005c014821ea6e71a0c3c253718c4e1d229b7c0c1016a0bd29b6c017005208923dec0850106484a18bc757062e1de43de88f6a6d7164c2e95369895a115a9b3c5790a7d4d963dd84cea6c71d8c3c453618db21c8a744c16d1d114d7e15d8201048d4d7615a9354840f081c1048748a6b71d24104835ea6b3223445185b6a6af01ec14f87d2a6ab07e4123535388ce0f041ff91b508514d4607783af05dd4d3e23583c10c3e0ffa9a6c0fd226d4d2e21d93498aca04b2811c2ad034a1f3a7b0c0d701b6350a7afcf5f0b5a16cc7b04f5fa04616c47af53478eb21e5a9a2c1ab01a14d0e0779341835a034299fc2b30d5609d247fc8ff11d54cf6258853ea67741743bb5339898a141c1e787488e5b018c396529b89864a6a99bc05523f14cd698c80d101020d7a995d32b06994cce937869aa6631c3c997c7b911e54cae3b181ab265607aa996c763265714cc994c3450f111cb6033850c8637120c3d2431386261cb418d532789ea0f3c3d2863908094c9613c825ea64714ec212532180a204a298fd1310f8e022a98ec19d01fa054a98dc2b705dd4c6604182bd01a14c5e07c80fd1ca544de02d9136a62b07d412f531380aa00ca988c1f30502097a987c5ed261b1dbc3a4530b817a02ec3d186fca6130b9c983c097052d4c16237861907f54c0e06780bd00d2091a980c70905bd4b5623d92d4a5ff16d445188a510fe23bc26a84cf08161cac3ba52fd8d364bee1b592f984ba0d6297bc8931212224446186b90d320bde394879485e30bdc05d82f0a5eb0dec979c2ff06b116062c086c70f294bc62b9809f03214bbe97792f11632))) (q (ReplayFast.packedGroup 6 0x149428c8a131c271db4a1e4d8f9c3614d2327d1e10a69192e327873d0c9536262b792b69a8302dc0f54a45887e1e3a521c1971ca128de01280152295256e4b892ff12b5124603380610966124470242918c165082111c60b0522088a50dc44f0f1d283e2b28914941712ec2b792c093fb1db4a1249fb8ea61e524fcc4350d5512460988491122f149429389308923019c259806100ca375c0318d830916124406280b7122e36ac0f281eb075638540d0830f055a239c6cc817d02f6353c6b3807701f2455a48bc13100ce12cc0308e310a6a018c6c189171c6a105470f91a11ace0514498866f07d624aa48bc0610966019c0318d83032e04c4718853500ca375c2458491122e27e46b380f9028a24fc15782a11c6e1c646fb49f980ce018471884df138b019c030892f999a1e3a48bc48f1389243604f845a8967122c248848f026210342078407121a290c3bd88ed11d623d443f904f115248d450784d5099a16dc39584b30962286c48b8145125d245e48b806500c6018402c8d891af6167452287990f2a0664156861f22860ffa486c40f081a04c4030890d1c9214d4030840f081a39242038e2909ba335c3c749f18ece27c2486c407091612442478131019203140308021121a389c66589f913f616a44fe8d972462058a4fec79100c2018c6c080651baa016403c819d11ce384c3d18e2b055e187c9c449fb80c2332c4f149f980c2101c20685351c4927b61e08424921b04c44f68535121927860ce934c922b0314010906102c52436012801513da0fcc305867d0e9a103c206848b0922123c09880c9018a0184a258dc7121a43a42d4490d80c201946ee80631b0e1e444f0890d0f46510c48a8a3b13f21dec0cb9170921b01940308ddd03e2018c6c380591c321e9c0d0830f055a1c646fd824f121a44a24f6c40d13ba512c4fa89ec93f301940308ddd00b2392ca2182af2711278603280611bba018c6c3876b0f3a1d9c3d0944313c238624fac769287927b63a780c9018a16a44f1c5630f1d277626e923293b325b46ac8d3d02d2355a4b6c96d1a8605b46c7496d82e2059c6a0496180c201dc03e8d4b088a381a49fc90b226d248615782a11c221c646f84131927e282c09889210f0625844ec853100ce018470280c7016e01940308025002a101c6e98e0307e61a0c4b6860b05ea50aa4ecc78300c2031405b8021002a07ac494822d285a101c88c8e0292c3031409880b703d6282c490878300c227b46d249218262282c49f89210a6225824ebc06700c238142078e0e92c3031405b81eb00ce0184010801502522664491895d028a35c42078d6692bb019c03180611b16103c6c1492380ce01846d9840f1b552486505893f124604c424480c5016e24a40f594490e4e14c449080c7016e0bbc010801502524bc40108015025224649f081c9286924763af8786826304c448e49538bba17ea4a5c2e9077104c6505806500c6252c3c1813106f60cda488c06700c2359c2038d64845b01848224131941614c4505894b0f0624fc0308025002a28dc4ae83f3026227e45038fc7143d04c65058025002a24fc4ae83f30f0604c44a9806112b63f1c4b0413192ba276430b86810262275c24789e28263009400a83f300ce018c0308059045a35fc7018e05026211841de840707fa24444fa89fb10aa0f843d749d9804a00541f9806700c227644ee917b0466380c702840713f945ee03089d71f8f0f7470149d993b2256a4aed42f12da257251bca0b12961e0c03280611ba5252e515894a93c30c3c4f04a2b8eca0d0c3c3494b941624fc4cc91091296018c5158061081e362c2038e2900ca37843c08025002a008c51b9425044a0fcc6e584e1049e35c46ff8145075e36ca51bc0611456103c03294471bc128ae3c0806700ca018400a80231bae38d44a586790cce09441298dc31bee08948bd9425146d282e7e38a0b018a02dc03093630ec61e1451581eb13da36ba515c94b21f601940308ddd00c6361c00a8023145608946e3824f1bf60ea470c830f13193f1e0308a0b127e1d2c0338065004a00543b187851f8e43ec7188ddd080e3894a20942f23c20fcaa20c025002a25744b694409f8f019c0308025002a38c42038e251f8e512434194409f8f031405b81eb00c236bc0318d87004200540a28fc71ad9512e0308e46a89324a4247892e92db1a0c4a9848f12d9282e3b18a0aa85f19fc3418a2b285e123c4f18233146d509e2068dd6945719fca1349dd93ba08cc5155447931a08cc4db5445849e37eaa21c06700c2392c30f8e30a88350f41f94fc79f8e04a2a1fcd7d028e357a7e3c763287924fe49f87631f8e282e505943d80ce018c25d85109417282c49489250a32248a505ca0b0a4214744fc4a0b940e149c4fa49d9941608cc4ec542f93b608cc51054298c3e093c4b34fc7927e018c0308067004200543b18511097604a46b6906327c136c670581491afd24fe49f8fc71b6141168228d6100c60184a0cc1451afd41160308da4827708f43f2813aa06b36140a28d6aa067008400a81289f8f032406285a91f8b1d2c8744db18a6236c270dc4df0f1d237646e878e9b6336c40308e0c9b6324743b1806700c614543a180650f06193470d8021002a04a403180611b123f1c6d84e1b9f8a031405b806700c207ac1d583431c66393470d861d13c1) (q (ReplayFast.packedGroup 6 0x1f5a4b3c0b7002a0a3c050490f80f607d43d747d781aa022a010c06700c2008471880631b0603e4666906100ca019c0308dd700c6360c06280b723a6078c0f28e33075e0eac2e781a31bee385471782a101be0c3c231915713ea243a052c7710681008606280b7014a14643ef8021138a15ac0f2402180c2019c0318d83028e145c06280210fae24a46cc850d0b12058a3efc57313890296030806700c6360c0a38115142602946a78ccd0f1e019c030844d089e1f6e71784131c3d1f5e030806700c6360c0a38dab02ce2462052c06100ce018c6c180f9014a36640ce91e512cd029601b806100ce018c6c180f900ca375c06380c50042058c0b2811b0fae1f6c3ef87c5247204dc70a80a5032e0d540448dab1bd609dc13e93511bed284e28b806700c64b2c28685750b1204c4503ca070a4a284a4b3c03702da046a488c60d09c71d0c275449380ce01842719451092651c448893a728da259ca298d6692cf51b406480b7095a0194031806108da28eca3e8d651baa36047148d69034636a4a0a8df50e3640cc97f853112cd505630e82530542036c93183ff00160044a0a547d947651b4030840b28a635c251dc783147651ee29a94778ade12ec27553a7819251c405b8911095a124c271806700ca018c0308059198e38146e98d7f1c0611b46ab81a3077a4e9c38e8e111be2187c1ff885d28ee42cc6a549118926019c0308911269b381470184071c1124462498911269951e603380611b5236b42038daaa69b019c030909393ba387c71784151c6927769a68e29080e390a488c4e30aea018c249891128a251c40338783212613644ee547780ee0a8406b87d4a8e70d546ca5471a8a2124ca399470a8eb019c032876d0c9951ce01080150b9215a42b68125122151c6a36878ea8df018c0308d81080e36129a6c40f2699244603089111ad551b60308021002a1d3c0948cb8a8d74cbc38654698e2e1bfaa33c57309d5514e01080151c3604a2918c2850119446632986630cde24b449590458bc618326c7c8f30ef535a6a29878e947746343c18d8e943f04dc2c1889d0fd1277628a87710695124ea288021002a44642498061285625046b5449389c641142368d6928a201842078d7113ba0fac24985ab2125124e0308a3b0c16356c50f80631aaa068c02c84930f6e036469e8d63889e4a723dbc7b70935124e249870300c201946ae81f1143e018c6aa81a300b21f3c3ea880d113a1614a338229047a093c1878d5f1ac60ea491854678f221c0c06480c700c2185c35d86ff1ae5512626e944893bb5144012801513ba0fca822c06700c241146b3546583e208daa31c719246141168229450a8c31aec311545f80ce018c3a1873d0a29517635d836d268d516e22494489ad351440308d6909c235826b4cd6928a2018426e90331ac151663a08514a8af3814a2ac4091c051eee3dd84cca8a7031405b818503c9514627185750e59513e0308cd30f1d513620884171c3d5126a15878ea713019c03088e127121034721538980ce01844708e48a27f07d4114464f854e44fa271c64f09c64e24a24892f80c2019c2b5892ea8930184a248cd320b151262069448a89723fc8b754498ad60184668878ea88f019c03094439c0a382c2068e08a86b019c030942f9c6a1024714538989c6193c9c4942f286a16faa20c2a103e20a1447d808d07ee1f144068238a86b019c0308cd3199a10246655433849e5052a17c4e30c9e4e24a1585bea85b1d7c3c2542b804a00543a7874d07e54e2603380611c8e38cc20684091c82389c224806119aa1e3a918c0c7016e0bd28c6c021002a1d3c0944fc78ed650ca327c64f1f8e138a822c4e120653f1e29790329ad3009400a929d07e5138e27189ac9aaf383c2058e0293eb1dc4a1848f98ade452a327c64f00ce01846b3464f80c235846b7864f02621d8c2998d6d0f0a10342048a1f1ad623e46b2464f80c235bc27180611ac2193c2068411081235ac6b88d65143e23e4494852b144923e60308cb900b216249c589f5087a28dc6ac8d691ab6112c48a807d08ce34f447c8d568c9f018465c8d6d0c9e16f43c7464f80c2193a51dc07700fa34f42228d68943f01840328d5d018e02dc15782ad054235cc6b1918d1abd27d62e285c71ada10346b5491787ae176c30285fb143d138e03085ab0262245c271864f8c9e35b24f3c85910ae42743e78007026d193e0308cb90c9d138e48b85ab0262019c03084e3199a363c71849178b5604c406480c500ce019403180610a2e149428c8fc7142628ec28689f5287a16a43b892cb13ce138c6eb823312e1138e098891709c641124b3c6b500ce019432986190c9628ec33d8966a08b04c48229230a69b102c71152ff9c9e102c715523180c200846698dc723c24c824f7c9310ef243fc3bd8751125a194c33789ee89c7138c91852c18bc6183a918c131208a48c247cc03911f148c603092310f1e335c2088cd2a463008400a856f0ae604aa4f9c7430e7a14424adc9f31bc1138e0989045019202dc27184ad0e3a1244098923512b6149428c8a1292b701940308ddd1bf6093c4ad51a18ef645ee20f886511e9452e25d84e489c71244098806119a2452c71f85250a3210245098e2309c61e3a8a5c061092233440988d8ea2871a3c34685e30c2544a603c88f8a08b14d426f92329f8f) (ReplayFast.packedGroup 6 0x1e3c22781348237124c0a28003125214cc24981451252065c1eb80030a2e03e40108025002a24c43df83f3124a04dc3f4889d105a1ffc3bc846d0236160a416c7510eaa509449647ff8006124c0a289310f7e249405b83d70a2e008403380650ef223b447988eb10fe218c82787ff12661e5435a864b125a186420f47ff80ce018c3b485930a2a12bc26647bf892604549c544918f7e1e5205bc493016e051424880dd032e03e441683eb026e1f8c3ff81d102ca4f82416c493016e05142488929022a009400a938b07e51f860f89432816f50ac03087e1104602dc50d8d42818b50846cf40b7818a02dc0f2942b20c1208ea1590588fc3000c01e94490fc104ce0f882a1049e48c4a2087c5026648923f0d42b010e28ec24480c5016e115c84685730a6a07943c189228fb3154c0b147cd80ce018c3ddc7390f431cd428a45c7843e184a259c56502c50fde12f882326ad0c4606480b70f061c74256868f046b172494e422380ee01f474a411b89621eea053c17102ce39fa001c493022a046c11180210236102420680610006388c9c48493028e00f408a856b014e24c42ec85d100ca01846ed80c9018e009400a938b0b2628dc1f98dc50d0619fc83c86ff1bf250a472240a78236124c0a381150a3e2712001c4930236051c01080a70005088e03380630a1a36242ba8131140e146428f8a24814f019c031850d0aea171c1114003828e102407c806700c6018428685750446162411a8da9032e04dc3f087e90fc61f0c42e87ff014e000a11ad42b0896245409a4223925204c42928930826b0454030896d03122462001c06300ce14342088409022a0324063806500c250d42748dd5124a14644948593000624b430f94691c55000e030861707fe000c1e087d71c4211046a640a780c6019c2868409018a01940308025002a029c1fb892d1c261db449285110a32147c3a181d1126219340b281670cfe490c1f98d968237124c07c802100c2088c08d8daf032e04d423084671c7e04dc71d87e1087a1f0c712803f0fae11046a8413584460184249811b121636bc0328ddd007a008402c8235061e386425983111c92102c712843d089638ec6a883c1026912ce0308daf1c7e1244494848d8ad61762188c19700ca01846ee80f9233a37ec15080db226d08d6485819700c201946ee80f9018e02dc02c88c90fc208d441680dd01aa036c71f8d511bf6112c71283bd007e102c4878e491bde1c7414682f2846b01940308ddd05420ab41578dfb1c32392c1d4923728c64e2208dc11b018a0184249803d01f2088c01082351c7e11846a0806500c2377402c83af075637ec70c82a101be0c3c0d0890b105908d60308cd3122508b645488488447018424981451b5e334c06280b7125e046e2b5944e807b00f40308cc720b100f601e8493022a08b406280b703ca15cc0308cc70f1d00f6010849300c6018400a80231afe03e411a8e09080e11844eb8e030622068c2598df1023600dc01e8d4b044636f208dc7a100c2124c0318d7f01f208d47048021080e380c3e687e10fb212344eb80651ba6331c02c811b146e36f40f887af078228ec703411b80c2018c6bf80f9022a031405b84c9023605949c581e48f43018401082351c12101c4b08e02896701840318d7f00ca374c15080df127d0c462468061004208d470484071c06275c20794470a2e01946e9806700c638342e284b30262289418889db066e0daca258a270f461e84708833d0c3e1d143288a20862304c451280611c1a018c6bf80651ba6019c18783111c02512c3ba8a2711da1e8c3d088b11c22187c51089170ca11f362468061004208d470484071c06275c20794470a2e124c0318d7f01f201946e98067247238045078e0d0b8a12cc0988a252896289c3d187a11c22187c51086510e8a245c19e88b513b623cc1888774891b018411a8e090042118424980631afe03e46d2890b032e037424891ef00c2018c6bf819700ca374c02c87ff0f9e074415682a702ce3804a398de6846b018466390b31a96291401080611c0e119c03e84931a9e380c01f83bd28aa382c6ab80631afe03e40328dd3198e032405b8059026a08d46d285cf095a248438e848d1be2365406b819d0f99353e0308cc7128108d603b806500c2374c0638059004621a43e187af121e109c0f88de70d2236f413a82770516023406b8df0826b00dc03b80f9032e1f5c06a87c50f821f8c3d887cb046a04d251dc4430f1d284e0cb80f9026d283e0d1813681130a1404449f586c60b6a4e2d38b1249259e06280b70b9e24be83081e49227031405b878f0b9a37ca248c5ab09211f7e2b28456891b283c3c74021925e018403380631b06124c70280211b56065c07c8145026e1f8c3ff87e70f6a1f843ef8e2f01ba12440e8816502e212346a744918b621242246c0dd00c2019c0318d83032e03e40a281370fce1ed484e80651bae02dc02c8015014209dc4e28deb12ce0a34247848d1bee244c15080b2938b018403380631b06065c07c8145026e1f8440e80651bae0a9c98a47df80c2019c6d580c9016e12b438187df138a00dc01f8d4f0896387a4e2c7c300c2019c0318d8301f201946eb80590fae353c2258e1f0882259c7168deb077e243a4b3c0b7002a028413b806500ce01846eb8967051a370c6fb824f0542036c16d47d782e2)))) (q (q (ReplayFast.packedGroup 6 0x4f565de836515994f2e112829aa77b2b1c9d3c365176d4e5633593cea7132b441b28bc0a70f073c525536b8f561ea43b389d6a6af0d2c1da532b8ebe1ea2993c10302554c563918727057e19f438053018a3a382a97fc1a703d148ee3e685550aca10b4218808502c209a43c7874b0e9a019c80f803324764bde07684a90d1e4bbc66b523b8e9a1d2c22d8055053603bc175868f25de341469c85b11a65019e39a806300ce14523e6c565086202743e6501f84ca057c0684eff9d7e3bdc2d88efe8f9b05843c780850f993d7e15f86fc8f9b09a43e680329ebb2b4c9588ad68b5f145c2d785ad0b663d7c2658ec08b5f48ec80f85af1eb94b963a98757176549a65e29241249319c45835243868e348a920cbc517822ef45e393c30bbe49bc34f523b89963be42d78ebca473146c28e8a8890db24e41b2899288d711ac436523789f64c9a148c6550521005632b80148113036c04452318eb25182912c0df2601408e02e9022a3df0aa41bc51e588de49028d0c1b32491248e03f89228f7f069c3df519d807248c28ccc2b5282d463e35c92f6a2f715949de51198e9e4f5288ac0d9011523c606e88f091d3036c4744e898ace3a2248cc563123128861018a20921f117c48748238366208a868c1b30fb1046e072811a8faf00dc3eb490d8ae62432865c56b272942863b4936aa11f1954973507986da43ca819c1b923313ffe2b3929a9fa7042491d48c980b62322036c0eb00d9085631582149ec306cc9214f2d8d4a434274ac5e10d3d3a260ad855a9cff056c722c5590e8e0d7a71dc485057e0342719c36b22cd389e3a083589c270b1c1db4df38cba1dda6f7c8ef0eed379e0ef93ca9233056c48c4d978cfe1e1427a86469b0307e41224d7f85fe0ce26bac76724d135a69bf8757131d355e2a289a69aa30d8c4bd4d4f93a61ad46a5c3872805350e46b870e9a83196c10892e69a7f0ad41254c7d8cb6084412c92e71162205251bc02d00320892513c101003200bc512cd8907e5288618f8248943f07e41244a0f879a48aa503c7450c9927f638a932f0ef527be3a3833c8b7306f42dc49db87564caa16cc27905b1275e23f82bf0d4e1bea4e2c48503721e8c2d449b783ea4fca4b8c051025525b67ff90110d2a3f4a4b3c36716dd029e0538e891e59258607980ef0bad24a6335892892bb24fc64186b7190d24fe35d86b918f924ce3b785e30c8d24c6498865d0cee2cc2498cb350cc23202497c0eb05e924b672190a11c9124ae3b88509067924a633c86751699249e3018925a75a1c3a491c06101c2423a490c7e50271246625e8558922f1d241e389158bde00ca489c753222a1e52487c3bf0849242e3179408913b1644941483b8402432a416c0e92375208e23e85530b511ffe2f884330d551fce5578abf04222b323dfc17f270e058a37cc0ef03c607ac37bc56d0f1d18860da839a8b9707e412645c98dee033c37c449384da0a52188c6bb0f2e241441a88ab062a1cc431242918bba4b9c35d92e4842b1cf439b8743220e047615a824682370a34062c04f014100f6209803b01b211841de941110aa215c41d887507c6147424b4021807e047200ac7550bba4f743bb40038042000c00a806300c2361c20684091b0a516c6c0401580c60184001803d004200540628cbb1aee259ca378d8502362572062c4930006018c03080c51a7e05c401b8cbb0fae1f043f982150aca24546ba80fb032a054a10ac06100c632ec3c741338ae60642062c0610006018c65d8021018a286ca3740c580c2018c65d90b2811305c40444015802a018c0308003197640da05bc7c5100e085200ac0030042208ca374003802a000c249803d0042018405b8145018a04cc2e785c9197a1e3a099c493004200f40018015016e0514062806700c651e42e287bb0926008401e8003002a02dc0a280c50b9651e2062c11528f601843a58783026227742ba848928be51d43df40b7802a000c01e8493016e04cc29a8131018a15d4a2f4133822a51da063c56f09d5031603087830a6251d4492892d0c1a24ac1ee86591c5102de00180b70a6624c205bc0152232000c28b849301f2008408a938b124a1dec476887f016e101c230917f0b56018449385891c4e068c50f40b78006145c00a91190ef623cc431841f092604549c5892507ba24ac02cc74d20b100560018517007a124c1eb80b7002a194c3c18059028a031a02cc003007a00543c18653016e0f5c28b80210926031402c80c7a34224c2062c03d002a000c148942b12ce03143c18653016e0f5c28b80c700ce0194030841f1bb6371443188f3026617143b6945f0ca2463c3bd8df9049e25c2099d42b02371e0c29a84dd0f1d031606280030a2e02dc1eb80150ca6107c43188f300ca00f4a15896700c2376c3c18021136e18843ba89cc818b000c01e80150f06194c05b83d70a2e00842498059126224b43aa917b0ee901663c1942b00ca018402c8da11b5a112c1888d431b4600dc7b090370a6a0fac09980c4802b02dc001802102365124a158025002a0fcc4fe87bf80ca01843df89b70c3a376c4b38da08f7f018472189671b6504d62578514823702dc1eb80030a2e124c08a8145023616ac09a8535126227bc4798863141624ac337841e826b046c2d58493028a06f4a158003007a019c0318781026215d428a84c3122a) (q (ReplayFast.packedGroup 6 0x3bf218cd03f06322f345fd8bf917fe2f7432f92d0863305dc757869d118e1fb441a949d0e961d8c28a850b0e9204bc28b82f9063207140a64319950629d452d875904660c62a4ecac9231e2b4a8b9c74b0ec219443a482ff22e5326635c86c51931526e5ed918f17c9525605c949387a200bc3a587630a2a4fdc17f81429d5f1ae43628c1082ef307c56b8c1517b21adc2478eaf02ee3bf2a37c43b005e51bc1e983d1004a42b4042949301720dfca0d83b6a9271d8c3a5874905fe52360a18514a07f305c60d8c0f17e22ff45e986bb0af2123c81f521f8e961d7c3d2847f08760f441e9921e82d73214856825d084251cc0b584a1085611fc980878d0ad6111c22187230e3e0a2ca46949329293b063ba84b11d81525632994952936184c3a1892d8e7a24b2a4dd497277a5204a4d8bed181a51f4605549b8bbe1a7ca1a836511962b24449949989624ee2a4bcbb9176e2eec5e2947d178d52565f18bf117fa306460d947d89624ee43a9947ca9271da4914548d851602f40648269010a1a0434185f5291952462d887b6a91b1d8c09391bb00ae51060198307278b131c3a4530188fe10ac25080cd019246dc98052d18bbe4b449e753018e464f14980492d8a6a142a470c8e112594f16146845b253a00641f9531597e22ff460c8c1b0962146c9dc90e309994c06146845b28e609a485680850066058c1f7826523ce1e3c38f87390e761cd439b868b06b619441cd8333257946de94492288f43131c09f92bc8b5f0f7418bd2c711d906ee2bc944a82d73214a398085087600941e983c5288216bc14682eb051646c4a4186130f421e3421f91b7087600bc00e812b078a009412e842103760e541c793c502d506ee21d802f003a04ac1e283d1004a42b412e808508420d6ca0982f90e821ea4a0d81bb025e0c5a8dbc43b07a20f4c90f83c50516184c175801d215a097421093bd271246dc1a887490ec2443c38f86530efe1df483d9300a36f09a4132825d06b6504c17c8741048a46dc38f864d221d46de3298681291a2c445f68c0d180a2ea425885e10eb21b148db521f8ebe52123d0c43b010a0bac1e88265215a1e3c39d835b243e1e822d7d441190a10ec1e983d10b5e1d343c7843f0e464c54a4287410f3e0d6a2d7c269190a10ec00e82250b5d52163a483510f51506e132949101a149a61ca923a8b5f108464290ad28e610ec01283d107a60f14017801d02565104134941b05361104223808504ca025c068947124d105ae9c4816b29020d945648ad515ae2b0456385af09624124760d0e1277105ae5dc8ac317762f1ca42857902d605bc76054718baa1e3c9e29470a4d30a6c04b926929234f140d4945906b549a6a4881bb06d60d441ca838f068e49a2a45c0df235149a69de825d24d2524c3d087490ea252042d7948b0bbe1a7c1b288c715aa2abc47792dea9172fb4606948b1599524e5f88bfd162a301c60c8c1b0af219c4a25549184ba04bc0da835b282648ec17c8316a91707242bc8f56862f4ef493483170b5e52061b28aca862f50d41b28ad5062e2b02934cbbd177616bc934431786da0c5aa0dd1e7088e10fc14d941b0e4d5106642843b005e0f141e9947304ba05441ab835502c602e40d781a729020a3414594830c265104017801d02560f141e983d1215a1084a48843f2915524622d878d0e921d44a49948506ca2b245638acb15aa2b34a488aaea9272f8c5f88bfd162a301c60c9491a4ca16bc87092dea88310ec00e83d307a20974210874b2656479c3a4843f0ec2443c38f86530efa1dfc83d93bd26035104980948d8bbe1a7ca0888c711124f3aa40cc8508760d5c1e983d104d2520414d948d0e9a1d24522948f8ed24c52a46d4870875522e3d0878ea913045c8825487803a0892980cbf926022a02a42d479176d520e2529258a903321421d8151078a0f4ca398421051e184ca3b547fa4ca51f68708776a8ef09749c493bd28f20d945649477159951e65dc8bbd28ef499495cc5df25722242a39c265010a0ba4a34843b004a00bc00e83d107a60f14a379473053651d43c6843f0e461c9ca3b835107021d24316910ea8ef0ba4134835b0e821ea498a8224a8eb1e3c22d873b095248241ad547385d251a40428097088e03443c7837f28e31cec1ad546f86aa058ca36c1a7076d51a6250847f0e454fae15e93eb2631518e173829aa8c3032c0f5545fa17e1dea968d2d10d3d516e47f8778a8ab178436286a0a8a71ae4334891299eb07ec3094c8599ea4d2249fc93f1909514639c878ea22f1ae488b544f80aa116aa24cad306ca2f0aa23c9070f2d51065fe9301150950d656b8365178d50ce1f7942b843a184a67ac0670f9933c6477916e99d733c4675879319e9509635d9346a03f069c06840678aaa15942168431010a0584134878f00ce407c01984a7012e175422d80ef284950a6163829aa84b015414d52f795960d945dd523ba5121ea23e6c56506aa1e3c39a87a90e9a1d2c91d842d010a1f344d692f7203d1f363a6874b04d2058491d87cd0aca10b421880850842116c1eb89ad203e00cc02a829b05d62fe45fe8c0317fe4bbc96954218c3a244a4ccc8ed2785000e0018998a82f4b442fe54158a32146c63d5411958a0d945da53f385660bd29f0c87f118a1334397869e951b071454653dd857e1c92937d26f2561) (ReplayFast.packedGroup 6 0x534604f8573084211fc37e91e7290645cc98a54cf97fa533682c87350f49532e8d88722a977122438654b18ad6479aa4fc7630a153d763b587ac838f221445b41bf88760f4c1e2860c82ef08240fd860e82d7321412e842102d605dc7ae874d294e06fc82c8bdb293e2f8a0dfc1c7037d52a63a9851b24d652620e3c74d295252ec82c81c6a08b2b3c1b28bbe838f52c49588753118e23bc44090450bc6532c8c784b1179a147c0e354cb97d62f2c28d86752785411695888c711de532c8c7904517f5532e5f58bef0a36531aa58cbf715ae300c258851b29561a7c3948bd90cea52c2a5dc74d20b252eaa54cc192952416460041bf8e9a307460b8ad320b206faa64c65d279633c66788904a98f19749eb54478e861cf428550458eb21b14a2a904511860daca235045896217843ac9455118e232c459889305f2411493245818cea1dd20e3c775099a194c1eb860c837f307c5ff8bf313861d4c28d8579293212c44478893111a23bc440890911464f0c26689fb0b0216dc2da84150d9206fc0e391a8a98b23bca61c6532785530619d94bf835e04240b154bd86da2eb2a5dcc1b0ea62fc460b8bfd0af252e641c8bd2a96f03c425654a7a94e52d4a5993bd0e9a4164a5a826904ca42b412e8421289252e4565851b0ed242b412e842129761eb41c88ac1209223b446293b50d3e52dc56754bb8e9a097421086b508fe275c34e843b0bc6231c1e888ef0e92412417f8ac0a9730d945dd8bb90a3652ac9da869d0d3e2efc35a94b78bb652daa55c4b1118e232c4408893295552de3b386510f5a0e4412254b587024daa7aec17702d63214856842112523d72a3cd38928924ef4a1a92b10d72231c46188c5120e235ca5987530f2e0daca3c8365073e2b34a52c6690e1d51e65de8bb928f2177c2588151294952ce56a836517893d7612e8ec10ad61e3c39d87351eb952761bd9412a90b11fc37e4f5d9d82416ca598f5d17d22f945f3949d17bd3d7682d94b7296a2b545668ad7290a3d72a5ad05b296a52e4a5d92b10d721d4c46588c31126241c93292ff0f2d52ee6068669285152e65f694af295952d65fa8c21096252d495854b797e62b4c60484b10bbe1a7ca5ac8c711962204449926502de52bc26754b3983630646038c1717e22b445f187530cd212c4a5794b18eea23b443f888d295552be28b850aa90b1d4c3348deea1eb5264258851b21e93b06760948517b6527ea4f8be8a90b52145fc8c0318022ffca4ec66925621d4c6f7cdef118d5216a4294a90a3652bca56949d15ad52be5f6918f181952b62ef86690d3e231c46588ef1102224c9e1877517ee1caca55d26502de133aa54cbf5231e3082a42cbf3183e302495cd2b929313b0660d8c19180e305c5f88bfd17c61d4c28d86691d8151be476877aa7ef4fdc21d4929a94e46fc9b583950702097421086b508fe1e7c34e843b28de512446283d107a60f1404b88d7290a1e3422d84890e1a24a4a0854a7a6d60e049c4546f8876009498c52ff86d641160a8835a89a319fc2f1831882ef321490f874b02d610843c7856b02ee134277dc67f2089134677d938882ef1d2c3c784430ad605dc23f80cd017a321490f816b04d209948568421207e4bfc268946ea94b22cca51c2f906b552869f39498a9372314a4ac8d70e1916b63c18da489a309742d68eaf292a194c26894a0a92b09743068a2b0c2a176c14586a11186241c0f283b706d61e5c9a3875b175513467579495179a2fec5ff8acb17d61784a2a84b1118e232c46288811156224c46b92310a861c34206816f080e1342a4aceaf292a4ac48c788c51796235c247870ca92b2fcca4d8c108b5b307c5fb8ad718062fa460a8b1b09621adc9da8661118e232c46288811126235c2a1853d0e1a05bc2d684cea8df2ff460b8c1b17c62fc46078579293245b49e552ff8cfe4bfa9e5c7590d761e5281fc74b0f1e111c2b5921f04d20994856825d084240fca4a93cb25ff28ac97f53cba7963abc34e88cb112651bca50cbdb293f2f948c78bdca8df51bc5e68bfb17f21964968546fa8de52645f68bef0caa2fca9e5cc1f181a305432a93caa93752649f39454a92b194ca149495179a2fe49688bdca92b526ca37d46f231e2fb49688bcaa8df2f549688c08a85330345f492d117b1506e847870f049e18929e5cc1f181a305435b93b5118e231444488d7211e1c3c1069428a07f1084856826504d2487c3a5878f0ad6111c6038bfd182e306c5f18bf1096215e49dc888f1122224c44487b9121240fc5158bad0eb61e5435d8c0f25ff0914325503f8ca640fc163829b041a180c8b9c3dd17a540fe32987151e63123c5e94efd81e60bd277dd2f7286a5124a4e918f06ca2ee20bbcc8502d61d2c3c7856b088e10fc0bb4ec5891e3bea18cc7610c8d05de18c843b003a0f141e9826904ca42b40bb860d044a0a6ca4a82f482ef10ec1e983d1003a487c7af8269215a05dc33f9173279505de18c843b215a525477e92f7087600740428025005e04ac1e983d1243e3d7c856842102ee3abca4e8ec525fe506a762c74b207e3b1479883570ec61d22798cf5b02ce3cc281fc77f0f06142a77ed21f1ebe40fa18cc43b005e007409583c507a60f4490f8f5f04d242b412e842128de0a2c30991730d1228ac18c4ec59dfa3b12781c6b90d8a31fa77ecf030b62))) (q (ReplayFast.packedGroup 6 0x26669638998a83f178c33e860ea74315843c7523b870248ec3d4854d26d71d0485b53498cae1dda983c391243f1dac3d44ec18d020c62722c2ff261d3376a5e8c1a990b301c3388b14925315940338e7f02d5134e23f870082d7019c26990ad02d6033421d83d11c8905ae03384d3190a3b0466e843f088e0a6410e930704361d340128085125205ac215871f0066181c183835f209a53ac90f5307a15a0d641ae8747060e39140b1416b810a11fc162816aa43f42b401787a10876033c1cd4ec180ce134c6428025010a3374223843f052e0a641718a371d82487c98080cd036210ec85d9486a603058c906521f86b20d7418294cf04493b0671383951252058c9148e818e820d7a713ce270f513916722835906ba1d040d785149cfb069c0d5835c9cf30bfc1c7835899bb134c66e80cd08760f4403390ad19ca39160d881b528b20d7a672d2ad06b133760338cdd19c34ab41af4cdd80ce134c64290ad02c600bc183843b06b2033c8db87a107353216174829728d2111c3c7843b0e7600bc1af892d86b206c40b144d38aca4a742694929a36224b40b544d3810a019c218842d0aca3914269815f02c221b48d8816b12520a5414b81fd08820d64496c2c50e4524a68d880330f9b027414b44d38aca10b4042878f05d24c2439c873b052a0a5c2ac8359013a057c1be941f01a105ae8d8930701a1019e64284d302d60974042842104ca1f342b591e700ce009473c892d08e6110425284a701a224a4a42947900ee41641bf8ce119ba33943c989d29cf301643e6492d8f9a019c2b591e702d610844968e790f9a019c012856b260251c404b9258925b1f34033856b23ce05ac210892d1cf324a42b591e704ba174428b89bf139e268449d89c7295a26ca496c7cd00ce00942b582650baa4c040d393a080cf019c9a447cd9d821d3452287cd02d610844968e811d821f3490f94a6925b4dac496816b1cf239f29b5c42102d61f34a3994b51d0124b63e6816b08420d54496936b1d0151de2f1918f8eda1d22740c9a7137e26bc4e3918f13a524b63e68ec1215a39f42218e81019a11fc82687230e3e0a2c341892d0c253a0673e84430f9a0d5c760874d08760f441e986130e920a2ca474e7d9d821f34980843b07a60f14a694e7980f201dc2238e7d1d02079c73c85b1135d3b063e68ec102d601e42109476a07f02e4a684ec18f9a108412e9473296a3b041329485207d1f363e69348a9d71da43a454e98cf6198c5a44aa58392070c55254e78eda1942a72c0850982139427383c5023e00caa71c6690cde2f52a70c43b08e6116a546ca8d15b95376a6d8c730a562a92a6dc5250a522a6aa6bc0cd073529560e48a54a17f16dc85f8774a9a7184c147845aa9a3058c05e802f0875533e00c801d02c6033421d52978ade0fb494b54cd918e22249e65143a2861852a3fc4b1013e51d628d94d50ef505ae0b58c8509a5032624786790e19009601280c8a85313140195291894a174283cc4b129b937be2db84cf037a045497849d7869e341a269d31504ba108483c89d71bde4b6ca149475118a134c46b8bdf17ca2fa45f38669252151d634f85df181a4ac4604542997da2fd45f98bf70cd24ac494893e19176235296dc57323cd134e258809f0ae6108446388cb1102224c9328151031e045426983d7121a11cca7052918d724b4c38683d709122432843c75b06da1e5a6f7c09f0ae610846038bf117c6305c60d91e718321d4c3348def02a251fa6f7c18f022a4b6c54249d7a0f20974210921f13ae421c7ae93e1299a4a445ef8be517ce37bc5d15291813e50a425892911752535c5fc52918ae6177c34f88c7119623bc44088a925222ffc5d386690eae1ddaa14c4b1013e15cc60585df0d3e231c4658881112649940a8818f022a134c1ee8bd6a7c32fb45fa8bf3174a37be2ef86690eae37bc34f5087813e15cc23f843b005e00749cd835526d5275e83c921f013e301c5f88be3182e3064258866913ae3d745d687570eee5354a6749d797e212c460b809f0ae642b421086b508fe275c21d876707a20f14a57890d09121c34a6d88d6a0f3099404f857304ba10848f394e3210e53449f08bdf17b62fa44cf8be70bbe51d434f8bb7118e232c46188891126241c83c8bdd094a243438f83d70ca64f3283cc579254643f483c815106d6504c5d153e18ae6479c21094d3094a243438f85d107ae194c28b93e1285223b49e18c0b25a22f5aa69c57323ce027c21094e509624ae4a6990f517f2177c34f88cb112649940a8818f022a4b6c53f54d38ae6303460185df0d3e231c465888129a54ae66058c2125723002a72c57323ce10845f68bf517d62fdc2ef851b0ea61a7c46388ef25be2c32a68c09f0ae6021423f843b004a0f1448684a901a21e3c0ab873b031a06ac1ad5087980e2fc44de8be329a2421aa71d23b236e0d54a70c43b031e537e017801d025153763bc88ed29b721fc44684cf24ca04540a8818e8193032421d54d987a610eaa6bc51b29aa41227aec3911eb953562b988ed11ea21fca69c8a925214c562b9929ca1eb12c42b99499111e223444088a32521421e2b9842123ce51d487a84a50baa24343c79087251f0d3c66350f59832306c2b98bfd262a146ca4c90f507ae223408a88a3251d51d604f8573010a0ba493b9469087a12a4a3a815701a1) (q (ReplayFast.packedGroup 6 0x51cc6f7c287004a02146f7951724d246dc8d853ffa60e4f6c2108bf9181630145d4851b0bc21da43d286b5209223b446286989a37226c42d4b97848a1942465cb971a361d2c4659079a0c22b4268dc8cb172e346c83c84a527fd51562ea947324814ffe5688b6b1bce24e283cc287172e346c60d8bf11832129421087530ad605ac2e88517013e41e268dcb97050e346a67ac5e919e94fae60786651629346e2108c1b17e23064a548bfc972f2e5c465828727d64ffca588d1aa7ff0f4c21d84a108fe446a68dc74b20c2346c21f91e69a37108456685df1a354fe6122864c9a372b2c56b8ac92942346a9f5cb970e961e3c6f7c57302d526662528de713312e5e6f7805928fa37bc4658287215a10842b584a50baa174428b9241019e02f423f9469172e2b540ef82ee972f543c5cb9510a4830094042843b24b2007407193ff27f2028439d835f06b6075c9f54b978ea61c8c38f8653278623b43c7888d118a515439d87350e6e49940a8835f06b6097441d83ad2482499c3288363172d54465b18ac903be0d8c5dc550f96e22b5c0ef951aa95f0f14924547d9bde1294033816b121a027c1e28299249301541f94def91960a1c2108def0e9a49241e9843b094211fc3c7871f0ae6194c56b8ac915aa51f456554558bc212c444688c511c64994a879454a92f54845dd52b98d8a1d643ca52499bde43d698a816a9bdf232c1438def21ea49225c1c77911da22c4a7b8b82a1eb525c21090f518162fd460092b90bbe12c4a4c857904ba223c44992f512122ec4879875b06d6544445950f5a15a108487a95152a4a2b2c5b290630ae61e3c39a9527295e4b0aa93c671161d549625885df0ea652642bc888f1122224c45988c312120be493392fb21f954565f58b630a365454961c5df278623b445888c50bfa09fc93350f58ea610845668bed17f252642bc947d21ea224c329844112124b0c38f54f58422417aa4bcad7181a308460190cd0ae61e3c39d9497111e2224a7b8bd8a92f146c5fb8025215a10849328151219e0d7c1ad825d10760dfc98c926708fe231ca7388ef29e949266f7828708425474a8f9525177a525c9248bc4aa4b5484a54952386c62dbaa90c36316c9547e5dc836316c554765b8951b86c62f1aa8cc2e92a2f05ac03393b2aa230be41ac4defaa220a1c210816b2a2e2fd460084b1293215e4447888d1102228c91c8deeaa2f1d4c143842102d6019c04f8299041a546487a8bf92a2e2c3aa8ccbed161a545e2ef9390aa2b19c4586551191960a1c56b8c0d17ee308460184b1013e2c6c3389474919754444659484aa2700c413a551182ca05aaa87c25d2a1d54361e9947308752666042856b094a26643c785d5019e0334a34873b075a43641ac8163299f00b413a54c581c6028266fc1171515266621d801d0ad6520c9f680a0919705941438421133205aca6285df06ce533c4b38b71087e232ca68869919be2da2a62c99902ca05ac1b394cf12ce2d9c21f84430d06446c77d84d3a30a134aa55c47f0e3d26660b2816b298a0d9c5b88b5f07ba19bc28f899891970d9c5b188cb2956224c28b950d252315ac948550f82a20be41af54c582ca0a1c0b5842106ce2d9c5b8874d07a61e3c21d856b087e11fca868b650e3e223c28d94c4aa1b2d8ca4c8b64a603058c980835caa172d841b38ac6a33303ac8cc55098702389aa83c25d25e95166a2c88b6aa0b0e3c98c550386ce2b3aa77c76506860ce2a61c367159948ee0af83950ab21cfc3d442878aca4a741434929913e23aa143c565050e4a6c91d892929864e242b2928b0d6a4a6c9ed8421159a2afc56785df0d32231c4448d41155d530ea778286a2c717743aa916297571d545d54287a9860a1c2b2929b158d4a9630a860f07de4a92a61c929050e523a8c2d1850e4d46568ca8726a6e71dbc19e52d18ec64dca143c565253a0a1a73fc4c3277515562aa87489a37534434c8acf19bf1ad4340871e850f0a1c9688565253615948f38ad4850f4b442b2828725362b4249cc36317810a1e9688565085a24a4a618287094a17442ea85171ffe540c042842112722b0c73f81d921a90a1e2b2929b2a061594216808508422afc49c8ac315961e3c28d87390ab2057c86a8e7f087a110456283dd19be0a1c68d4e7f8bbe39fc39386530fe617f2a81cfff1599530e9688929298554061b18b5ea9ff0d8c5b354c386c653fa73fc5df115e22d445d88f324ce1a6412e86b51cfe1c7ca618ad6a9ff3ffc55f539b812a4e6aa7ec83b1afd4b4649492d0a94f12942ea52f9910e1fc40a752d1a90a529c2b294cf0bbe1594216842106ce171c3c787390e7615640af92d10d32231c44494f716bd4b46042897921aa108435a87230e4212a43298b5f01a24b441be92f8a9f730843628c12a9f3129438f5471a8e22f1aa7bc66f279d44d689a8b70a9eb4f5c60a54f38ebe1e92a78cabf06c62b0aa77c9292476171a9a4c755269153b624486b50e45534e35a90869cff159c73f511b8d061c7a499c67d283e192c392893322350f4e018801d07a551ce06780bd28e553462f086c50d31533e8f38966a97b03cc17754ad8ca64e5c38f54a786ce2d9a2e3c3650b8d523e1b38b60a90b0d9c5b5547986c62daaa39c2ef28d1171e1b38b5c87a70f4c1e285c6a7af195c9eb54718d8a2efaa2cc88509a9) (ReplayFast.packedGroup 6 0x1c3a974d2e90b6d31862ef869a973331841b18b98abeb3abc35b8c14a6b74d6ca2a50e3a1c64deaaf9c21114b557c61ee917eabdf1fc445652a7891e4a9aaf6c0e9032157ae9e09494abd30f7433584b1273d579e2f0875d0d6e57961198624abc74394242932aabc31684216855aabbf11fc9fb53e7a4ca4f9c34c55ddab564cf2aedd3152ba95766a808bb4abaf14c486f55d5a9fe2ef2ae9d2c710be107aae8c51927fd573e3af932896432dec1088b20ab9b062c0c695cb809604a2ae4c2c32801571e3068055043d414e8298778ab8b14845e64d978bc6365aae1c88f112223bc46187770e521a6aae0c2bf247d27f633b82d513f956fe3b387a6963f0b4c1688b1eab7b1314a7555ad8e1e235cad688d4ab7722a494955b985a21c3aadbc4c50e9156d633b82d113f956ce35c9520ab631084ad7c3d708a156b6462904f25f956ae447888122fd56a645488deab4f013c0c755a59076568e1918358a5af0d7c96b835a993b1adc64e55a18d721d6c3ca50d987024362acfc4890aea16d2acec6b50f49566e1618244903f07cc3d8881f04bd18462f18610ab331da4a96554d8a7a55342a1559791521da42da95958aea54b2860d0c10ef1564e35c870cab23140c3a4530d8e9a178c986536789624d9a59dcb3b0cc61994595558f8b3a3ffaac6c3e70c25562e28d851f0a462a62999d3330eed2cee634867b167556262b9801d01360fbca70558785a25482ac2c30506b10c463ad8310a3b730f428c8c32a0df1ae482a4c53a3b641ba624cc4918a5560e3aa8c14ab032d841b18bb6aaff19945e8557baaf655f65eb8c010a322f9aabdd57b247214945e4557b979a147c5ee4c498a4a312261bcc370a3e30a2a8bc0bf2a2d4da603f8085016a030c9b455798102007caa75577aa860d62abac023041609bc0685573812a0342ab8c081005251524bcc97906c6264aab7c0f1220131063a987570eaa3102ab6c5292ad7149453c55698a562f32ab3c47d08fe53caab2c36316b555360a8954caac7178435b869aa18b1ae43ad90c4aac32c1c1b18af8aabf2db41b18bc2aabb54ec1ad81ab0315556e1ac83b72ab30acc07282f2aaaf555c33a86771611555e58b95558cf62f52aa9cc172aa319d45e9554f86b60d740419542aa9b15d49b5554b8102020c1ae5549897653aaaa3d543006655160ac9454aa870c141838032aa8317a410550d986ba0d6c041874121b154fe06780bd05e54dae9b5952caa7b0e049ab553b8316063c07181eaa9c3538422c553988b2039c2565537856609d286cc38121b20d74a9ac2bf0f4d54ce17f83910ed6523c1a05531890a1e9a7aec2ff1eba0e443b5952f86b23cb43a4552d87021ea2a95c6b913f554a63a683050bd21d22a93c6750ef551aea3593c2a5fb178436292fd268d2a7e2948525153d548e0ed83b6aa434cc48b7551b897614c427255198d7619743865517819606e486c551582a2150aa89c2ff07220d6aa84c2ff07220d62a3ac4b128e9245e0198305122d53f697a837b29f9527e25d949ea96b52d4a844c458ea61d5c622551184ea4bd2a42c6530c193d6ea428ad09eaf3d447ad87931ead527e298949eaa1f0ad4390550daa462f12a81c76f0bde1d22a78d50316d153465b894a186ce2b5aa47c83b06b119463a1873f0ca151ce2b79472a8fb0d8c5b8547381360fb422d545586be0d6c15e8274963b19bc58e53918cde149493485fc804b48d4012533b85fe4462328c2410ca1405e20c84170822405a980ca3726014bfe3a2835892cf259c56a52c384222c6a934d05d0ee940fe2f1867d0c19278e134829893330bfc499c38d06b1232e3a789e2897b158c25e805500a213aa0b5c579111e24149518067a5fe43f2012c02517c6019c3a59061004a2b1c0b5948e850f1d2c17f87650e91019e01282870842019c81f89990e9a1e3c934856b1266232a67accf504e9232e5ed8be917ba232c5f0499980ce40fc012828708422f9c5f48bdf2a3226645b08bdd1792149433792c2a4d31d345224933a15a178c33e89330c1a11fc1f3843a919715e44655241a1824f0a1b0c2ff06c143d618383589bdf4cec9e64067804a2edc03380251bde449a033d0f5004a019c02c8bde80cf00945f38be90ea60a1c87a84a50bbe15ac2ea926900ce4902934c753019e02f4a34806705dd43d60128be7050e108487a93db17c24e449348bdea72317849a488ed118a1a6435a91bea1eb0a1c0128bdb17ba42b42108be90af24e4487a83d30876128423f893311962f829c8c02517d22f9c3a98bb717be177c033912786c62d82033c02502d6019c04f8299161608349c848cba9a2449c95c4025919637bc012903f127324e45b540259196009481fc2871bde40fa012c287004a1294465856b1bde51529cfd39f27994ffe1ee93cf273f4e7c45b51b782c60d7a012c8cb050e00948db92699bde54328dbc28721ea40fa012c8cb050e37bc81f80250e9641842e3c5c729e1009614388cb1bde009481fc3810f56389c23f86e72a2610ea012c28711964ffc2ef8def27b600940428421236e10ec01883c5207e1ad4373869904ea171c4638e2711de0e5406884a9220252cc565851b24d144062b99100a4d352cc9eb9044a07f0a1c21d8031119637bc01280850f561e941c983950e821cd4068827520c240fc1af51b79196))))) (q (q (q (ReplayFast.packedGroup 6 0x300a437c1cd292d1f760e6801318051c461f284ea8d9319a4678952a86e7019c3bc41cd84fe55b40e6430d8d721c420e6c7dd04fe4c541b9830d039a2a1225bc4b100cd07362bc8753137626fc36488eb11ea23bc033904f115205ac25b90fd0f2a16dc2da845f056207340e087d510de109a364cc852785019e47688eb111a413c033853e861b1b241b9830d19f2306a1b9c3730d921f7413f92db1a2a48d42bc875316c22734a4e894902a24b7c870933c9a2b1b241868b7119f31d3c25d88b2935b15e44c9c753135a1de21b9d2350d921f7413f830d0ea615e4211894906e62c124a4d49d13262c2a211c2112c210dce2bc94530ea60b34585894d1292549421183730ef10b362ef82cc86e723b447588f51162223482788a929ee4d9c87e85b70b6a06541b980dd235127362bc8753139a26b496f8b04939b15e482489ad91d623d482788a921fa16dc1b581bd26ad1b2613f86c90a52298c13f86c90a520d8c53b46c992721b244d2c74f20c11b263ee827f061a1d4c2bc86c906c62d844cfc98d06d60d6c4c9c15124d526363a9945a8d9315e4a298753176e26444ca9525084625dc45188ed120616d42db93c321fa1e540cc80dd0cde1b248d44977976e22c448cd4f7176923de6c785fc8fbb1f74229827f16c62fc453e8529161a0844338905c8fbb1f7448c88f68c033f1c300491989761dc43a7935b02b6547a300d119097615c43a787712ae25424a9986011eba082427c812109ca0f1caa348f78fba547c8d3815b1ffe159c1ad94550b3e166c1c6801b00464e6c99a4893a61e540caa347dd91261e44a8f815b0fba3ffa449c30d1126547a13fd23504fd22ce1c087692a5e48fa449c91902b616743eec59f25ad18062b8953309764adc27c8f5c861b09fc009830d18362dc428d83e1258641721f0c67116350c360098be8859b19c4a7a427f84fe4b6c60082cd06171cec83042cd87c2583496d801308a6306496d8c210bbe0b3497a883b293a054497a825d06f62fd42bc93671122230c34d86b529f61dbc83083410e6e539c28484fd247234d2166d2db1842177c96d8bb117ea1d6c25885790c0205449b382cd111e2244449836b1166230c484835906160c3497e87951076304c35a90610e6e33e468a850929cd18062bc835b06d643cc481887f247215deaf88bd688a7056c1af883b28aa42e4ab8815b06be08241ad837f0ace433caba842d20c615721f0d2db08a62dba17dc6b927590b362bc936722da43ca009d31500262fe41668013262a0bec86c815102b60f842bb95c105f515ee37296068aef1da4a9685750aee1d5c5d445778a3649ac5f643e1a62a004c5ef42fb80264c545b3931500260d8c5de42cd802609fe96d9315181509ee3b495952679004e3b4801304f609fc86c83812a5a48fc04081570b4a2d945fe86b50e222ffc4d6960684ff004ca4b4119a2ee125a009d58f02ca267c13d827f00261da428d8b6316d612c408c8b5b2a2654240a8825d2c2a23b49eb877b16d219a48618b6c8233177c3ab904911da238c17c835b06b2054412e961480270dac1c083910a362d8c5b5897b12ee2d745ad84b10bbe1d5c82488ed11ea23dc458887f11c622a442594f722fe133c17d82fd07b60f843d8801310ea1f7408c81cf074e16dc2dd857b0aee037c24c82cd0f9d09fe4cf827b0c0226341b1827e931b18044cf827b2b1e1da4a9695c1247e15d42d290d902ae0544040851b132612c499e888f111a23bc44088a3099e16dc08a81bd076e04cc15c80950ef203443ab898c93271ad44d28bf12c0e2fcc388c669282d09feac7851b177212c43b48bc104fe544ca84815104ba585447693d70ef62efc33490c3178509fe4cb8bc11326563c28d8bb909621da45cf875704fe557c86187a70f522efc37286e70b4e4f5c068809529a909fe2ef86690eea582c476827f11c6528cb0a460186c609ec1c88381173e1d5c5e0939104222c1a13dd2db16de09ec229c3632c4109ee4cf961d2c3e12c496d876921b254b491f808102a2055c2ba85a50a7e223c448888911861ee435a8c19139a177c9f38c612c0e108413f827b183a4e0c30087110caa15cc1eb84891826114c37a9572ac434b6c5e2561fa5b6563c5fa561da5b62dbc96d836307022f12b0dc6df27b61c84903871e9b1f22d46c7526ba4d64cf2b0cc27918c1267e3b4960d2b0243641c0952d0102055c3d385a5133e2d82ae0c7692a5a16941c087a721b2055c0ac808125ea3f1c17f95332b823cb4b03850304ea0344a75801b03b61e34094955b0321267e35a899f0cd22f8ca0bd41711ae22c446293832c2f09fc630499f933e581c5f254cda99a318282ed05d0ef5585644688c50a7e31843d6c5750d6a1eb21fbc29f07ed584e06f8709054a454ab08c6712c15583e12e86b50d35583696d8be6a723177c9c88bb4ac171dd482ed05d270558263b086810f0d581e37390d52c0b548c068548f85fe523c6bf55458cda0b544929382a34f00b4aa24ca1810a469a64ec3451239326664c8c9d1941580e0a8818aa54f14649535601ac022a12432c865116d580660b851d254e2f4a9d6c2110cda4e0c9d69416abff14c495b55fd8e9650da971d2e30f3157ee9618b7085ef0bdc34d54a382a2528aafcc72b0a7d57de16a95f6a82f177c387827b0506505c63055f78cda) (q (ReplayFast.packedGroup 6 0x145c2b68b971bdd29968858b8a92ef321410483e1061a24e44bb852314e629945378a6706da19a48374977972225dc5c68b7916ea19a45c0430d990a0824186893897030db482a430d87c25474186955e94d729ec534c52b17911cb6396851f0a4629a2396cb810a5629aa1f0c0130ada428428b80130ada164c90d872d072a0e4c9ce83e0990b4384a864c458026545c0eb85d691270d6ca2a889306bd2ece3b6864892ef2e4435c8b8c9267004c2b692328beb144490b850a84132694104417b8bea055c0bd8207126625da5cbc3d722952e5632b866918212e1e3378669170d1a4e12e86929707056c2ae497785ee1762449c02326311a4e210869e8af702ec05c839a8aef55c4449446b869e0cf2229cb7707c315b417b85d10bb2165c941437399f2307213fc5df0d3108262bb877304fe1a4c1b982ff04110dce13f86930af6114c38183e1002615dc6228be317e212946f3857506e60be460d8c8509621dd448988ed11d6223496388e3209e14f41ed85dd21fa0ac42354373988a2fc425883731835114e0098453060e4312349c27f08460f842bb8693182e2f8c62286690eea23b48b992c68d2715dc13f87730d26004a2bdc0130ada4ab42bd442385fe4a1a1f0c0130ada4ab413f85770ee6114c4bb857b04120f845b8875316c22e0c5ad80130ada129496f904887c315ec2298b9508460f843a980130ada129498743e188a615ec5ca842309620f849cf83dd17b1108e5fb875308462c32104d1a700264df40ef856d25ea52741bd883b02ae0edc17282ed04ea088400d8023041255d409484a30322379c23e848509022e5c2284b9597d21d4c2118b0a8af7004c9be81df07022e4c1ac83b70e6a0b942bd8b77804609d24bbc27f08a6004c0ef8577172a445c4bb8c8916ed25de2299287222e004c0ef89771eba2ecc1868bae9ebb1d5c7ae830d0ef223b445894f717a93d762588c1f1eba2f624bbcbf312ee2fda88bd11716c14a1e8d3801303be4bd41bd83b7056609d4aad9281803604a49255117a50e2f925cac01318de09fa5c9c6f700252dde5c98b9512ef19a488b928106d6384a13fc30b127209fc5bb85772b0225dc009906316c615b4252951d0ea64c3e3bc92df896223b4033887f0aea45fc01295ae92ef0d8c2bb827f12ee54724c9c75311da240ca56877492ef1d4c3bc897711d925e615b839a84ff2ddc4d6827f2ae2004c4bc8992a5870e4490d4993a0c21cd44a48992a24f0e448614b77aabe2ddc2bb912728f20d8c3348b71222e0e7c9405287861a2fa2893cbc116ba0c345e34b77aabe4a1c5bb912712720d8c5b18c89896232225bbc577250e2edc5e0866916ee004ca0b86b5214d4a1e2bb815b04fe0d6c1b592872abd4a6e3b78648a50f4a6c9439478a5372f04943c669222e5472940c6b926624f0a936c6b90e1d15de1858576a18b077c2b6815b2b99325e2c993da992b0d143c34c8d97ca2e8c8628be899132db47ae8b5e98df0e0490d49db8b123ffa2bbcb7d1832543422989db00262f9c2bb84a518de12c45c48f5d18392e266468b8919120bec59a4c6f992e45b46378c9525ea0f7435c866b24d70974a6645778026114c0ef91a70ada379c2ba95cd02a22fd4258853f111e22042bb516d992e325461d86b922da122463793950cd6462e4589494a2db379c2ba95a118de240c458939496fb004c5bdc56d23cd2dde5bd8b7d2bd22dda870d32d0025276e009859324360e04983950d0ada14cc9d185d303ba276a5cbc013094a15b40ef85d5219e418439a90cd0136025484883f30d1600c4a888b96a19f055ca8b50638026056c831802328a9418e2b6815b25360d6c1af90d30b16163c98c4fc78ce62d0a7aec3dd0cd64e7a69ad5710026056ca2a90d300460344216858b1d1126b61ca815706b5267e1ee86732755264e25286970b2e034404a93e492930e4c37387a69167165c3d546978ada4a1c3d2469383be54f2300c3932a6a0d6217bc4a7093e034213fc0132ae215b40ad858d06b6515491d83930046434caf080d0839b15c42734013839a004c98a8bf880274c540e68c0704fe073498a94db00264c547e3860105fe09fc0e692db17da1a4c606857905ed1a4e0e6827f0c020bfc98a8fc70e824b6c1c0952d0aea4d5c0de85b717524a044524013802615c498a8fc70c020bfc18287410e8e09fc0e692db02b63ffcac7855d0aea25240908d3505ef264c6064013a62a180417c827f039a004c606869320c62fb45ef857909620bda349d31504fe07348319315039a09fc0098601181a3ffc2ba87530ef2159c0ad83071eb90bde3a98779295223b447588c511c6413c34b869305ed180698a899f1f8e114c13f81cd11660dec97a86012232082413a82b329b62fb460687530af21de447a88a924da16da459d31504fe0734a6d9315039a09fc7e3899f08a62fb43a784bb1166303496d89ac933f3f1c229801304fe073498a8c0d20c62fb42bc8753133e2f7a831c51b17bd3f1e0e695da8af70e0486c87a702ae15ea7aec8f5115216dc0de95cc839b0c2c0e64d8f856203ec8c54d358a2e50f4a724d15a1aa0ee267cc66b17ad27363859152929315c42758445031d24563b687490fbb17b448a41cd839a1f745fe486f82b60d6a3eec1cd16ca09fc3ee8753059a2c3a3eec1cd0fba1d3c25d886f1166) (ReplayFast.packedGroup 6 0x69c04080f1227146e606f91b8ac2b441c1244947810601fc1498946ac2303a42ec560d81060aec06855f188ce0f041fc52538fae494c4644f5f8d4e3d7aaf5c5e50d5957a636c8720abc31b6435655db891e57aaae6c5eb24f95706ae08340ab8f108435555c186d6263207fc27506b103e607f80f9099d56de47a94c6ab571ad424854218c3e50828b8c52522e243fa8b5c51b22d512de2bc84b6ab4307140a75595841a423a997d32f0eed561e0a28db2ab07374c30f8e04a6cb4d943ba557985fe49e2abac8b1118a4b9cab9cc61041a55c612e8294aab71b64957554785d21c82a9ec745068154ee16383b2a83717744818905120e22c445587b9283554d693e826d25fd0fde35d8755276a178434d95192a4211a431281f507ed545e33b958687ef037c1fb42918eb20a42044c03701114896152922494270514509519d8ec6545a813c575204d299604f8a649707159c5c149238372248a06bc0d723394cb62b0932ca14315a485049e780b6279a6cbc7611b2d278603c89e0aa670b9c17080d0aa4b1d7c3d282c52655545e29987848deb1d9c37a87a6aa234f6c36f90c30cfa481c3905505ac36430aa7dc5990ba953d6078915ea9cb1e9c15f860106ba043c0b154db83c20e2a942c6e52509535615c934287170e2c1c480d0a95b07841db5195a32a1c7a47fc8ff278543ce2bc90f2a9534bd41bd828b076d528e0499462a92b01fc0428458a8f30204042855ca0c738948318e48a8e304fc288945ba17a143aa29c4690a7627b27aecc851eb92806040807f016a02fc500520d8102020c05f80c1241a55e2a1ec5e707d218326bec1451af950663a2873d0675505e3208748a7cf077c9254c278ede193208fd543023d2df66138b7c823f15c408f8032a7cb17a410d860ea7af02eca3053d3832206340819320a78b00cc0ac954ea75b13141ea539b8ee256da9cacbdd22fe2faa9c8c1ab25ad4d6ead59498a6af1b749078722a67b1b74356532d8b1204b28b6cda5283235827e6c3e9097e13aa7e5c6d70d593dee3b693c49ee30204041835e9d333f2c74c8f709ee702148b64ea18b52208c74dc1b906b53a367468fcd1d420a047bd4e8d9d1a09e41428e9a9d1b3a3413e8f72a61f321494352df816a03041774b538cf6198c5a9528789864f4a941d17d0ab547be06791eea4bb14d49dd520f85660ae43564cf98bca183c67c920980aa183259dcb3b0a36147c63a8665165944be065912ea3df02f41775115807644528edc74503fa571a8d3c02d24b945ce1bd834aa2db0f1401951698ea645a2885d10b1ad91b4636888451085452e09b80070f95445e174829aa217361c870c1451b5d409e2349026986f52741a54c27986e149461350d38582091a862c2c50e011fe607d920f0ff247ba85ec48108093fb60728feca0df10c42285063881638c2614cfef20121e4c806411f823e0564aae4c27984e30a428d8c32967f2cd459f8519168d414e3b78c850e912cde6418665166d401e1e1940a988b31146de4fed99121c8a624cc49200513de27784f721313d763b893c499f3179435891870c1d32161808c8499e30c843a44ca1819a101264dc4ff191b13cc3a44c89817602f43804c45988a37c2642c3030065317e161824698ab315454a852918c93156291851b1531313e3a9905289231d4c2484a6d94da54ea625d4711781312680387931fd931161278dd298731d941a24b978ee2131c1818748971715c42608033023e139a5c4c66316112e1e2ba8422970b027c9cc4b818ee21d1c19c4b7da3b630e25bbcb77189e315428c8c5e96ef312428f851b18952dd60298128820b0414083874894e719fc9d444a7894e37c2536c1ad031529962b9845894070d3c19c4a0183d60622499c23321792276085851091272d1c1198c9a911f1d3437b45778eee45bcac144a784a6374a24fc5192039114e5e28c1d05aa2c62211ccf113f50f863cf8748861b1d34a1b430b86fa482217dc15706b905ee04982e7052d008e1048517002615b401181df1266176425284230412008c499817b05f62f4c28f8be285f7004c2b6851703be174c2c985750bb21294244893305f619bc28f8c8c85f7004c2b6851703be174c2c990cf0aea176424f84a726fa0bec18583b706b20acc5bb91b285f712941be82fb05ee19a450042fb86d60df4a258a0305ed05ee104817b12662f4c5f1817d8a422a120bdc0130ada082428b802303be174c2c985d9094a433c2ba849f094e24cc5be830b0026276c4498be702a245b42588b890a7e223c44493951839008e1048517002615b418682ff2ae2114c0bd84a50bb217444bb817d06be51541378023113905ee1048517061a0bec3a782ff2ae2004c2b6938b09761dc488c812109ca4d6ca1e857707ca05ea17dc2fb12710e7e1cf905485f7082417d958114c614845af42fb84120c3428b83e106c62f1c58382fb1785114e17f801302b6114c869835f28aa0d6c24f80232a09114e0ad835f28aa31141378d34885710ac84643e185fe55c400995090722500c4d682bf08a50c361048517002615b418684a520c217642e8873b03ae418c1f092d702fa25de22b842ba4b210ac84b43e18026418439d906303ae077439a84a51292165c650889302fa4232186c209002632141f08977061a29945398b850a5629b2539c753170e))) (q (ReplayFast.packedGroup 6 0x27fcaa584252d7a030c06080bf00fe020c040865307360d7c86288970e8237ac51e86b30f0e0eac4b4890104a6250c6a48d9302d2368a4ffc0c10052194c12289658106020436a835e92af01fc041896512ae351413c8d4892af09f41408dba912f030421296bd01861c04014824d2d96187435946d58e82281a2fcce570bf2398a212d16108490d86041808107220d82212c4250b0f020c040920a884b3a044ab86532d921094359861d147a1b542c387848dab0304061808301021b52359c0c10186020c04086b30dab1c048a096c68d670304014824d010a376404080832cee378c30c8a3522821aca212c0c10052093404280830f22109444b8dcf1bb259dc6f184670782186415586d5145a28d4466921310ae28e433583fa912f194c30e8a3d285a161e30e8a2d010a00ac00b80830a6227fc1f9840b0cd637a47108e2b054e119c1e086951a351096212861d145a27fc3398968884b0304014824d017e009c21281431af510960608029049a1e4421293f91bbd10960408d91033a02146ec83c108ce14ec2c3889710d21092b64c7411ee15b1e04280830d6159de6e786951bc53a0604180811d02020c04091412a96030401486530c9a59dc7b851418e8a0d7a6f2c05f01b245026dcc85707f5351e06180bf233a16a24b2cd471b720a146f249578ca625944ab53f98f46552a4b2c76d018200a47b8874505fe4fe24abd6c912ca196c32c895692cb030400b80292d8e2592b65ce370c36375ab64c9690182005c01496c7848e375c12882251b8537aeb5e80831bd602147168e370d2a29042688a3489c715bc1f584e3256949a693493ccad8b19bcb3456c3851a0adc1af81b101a14b4e22d845707ae108496956c1ad7e09a4abb56bf80660584aa756bd810602148fa542b87e250aab5dc5e904364ad2b5cc3570e915ade9af82150d595ac623f91e2ad4710bc35556978e9a1d2c347557d961e2fe41088b64a7cf010c8e482969a4308445b04d038e9e2f72265d6b10996148c295874f1791132e0a5874b0e9e3484abe81150e961d3c68184cb17cd3486b5196969a071d2c9f3834f1a42340c66381dd00e54f9e0ef93e7008632f2b58d6b10e962a22b5ac055044a5ace01883f2ad631d3cb57ca7b2d5b147c53c56ab8f1a077c0c55605aa665812b54c36b268d5a9e0ef85d2ad4b09b497a56a38e96148c08b8ad4ad430a8411c569f812e0a6a99ec73726795a7639d8f70ad374a1485354158b4a48a2633cc73282a319ab4cc0cd08ee4242b4bc74b0e9e2f9ab4ac78d2d27021422b5691a9aa1c7ab47c6e329e95a363718720ad17100c286511f81be447ab44c76f06815a1e2f586acad0b15bc8f355e58eba5792b40c6d92d021c7ab41c68322365a06b358720acff58b469f8720a667178435b865d266559f60d681a726d559ee1ab8f612a5d59e616388c28a9f0f442a7843a865f0cbc0a15677865a0912b3ac6e91a9559ce07481e49b2f365ca7956718ade0fac2724f5d9eba00caa88c6df0cfa544438f54d5890a5352b37c6e929e53a2621a8e88acdb1da42d387a89d37121423e924c9b9706cc74d4b8d8aca155a4adc95b1b952bf657e82d51719074e2d881d2acd753cc90390e493f715e44fd52b78ac215b40b150ab89764adc2728053215559a6a7b851f24d1599e9c585690a5e014c272565f8d721a6a2aac55506bd3f2e3ab937e9d0b09b41ae83590e8a043c86886b0995317ac7e54805acbe32a474242139016201410956658206041c2ac522d894a48b2b31c6d72499598604182bf29e9597e0b88e8484770ab411d565d833203743ea55f98b921bec24287a8911715e4827888b2bf21e52b2cc38b0f513ca62e880f10ba53ade7358eb702d23afa742ce8502ce39ea654c16d1e512d5e5a48ca9169a2d5c32a8b50acaf08446054b4ba65e1c525a4d6572cb22d2c32e8b48acb72ea41088b5aacb3195c3348b4eacaf19943388677194532a6b2b8ca90cc23292b2bc65b0cda32b205bc039050a02dc06b53a5a74a0342b2ac2c50df9594e8d38122aca3371c0a48d788653092c1238329220d593e016812281fb03f409b564d820a048ab25c5692465200e401887b092d59261008631048d591e29b8162ac8b014c09156438ee61a3ab20c2ad0f9535f66be8d5ea23f0a9488f9224ac7f051472f512180f60a7c13c912090a321443e44af1808e18341124adf95e2294c0e78ade95cf2bac574857915cd58f607684ad008611cc22c5067836e419a8f5c0dd23d52b6656c8ab704662bc215dc20105760912b1dd615049604340658142ac730114094563781d207aa931d26307f6002c0088228ac6b12ec28756338d76509433082d511b558c615c91ab0a2547fe20691fe9a3718641ff8d1b0d9d58be21a925a8d831b042be8794ac5b0b0c12551ad8eaa46b2b15c45f093158a608b84d4ac4f17b4200864ca5f34be426a56258e8e1d04287553b8d72462c9c15521a0aa54841b5953aac4717ac3245573a8d21b6c35555179182241a8a8c4c70a2120861ae83b7034e53d21fbd42522a2423a12fc6b90ea617848b790550846545c47688f3034a231446087b90c46017c1fb41f783ee208412f549b81be118c89048c38bbe22d446195730bf91a66a4d8698ac4301547b9406380c6553c0848032ac3f187c30d8ff8ac3b09c41328012a273) (q (ReplayFast.packedGroup 6 0x226c13b8e5b0d9e0d54348835128a9366672885091cd9364e43a91b89b230a9438480df08c2017c2078d911b26489412982551a7a397c72c8e57239644cc72a8e6103323664982800b235136666c88d93244a095472b8d3d1cbe472c72a82531cb244cc73081990e12037c15282dd04ee118402f885b10ae226c3e791e500f61a4441d8e5a9b27364c12982551a7a397c72c8e57239644cc72a83a31cc1364e6c882a50e12037c4fa4d91881e1184417887b237101ae00e806a9b0b007c38287071cd2397415b88be9b07187c1de846f07fd07ce0f993249aa74ff48cb931c8c5b18b49b84d499c4a101c71f4c5598aa2a8eac5852b0a4a2a8a402c8051d6913ee27d84f10e91141e2808507220d30fe8248c3e9a8f351c14082791ced351e739827d1e19015e22d80570ae6049a6a2c1410ee2143a68dca63157e045c5b04cdf8ae6114263bc4610b66103424e4c75803a1012638c597245131b629a8d2298d7012c0954c6990d2109a596c0530255275e3a589d6952f1d2c3a78a9696572cac28d8b2c98cb06a48aa4c518e96490a591c74b069e33a2575c1b1022512668bb849895630d3c95d4a9585d22a54550c74b251d2a763a58a99868e349a54bc4a50a692a5617591ba94bf1d8436b9622801f44dc4f3800f07f1261e7078dd304a236f2473c35f03620d62464d43b1b6516fe66f8ad689af476c110424da2b213da098c0110e9616fc3c785650ec604c439088e70f0a13bc27c89c509ae093464a4131849a04c4008874b0b7e1d8c3c2878f09f213bc3c3847700061c6c2b2843f1a8e16a4b3186ab240e032c4648986945b09446e649dd945a2772527cd9f149309446d0424d826200443a587630f1e1e1c23b800314921c841d4824d087e1aac3a28dca94931d2c2df878f0e36159451c4a3d8e8a1a941af4a39a0d227141db4a35841a124a516ca2d039e07145584a2d9646070c55b49dd94be29740e48a48930f1d141a0834492b716a421280d091cf1e143c386dd0dae13bc464c74b06511fa66af8d7104a6357227bc95b0fd213dc6dd87e992b609541288dd089ef094c6db4411a41e1b74390401191ca1044008424daa964352008c517002215d4298824d026213dc63b8c6b18e22a8496d8aeb0b7b045c88190ed26f513de38f86d70d6a13dc2de8a9918ea31b43ac84b10f2a240c43f84cf022e4b6c57445bd8e3e1b5c35a85bd153a2a5c3ac84b10f2a240c484887f111a22a4267853f0b6e059c96d8a4e8b7b16f43ca875917a116f648488a922064b6c56244f798d2319454a87590f2a2424454910325b62b92126c24d218d135ea9e8286849b0934208c5bd23cd093638f91850e4e0f5c28b80110dae1ad42ba81311f8a1d8c8ae89c5036e14c4126841109ee2f643ca84d7179113de27b8c7718d631c4641917f0eba21fc61a88a3145616dc0e78c5089ef1d643ad94311859135e481887f22fe2f2a208ca9d152a2a8454b87590f2a4b848bf40118e4e277491e871f0dae28e44c388c9037213dc26b840f1c2e1c9c8c2841113ba06cc6cd8531049a376c30e82ad061e4ff43f387e9102221744db823d1bda004435383ff08ce38e2464c71f0dae28e44c384f709ae103c393841113ba1b6c8c281310d2214c41268ddb0c3a46742d4853726a610d471c44f789ee28e44c388c9081e3612464cd8b09ef1c9c51c898709f2104226bc0030e3e1b6c8c287271472261c20889dd146a4d0c6d981310e96135c70e920503720bac17680e50af614c46a9830909ee014c9298d7089af1c7c36b8a39130e27743938411230a23241878de109ae383a464ce0f0e4e1c7c36b8a39130e104400186db230a277451a93431c8636cc0cb80dd08c2017c098874b09ae378415688e71b3a06cc29880d1236203946a984f700ee014c3e78d710fc623224eeca39130e28b44ee441191c203ac83d8049147a1044205840f203928f651e9021081240ea51ec407081a409251cc4f50a0e1e124c3c987145a38d227bca3924f613dc10f4a3987e60f1484687df0b5128d600b802b2d7a14c41f944d78e96093426b8328945b46f439349878e4e46f44c34a07882a40aa4c3c0030e3e1b6c8c28727003e4d0c36b813111c238bc6d584151c3e479c06e84dd0b7a110c1268e2d1bae117c2b285a9138a06dc0d98e151b06239c6cc424da6ba49ec4c3824d13ff006cb5949878e961d943c382471442006c8fc4131a85a1ef436c968129e61c7c2ba85c30261253e25d918e803f007c4a7898692d312c408b84ce929f25a44808969003e1dcc03f8027002e02049c2891f127a048c4d88529014e253c4da89c90a69253e00f8671129d029e0538eb6939315bc1f5949492d3007c4b48987939219dc4a74969817e02d49c281eb03ca4e347b880130e8a5b1a00fc01f13a1109606180bf010a0204941401f884a00ac01380170052502c3b086530f0e007c2c38344803f00ac00f80b5004e005c01480810ca64ea483d88e52a9e14c41d583a9025224049c79379043e253c4b2cd5b04aa357a4abc7610f09250e140827d1d95225e3a087450c8d1ace90186ae884b161c32984250186030405f801f016a4e944b24425884a458404180810ca61accaa5838106be0ea444b87410f0e28f2359c9d12d92194c64a4425a2c2552c9c784250702005c0148653043e255c64e8986884b) (ReplayFast.packedGroup 6 0x47940058e81027131de230819702921034739800b001d18468de8e5d1d6a456473491e5105a39541fc8e51032e016c23287090c2239946c88e6b0292450463b4d919cca45647348d931cb237ac6c84e73829210348904611a2b239a423291bd1cba3ad48f283f91ca2397c3088e591ce601ec03e80791cb6399c729800da5aa185c00683551cc139ce1fc8e511ce639b440892429ce7456473491e508ca0fe4728805b237a397475a882d1caa065c38494908c23336c31b913f144218441e7939b04910fe61fc9156960311fc15c913687f339cc44d807119b60fe47328e5f2376050c85a80bd0a0a0c8400e863287f30fe45804859905a39542d885b31e1a39b21fcc3bd080e118472f882d1caa226c0388143224a0c2473083f910b220fc9285121832e04e26f4c461080e471a6c9c461237a503489e8e5d1cc6215c2038d929b2339946c88e6f224239646f4861f1cae503c406882b244a0e748bc8e5ea243364473791211056215c89ec4612376503485a80bb1cc6006c20383bd048e185c1fd51218e1220b472a922511d20e747308e5f0646467a75bc82d1caa118423f84851cce39b475b8e810b6238e47375073817a465a70bd1251cbd37b696a922b079e1aaa678c5e50c2513fe0a184f309fe33c26e7c3c312152bfe44d80710286142418491a31cd90abe07982ae93cf39bc8de8d911cb927861608e170489248608781110c89226e69e801921692046416806b029239523cec07104a61e7472e46458c7a19143a447e78c76505a3ced1371a791c163d2873d0d551846018801b080a02f483945f98336216a2a7c2b9250a034417a8485279101b62418071057244dc00b806c893b0a8406d819703e208e44078811109e13d4736846327f616c470a807d1cb6399c35390ad0a6e160a11dd1e500ba20b472a86170c3a39bc3c1940d0d1a398c381823b080e39b44aa885a855f0ae48af423b905a395475b8e6708fa0214038823b1cba03ac8d787191cb2187c738423b8c2e08ec8ad8e57049e39648dd90b50176458211dc82d1caa37b40588eb5058e1c0c30b882d1caa3adc733846123ca017c0308cdb041a0abc11d8e5b093a39c430f935f1cb1127605d847d0d4e32242a7879d040e0a6c13a42af88fa021423091e500be01c406882af1cb2187c7389205057e398472d83a322410abe038960d0586396c738807b04f2584a11dc07b04f2454a09cc9e707f102c68ad8e5680d702c41e583c308aa01ac058c481105a395485e84f50a1239ac72880b11cb2190c31b8e711cde007c11e8139047639a209cc465027108f6038829d054a08f211dce6f003e018403880ed222244f4b0691af0c2217e457f4139832e016c8f285b30e0a10648a0849c816312042848e510a0242f430b8cdb027239a405891e5047639bc31786331ce20abc4f0800d1ca60d4c730423b816204e47348481105a3954038801f036208ec14e82a1047b44dc72e423ba17a185c2848e51032e08ec73091e51c2a278444d40b1827239a44168e550a1239440cb84f5217a185c05884651ce2242c73781b1047a0c2472f88e5069508ee1878921047506c612882531cae472472e4139905a395424085091ca2065c85e861700c201c407681b11ce2242c6e78e6f1cc2007c18780d102720afc3f38e5b102226da0d8c82d1caa39440cb914b0361490e27a8e6aa3cb03748f251fd880e47f2905d059095947e638d84aca3e7036c8f2ce55105a34f2038c0711a79465e8dd8d3ca31f11bc2388e6509ea39b2213c0ef23990efe22f83bf084d458600d8246a2af4564734423da3e604e209dc2c51216120c01580d0801b068402d830f02761f3c8ab880d001a08f209dc007001204ea3f2c23d0fca4ff284ec709291541ce83d8d3ca0cb065c0cc8e510666398242dc46320e506c615780ed10b6399423a81b122c2185c0f9c06b20c906c6030880b101e207484e8139026e0c3c98b8e61010244f40d893191cae034472d82b703e639728b0d40f1b9b44f472b485b855e187c42d934f1b063734733485b90b2216c84e8811026e003411c514b81da41ec0238e57049e39ca8a0c87510e21f8c8a5513f8c6e4c0c202513780c203ac068513383320a8c3e55069878e4c4a765c0df080e017c22f807d10ea1f3cb158eb50e1639ba75bce811d6d37b60cb8dec9d6f03740de83c100be117c03e8061237a397475a8eb710d621d43e781990336065c0ca8e611cda39447298ecb18ee3c3627c8e6a9d97020422f87030e1239c4902930b0d2210a429b94bf2496271275bc8572be13ad614e829f05420a9472d8e592c9239c2740c4071603503473142038402080c1ac406983f2395c283806895ff396c72b8e5d052609e457f450799b6081410184fb0402083405e80e901da03ac72e82930a0d2bfe12a8b008a0f080472d82791cd639a472a85b30062336c20285070c6e175c737825515fd1be60d586f89ce746f472e4e3981be1c2c24e4e2d84f2093c16d4e2188de0ff270bc3231cbd385603d913e9bdb13e47284deb849e395c6f4d15b1a79376606d819b0451373e0dc847700c203b498c82c50f464814042801f1cde1c5c9014dcd887a398a6cdc3551cb6193c40988450d9e1a4434a8e670aa642b2114c7070c36094c114807b00f2226e72d83551ca508a6150805d04521f4c8a981ef03ea)))) (q (q (ReplayFast.packedGroup 6 0x8f607380a084771d1439e8338846f0b149a24229824e45b20f9d061229d072e0e58fcf05023df20e5c28504fa3dd20d8c0dd244104e60278f728163172437f847f0d6101ce03f809b278901c6217924c80d70a2c178406983f241a2030c5b10b09003e14f80728017002c69e400da20e091a005c06b0c2e002c00680b11cb900368ab800b00d6185c0068e6500d239c40078e6f003e01840388461081e1c2c0e582c301a211fc75b8e6710ea0f046dc400b80d6185c0068e6500d239c40078e6f003e20b472a80611136336c05d80eb01da39747348461081e04e472c86410016095472b8e5f008e36040fc831f20ca00cc3f3906907760f4473183fb1cce215c765400b80d6003c73780eb1cba03b4734800d1cca103c23086170016394442c81b08017003c73780eb1cba03b4734800d1cca103c230806b0c2e002c0d8ce3910ea215c1fe400b80d601a473881391cb218ec0768e6901d639740698617001a39940078e6f105a395466d85ab0b6239b4005829f0546396c73082bb138a0cb4943400b832e103c230805f0362214c3e5800b07f506c63858827074a0b7a09cc00d1cca003c73780ed1cd2103c23080eb1cba034c05e80bb00d6185c00f882d1caa1e7415081f3027101ae0068e65001e39bc00f882d1caa01ac72c861d036202ec05e80d301d603b43ce8e5d1cd204e41508461081e07ce42c8a4324c506c60068e65001e39bc0358e590c3a01a4738801f105a395403080710362072c72e82af05722c0473480d11cce11842078485078239b41fd907511e1072e72c800f1cde007c0308071039641cc06841cb801e39bc129800d1cca18740348e71105a395415f82c51cb63984327880911d106c60068e65001e39bc0358e590c3a02c472e870b22ad02c60068e6500d239c40078e6f003e20b472a806100e20abc15c8b011cd2034473391e508c2103c24283c11cda0fec2d8907680db21d424b406b80d239c44168e55058658b49af8c5f26aa419472d801b1cae41ec03d800d1cca017c0078e6f01a603ac0768e5d1cd20a7c13c825508c22732006c0691ce201ac006915b1cae01b472c850718bd01b60078e6f00d239c40368e5d00d603b4734870b22b6395c12a882d1caa02c443c87b511d2398443a880d001a47cc2418cdb054207c471682df05b608dc72d839d04ee0c24796857b080a0d44ade40b1801a003c73780691ce201b472e806b01da39a438591f3090602c4202400d801e39bc0348e7100da397403580ed1cd21c2c8f9801f00c2226c30b86431cb20a84129800d105620bc406887b047207bc0f88e57008e00cc058c3c30796398c73384152c5500360588e5b00d239c40368e5d001e39bc3218e5904a60a8430b806b01da39a438591f3105a395411d82db1ca209dc0d88e57093a003473541b1808e461a058c0691ce201b472e800f1cde190c72c82530542185c03580ed1cd21c2c8f9864f101a20ac71680b080d701a4738806d1cba120c0078e6f003e20b472a806100e2034414e82c3057e0b1472c8e5b1cc2094c0fa806b0c2e08e4406882b05b23732035c82d1caa01a473882c51cc2066415f8e5b00f601b472e800f1cde0b0c72c825300ba0a748f981f31cd21c2c474882b104e20343e5912308c60c3c6cc4069801e39bc03486170c36186472c8e650362395c9aa80bb00d506c60078e6f00d21864732861b1cb2185c0d880bb0a0e091a0d8c00f1cde01a430b86191cca186c0358e5880e709e416d406ba0f64c0c63a4069a2ae01a4732800f13cd01a6034847b08ea02f4039845480d3003c737801f00c2226c034806b1cba094c12a8e591cae011c0fc803307860f3c578406b80d2003c737801f00e203ac8d781b11cb101a60078e6f003e01c40358e5900d2397407591ae80d301ac72c8069105a39544f08e6103320e8c8ac8e6908ca003c7378707058e1ad4734872512de25ac88f406b801e39bc00f823d105a39540358e6d033608a473082611cba47cc38381cb11d109860358e6d045239843c9882d1caa066c238800f1cde007c11e806100e203ac8d98e5b0c9e3854407881323ca213c4228e690da61c0c25685ab0b0908a6238800f1cde007c4168e5500e2376472e82b7226d01ae0078e6f003e08f44168e5500e201ac0578199032a39847298d851b3501ae0078e6f003e08f44168e5500d639748f98707039623a411d8e611ca208a48c788111cd5072e02e800f1cde007c030889b1056209c40692610472503c73381ef1cae0f2c023803280d7003c737801f047a018403880eb236644dc72d82b70c9e3984407883f00d60c3c57f8e5080d7193c407883f06ea0de4327880b103a07d44168e5504c21b1c70a81cb00d508ee4168e55113623a470b8e6082730a84230840f0c3a38e443a8857101a47da006c00d105a39540cb82a100ba003c737870b23e6106442d88111cd9003603e8e6700f2394c03d8e5b015a0a848f9800c801f1844738800f1cca242c00e90b4801f184473891bd1cba3ad48ac8e6923ca20b472a83f91ca2065c02d846118ee39ac007963f281a456c7318e57080e04e43e78857227a37a472c824f047504e603d89551cb6093c72c863126bd003e4168e5507f239448ac8e6923ca46f472e8eb508c2065c09c8e81001d04e68de8e5d1d6a0fe472891591cd211844168e55032e) (q (ReplayFast.packedGroup 6 0x1984607478b82fa0e7449c86532aa630643c58c390f0924e60be8c1707f6306c49c8c190ea61ddc47987b9010e1c540be8ecb182d24e61ce8b7b27111eae3d58bd290a30e141c182f68ff727f458a45818976314a043cf0b0912021c0bcc56b0ba1021e542848902fa305c1fd8c1b0a2e15ac2ea81bd0a6630645e987530b0223b43fd887f010e2b440ef8bc106c62dac4ed88511219021e08b84cf21d613542578bf107ae156422d8151010e05e2428c3d71e190fee2b583fa8f5719e458a43fb87f61eac2998c188f570fec28b817d182e1eac24485d52436429c85082c517c624e46d08851181e2214adb4939937a2704a6d93e92711214623f924717e256bc8bf47ab8f564c1c5d647ab82fa305c1fd8517214e1ad482488f30f72554c38643fb8ad61744244817d07f627044de856b1e52174c2e890a7094711e411b43fb982e4cac3d487ab18ee30643a886b507f621420eec80f0f06252a0ebd5fd17e105f6a588c1902fa24e44d284a282fb05f44bb856b137a270478b81dd03ae4a149454f17a962128c60c4939983605f4948851717c62f4c2519315180e19bc1ee93c311da21fc8bf89db17e1128e9c484a312722f4a251cf171e5a2b441b384a316d53cb64e089bd02fa15ac4bb93ed03b25a6a78bc17d03be25da0e3c1c70bf53b2e16a8b1489473c2c0be802509460ba454a86f72711128e7658c1b02fa128c9e188ed10fe15ac252845120b60f5c2ab8f0da2fe2fc2251c9bd1382194c393872117a612ac251866301a21b8c6074ecb9d963c2eb258be29d97306c3a98ecb03ae069c568932d150a52245f84ecb82fa25de2b594a682fb12940be49398a562a120c1c523150905f62c8859502fa1c8c4de89c121aa060a0bec17d183215d435a856b1272145c2c98491183524e635a817d183215d44de89c10bb239b432985930846306a0c1d1b1127105f62c485910ec64674299868102fa2f8c2b495ff0976546c83584a512ee14442ec8183215505f68ce8683180e1a046078b150ca62f4c2c98c1b0b122fc42ca85910aea26f44e084b107ba05f435a8a850a42133444188b510c64eac20f8b6b0912532a0bec3dd0eb24bac0be84cc9d6f025c2154eb586ca2b421e4c3c917c53a8e2c98c1a99672dac1b3801315a132c633f8a2a995b07fc3039256802300448ca4cab995632b43628cb099571ae435d8caa995f32bc65a86b719653a7623c91f88427093c0f882850072084a747c76d0a213a062f086c50c4939d60cd819911fd226e168889a9ce71e3c226829a9ce31ae48c593cc9cdf1ac435582bf0dfd39b6b4887269cd715bc2724d9389c236626a3cd931a8e39d21e4c74f0ee212ec297933b2cce139410383c898a7174462985d29cd303bc0f54e678a2204042fa4e658d765094a8b86249cc7092c16083589cc31984af34e5f84e6082a72ec3810dd2439272dc6830c1d08561a182ff06f6085272cc33b067a0b040064e5785aa3f6a72ac20d22c5394e2bc91029ca30e046cdcd9b2a5938e62ce952c9c5b167470bc4c32551385645595e490a34cbc38643e380760f8c428808a9bd7176c39493970d5937a614e87432c5d377e11d86489bb308848c882249b9b40a4358457d9bb21d3c6e682c503721e8c2be818d0322040c0408ddf10462dd422c4ddf8e9a1d3c17b8d9908b537662be878e9b9b15f40c8857d231a1e3a0e8c19703a115f62b3856d1389122e292848b0afa4902130c5e5053a33c48bd81fb009a0a3c1304db9871659b49424db18c6258b26d0c7670b2e1bce37987a49b370ed41d994d50f4d366602994df07e5364e0438d471e160a1478b4d91810e09f474c4d85959e2f8408b8a829a7b116c2b2843b08a9336e35c8c60991b1b646a54c778ece1ea2234c46926452c06028804d031d2bfe083942895e3443c86283589493040c0b14a438206069c0b14a2d8db248fa4f3c57925d127862bc93590a7d222e2bc888b21e127363588445053125be21a921292d71a04a8249558be60a72492c66920a923a66cf8da3049e36820aac03b01aa05a498f8154913719b435d89251a8121e6136829890b74adc3c748598d064b3c02a921490a7393c5168de2909f213c4298d9f1b9216c46e24853949209446ef85b11bb5213e7218db30b623932413cbed161a2d8c6a08bee903b0e04af148138db21e9a084d49d25ea0dec084935f0681204636b95cc901f0ba4393480b8dba47ea404c3ed018d17b62f684010c8d1efe39584ce8f6b0e1c90d479d90765a22383c02f003a048a369c11715951b1e5f2811715a5193e5ed811715911906042847d2681072e0e58ea31d1e09e474e46118e7e1d1c19d442798be1ab21fec76f06760ff421394be87fb1dbc19c862b09864a1c986969707fa161617483b2884f1dbc10a83390c56446421345079c8e392c3c98e18893b35247184427876a077c0bf957b0a6a348c3c743fda57604fc88c821501021dc41fe8241048618c431b83b5076603bc21387bf0f1e1ce497a948f267e3a6c21b925d03be52fa1fec68b042b1d2c3b28a2b21f653bc19d83b3042a32321fdcc0f0cba305a034c06500d10fe61538e1487a336c46d243bb897659c21d2c6b70cbe1c321bcc2bb17650cb61eb842114c90b7e1b58c4e85b75a1c14a86b527610b6613686b0853b10d43584261814202ec07390c704e9) (ReplayFast.packedGroup 6 0x12545f88cb300ce2ff404f89a528ea2f8a24ac1832b1e2b421b4c3fd1832306c3a9806717fa152460b93c311d6413c36088f51152122c0c18ad1073a26ec4df80131ffe09dc5f8857913f616d42db86c3092a39d41b487d287fb191c0c1c18318361da40338bfd137a270465983812a5a59b42ba859d0b4a54cc5f883b7037a16dc54288a310fe25a4521435786ae1f34aa141838a92305c49c86bb181e060c2a483fd1832337463e43fd8a92305c49c806717fa171463e8bd3114a123c430841d0f160fd4a4f8be283071e442ba848b030630643ad8bad14560d0c17f837b07fa527249cc06717fa152460b8c7d1272229a2e2c5490b89337645288ef2aa64f0a63ec06717fa2a140e28549182e301e79885ba96d71a0c5154b158dbe352a2a4cbd30a92290e91a8be2947315e46fe48ff85d2376488b454980ce32cc5fe88170a9230645428b1511fe301c341880f091228e445188a510fe1fb45218ad1038a045c0a74a438d0657f45f8917f07ae43343064a3980ce32cc5fe85bb0b6a06f40e2927f15a257f45f885790702306a47fc067196619cc1ee93bf10be107c244880f0d02303c2ee85fb116e221426a917f022e2fc4afe8ad08a93205c2a48c070cde4efca374549902e26f44e0854911da43fc607951118362c5433d93c28a93205c43f888d147223fc2a48c1a9473223443f8817246a2f8c9df8c070e9a23fc60d87690f1e41842b28ad117e214fea9684b121d615d40b7853e91ff1d340338bfd262a2b443c7856517e24d9c0b790ea902f019c5fe852715091fee2bc8bf1073a3ffc9c444d18ec21344a1192c1058636022a4c9bd1382194c3319505181d122e2ba8c1b0ea6060a0ebcf670f063d4a0c1ca850916060c0338bfd1836075c2a482e92a8e203c35a848914721e54465890917c622a428e85b48a93019c65941d78306019c5fe8bc1039e122c0eb8c070a924b4428b853117c60c6445287ed029e045c323d2db15a115265e0806717fa073c60d8c19069e14a48b5898d17c60dac66e84bb0ee20bfc6bf930d26be0d620ebcbc1162a306c0338bfd03ae30641a786710a5223fca25900b1a4e0dac66e84f92832191a0ebc06717fa073c3b1878517a6145c2988be307ba0c6497c88a3022e21fc568917f03ad122e0c1806717fa306c329848b181e1fec60c874b0ec61a0c5e98c07162a290c1b58a850a4e205c5b58bc1039e0bfc3c7835b06b2372c2a4935f0b520d0405e940709f246ec6d74b6b80ce0d0c2c28cb2902f019c5fe8bd30a4e0dac2ee874b175a33741198bc118fa2dac93f82e9037a16dc452881711560964af2820d0d6a39cc93b4a439836060c24587fb18321d2c3cc89091152290c5424c539ec21442521cbd300ce2ff4293910320f11fee3fd8bd28b7349dc93f84890b7123fe3b98c1b1782512c1b58cdd0ee20bfc1ac935f069e35fa3fdcc0f00ce2ff48b8806717fa1dcc345931515a20714542448b8ca61c0c0338bfd137626fc30b868117a6306429293c311ea22a447f89130562490424585b727e259720c1c7fb180e060c60c8c1700ce52e45fe46478eda306460d8bc10846512c35a8cdd0c8e140417f87488307305c0338bfd1836060c60793cb0d76241c49cc7b9162a03245e94319839e14742db41838ec619fc0c184f50f09060e2f1867f28460c6416181828ff7305c3fd866d16291fee60b87fb17c624e45e941c1838223ea49cc06717fa123c25d8839183214c454285270b6a2294430841f07ae39aa428c24104151fee033960117f91eae8b691bd0771019e03394b1183117163d58c168b831aeca0d93ca8b030cec043d4bf06b5019e04380671d4505f6998877680cf05f460b955100cd0f262b690da8307121437e4067810e15d4a25836b22de1e440c18bc119ba3ad417f80870aea26f44e0856d06b60d640ad815917e2019c25883c8830705f460b80870aea45bc47987b911da223443f944b06d6060c2b681df1c261c5424485d90a2e16042978be28b0315b4043857509ce16245f844e7896243ac29f81152c05060e043857528960dac8b789bd13822b441b38b6b0ff617042e281ad0b020ecca99858b17e2139c0c18be28ff745bc568836716d6021c2ba944b06d626f44e083b72c962f8c0c18bf10b16163ca99418391da223443f84b10a7e05bc0c190ea8b032b441b38b6b0ee6021c4de89c10b8217140d681e106964bd413280d119de162c273c9bd0976139c27287071486014caa743fb8bc64ad2043cb15010e05f460b83fb1836314c2c08517127230649e188f30f721c5416387fb178256d45b5856b20b21d3c42881df1d952146568893918322a140be8c1707f6306c62980870b02145c9e188f30f721c3435a87fb178226f44e0874f17c6049c08b8ced19d233ac428834a98a705f460b893918a51fee0be8c171272306404385810a2e1fea765c09f27a60a6a49cc5330b011e2e35a86bb181e107c20e83dd07ea134460345818ad61e2c5e08c3915a22a14794858117c6049c08b89390a422f4a49cd1bb1ad916063c58bc11272306487d951b0b0257fa49cc78b178230e41fd893918362a1456887531d9648cc677cad1150a2f8c0938523022e33bc3c74ecb8ad215845f18bf10a4612c408b9364927305f460b893918a7554460c4c398ada5a9a49cc65302fa305c3c28761162a))) (q (q (ReplayFast.packedGroup 6 0xe6ca2482c505c61abc84584410e451a8e2e3826d127a21b417f8e7906b20e34351849310f2039406890ab0bd620dca24880b20661aba855c2d908fe49f2351c5c704da0bfc1ac836b286a1a8c93e90ab0d6a52cc3a98797120a23bc870944926fe2aba870c5c710222b3c6aa8aae8d47171c1368e79127a21b42f985e50bd620dca2486a30d5e1b6c8d8908b218b013411246a38bd617942e3826d05fe0d641c692b31cf21a8c85891e70a9a4c02858cacf296620dca2485c704da24f443686af2bd649f4566874511ce3954819c493085e46c241bcacf0b8e09b449e886d0e0640cc41b87450bca0d644738acd216252cc86286b50d761abca1a8393235a0834249887901ca10bc06850c5a966171c3aa817d235a28d61638a34a1632b0c2e3826d0e062b3c81988370e8a0d641b585e50bb62abc16a90b10e1e236446a88ab209e57949a38ac12a1250d2858c5c704da239c1ac92b310da1ad435d86af286a559c1c994f3266a434451b809710f140ce3308aae906f2b0c2e382d924fa11fc35a8acf04da512449e886d0aaa2b3441b870f11ae236445888ef211e08342498879241e144c072950901a22b041ca88e726920d74a59815f218920de2e382d910da0b1c8458493009a08348b194b3216220dc21c954299bb2b0c2e395cd0dd250d435a903305fe2b0484389070f7233743368aae99bb2b0c66e870ea067171cae686e9286a1ad42f5826d06b242c41b58925296515562e38ac304da51243a685e51e2e1ad455782d50e1e2354819904f0dd250d48438ac105fe39e43b792b3261a15548265033958651242e390db155e0b5478b847f0d6a1794042886d159e40cc21c883729661d540be50db90f2111467850339e2e17943a6826d043a086caa1957700664acc8f1811107c120de2e390b10e820be43a3836521562b0493e86b505b211fc136893d10da43141ae836b20660b1486d966f2bc20e54567944901a21d7487083c521e22abc11982d5062a1c3c3dc8836a1e3194c32a9215159943861b28ac905f2171c49e886d2a86025c91a943310f24ef4566820d0962195489550db86ca2b245608421286a18848438903111a52c45659499277a14c428750c586ca2b2418387410e8e10840a8835321a252fc9959435210e240c446850f254614cc56550b1a1561d2c93e82d904da4acc1ac88e7058a1e3c1cd854d0ebe41343a450ab8e960b6413682870eca0bfc73c8555209a4aca850c4ab0e4542762f9826b0d59422e1368296993f326464f50799782495410b5077a1162eca71dc0831c7512b605c80cd095941d6863959f255141ce1c08358a0a341248289086996732cc845506f876e171a832c4c30a1d3f3e808961f1f593f1e3638a869eeb119484e49439286002a7afc1b503520ed48974f318bd613ea657c0f3095932ae6558cae9e5b119c8da95f09e5315ac252872708ae03947864f1784da57aa324c7410e8a1922786c457018a1142785d6710e864ad2765c26b0be6082a3ccc7590af21e6275acecb1d6a57145ee4ecb94f229fc28c8a7a9d6b149c28e8bc895571d8c25d85312a362aac85583e528b53a8e29883ba9d4319acaed482981ae20a48a34e9d8a3643aa740c479095939d6374924c9ce74444b1e4b8997122f4433d8b129c27321401985f3223135563aa86650eed35262f095e4971319945c44d458812359a677c5951a8933b60a48d548b7f16fc5f44cdd85aa2aba626cb0b17ca58cc5f04b25827e044a58ecb1d0ce219ec6264b1d963a2c92659d0bd13e531f6376924c98b7184416085489837015430590b08c9f193c53e4c1989764b7260bca8915aa045c5f34c0f86d60cea1b9d4e306e5301e3a28e5897fb0a4c9af84f6921356ec4844af3894a1c9a555c76321561442554c34f1cb1122e2458c5b15e6070c5544a5795562a4c0e48a568637169418d44a381e2128a5f8c7591d0104261818108929f1d3c4a74be3835a48724f6c4652371008e2fb8022841317dc10449bd937a430a233c46713d92f4e0798e9c978311848fe4bad851a55622f6c76d0bd9297e3408a5e8e2315bc3884ae185d20a52568c76d2c4d2a7e23f8f5e80cb0194b064939805624e2548c56b27d92a163b4941494ab12ecb334a4380fe5a524f8c39329c927be23e8ea0938319ac7e349bf8796524a3fcc19f0ff126f64f8961a9377051c8704939802e4832430c56520dd168e2d1923a902f0c04a8147fb8cde53a23edc47b25aa13c432286331765067602890f681fb067407e473f8aa6425a2a4c73f13dd127624e8d49081a1024711449d8fb6127224ac2c10495122e24581c5039e2b82245ca551521060e294945f2205019e3238c1700ce205c3298549183226f44e0950527d5019e2a48c1900ce2ff40c18bc11836122c3fd85491832019c5fe8a9f183612540338bfd0b6e15248b48c18902f152460c806717fa2f4c29284950c8e305c0c1877b19664e2447a88a90b6e1f362dd8575091200945c2478b9bb20a6a361c5b50a7a12242108cde892b060c5e08067092a2ff218bc3170ef5191e2a48c192aa22a142a48c1900ce2ff40c18bc1039e14a43bd88f51152301a2e2c2c709121c522a4c18325b64e2224ac1cf15090ff641a831486d31d1c39f952d0aa242da0c1c183102e2f4a0c1c54907fa3064aa983fd1832060c568806706d2) (ReplayFast.packedGroup 6 0x4cac2ba90e50d6a4c5c98c931d1cba2f3c5af8bcd17aa2c2475a8ac514f2019c336910323f2229a98ed319078a0e04490932b21ca20743af966d0b3a27c437d8e8516bd4c6698c83c492430f141c0954b1242430c54295992cda36e484883b701e21a2c1c0954b1cd922ce17688b2a14b0bb46dcca851b7122ce84892831165248698b957b179e0dcc1e293170a6a4c643b49599070259b42ce85a52a9627c40688b350d1e0d2c69b82ff293a52fc0b18f6106824294490810886d30da4a5a8556a6330e04830873b0e6a0d644d6952d0f4e38ec0ed952301e602548808d9902654c5e63783c496bf2b141b38b5ea6273d840b183072a5d216e2c6885a878b0f145da4f5d8026171a001c0031eb938ee0018e3aa03f000c80f50f7800643da858c00321612cd60018b3499bb000c66e50e180064382709c0031c250676001819c8947000c2514d9b8006366a736c0031cd90d5e00183569b9b000c6e646418006190257fc00315fd4c3e00193e88fbb000c3ee4915800624524b5c00312d5435e00190d69017000c4054db9800636e209dc003027501ce00180728273000c09c5069800641a2985c0032c41153e001854e846f000c11b530580065b0a981c0032c094c0600196c0a0a7000c82952ff80065afa94ac0032529256e001895aa5d7000ca2052e980065a62970c0032cb14b760019510a59f000cb3552c580065a0a952c0032d1d4a6e0019660a51f000cabb528b800654ca1c5c00307154a1600194f4a273000c89c528380064a12410c0031041498e00193c4823f000c08f4f7380063dca930c003261d0c2e001830a9717000c5c542f780060bda642c0031909497e00196069a2b000c68a52558006550a928c0032a9d245e0018916a48f000c95251b3800646ca921c003263148860019334a363000c8d852058006497a8e1c003238547160019204a1ab000c8e250918006435263dc0032121034600180d08067000c01944c1800613021e2d221243a000c3b48949150a4184ac785730e761cdc7b889ad01a212a404a910108ae0f1421d83f3102657841aa8c7aa48322f4af2522197922ed4910921ca477045c53c486d80061d7c2c9853310d948ce0ad9512a4434b6c5da921d176a2f5c5e7922117aa19a4ac78bcd179651fca805225a05249f2910c00324360e541c98593214e2f3c830969d05ee4fa423f86ef170a008a90ec36515891a5e001876b0f520e6434b520d886a1594a9c90c69537073c54d4eb780064e14252859923621c8c36c8eb72509469600187bd0db21cd439b8a9510261e94af095730e4606e415e91a4a40f027c532818f084254528fec0a1003a425a8fdc09f053147e63dc96790e1d30ce6188669186547de17780e5031947c6af491f10e3d47ce34595e8966319c432b8b308e0b000c36c871f2bd21ef438286ab240e1cf440951f180061daca0192070f4947960859124a3c7000c3b393d91b421ea435a82c529764fa2436c86d214d471e001962f02c24aa421a83551b9a1abc90284a901221f7a8dcc26d25fe0b62275c3f127de13aa8dad1b506aa58ba8bec48522f946d621a829d0d5e17ac8f851afa5521d0c2b28435053a0d542ad51ad8c0a1d228cfc7492053000c814519787da13928c7c6e92b9946361c986f10f4d216ea96873526d605840af885aa3171da4096c12d1fa64f1a8bcc6e927b145de1f28e6a8df30eb437c42af8006422c13682d90d5e1d1447382aea2d303bc9f9516184824a6a8afc0f3235d0fe60cd83f8a2af158494e4c398aea30e28a9c5752b39452e1278cc0a28f369470685b11c11450694e8220862308cc3308310a27f051465c513d858e2d2a70ccd87061e3862895c65b12a5448e1c38340a243158c9624d799af6093c6bc4a4f949e36ca88fc65d0eaa1adc0be5107813e0a6a116c22d074d13862708b74a1ff1adc3864e5193f21d0c9544ca58bba19542fd4c8184e60d7a63dc0532b4d2d4695692b2969b530c5b34b358702552c72846598cb22cd4652867319012cd6333865b18f5196659a8b4d0cb22d4244bc7450e821d1c32695c9112d43de25084a912b543c69af8d7e92230fac2b78910a1c31d34a949440a1b717a40fc860ea1a30e64b3650b18ed2252491f871f0e421e941ca91c49b7336e41c5923ea0770e44409503396ca146c5b04e879d0e05b40b48ebc9d0f002c0b38e86a03f020480f50259d5205c47ac4e8b81d20ee25bccafd16f109e613c8e8a940f102c5034e57a04a40c4203903a98c719dc72b4b9d973a0b3c631408d88be125c8bb808c9ebb13042754cdda7363d7263ec45f01652aae023822492e33bf40678cae927b437c55549338bca31f4737486d8f52174c25185d0906f25c45968612906b0e44a84960f0f4d1efe43f87be8d471d549994555927a171c436826d0aaa1a8c3a2873d0bca17ac95988e7106e512490986d921621e94ab390d1236228dc24946a38aaa171c136927d2bc21ba487045558b8e2b0c13694350d462b041b6875b206649f435a8797120a20d487b88e705f215544088acf12662aba2aac5c704da43dc4738305060e40cc93e90f105b221b4a2480b119ba2b3486d85552c42521287bc5c7206649f487886a305b209b41cd835906ba1cec18381630a9a1e3a878c6ed0dba438641b9448a0671a8c2e3826d0e8a17ac1ac88e7106e)) (q (ReplayFast.packedGroup 6 0x4244b4680d0831730cc121801f0ca6203c1fc91850e4e1c7c17686e101a221bc2b581d90baa06cc2c7842b031647f4794447b803e194c23d86d721221c821e4c3c90f392bee6f3802523b224aa437c6531866090c1fc880f12c2194c6198243101e0bfc1bd886f169a2bce337867115f52a6e05c80bd0b51258617f837b00261e72495c2ff06f61e76a4e92f5297e1e7231ec74f0982414a2f6c6d70bd649f42e343f98dae1c7a1b7c38d06dd0dc61c7835a86df0e3c06842df852a431414b4243848612ec3a78e6d0ede30cc16f86b50dbe38cc248857506de190c28a83310fcd0dbe619824305be1ad473686df1c6612442ba8773069e0dbc627836b09761dbc00f865315a20ce419b823b0daa13f4618857118cd0dbe297896085bf30cc16f91271c650b7e32982430bda007c16f8c8509762c7494b84a685bf1dcc1a786531866090ca7c8e6d0ede0b7c2ba892b131a13e460742df9866090c32994f905be12ec3a7876f06de0dc428a8333134a079c54d8f5686e31d3c31e84fa86df191428542df8ede194c3249067067a04fc59c424387f215d47368c3304861ad436f8af2848731cc12082430ca617b41fc857505be39b458e876f18661dcc00f8535069e40344de8e33131a0dac1b8836f1862325c6f2c2ff0675325e00f813f028214240198ff708de017c3818573013643dc753900100ee036420791a898e70fe4736876f0ca6192c324850924020d041c88e329863079c7aa8a9b963a2774338867b153631ca1fcc2ff07f20b7c3b98c310c86325c677c5350a19325e3b7877305be0fe4618864324ba30cc36b87390986577c00f82410c76337437186e127b639b458e8617028213cc19983271c6603448048ff71fde3ff404884a9204e0dc41b7807d07823a9c6f29000986330cc1fc86b527b60b7c736876f0ee6194c618834106d6313c7194c31984e14d41a78d2322790fe616f87730a6a0fe2614ca95225d129e1b294110cf62aba1fcc3f918664f6c7368773069e38cc61483332d16007c329871f0e420e3c8af43f98ca630cc16f8e6d0ede1dcc00f864b20ee19242018141069e4034804833908e20fe406884a90e3d0fe67d486170ca602ec61882bd237607ac2538fd91fa23d5406d83f885bf30cc8cb86b5192e39b416f857515e7124471942df99de1dcc1a791970d6a39b43b78c332666190c57985150c220b7c9064af3a32e30cc37186e1003e194c0a080d115e603bc4bb53338d6a1dbc6198653241a313c1b58337067213f436a520d992e38ca8cbc65329f230ca882c7430c7a1452833c76f0c96192427e833c9cdb39b48828525176539b628b8cef9cda30ca5d9cb090ce22f3a495c6530bda12ec00f834f12562ecc747863d0ade319e3a7919720a52ece12086530bda12ec00f813f066600cc86191970ac6419c38f492b8c9619244954b398976007c3298bb30fba15bc8cb4b2b8ee62ce463386711655258637186e1003e194c4b080d1028233bc28686430a9125864b084ab0e4d2ce633d866f0a3e2ce2736c01f0ca639b2901c5232d5939b625292911cda4d3a860c7530af24302900c5750a125702613c7430a0a309a89ec63f24b944165e6866f17f138ce5ec866f1819377e9e484851a9530e68a780a6986b0bfc1bd94c1293930ce3b992ee810f021c1a04c318ede0adc15c8dde985f09046134c2d890a4c0a615c3651779308e2b7845093b7321466e4915894a441c323cb85295e24321b9d2ef06e50e7e262891486e70e7c5e78b7306e62f543238b5f0026082428b8c228c8f0f145b99333073e2f3c1b98647134a2d7a323cb5f11ea22a44768647179a223462a8bc9258e0f5c9068bcb09624cd2323c8ed111a191c35a9061219a1aac210875313b62f2453c8bcb220a499408a81512d552bee57d83671565308e0ef856d0ea630e42ec836b091244f48b346478ea605f482a82c71c650e7e5ea8b73179e0f1499988f3073e4d04033439f979e0f145b9933311e61ee41b9839f17a209b498495cd24021ad437586ed240652941858433058e0d641ab835c873f23cc3dc88ed11621aec8478a3529490beeae686eb0dda0c2c17d80d086e72f3c5b9839f06e62ed45ea916f11d6413c84386b506da1d5ca2e92d92a022f44ae6864696e70f145ec439f985630cc61883c5186a1d4c611836316e630b41cf817c985b1ad435d86b9185a57346174c198a5e30629a9c58920c94d3e252848ca68b027c2b9818ca6874b2403353418d7247e2906d0c720ea48343a1847913f14cd62bc86c2987330e4a2552078ae6481a999c77722de1d5c61a53318dd61bb4068447b8dd6501423d924ca65f0a5c84c90c4a65b0bfc0d9835aa64b1b6475b94f2a6470e043b593c92646352a873c2ed21cd4c8eb3d92f4878b48d41e24eb78b2e3ada63cc66518f14c7e36c871ea63b57e43d35319915e22ec6305317858e124a840c0bb2101078e05e80cd03c5497e0ab928a906b1dac41a51038b4a03426cfd6511b3d1bce3b485a50de517162e2890ca19f10d473a4921836a1452453c2950532039417a43c5878a0e0449090e52656229c40e875f1026433c3a5910321b206cc2ce9312a2070e04aa5932b103a1d7c409894924fe06b48e19205222e23fc00e80551a7922ce2cc88b3295a4a0a867c3812a96497c0ea927f219d229e1e283811242) (ReplayFast.packedGroup 6 0x3ade39e91048cb3163475b4243848619622e0c7590b8101862318060969f03748cb41d381ba074a26dc4db169d448e2f7916086371da418d4be3817a448a388c0f117c516262f3858889bf12fc3884185830a137c09351f186aa59ea3edc3cb0fb52086aa588209eeb0a947ba51db80fe4c124f8c0cb13e14766336941a89a319fc26845c18cda17026c8c2c71b2144ce06d91328363066c0d84061833601828d4d54b25fd465e23091fe83a7066c0e941f7855207da031d54b00c5097e332825ea27b552c980512381864ba2577d54b251d299610495d48d2747ec3498a6494a32b7452881cf15dd43de1b29387159540365618ad3201a2b5a862cc0d175230248068bbca1733fcc7fc8407200941deb34872b27fd419e8b7934111e5303e0178401181d0e4e1ca83932441169691f85a5071541461c0931ca0670f5c90350279fa60d72806c6b920a1402636290509ffb164c90d83ab0bad227644e87489fef159422d8451013a025c216830b260131de1c08c769fdf40cc1b38ac70a362b2a7e8c1c50b753d5e5ff851b17c9329e35c8ca69e5319a4a244ea7952a4182736c1b7036a1ea2719c5a7237d379e0af855d0ab61d1c6e5455d82be157264bd1b10516239a0aec02f00324a3c928826502ba0342089c307098e04f40ae8112912f1cec44b4c7facda4a0c91f4bab872a59b2459c75717551e8e3d188b298f32abc639c36715f1319e0178c0f898a17d22c7c1d90b1d2e260288032894f129c5c44bb386962cd259dc01316bd2cbe0d9931295cb1d4c3cb4a91a436164c548838a894f129caab4931a2fe2fca259cb6d06ce2b4a253c4b312624c54253867b2821129e2538b0690df4c542e344b390de24c4a0f903f00aa4c54329874d0f1e469c8c391db21720d641bf84b290df21bc0c59180955319bc3388b089327077c0094931976619ec3378b108b130f9c306433ba6be2cba11dd28b295907cea41908c8317062c11d85891262062c19d876b047612ec3a68773003e194ca1e8993213207cc3a683f10c12276a0f9c1f30315264e329858909761d3430789930e8a17a409f8aa88b1312ec3a6801f102e303a1c2c033252a4e6a11dc33b07220cec633876b03161d3490d87a9167608ec1c28609172e162418081f92132140c1a04385867624c43b587a9150a062c329860d0bce0e14202915b09f2418cabf8b0884770cec6338931072e2a14868818b0ee6194c30a860f047650341a7818b067624c4329860f280617a462f801f212213dc5728b0898cf0cec0c5801f25ba555a554c76b1552319c62f8d4a95f7131c57d4c678ed6448c554458986761dac0c5874d003e319a0f9c33b150a1624329874d21a20e5c30a860d0bce007c3298b1d0e4e07cc69e4397872e1b9ca014c0f98e60fa46074c738bc65212633c2ff20d130e617f92fc98632da41b38013159d0cee19d9556969f041c5ba4b33819602e41794b2f965e091a498cb4f0ee624c4599866518fd2d3e33d86750cc62d3a568c31f15a1303e2f183f10c7915a62b4929c8b1f163c2ea433b8316016419d47f7869e1fda59cc74d0bca2e5a59bc1b90b51109e9af8426856709d415993dc9663091c62f950e847717a4123823a965f0ad414a4afb8ee251c2553cadf038607245534ae58cf6198c58943858e8a0e124c9c01f0ca6185430783f12529134e3a28c3088d7456ca068614870b17a41a08c5f26ba1c8219dcc0f08d6062c98a833b0ee6062c1dd957b069e079c0938eef1eaa361433289dc86771dcc607818b077655ec3b8846b262a1d3400f865315f6049c19d90f911da21fc1c28993028204fc1908c6709a60f5c1f383ef0c1249843a494bf095e13345728b2f0e4e0ebc61c4b2f889612a40f280a695cb2b9433d8ab489a7319c00f86530c1a48543a185e7252a0134597845509a61c7a597c01f0ca6128491590910a161c842ba95aa93271dc43a6801f0ca62cbc30683e707de321459889da870b007c3298383070a0ea459c433b83160eec32981270ee655ec3b8874d003e21bc19d8141027e319c8ad911323b62cdc1eb90690c1201a484c92870fee12bc28294bf06d60e0c58e8727132623848a786f910fe029c2668ae4966f319c00f86530c1a48542f49295166e013411d8383163a34f4a55845498cf007c3298c4f8c2a0f9c923433b8ee22cbc19d8c31a3b6183a607c77316a748d429a486f9296007c32984a3aa8e203c251858486770cf4437833a96732c743934b37a1a64d741d94b31a1b60d02597c5e719652cae15a8328963b12a425080d095f72d4c59b486fa1b6434a3cec0bd019a07a2235c77303161e7481f941f00aa007c1f38c850bc61dbc3a6801f0ca64c345cb8069184e11aa3fdc80f08924a723cec01f207e507c02a83e7190a1d342f1865319ba05dc97a46e18d6a500a2c4c01f0ca61b648f8447b8b524574215c4770e3d0f268d887268317062c121c7fb16621fec63c8b2e831730cc12186530316129497a837b05fe1dbc40783f910760d0457d858909f20f220c5c18b04861dbc619865306f6527491a86e10856049c009815708f510ae00f86532a8e49fc21592a48dc3203c1fc8013024d10ae1c2927f03aa049a0c5cc3304862c543b992350316129425084a91c662cac29a91bb0856032c1c282ff293a372c80f83b70e36141a215c01f0ca6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ede11e8450a51f1d0ca3c520d819609d447351d19fa64b5c0da835aa1370d64473839aa0434b548e886aa9b17362c6b84e578be640a472b8083251d40760d59636a037033ca6b4fb18c3618647d850198e8e4832470c53511c1405e05d80bd0dfd395e2e490290d4a030484d43fd8eb61e5c1fe8904940f281c80b93b72042103480d4a079cae281c80e840f20314ede209840920592a3e5538a8e92431d043a381b91241426e2f8928f21361bfa9d8c4330d6111f623e86ae994f1adc6534c8f8e1e323a9d4cfe51f7a093c7c95259879a144220bd259082d4dae34792ef26d54e962c885d6a72f10cc8fa538789624ffa9b8d53f195d4dae29a957b20154cce999850ea6cb100444b4ddb9bb6377292cd25907e540e649f85c910a51a5681c86951fa94c160d9850ca3bb16542c8909095d714ec71e4a718e4e1c8425484a1058a477457580d0882f29c498284170832388a831d063289a50ba9aec5eb073d4d6627d864c94a708cc529439f9ef60e7c0195335a5aa50249574d5b8bd6253a5c7cd5b049e3572538d3051c52104c721472d8e5a2e3c2908a70a6670334896532d805e0fca989c52b0a4e2d1a982ce251c7e10547244d8bab0e362a1bcc6d706f232a2251c4a31295257615d8db12bd50ec692383b0927f257449f53018ade116297fd4571c154ba66eb84091ba93fee974861b0c3a3fea974cfa30c323eba6edcddb08263752952c71f087e1aaa058c0b10d594a3e35686af010a40a207fc2e5075203fa854cddd288a371a2e6c5cd2151128e9c684a2a4d3182c9a6525da84e376a92cc3c311c11a5634a9042a48f02ec06581e49917322c6ed5237a76e4e0a645cdd5080e375a4aec95d1915363635c8d8ca41b1d141ea4f03822e0f74a2c93ce99173c0c645520785721bea8f1d0d30679454e85194b68b7716ecaf7814e990f3a848a992a6927f24fc64351699b6616b62d68dae8d2f164c34b44e3a52a321488c40038006138a7e6c4a50cb21752001c9c907d615bc7e694e1009a000cb5d80a1017a039c21d90c8a24322c446293cd2b6209fa862c51b0b7540ce27183eb2d760874001500da1d645fc08a90329eab3d547ecc08300fe0a627aac769150a2eac4a491b12d3e0342571c3d715c5207e2f086c52bc90aae939827f24ce0aac40f4eef808648f414d4e1b87d64482571c20d0b8929a660c8a768ad315a453491fc8ad315a4295941114d315a453496af0e9e1bdc552d56b14fd29a62b489a50a4629a24fec5292ad115a62b4806690c30f9c430456993fa15a4ab28b9e93fb27f4552856922c12a9698a8569094e2ea43bd88ed118a22c42ef8aa511ed27f65cf85698ad22b8c8fe456995c6171c70d90c515c627f42b484a71dde1d5c3ba88f30f7247fc16a83650e1e1ad4853900c9ddf1dcc1a68eef0ee647fc16a85351fb2382a777c1e70eae1dd447988c10ee647fc73083651dde178ca1590b521ee3692777c1e70d1a2b7c7ac4e1b95c6171c8628ae313fa129c3b98eef1c361d5c3ba88f50fde1dcc1a6812715862edc08b814f1ac205d4021800a9c370d3470d4eefa2d2079c3b9834d024e14d47778f5502e62b0a8b4c7570eea23cc4608773069a2c1c7308bbf0bc650ac85a9206a2af178c4a750c58ad22b8ca24509783862a3260cc36314c52bd629a85f495c74c544fe4a65a20e45a48fd49fd93fa4f5453284a713fa15a43ab877511da22c49de94f706e5299684b84a70eae1dd447688b1279a0f5c60c49fd95ea2b8c84b8569094e1d5c3ba88f30f7223048f18b1113fa398424489b5094e29948628c05013e2e146d0915724b1478e57a85691811455e2c691e2a12f425c8ab91fd984629da8abc4a70ad2425c8fe8773069a079c87b9156a3fb079c3b9834d15862eec0e291578d1e3d6284bc5690ee60d34253868f201614d42b88e0f0f9b46ec021806f2bd915a68fe87cd094e15a2804d0970049386e9c5852f00de382a2b4ce1b0ee60d342b491ff06ca1d5c3ba88f311824024567867d08d6383a804c5e12bca402435a90a715ad15a63ab877511da21fc5618a770ad22edc4b491571771386e70d85c6a403006c85a4e1b83ce1d343b9834d240243dc7aa85351c36282a900d20122b61dcc1a6920783ce2b0c5dd8a77038a3692900c1e70eae1dd447988c10ee60d34a0f9235024e14d47778f551b0a27742f082332bca3ea435a8249208e34fc10282930c26112c39151ff86ca2aba7ecd1bd1fb147f698a87cc9ee708cc5df49198a6a402a48ac90d1ee62e123e6d1fd27aa47f448c89a529fe2a045ef87cd17f2245454a86f68f9b129c3ab877511ea22a40e787cd063147f648c84a715ea48d43ab877511da22c41b293bd29ee2b12611c36514952bd63ab84a70eea2bd44764919894e1d5c3ba88ed11622b8c5de8c2312322eda611c4a70eae1dd447688b1177a4f341eb88f51152592c5618a77177607140c185bb0aea12240128c2295c7129c5de87570eea23b445891fd118a177c57151fd977a4e0c8cbcb0704222d72628cc5120c117162e29106a2c30d945605105891e43fa881c5a72205315e91d8ac495eb2314253960b0bbe49a410683d70d260822571d383154b4f3410683d70d252a3657181cf15e929465288aa5151a315a18dc31b246d0576013815c8b1f15842c7438f871e4cb21b9c77306e5) (q (ReplayFast.packedGroup 6 0x17dc107837305d2203caa384a109521b74185826d1041083e5798015a46a005208dc48f1fa1005600a80218ee6522a00ac01500422fa497296c517b1008691a80208083159421289328043008403380410702524a020c01515ae4b945f489d512662fdca448a8a804348d408d8041002a019c0108abf16e22d845b2851b0ef60c5c47683d710fe22341558b631d3a05bc13d402182363fbc00a80410236019ca68877b11da23cc458887f111a1ee41b394150966542c49d8ac1126e4b1c3ab83d705562b242588e9d2a9a108473a94f10bba458c6a088e3041e0a0c17e8715004221ac1df42ab8702552c2b285a306d2431c8bd90e90b42039c39d87350c02034208dc01500ce432ca68856b0f1e1cd439d8381216e41cc300952d0f4e06cc8d086a705ee0784846845102360eda020c01500ce509ca684015a46a45bc47994ab002a23b44589383041a0b6c9b487531bde01049a0827711ea22a4462888d10fe4e545ff8be5296a0f6c2b28be50a36270c5438fc70306133c2ba84af096a0aac2ab5395a2de23b400a94ab0ad61e3c479934111624e0c10682db0ee652b29b4c01522de23b44589383041a52ac479934115a60b6e9c682e915c2445c4618265012e1ad493b84a1089a1e3c185873b24fe407c1ad4015802a019a063c84d233500569ca94ab295e506c8b788eb209e1d4c2fb8373277215bc9b49445002a15e441c94b7175d00563a7916f11da22c45ff82db002a09b41068bfb22ee180c2f583d729721d1c3a08307033a031aa22d16f11e61ee45f98beb002a123c5f7870d0d6a57329dcd16f11da21fc3b993b12af64ee49df944517b94e56a5594af28360ba491a9394a9770d2c2c25395a2de23ac82788ed10fe1dccabd93b929064e545e683dd17b94ee65e593bf17b54e964fd93a5277152ae2fb9235295524ce21a82d923721d0c499541ba46a432c2b5878f0e6e1ceca0d94b984da49e48559309061552de5f9947917fd52d65698bf317ca2ffc28d81679d3a059c9b354afa1d21ce439b8b8682cf059c96654ad8696049c7e38ce8a7632fcc6488be4970f27e495486b5170d4e8613695cd0dda426a648c3dd19214c8e1ce855586ca155272fc3051cbd48861198c04a4071b6485342ab88420aaa829c5eb20a500568b788f30f7223042ee80152a32101c9184a6ba40629aa2c7cd4114c5162e2b093a10b1e175439d858b2441397e2f98e5e9f9b15ac7e64afb805e2bea428c5ef10a1471e3a79548a2ef17c49d844bf897e45da11dc0b5047524f6298893c8bf303742fc51b5802612ca553c39d154d46be991949c9267471c8da91ae86af033c499419581020d5a0aac19502a9476e07291daa957506c5a64b2b96560d02a53ce3b2a11072e00b81caa9470d2c68a54239bbe4f242c392f5071e09949459423053552562c99178a92709b47428e26a9231dcc345548fa1221c8aa45c769176545ce2498879294601fc04c925f061642ac3a2902902b24aca8a6d16722e64532a42c92d2565497e13691b906ba54d423f925ea90727eca7690c0a8ff0d2c1dc5479a1e627ec1b586b52a690b6e24982c704da45bc47987b90ea62ffc0be82db0d762feaa0dd16f11da506ca8593bf16bd2d061a583b2904f0d2c9b544e7911a21fc458944b1682139c413424b84960b041d9547586ce346aa38c2c5076d10de21b8024a8df424418583b28ab70204042855aa8bf0bfc986545d869e43c281dc76b20754fee9fd833a811b036404653a58d6a571a878c76b072243c4a84464f89aa45fc3274dd791da23ac462904f271250d461c904483c7078c9d24c079bae370a271c743180d0cde97a949d26be0cda1f4c3f107d2138a2a7cd4b27920e3c2a74837820a20da19bd4bf066d21461808850a8b70e7c019874708021452a2cc59d279108fe11f80b0a8af1dc4ac892ba9b370e1c3b58d9aa89b09cc08f5445891e4302498c93117c9510623c910ea8771ae41a59520a8632d8c1b38ac8a85f03ac14d54298db257aaa13c38114593a2e74591baa8470e041db90a32cfa4812a0dd4170a46542aa0bca6306ce292aa0acacb06ce2d9271cc7691c71503e21a82d8939b09b44e645998b320342a05c1b301a150163b692eaa7fb10d44fc8e6f202e11e478653fba6be08fc45353df95e246c439251f3a6be568a649d53707520d62648c51f22fd2e46329927b094d2d066498c91168235045c841cb817e020c05a80c101864f7c83d81caa0c7418c38b849ca143428406849f38c5227ca0e5c01f00fe072a6d1c04322b211525c0c76b1702368c1a04947a36247ca0e5c1cb09ee251a9fcc6e92bd513fe27f8340a7e74b54a0486ae9baf375c1278df6a7e310bc068428985a20a2298cd31927051bc61f391428ddf1bc437780d08deb23bca63438987121bd2920c2e3057a0a5c226872292533f2c4948e609c37196c2ef95752481000e70d8002a7db09244ae90daa7d754fc89b4fe79f823e54724824f20fa3f9a9f4c2d102f94f763299215094d1c4ead48712a7b30f74ae9508d85ee42329e3c3ef0c253ece29a957b2215368e2638503224a1ea257fc03315fe04042874d7d9afa368a11ed4e1009608f40508451017a5362154c2a9054e3eca764c9431d914f1658e8450a787202c356528f80560fcca4a4dcda51e5b1a21cc033087237329dec4851cdd) (ReplayFast.packedGroup 6 0x43926bdcd7d1b161fa44648253028a35ea877c05f1c09434e5e992cea19711e437f48d387d618521dcc8d30771431e0c5905494bb1a9c3804a419f8e16fc35d8d8492db25b45204a5994c229641698a5c90a309a442850b7a1a6317c8725075a6be434c1ac50378e9a0f9c1f7860513b540c69f28033043a313a1f8c21d07e2450a100c21b0401404e2f4821b0c2513063a1942b0981403e2bc90ef21d53ca679492cc9fdf1c3c9f095629f6b069c7344f29a1da43aa732c7591cc90dce1b9890c9dc7049c78090311f8216fca108d849d9710d467c4eaf814200640268c4e93af0c0c4eb4e89841a33c2740c01329a139562f280b08d870f5c3614d7f8eb24b8a691c3eb228527e62f289f883f307e42134cfb977a073c5404c918c1a183c02a8cdc98db0f9c1f78c8498c7202c38f4c51a24e43c261ac37b066f0cdc3b78c34985b12c44f04b8b921a2e141eb842126b50cb6738832d0d312de604b80f492870b541678b6c8c232db41088b1689bf002c4a182851dc512feaf98a628867195446d93468523195497386bb07ee0a4445788b1055a413c46b93cb0e1a1c3c2bf949a87db05040d6861125790f9638384de87ab17ac200843307ca0f5208fd297023d048625f8b8b07da0484276449f87ba127a5b8c5f11965127e247849e84d71dac1354b63963a0344a348f0c964b0bfc1c89278964315bc9db9300963f4f0c405827127e21aaa552d2a9086a2bca4fec9fd15492c162d080129603440c9e444b7896e547a54eceaf00cd275e2638b24923303b422d482784d256123ffd0d1072e2a141e4cb1d079119c61cc8b1c8403214418082011d95191e06580cd0e01173e36c936110261e940dc8b1c84d70e446bf407383be15a400a857304d601cc04f908b069b2a543c74237953a4182039c0150ee6077c1358073094a15cc4d2834d18aa08da2cbc5eb06f108de252878f246a31b2039c26b03be15a403986530cae19c41fc8b1280e709ac0ef8569002a1dcc2fb8073270a0d1c11086f70e761cdc4eb93572406474484d8cfb0576344c11b8d1f061e14beb2d8b04846f406c1cd8dcb261d01ce0ef8773002a15a413585cf0bee0d1c11b868b19521b5cb0e87ff00e63154a39852e80e71b5c3ff8ca904e6173c49c85730b2e1684039853508b6503470545978dae15ec98d8722846f17dc110877303be0d1c00a856904d6173c49c85971f0e55f411b85a114d624622d0d4730b420aaa11bd005203615ec59b931b201e1c942d882371eb1173e2b9936120c24a245168737244e57848c6835523ed16861f2843319bd14be49c9255289a426a135c82704d5105e2b9809b289d09ae535826a86e7027c2b992f1082e0632135c1df002a314400a81df0ad20dcc133826b0bee14bc2e792350c8d14be04f857327a61d3c81b8b2086e709ac0ef8773069a0dcc29787730bee1a3ca71900a86e71dcc0ef834d04d615a42fb83730d1e538c964877b11da21fc1788fdb0bee08845808f870b42324458f8b7896834cc40384b218ae6116c6c9924a960319bc3bd88ed10fe4ec2579d3bd0d552756219803284d7077c00a87730bee0d244d2936a84cf027c2b98a6523f6441c978818d04ce09ac77e810305ea4e649fa845a8b430bc45908b0d18c62fca2cbc5a10e86165a49bc57328a21682273c4c320e908261eb831683bf005410484a713aa077c3b984e7126d275600a85730ee648d43c7834b138714d4abd8d22928f15cc9448b34926f538c1044925885e11e466f486ba02e3a02104c209104f1d3c83080148b170e044d686012a5a30b43d3441782062dd21edc535082d082600a85730b160f6c10483ad2766441c830835503f62c0492742098b1608243b985f7069616149b545eda4be422a1edc0150b161dcc10483db013e15cc0c682e924fe0d549d9458b8b16082400980148b471ffc35682730065162e3b982090b160f6a2d0c4351705165e2b9843513f23a240ad8de722f9162e00a8773219a5b1c27381d503b60d2c40596a328dd139e86696c709ce0dfc2c580bd2945162e1bf96c70616202cb5144e78ae61e3c39d8b4106b60bb40ab90cd2d8e202cb5190d68413082400a87730bee15cc3c7868f0696349a104c01526fa077c2b985f7094a4d3c4bb851709ce162c3bd820911d9162ea7d85970f46523a273c09f24fe15f493b42098412077c9a78517219a25dc25285730f1e4d5c39d8dcb0aea4df40ef8773069645349558d1505da0dac2c58e9b09cd12d6018948687b717dc41342ab8556498a17ed0130c3e3ed200ac2fd07b6005479443db802a15a42f682fd0cae005482242fd802a15a417e85c7231e0e4c72a9044872709b443c809d012e45dc03f925515de239c1c986ef085e1aba17ec0150ad20bf425a83da899f09b4249887922ee01fc04e925515de406c8ed44b5a86a1d5c3bb88f30f72171ca24826d22ee1144492870f06d60b1c93c819506b911462e386b50d76573482243db802a45845cf42fd802a15a43b985f705fa0f6c3de826d292620449098395085e251a1edc2fd002a0f6c22892e50eee23ac82794350ad212d49918569177251e45cf44b58ad24c8c5dd4451802a0f6c2b4804105f90f6e00a856905fa15ac136878f267a1cec84d436984da426a17ec0150b8d0aae1398aee841f15d47284015802a129c337801f0ca6))) (q (ReplayFast.packedGroup 6 0x2dd6227829a96df4c5494449ef938a27bc3574b41896257420cad27904da54d48dc8e8522ee1d041ae930908fe4b842898194963f49e41368745016110e60b0843895bf071492f4977a40a445a491c01324fe05fc3c74843a7c601cc60b46d1a02e46ea354c50b0a1a131c8eb46558eba1d6462346418c26418c2f3890a8afb18c4161935489bf2b1491d8bc8825b1594096447197fe19545fc4437977e2a0c0e78bfa876b14ac5b9437789be3b2219bc01b2c9d0ab66d98dab081e36b20d7d25d1bb90686491857c82d7004c052d49d25ea09c413982ff1ee25a941bd839d00ae1c0c6468109055a10843538337076a10dc0d082ed2122407c0af81af06ee062c91a8977014a55f4972916f11de05aca1840a5824e08841848471014a3ce456f941688e3343c79e8f131daa1e3c92984471d210dde02b83b525ea09c4a4e837b055a1a9c0d082ff191a10dc19b86a92d4a0424110870304e608541ce81ed06ee029488c8127182e3b521bbcd091efe1e3c1d79059087e0dda0d0c72322720eda052c6910612068405244379ee2372c411909121410686158847123461e4c36840a585621a441848d0b0f1e1534a5f8f1103420dd44218845014a119421f8f90814b0ac417f86cf0c2e41d405243b5885e0ab219bd2f5055a015c13882ff1ee252741bd8157085e0cda1bbcf391f163e242d88c00866f435c0ed80d0855b015c17f8f71293a0dec1568157066e1b6c40590912a450cde15690cd0d550ab697a827305fe015cb319075293a0dec15687370e7a0d0487494be855b4bd417f805704e23dc4a4e837b0d561b6c156815f212203441db80f1240a1f7a156c0572cc60dec97a949d05fe09cc83a94bf0149042602b96a5293a0dec3a685e5253a4c5408486ab19f21c641db81a70aca2e5c0b1410980ae4bd4353949d21ce0bfc7b882ad0366015c94e96a507a64bd43538109088610fc8dd903f266a1c8c91a8127087e110ca4e854d297e08541d789770a6a3ecc24e8a78855b179458f410980ae4a742f292f504e209cc17f8f712d4a52741bd83b3076a0bb40d3817f101651bc99f8641086e0cda02bc109253a2d040c5805702125a9410a868704420ab4686878e855b085402b868702121e3c5a0818b25ea09cc17f805720ea09c47b896a5293a0dec18487351a56345c9648341055a0ddc41e880d2342335c9f58d1c86ef062c1bd8d2b0e6e1ce497a8271293a0e74184837506ee06940cc8791170e34e468294bf15e6076c3204b4180ae5a9410a92e30e9a2d5c34382f7844234340f6c1ed1631015e08492f504e20bfc7b896a5293a0dec02b924d25921bac99882f7259e0eda17bcbad01e6115a02bd2f504e20bfc7b896a5293a0dec02b92c9168203420f6d65716dd015e97a96751d36042413896a5017a02e497a8a9f05fe3dc4a4e837b0f1e1d3c3a6822100ae058c67585a903c20bdc8be83b7175a07b202bc0bd01720564a9181db175a44dc079819102522dd402b4ceb8e9a08843a780b9149233ac6878d0b1a12339c3c985be99d71d343a787f325ca51d467552e5abf6303274dc4351d361ce4971c1090f1d3a6ea4e815f05fe042497a82711ee20dec2ab924d1d364b3c1db8bad21aa115a967d29b240a115a084c78d21d21e34830837b293a5a94964878d05fe3dc40b1904d003200bc829877102114b26599946ca11b129c82a4a9b8fbe423454d46f18ee61bc295ec02b26ca0e7a931c0590722544ca84923302b24af4931827304d2004a1c2c74d07094af61f78cf12b11498e94a958d24c54a262f294330e9a24cc136927d05b24e5c57792552d624acca5c88e72742413482949cd8bca2734678525f8a3a3ca281cd27b2071493e3af881d2a5a1d2c0c3922789ea13420c3c38123f61e9ca96920d240e02ec15f83b7052e061c838521394a6481a906d1fb2639366e1a18d9aa3f74c54a4951f7964a0b120ffc26d05d22b8416f81ff060a52e28edc25d25e546ae33b93e886f317ac1bc4dc7894e56ca6e2cdc71b8a10346e14b2b843a086c01947e78e7a1d14595941880231a0c008432985860ca43f38631063e225a8d0c2a1049e51928cbc7490c0e28da109c1f10426093cb5050978322063408196389e1f55f40e78ecda32e2ef262cc5110a1a130c54d4adf9d9a05147874aa795be2a9c0e28c5898bb46ec85a80b90032050a546ca8d038a425c62e43798d020de2885c1df0ad1381e03f96929b2b381c706853b1b291e6682787989e9714043194f49a81248ac38f4f478ae645026d4cda9081636aa2f6c3810bda524a78ec565281e4ff21f0d2b30e8a0b621b4c73b06bd0b163a689330bca3c5c136943322ee2bbc92a82c52566239c1b4904d07c13c6e25387769e330a2c1104a9391da23ac446904f274908fe9af823f084d29be0938eba94cf2a4c5378a669d0706ac0d6932a9aef501c80b94610dfd33b606591a09377442c67689bb029635da676cced1ab129be16a82cf14dd39de7418f1b1e3a39dc01e8f189d0705247414a9385a20b3c5494e839e963a0c7a3803d1e91468605c82f494a7033c8d54a4d94a629327dac04323760bac14d418f83223ed40c74e699cd2032c8b0518da7220d6a8bec0192659458607782f4a29b010ca1791baa24f46ec0769610a20f48340b19454a1e30adc8724df9881a37e26bec4952c5a) (q (ReplayFast.packedGroup 6 0x3d042d982231f4202bc0b2817102d23b6479787d914923e9429b845f018e243a057c0e11d262a347d382231f42068c7d181551f5203a47a085b300c2012406991150f8e1f24400887b092e02bc8f581490a123c52111c1a31f4603ac7cc806100922a347d380bd1a260f0c85e8f4b0a023eb431f870b0e4a2f520d1ca8d1f4e11840748f4102aa3ea40308049169e21d4439885710d21f0c8f480e11d2603a47a087d71db2034c05c808b044605940b4853703432924797415580c2068c7d184191d26374c2338fa1024b2a347d380eb1f3201240928faf13da21cc3e18a8e824b017c5468fa708c205547cf804901a604944e285ab0796125a0aac0e91e8203ac7cc807722661f045474125951a3e9c1de846100be012429b81251e5e154c7968fa4824b00ec0748f4101d63e6402480d302d244a40aa83e3054603dc07d84c91f3e3b640d080450249119ea068dd2879721d442b8bc08447034c05c87d70116119c55341a389ea01865468fa71f5601842d887ca80db3cc496a40619f56068c7d184191d261f2c03b805f151a3e9c231804901a614ec0308a8d1f4e118c6e980eb1f320a8c14f8f9f1f2e088c43988690f8601b47d283c108d22982036c0d301761a9c06b8f6d24ea09dc1aa8987011d01867d783cb1f3203bc7a0805f00922a347d385f900da23c443a88710e122254366806080db2a347d384630092034c35f806d0e13012442b8e208bf33d0403b8a8d1f4e118c02480d30a7706c48cd43cb80ee017c5468fa700920a9438485f90f95068e4268fab151a3e9c23181a30f9221ec11141a39f56068c29d8fa5079602d46e980eb01d23e647a082a5053e3ebc7cb86a7215a035c3eb85651eda3b64b3281fb1711261e0b48f2e8a772a347d38463044621cc43487c30a7618e67cc80eb1ba514ee5468fa71a260a8c152829f1f3e3ebc7cb84191d26035c7b681fb0a763e8402a8dd301d218e44c38f408a77243c29d8a608c7302f405a83c30066101484f86390209068e0d1884d9d2610660708dd2844701245468fa701a6125a0d1ca8d1f4e3eac231804901a601dc1118f1500b6068c20c422384461f2e7a087b781d2374a111cfab033601dc5468fa708c60124069822308331f2c8cd4223837a012454689f709fa175a024ca8d1f4e02f468982231f52104c20684191ba63e847d18fad01d6038407483c31b9e3e647498f411f5e1c242d982a50f6e3eac024819b0c662134282805b1e291ede5468fa704463ea46e980eb1f3210347d184191f5a104c7d08dcf1f5e0a9423280e91e8216cc0708e9300ee1c2406985091e2a016c0cb87b6954f3b643ec8fa480932a347d382231f52104c7d08dd3009210347d183c3156d088e5468fa7017a344c55382231f5a10546e98fa101d6038407483c309ea3e647498f41080a13f42788fab0e1616c40cd8f1500b6213415182a5053e3e7c7d78f9706a218fa426ca8d1f4e118c03b80d30f6d088e5538a8d1f4e02f45568dcf0c5e3e8427e84f51ba64b5478a8fab01d603840748fa50446016c7cc8e931e822a3c3e0884d112a06c41df8061053e1a443c8910f1f2d2ab65538faf155a3eac27e8f1500b6068c5598dd28ffb05c43fe8a12956f02d492a4ab3951a3e9c23280d301d603847cc8e93054a01dc8a48a8e955b13d4553ca8d1f4e374c7d18407281a3e82547c0d722b63db2546c0ed1ba51f660b281691e5e040c3ec4a6186aa3cba4c3c7d71db1249e86d959a922333cc3c7432d8bbe027c96984890659243658e87de91031724808485382b62d423a8c18b28951be649b8012855b24341eb892682eb1d343c79315022a24449bc81750ff640fc4079547094212a4174844d052e36e488741758e9a4c5408a89110b1205d410e93e5055a178c9bc9404855b0454488931508d60ab4306873d0e8a3f1c8ba8d850d6e1be493885c88df33f1c6c286f51c9d0ab698a811512221d343c780590b1205d410e93e50c12113c15646f58cc2197c58442ad9f8e45d46c286b726f249549758751055a0a2c8398aef0b7e0dac1d4879722122414abd86f5182d0ab614b825d0ec634220bac46b27ca4c543a6927b0c1e4b0430a88d30e7a0f5c0ba8d8522ea1e3c02c8ceb06761594227829904ba099415682e920a23f1c2e48a412ac6214c4638b0b1102315c3278519161d0ab693d93e50c2a1d343c7844925820cec6758059262a234c0ba9379189e049c307873d0e8a1d0c235858902260ab47a482eb1eaa31ec3d0848ba3a21452156c1e722ea36147e38aa70d6e122c4ee8b0b055a315a245c853242613da0bad2c127ca05d459886150ff64c5446981270c1e1cf43a2846b0e9a1e3c02c8fd90aca113c0f38c4f053235644ee8987068a021c1aa89d682eb4c5446981270c1e1cf430a92c124f611ac9f2874d09161e3c02c8fd919d60cec2b28449089e313c17382e1001641445478a610df235640ba8ab3156e2a3476246f98df2428c0ae4a6196b22cf455d8a61168a2b7c5a14a8fa4f617244c3885320720ebc6ac8d710cf2199c64f8aad038a2bda245d31511a6049c30787450c2a4b0493d846b27ca1d3483a805919d6233c5478a531ab2481c4ee848b14ae1adc4294aa7880a294c6754a8d9566197c55c4a57951a295a547c12703ce36146ac8aa7151d34267e38c171b0a1a8c8ba4ceb8f1e) (ReplayFast.packedGroup 6 0x38ec0f2854e8b0732e42658cd28a9f1c841db87370e6a1cec3a5874f0d16539c284834110862c8a296c7391706496c28083550aca3c3407280e320dd14062b2852d0a02379c94e878f27262a542a7829b052a025c1328e3b0ab72c74391454f8a0215943c7873917064a749c989331bce14b48f3854f04ca0a3c486454f952a1cec9c9829706b2025c8e2872309420dbc185853b8ad252ca19ac3350019140629685650aa610b429d878f0e762a546e5835b06be490c04b84a90a0114ee2968431085a154c042802d00320c1c8d48dcb06be490c8d880970536159494e8a368a5b15942ad8933004a15949224501852e0a6c22d826926150cb635c85730659139e8be81428933045c5d143178086425a13dc56b10d905be24c8bf3062e48d45f2931515a605bc60f875309cd05be13d831702de019c4e68b17043617943b9918f164a30442138baf046600dc1a384e1870247ea13dc317262a12ca0b7c4e117fe12645f9923517ca3d5c34884a70ef623b443f8e9d11ea22a44468501062e4c5456994b502de09ec60f4501862e4c54a2444e7a9122a1a270c059062d12662b2929d062d0df6132837d06b90c5e604831717fe30cc5ea923517ca147c1ee877b11da22c443f94f7268624c218bc317181230445ca849909c23024039934911d6413c47688c5116217743aa85ab00ce125c9c183d7041a46d434982ff28464bf460f44e189320f8c6044499981230449a488f5115223b4446887f246a2f945ca851b1786138424c8c1f06c62db427383d71262130c552873721d1139e91a8be50a3616ac28084e7296912665e1923517ca30449a488ed111a21fc28d8e2d12620f5c1b1852d16d90c5e604831729c648d45f2851b0ef623b443f84e10bd614ec1eb89310986433c24c453b89c248d45f2851b0ef623b4446887f0ee60494296d4490a03088c04f917b17e5138691a8be50a3630243bd88ed118a22c403385df27064f3410683d728921a4caaf4317a46a2f94604831707ba2f52264c4b115250c5e91a8be50a3630240ef818b062d12665c38c1e892f019c2538dee88d30d9456944678bbe20d21f1c0a503bd0e2e8c395ea8693092c54341818d7251aa025c04b02060604091426ba3ce2a22125c91f07c6092c3b583970b9e019c1a486df150609ac52d8a790cce0e2c3938683150210668f3856f0aca15ac53d8a7d168229fa1c5c91f04960e5c8688b1c84d7092c48f83e306921b7c54186b515121d541354349872e1c8c338940284d7092c3b5891f07c60e5c2e780670bc22a240c583490eee23cc460862504560d3c13543498496247c9e48d4b0f46092c1f18a7914fe2c5454193c90aea0e1c1cb891f1602548c525917106ce06f493f8a6284970f8c48f838b151201cc54092dd06922a0c53a8a5b069608cc12580368693247c1c58a8900e62a0496e8a8314ea119c1a4856912ba10ec52d438b87c60e2c393891d0952247c6dc8344871729d448f896b15061d741f18a790ca61a0c52d8d7d150208cc2ee8037068a0e2c35a87170db2189403388bd116244849e7856f14f50e2e39190e521ce12841c543e3923e106438c83e314ea11a44b590e51506296c6be8233006e0ea41a2446987c629d448f8a8900e62a0496e8a5b1a7e0d2c541843b846600da20cc3e30832119c21d8a8888cf01cc2b48a81263e1c1421e92148877327420cc91f21490f8e48f83e305da153a1f1ca7718463a9c60c43cb8d064422166c067059a296a1d1c36b06da55e453a432fa0c2308a064c91f0de62a4453c8a5b123e29fc75a832f1502365c96e86b5150e123c064959711bd0cbe53d875f190e2a1c34086df2a8e43941c08a6885e70e5ca01839927890b26572869b04fb0dac8ed4119aa7e0462111c4b12019085e04c829683a7560c70841d1acfe3dba0d8d15b2299068e3fd8efa8343178c10d8b9719222b445954169835659ca0b2c56710a5055616982d1160d049609292ef04421a3c1a78f86824b557c766812505aa5582092d2ef05e21a3c1a78fda82330bcc1c59222820f16948df40e18eaa1952063cfbd2082187c81640af9f7e1874817408fa1ea058a045c537087501262308407009101860938123020e139202dc10109c1012606c8499011500de6e991bb109a016c7d587b71e822a347d385b108c601240698077092e21cc43888770f86200401b81d30116000401c81b11eda374c8e48f990592023a01bc0371db21edc7a08061017205940b481a0806f2a347d3805b1f561edc7a085b108c60124069803702e2046404540618a6e213403080c702ca374c07480af1e81031e3e58a8d1f4e016c7d5846300c202e42d8819b01c23e7c0638f150b0622643f18a131db201bc6e940fd82324452070c05b1f562a347d380e103a60e8c31c40e180b63eac5468fa70b62118c02480d31005031e085832e815f05c476c8045215d016e6e980c708ce3e840248a8d1f4e034c07580e101d202bc7cc8e931e823e8c03b84f50a123ea478a85b300b6065c3fe8f751db23ebc02281250f8a1f1c3f18867100203f429681d11e5e13240b29326824b01843a08a8d1f4e344c88a821702ca05a413b827d1e5e47c47cb40c79ba603a47a080af1f4613d42848fa902923c52057c4671f4203840928e9280c3374c0aa8fa900c201245468fa701a602e407080e91d26)))) (q (q (ReplayFast.packedGroup 6 0x2faa2cecc0107c62fe22c9c66d161d163e7308bfa8b1b0e043b387a718ee1ba42ce89608b173d84b5c4583973a2d622b0c2d105a62ca22aecd8b064a38722a9ca6714b1153e2c4903089ff294c67680f31dfa46cc4cc4497808646eca06891888af3bb43c18ef6883315bc81943f9a37a3a2a1d1cdf10f0637fa1a4c56f25390b26afa870e84f7163413d917910b6115cac782c910b652ca164c561270221b213dc58d260e09ea07ec34f23c5036606c80fc84f716342b0918a84971bbc9124173801e4022064c2c915021d348f080c90342247c2a98eb504f62a22064c2cd0342092c0648a7903424c54525874d14f60d24544952711da23d443f88a921d229f4875878f0ad629fc24781732189092e3a690e9150606841a483a31512531c476887f059a4c545258a7b049629f432790eb07ae0d9c531868d242a05d21d1c1a10ebe0b3498a874d049620740c39416859b0b24540931523f90b2616681a0850f1d7c983839105fe13e41a0426b850e0e4417f8b80834348d413581a129623ad20d0c26b14f60b245408a79034252c453f41a183422a1c5458ea1254e1ad435c85750af2019c7288a7c859329e413581a1123e0b245b792db282d0b2613592db1516068454380670d7209ac3a58a7b149652c453f848f06ca29dc10a878f14ea15943ad8a7d201e05cc4f3426b95120b24540874d20b20b2454081a1150e154c53c854f15161d4c53f848f107206042ba857900ce385c53e41a1951648d453d826b1502016453f855d14f2068454484190ea61de42f284c914fa0e8c4fc41a184d62a0402c8a7b0d06068488488590bca485493d85890aba016453f874d123e0fe410d87fb13b60d121fcd21507ae33e4765842126b629f2135c2c915120fe413581a087f30b2424b43a38d6a2a241d184c307f2019c36b8a830cc6244c2ba92a887f32a241648a8100b21a4420c41a180ce092c54581a100ce13fc1fc8a8089ff019c27f929f14f913fe53f8eb514f215e41fc8a810d0640fc2c4861515063d248ad92b91212424a0d0c76307f22a04341878725a229ec3a6824b1516157453f891f07ae160c53e857922fe21f443f904f11464ae42da8a830912178ca0f911b0e4e1ad43ca879b0eb60dac53a8cb1172e31b40d0912f00d213fa2c1c3f9253e2a0220cca7f00ce0fe4540841914f6092c545855d151214d498a8753094e1de447688f311d621fc460904f0b060f5c94f864e8b071d4c81f8a8314b617843628bf1257208cc31189fb0aea29d41fa8e7f14f910661258a8b00ce0fac751903f15122a0c25386c5084615e44658a7c87f30b245448a7914b619cc20c426b85922a243a5826b15061a041fc8a452cc509ae53f855d14f209ac2b2856f0ae629f453d857907ba193caee8a5b26b6220c0a88421116a0f842c7426b859209aa2aeca7907462a242ae8eb50ade4b6c49e455d94f20e8c24bd4b115110e8e16485251502016453f432f8cfe255a166c2c9065e2a22164c773059a442c2d2849705922a2a166c2cd151601cc5928582859b0f8c3b983a305990cbe53c83490ebe0cbc53f8c872d0a29ea197c91f04f50b26164874b042a0cbc53b42c985fe1dac03385f7123e2a2425382c91a964bd435a825d26320834137858b28450b2654482c91506164c35a8a770722430c54384a700ce3d7461195090aba09741eb931918c2083446288d70b891696544910b092e4b0c5454593a2160e44adf449795121d4c24b8a7907ba48d453d42c980ce177c544910b0b264d2447688eb118a413c2d28a8b0d8a0b222d2c0670bbe129c3aa905f041a29a41a4911f0d460b1cab845939512019c2ef910b269223b446285a51516352c35a85928b4b2a249a488ed118a019c2ef910b0d8a164ea83869a859b2a243a98a63059a2a242c1cc1907c629da1d1ca8914ee0e8c48f80731266431c3a88a7d0d6a15e493e8a7f0e6e41622aecb252a1249ac03345538a2e0eec535454f8cea29e2296c2bb223a0a52086d0850ebe1d2c2c9921b0a5a4494086802f1216142a296c50d2c4a18bc5074501a3060d2a25fc3210695116664b872088af4c1c2b4443980a2594a218d2090c1d10b630590191655021e17f8086879f52f438f436986d2444c9154369a45641b41e7861282bf0304061870080cb3fec7e7400f8a0215948a0800e804b1d34a3b400f8aca4a742b2806502be003c21880250e7e3382007c00f0aca10b2185c1ed1a0d003e2b292ad001d09be25f8a80801f019400784a9094209bc185835884df01940af850104de171a007c50100ca057c137856508ae3c3407180e5001e50e42e3400f8aca115c032850102be09bc78680e50e461c9c1b486310c2e034c8a287030f1e32fc6628cc1049e07c41508239101a20ac0078cc282bf159421a8dcd1bd225544b786b10d5e10e40af87430dba202c58e855701222a6a216c01726ee4a3a1b4c4571fda3c32137c15b06d22e4a032d2350aca019421a850108b21e3c39d945504de00946e58d35085a479c218873b1b961ceca2a801b04de020c58e83f308b653142e38c371a2911662a9802480cb15943c785650e721d3c2ae925b1706155c0b0852d0fbe116425084a9165a01948d98e3b0e421cdc3a5868b2222539c27a85828a5b1ce492d835502c215942ab8b830aba1d3c635852d094a128425480652366) (q (ReplayFast.packedGroup 6 0x26c41248bfb05e62dbc5fc42f382ea019c2f5806d23ce164cae682d90d6a111c38782c7211509263818c0302ea019c090806d1362185c35d819516de0dac5fc83f708e2083498b870e820f04840ba806700da041c2708bf8820f05d4033968517ba479c45a8593020e0f745e6410780da04844d8860312a608345fd86e91cea041c223946282eb04840ba82f304922fe40ba869100da048425390671806352c06483b50d6a1dec8fc88f2849305d4184869102420e744d589af0e9a09242f1876f19622c3c60084a725ea527412e93150b164f2460186b92b664154211916f05ae0b2c0d288ed11e60dd446287b9107e4ac463e870c849305d4090824905e70854600424997f605d409095070d4505d6587817518022e9c4948bfb05e62fe47e588ed024209243b3853e849305d46008ba70eae01b41798bf912522fec2f194331f9623ac827874d1362300c2d286b90f2e49541b5835904d250120bac37917ba04841798bf9174e3f145f58b0f096205d4329867f06022fec45e85e10eba08cc46288e32ac60be412e907306b2300c1b58e6482eb01b409082f317f22c3c5d386910e064f940ba8efb0c1a2fec124873d0d6e08cc3308fc90f0a493c2e4417580da0bcc5fc93e506f204845878ba70d221c0c5e6867902ea2fec12486b704663f242e4924f285905d698a874d0ec2178c41b940d02ea35c21bcc2f306922fe2180c2f317f22e9c33f858f161d0bce09081df18022f34335874b1f8a2fac8f0827d979a2f7475a938684cf0dbcabc412182422c3a111c87f111a088a090c12105e62ffc33c8bcc82432eec26b82f304ce048428b8bff06022fe413e8bfb177601b4a40877b11e61ee447688b1231e019c9e68ae320b90486133837906022fe45dd827d17f601b48c78067290201b4a848269136215cc919812117d62f742588bcd13fa4ffa1bcc30117f20de40398c00855b236c843426798062eec1798bff00da099c0339481262a0cb45fc426784fa2fec2ff86b50dda0bcc5ff8bbb00da520498a809f04ce09b45fc8b0f052e083416a8efd055917fe13e8bfb2b9a01b22e5c31f0fb5171633e859685e701b413e8bfb10222eec0338bcd06f23004253923517ba55ec83b8bf9262a520213ec27d161e199c5e6427d8c2e2eec1798c0306f230042bb88eb209e09f45d390870d6a01b42b48f1700e62fe213ec61706f20bcc600857711da23146018bbb04fa019c2e290c70d6a01b44d882ff04da3c5c93e92b317f21d0c39b873d22c6083414c948102b202648cf427d8bc21b1434d827d20a9171603683a586d655e21ccc233068a00da1bcc37917750bce5e682f3074a2ffc03689b10b8a2fe434187ff0731171617983a517fe01b4b428fc517ba0f745f584b113621d7c8f385b300ce3ad49cf45b3950a1b644098e33248246c42e74399874a2ffc179868319390bce60087550eee23b445883a517fe01b44d892f7262a41842b9809f17f22a5414d85dd00e608341cb876b0bfe4e0c1eb80670db2204c2e782f3073210bc8d843a5979a2eec1808bf90b66019c1d293cf0c490e962d9806700da22bc45888bb11ae4ed41d2842109122e14a4045b380da0e4c106908f116a23cc9a484d798020de696d948086034c5497b41d1a62a47da036c301174e07440368bfb0b6607e42f284710e7a1d0c2e28c010e962c3cb0a957d044208cc3448f6e860307440368bfb0b6607e42f28bf90be61d145b28bff0b8a3004587889b180642dca4b838729dd07e6a4b8b0f179a2d940e88bff05a201b45fd85b30b8a30040fc83792afa49ec678902106020d0c3c18ba712ba50341198dd11bba4dc492e43018b6607e41bc957d24f6074403685c518021d2c26b895d084e08fc18093c9070e515a26bc0370b6607e41bc957d00da33c481085c5180207445fd89b104662e9ca068c4503a654fc9078d9b0dfd07e60e8806d17f616cc2e28c010442444c99a81f909ae4dc48e485cb006e08cc5d392691455172e26b91c903a24dc403685b30442444c99a8bfb0b8a30041a18ba7046618743058c8a89af2d940e88bff05a201b45fd85c51802135c1a18ba722b608cc6e844d796ca07445ff82d10823456c6f8437983a22ffc0368bfb0cc22d9416885b30b8a300426b8f7d08221a241bc895c89af074403685b30b8a300426b85cb14561a24678923d1b79172e0e88bff00da2fec33085b3174e34fc1198dbd1ede48f4678868889af01b45fd85c518020d0c5d38d3f237a08cc6db441196ca07445ff82d100da2fec2e28c011ed608cc5d3837986863dda0e8c5c5180207443418bf900da2fec5b28b0f1a8222e440d957d0ca6525c12c8233042a2e9a0e8d4970b66074493d85c518021794208806d1456172c5d38bcd17f62c3c119861c83a31714600949714562c3c0368bfb174e08cc5fc957d0442196c0e8406da92e171460087610b661d2c5b28b0f0c9e0d0c1bc8bff179a0b4433c86390cfe49ec67c878509a2135c036464f8b8a30045878b6514e65824abe822117fe0b447bb91bd1b7918e65878b6517f255f412d88151162267c312d23517b9188e48e88808c3b199c2358de08b8b505498a8bf90b8a525a2fcc19d141517160b581de8b67004ca0a45a58ee600bc98a876d080213141f28af48a7f4c54565888d10fe1dcc3a6878f246a15945ee957b0a7e) (ReplayFast.packedGroup 6 0x14443a384bb0e1203243128d651ace35b401e8d6a8e13182c99b42a9a37a503402191bb216a456c8ac80b901d200640a180c90552093c383ceb91da6052475946cd8ec64b6c87d87070df61b32383c707024e101485e84bb26651bb605c80bd23aa050a36fc019003a32840a146cda5b61b34274874b1ada1e3c2b58eb48d9b1d8c3c2936321f61d2c83583c30186033424086cd0dda050c287962520ca12ec8268c1b0dbe1392376c4c70a1e042c8d68a268d9b0cdc0298afe8d631d8c96d874b0d9a1bb41e187090d625912384d40d1ab91bb6a06876321f61c22366c76325b643ec37686cd0e133574382c321024d1b368de804300de456c8ac8ed700161b341428ec68ddb1bb437dd1bb216a02f463a46ed8dda101485e80cd1aba049c89696348ddb1c1c6ae46eb9dbe3b842098eda8dbf0ea41ad46dda3ae1b4e0858f7a89ef13dc854431186d60c42366cedf00163b7483c8eda8d7f242c91592768d63040465981048d4b4d8c1d583a9215228dc9909125137504661d4811901764c72023c29b008e376234dd0471442398a34aca37264119c67678ed308263b4232fd02b207a187c7dd4655a5d23772327ce2b081238da320c117019118e694180d10f4e0adc3914625a2b203c44dd461d8d4a1bea27bc4e5287e051c6bc44e5971e357a128cf791f3609449d4433f857243c2190c4bb1ccd0aa673b8f4d1e3e051477241f583ea0aa479f82551e890aa6128824f1e9d07d679b8f3504a63cea0cfd40d00de13a20b6cc450f0613da07dc067094e4e0a05ac5890969018680583090102020c03f80851e663f5475880611e4e0c9c1928fc1202a07d40cf80b51e0203ec0b6833f02a61fe434886950fea1e44406815f0c2e26da05ad00b00c23c9c19080831faa0c9c19282a900fe3ac40138029061202d490c93210ae212ec88c84e50c12495a05acfc11f2a3f9c47e931080c3018478080b5212a3922030c30901023ccc03f8eb102da354a028c3eb00063c2c028806089db2a14868839701a113860c58776847b003c2b783e500060fac0b9823d27de2c82030c06109d907465b784e103a1180e33f832a82bb1a0c0ae45ff85aa14fa2f7c5270a422f722d2cb0b022e2aba1e8c3d1019116766d48db2821b04349d145938eae46aa2c7cdb1124d153608b8ade8a7f1a446e343d589760f521f6c1ab07d9138e2f58b70883b1cf420e44d7a81a368a262c65f220912fe05294fc84f709ec99244798bde30ba20cc9c9083111c60b78c1c80e31bac0384459898a496207fc2e901fd107639b84e287bf0c7c8f943d98bd6395a1dac5211e0508ee05c823a86f302944954049814a258201dc03b00910cae2f1874d27ca10c4a02839f05fe4af218ad315179d04368ce90a70a6604347fe42f9a31e461c9fc42f3831645ba16eca3702c509f6145872128821c9a12dd01b15e23dc422c4231ad7a4c54162422f912630f20d1c60b089e445a0aed547101e11e4174938d262a12a42c4923520621fec093860d0e861d14538815c830b1fec81f406d80da04840838bff02ea300458780f9174e077c1a58bf9094619f45fd8233034503e60ba8c01020e2ffc090818b01f22fe40529235001e019c13e8bea81f305d4600818517f61d540c58a7f161e041c5ff812100da2f34295877511e6206443180f90d6a49dc6a584891806107c20e86c507ae187c0338e8904b103e6036810717fe29fc180817518022f3429580f916a6392a07cc06d0242041c5ff817514fe30040c58bcd0a560bcc94e80f9222e48d422785350c8103e60368121020e2ffc0ba8a7f161e30040c58185179a14ac179871717f61d543ba88f3103223b443f874d073a09dc4d589af041a182c12d8259046208bc91a8bdd0a6a38fc8318e0b1c4a037ca04832b07be0f6416e8d87105603e43d842f388d62d4c724418582ea30040c58121020e2ffc03689b10ede2c5460181850e9a507c33e85e3043a086caa384a30d6a108c2ba8b9719ba12fca2d418582ea30040c58121020e2ffc58a8c0322de23b445888f30ea601b41748bf90b3a019c4619383179a1ad410696c524ee445c68190b282eb29fc0ba806d0242041c5ff818521f60be41798301a2b63ed217cca1f208e2b82179c12102ea2c3c0c290fb17f62e9c119874b1bba1e3c2b78eb48347161424a8036830b041c5ff812100da068c40781dd105a1e0c3a5878f030a35843a5968520c21b4c5ee41a380da04840838bff0e960ba425481a306860bca0d1c10717fe2f340ba8bfb00da048458791590cce12a43a582e9174e08cc0d1878305e723744a541a3acfe37820bacbcd00da04840838bff161e437c3408517101e1224aeb8bdd02ea068c5fc41758ce64f62083c12102ea019c17c8bfb05e639746018249174e1d6c036817500ce0be45fd82f323ce17ac08389071122573413682d90d6a10843cb879506d615d493c835d02a215345f5926517ba3f4c298962485f30be460080c9020e220c7e292db2d0a2fac5658bdd1d6a25a217cc10711e61d546f94107820e30041798bfb0cba048412481df17f22e9c3ab88c102ea019c381806d13623c5c98a86b5161e08cc6aa95e511d61cc4418831506d60652179c17500ce0484600824903be2fe403687031362463c5b7424982ea019c09096a500d9041e3dc81070e0605d4033806d25b6))) (q (ReplayFast.packedGroup 6 0x18a089c0c9011a014c031938b0ec21e1487d867f1ada1484089905b0ec21e14086938b17d2437c5f280c90cfe43ec3a58749035a17d43178d730d72019c0db927d044106de3b0878526c6061e0918186835b1d843c2867f26c6042c51b8186822735b43a186290bea35148be8d64811b2d7c3a590fb26c61d843c2867f0232014c03190df17aa4e2c26f808d133a03240d681231376044c9a9818703b20aec3a384c7236d06b6314862b288e13942c885952515061e08986371d1d048e86f90fb0e961b743698143242e02e4066920b0bad02365b985ab0ca628dc82d85f50c5e088413b820d2132089401a804d2b9a002c033953b0d72023491b406380a6032487d87610f0a19fc86f874b02ea018c51b81230c5e18dc0c38d8902ea03247e28104830f43ec2938d6d1bba362435280c5247e38642df85090a0d048e06485f50e8e130c25d8709020a048c24e4105958a06dc5b9406380a6032487d8761181e1e1433f81050e8618a431585f500c600641738eb50d4a4942082c17500a6032487d87610f0a19fc86f874b020a061c1e28ac516e60aa435481ad0dba31640f242a981921d843a589bb0da6485c2fa949f098606de5e4854d1795061e2938d6d0ea217d425d8fc7091e38fc091c4ad028617344dd4105a6c605d402980c90ec21e1486f90fb0e96100c31b81130a12041429390a91c8e1b746578daf0b6238fa082d36300a603243b087850c6e044c87d81750e962b140e28d891d6a137c0c38ebe80a743ec3b08c0f0f0a19fc86f874b024e0c8419b88d10976100c31b8629024604144ce8053280904160ba80c90a4e42a40828caf15a6123c71f41238c52048c0934119819243ec3b087850cfe1d2c5e78acd036e0464093832111a218dc31481050a4e01b4091ca552c9904169b1812701921d2c8548105075e048c6d78a55038a05d208cd0fb0ec21e1433f81b701922f3c15481191ad90aa6293852100da4e2c5ef41b7979e03248de940d237601bc85a915b033e456405d801b27c62f7c33882450a421bac1278ee4830f0ebc36e862b09c904663b087850cfe04546c493e280a7014c735411393760ebc27b40a180ba5902031cfd318a6143201ed2db21f61d2c3b18785007a045403180a122b6044c08c84e91b0a4de426f80c50466376c32a847525aa48ac88984b5055e4b448ba8fc72416061c35b90171bc504663058055044223fc3444113814204543b18785009a044c30584b51449044e050915b00c6045487d84e91b0a137c06282331bb611348f340c594ea126456040a1822a1d8c3c2865326c6044c05080c5058e0ea417482e10d1204646c28fc7036e184c6789175263a1adc2df870f11ae2354462904f0e8a4bf20dbc44f23cd0466aff844f09d1031608c80630226010c85480c501c652c484441198226010c03185108143044c0218063022a43ec05090a905520464062c0c511d10466a62801923ad03160a580c881434d8c021811521f61d2c1d780e5014203146c484df02321b7c859849c8233045422c4113822a4d8c08983af237a04640db84599376505a0dbc11926c6044c1d487630f0a43ec7e9835d06b61d1c3a2810b060a17d496a86ed24224cfa08cd36302260ea43b1878521f6445c344829902323f4c134835b0e8e1d1408585f50c261b7c8034119a6c61d8c3c291170d120a6412e82e107520b1c08a8653023236147e38879241a45d45208fee82270a6c03181150226505c27b882d0ec6044c0db80630e960edca1c835108b214448dd80bd080a31642a3c56b224d144608a82a989ee0322089d36321f61cfc3a590fb0ec61e140db8fd3010604540168019005e042c089945525d628f413885e50ab61a220dbd36321f606dc7e982a885cf131c8f642a986be47941ae41b7822a1d8c08c8d1b1d1a351c0a380c8827b130c8264119897644342744063a6c643ec34d403da6c643ec34d87630f0a4b6c87d874b0d621b3438282a9007a018c08c85f50a22042c3854119a29e131c87d93630e7e43ec3b187050e96143406489bb01c641c2031c03d21f64d8c3b18705055213941d480630bea1d1c08c850d1ec20d6a08cc4e526c60ea487d854680c7039403f90fb0ec61c143c2874b0032131c8a880a10a1604f417482e1051a440c86a8a1b0d123954976849d127e35ca01ed0fb26c61d8c38282a918ce1e1401e83af0752552c08c86890e3a0bb463f81b7005a00640319150836f17d43ae84c3097606da08cd0fb26c61d8c38282a9007a0ea41d7874b25a2046417387970bea1d7426184bb019a59b490581b7836e2764a5f9304836f29344dd81b71ade175c5738ad90bde3bfa3cbd1510216151e7e9835a82334b4487d93630ec61c14154803d0752552c1d7874b2a7e2ccc3ae84c722a21d442858fd30bca04643c787970a8e496a3cbc0590b511d762fa8143098641343ae4751898e227201ed0fb0ec61c1415487850e96139401e87970f46143428587470ea11e8e3b190fb0e0a1e8c3d891a70bea485c7b0875c8f631d8c3c286070c1643ec633874b271e404c10e92ea8f471d8c3c290fb04421a2451b829724fe485c1aa875c8f2f1d8c87d874b20e21aa23aec9bb13b229323a8c74b0ec61e1487d93630e16131c39fd1d7224a0eda385d1970be900f638284e5017200f40a184c70216465a01ec4e50016) (q (ReplayFast.packedGroup 6 0x26e4332896288b310d41448995049e0bcc23a89d3162a116223ac24f05120bcc0c58435089e26545198b15093d113e21a80590512093c03a844f13724b7423a8499140a412c5144499849e1d4c179849888eb093c4ba82f308e9113e3b987551aaa1de40649313161110d621a8289132a093c58b844f148e2f54637904b1445113e21a8289049e55548b74435849e0a2425b824f086a265403c807d00f61cac3ab87530eaa26e44c7818b134e274c6a593c92cea1ad42ba80672b86151221ac995049e113c21a87570ea638e44f54435849e10d414484b7a6fe1ddc33a8b08886b113c127843505122c5c4f287570eee5554127449f8eee1d544dc4459a69226e2227c24f0512113a21ac289049e10d4227c2f308b2274a21ac289049e113c02c8475093e1d5c3a98434893f0a2424cc24f0eee355432984a70b2e26e223ac24f161225444af8757257d113e127899503be0a245e789df0eae113c33d896288b351644ca444f8eee093a21ac289132a093c03a81df13d6277c96e8d5513710a2614489c7001e48d4476888d0761048e02c874d293a04241bd892325ea0bfc174826524fe069c85185cd240a1c8c39391170cfa15f4305812315e10ec603c807d089d0a264ca83b105110c0e44683030aca2862181c07900fa0c0a144c24f03be26cc14488ed086a1c0c03a81d100cd10d6462807d00f64ac4ab1928d13721ad46ba89d28513093c0ef88ed118a01f403d82892562558c94689b90d6a10d46ba8a32886b25ec1b3931512750a26033897b049e077c47689b3131e25342f2888d104a093c03c807d0b260a2435a820d0d564ad421a844f934249944d343b1932a23b41d880a500cd0ec646283971a9e4a32144c07700f60a221cbc24f00fa01ec93782f28607499491a8a0c849f0c0c4ca824f25b6273a1c1d1a520c10d4e1b18944866f4acc136830706ba0e54125432187b20b62181c303139e269c190800b0a622682190c00b0a2e4a84064811725b624ea181cfc5139d0b362d280c8855f18c462f4209839e4b3208fd38d0185026e13b8073013605ac08f409b8412026ca5042098412047c1b383e303be0bcc47688b104ee17dc1904209823e077c13b816a823f0abc10482770026047c2f8933b00e5047e104809b127209dc00984bb00e64a5c08f802d1c250826166820901360d9c13b85f706062b5c17988ed11620294190c7f301f50c0e104827702d60b361048363013601b41b3827715862f1c5db828385e63d7449b82ff096d08263b9809b03be09dc1b18b772a3a5604aec87530cde16bc3ba409b95520b3403689fd050609dc7ae8363132e09dc3bd88f5115223cc3dc877300e61dac81d83912a12544c238827302b20b9c24485a101360824ac042e78e1a1eb42da409b8ae6337c22d809b03390b3614182af84ee171a141c06d03be062c141956d0ef50a0e3b981df03160abc2388d4b0d6a23b447988b1118a1ee4adc94a5059a59d4141916316250a0e0ef8d4b0d6a1dcc157847111e61ee414194a4859b019cb0c80fa855f077c036818b1a961ad464680670bbe55b43bd88f711da2314b0b42a987060ec214cc74f1385093e1b2893a8187020c04280c101861aca112d0351b59080e9978294835f37140d7824f215237e460341fd8016573a0ecc083003e25b20e6d191053506dea59801527a906b64b9843b13d1067e174868e827f1dc409f89d706aa0d020cec08513a9012e8b680c880830bfc25d91191ab617cc2f8804b271606747b892b3164a09b4abc88e727e6067c01980410f41067e00c8055097a519c0b1419d833a14c40528d5b0ee212ec3a78fd9033e03f48cf419f809612ec404419d809612ec0e692cb033a52fc959419d89c64462081c0f9059a43dc0e28ac280971dc488c85f109761d3c7b892b304da040c025819d05310106136804113dd061e5938abd03922d1a07ec13f060600b43b880fd156105d63a68c6d0c123372091ccf50ed60a6c809821d05fe0e449838385068213e457d411b872e0d8496e811b21a22c74276812301ca1c8c3418a85240a1dac17f83912872280c1018c5e82474c5408d8361072e434458e903b150a1dac3a682ff260e003c9fb84552a265424302858a82370d841cb90d1163a2a1498f87ff0e4e42447ae4061803e14d4abd80608233209c009411399d21e3a086c1fd03f624b485d40b7824e3ee46c28d6e811b0aec69f829480c702ec8c9405384d20d6201ec5270235002e01e874b20c2002c91a812680172c2400580c91b122c2c2d285211ad9002e87d9159281a010c0648b09237a46ec03790b522b6067c41680bb0172006c00c8b0b0b4a09140a1852100161c1c3758ee51de607c41ee80b6807b43ec3a592db007a1d8486f87850cfe032408c8053237a503402191bb00de42d48ad819f22b220b405c8019028627cc2a381751d6a018c1db808d0e920d44149408d8e920d441a98e8d014e2afa031c4c3209a04140538ac7093e2b4a029c7610f0a19fc86f90fb00a6018c086938b011a044c2df8fc702461d0c31485eb0c4e17d4033917d0d72193c725412380a6018c9b187610f0a03240d68187035a014c031938b022643ec06280c90ec21e1433f8221146e17d43178637036e1d843c2867f1bba1a940918e18836f437c7e3810d0b7e03240a3927d0246363403341ada0b6) (ReplayFast.packedGroup 6 0x178c17f85870e9a50cc66e430381be118c181442b8bd6598c65486d70e96437cb048a5f1d82172c15d4047950a1d2c874804687a73dcc5cf43cf849e03449418721056e1e9a08dc05900961d3400991af02350bee1e78720849f1b942159228811f023c08dc04b049d023e02c808f00975af436c92c50bca046c3098f470095046eaad83d328521794b5e874d0ed20fbc13992ea80975af436c94290bca01643a68769145a046c5428e330f4a0af4a1385cf068e0d4486e9137238e53ac0508503009501a63b9806905f510d610d885088235aec4e485e30e9a50ac2608e450c790eee8ad940d0c250ec691a818b0ef63154961818b22de1dec1d8852315150ec60c5916f17d107869c29291269e47740f09165238a0eca1d5c80f250a551a047c7692b3243641c08e39002627c42d38163299e023a050c74d106d001e00380a08523001c14843a3800e44ca1cfc0070fc10d4e0039022869b001c3d74331800e1f52059c00701650c4e00387ce8607001c3e942fb8ede12fc17f833906d6178c9b9930d05f6450ca06850505e2415c1158df085f71dbc25f82f105fe0ce41b59373261a178c2829057082208ae2c1856116fe0b54581406986060bec03485870d1e0c0c8a183ef0c561bc417f876f2d2e1d2431882410066044412082ff28aa28ec95740698c6e5a5c115876f097e0bfc329820d234e4dd48ad806925fe145c3bd88f310320964ab043038ede12fca8642fb8ede12fcaec408d943e023213dc1232975028e61e8c4713ce30ea04bd6871825011e05192db0ebe09ec02391b10ebe1d2c05d86e70c72439415e90b3052d011e8d88b1d01a22de404b804684f746c48409205163a173c91a829b096a492469e40a38ebe31c47e6865904f6028c9c28e832a4a034217cc043008d0bce005932885bb38c43c18e34851359f4a1c424f80b23d7211cc6e705c61c820e0c2dd293902ae1c080ab231e0652076d2c302d646ba06cc3a31bf5034e353845480773a646c882811eed00d601a91bb01d23d640758fdb017a02ec0218ea91a4e42d48ad806f003600747c38ef1080a022430b87c504261f8c01b8a13048a3c8c19885050c8900d68dd80e91eb203ac7ed80ed200a034c0218ea91ff2017c23090b522b601bca0680351f0e3bc47f990b9050a409401d80c91612036416581c083e7305c0c58842826f073455540ad88ee502a055c3810bda09b4713953501260d740d986ee815309b417d40a38956025c0f940918ae60d349d9407d80b255ea03dc6612b5901e61118b8b11464a4a03bd247238501d61d581e680134c5456b400785120d8c127830311da001c27087551372062c3bd82f300f600244c4949512fe14a448d4009800e01ec592824f060623b41d88007860623b403d824f000e00243ab87770ca619744dc85eb00ea2e4421882f900f201dc4ba407985120024181807500fa01dc481807b210e1ad478b894480eb01f4003824f0512002418188ed0eae1ddc32e89b90cd2240c03d8981231e5734a698a32801301dc4a8400780ee254403b8303120601ec144807506da421c35a800700f23c5c1a94007860623b4144824f2092211c419807b0d22028c0048007015a02a405586cf119a21143f1880d105e08e41898137029227d41d34079849e0c0c476934912c501d6127830311da1d5c3bb80751372198c4cd407580ee2c5c127830311da1d5c3bb865300ee01d44de897480ef0c0c476824f00ee01e43ab87770cf628141278289060623b403c87570eee19ec03d8d55137217ac481908706c61ad493e897c80f301e403b830311da27ac24c89e480f301dc127830311da19dc7e5916f13d501de127830311da35a403b816f049d01de03d8289049e0c0c4768d5513721ba43b38773073a0d1c2f5807500f201dc4098ca90de638cc1aa8351248609cc73d8cff01220e7a1d8c2f313a50c0e91a8302872f10bc49286aa8607116444683b100f601d4499407d86c60a2203dc07b049e0a241ce8569094e019c93988c711de2224179877b279a145c1eb88f9060610d403e4303849e562c4d0407b80ce0c0c1278289073a15a4253807b118e23bc179877b1466145c12783bb00fb281428f8a1480f70c0c1278289073a15a403d839713a501ee1278289073a15a4181844f137201e403e807b1462291c17988ed111a0bfc98684c3143a49948ab8a1080f7093c144839d0ad2113c4dc807d00f6127c2ed872909c223b444684c708ea1ad434e44c780f201f40078a1724ca4cec504449f80fa01ec34f4475849e0a241ce856900ea178ca0f867d207e10c48918174889f01f403d8e948607127c3a684751372113c47688c5049e01ec26386a306061e3a263c4c700fa01ec74a8a3e898f093c144839d0ad212de02c811a893f11d44dc844f11da23141278289073a15a403e807b145e17841c886e10d4111d622788ed1366093c144839d0ad211d4a89824f05120e742b482ff261a12bc446807900fa127c2ba85511aad127e1278289073a487c2b44475849e0a241ce83910ad111666a88288889f093c144839d0ad2129c270877b0eaa26e421a82ff049e31548ab94dc886b093c144839d258615a2144c435089e2654127845903be11d45199427089e093c4ca845903be277c3ab82891e3511d64ca8435089e116412781df051245bc32984a70b2e))))) (q (q (q (ReplayFast.packedGroup 6 0xae0b580179c7202d400b802b0702524c3b489f120a1011615c94708057005c047880f05d2551c11c8381104250e4144929a802f005c0ef8b4c802f1ed400b802b008a4f241c38077076d01163da808f0ee6011400e83c507ca42d41ed4045878a023c05a8ddf0f6a1dcc20280b7216a5034022947b140d02de047818b19ae03b2015cd4b05721ed45e98017070e377c3b580b5011e0f143b9802b003600b40188405214a4c7459991371c262382015c76b166a029417f8c92802f1ed46a580b5011e00a400b802b00fe021411381cb17a611541f9856f1c0d02d671c80b506f202da05ac0b51b420e241c08c772a9608ec2cc40b5816a02de3b38773176502d671c93c90b1a0e3c0e09422807b032401e806c811f5244b2183812185004605b80b50d06023c0088b6b0eca1e1409880fd01960bec069864681fb02d4047874d21d203fa008c76300221a0c64a4011816e02d4047874d0016489c94f80ff019a00444a080fc81ff02dc341805908f503f605a80b7253e1a0c09884d30c2a18348d385e9219a441a05bc185001603f405a86830b12134c0c383cb0f0206b405b85150e8610c472d918706b102de94e818516d63f4c341800b016a1624269805901fa061c0d684d12cfe14c417283cb26a2552c07f8b0908d60bb43a6857319363abc09385e5016e03342508143234e27644278ae8816f03fc0c2800b0a6215cc0938b6b00b21a0c07e81872a9602d41768eaf0b12134c0d684d107961e04096967f05ca4d44047846b0e0202dc4ec8ae681ff1a0c0c280fd01fe061e1d4910881ff0f2c0c28b6b016a1a0c269858908d6002c3c081ad09a204b407f80cd0942424c1f792db24a23f4c826851481ff06145b5800b0d0602d42c484d3035a1344047874d0f1e03fc3a1860d0892061c8ca40ff830a002c34180b501fa1d3426987810e9217a42f280fe835b1a0c7a484f10049061e05a86830e9a28ec67c4185816a21ba09dd407239903f6341872723ce11248f380fd016a023c34187270e42185481f860d242a469c1b487430e7a191ca4640fd816a2dac2b985c681a702d434184d30e9a3beca0f85e307de087c27d8478816b1d343c780b50bca019205ac07d0c1a019422182d8815f02bc30d86191f6d019603e93e502461d3405180d300ca0c1c2a74065816a372c3a6812300fa4f9405180d30656019423b91b115e21c82032c07d27ca1d3409180a3016a034c1958dcb27be121488d9315016a1214240807d27ca1d3402c81230146034c19590750aea0d3c0328c13094e15a491a87712af63b8c27c833c81a7020c00b802b0182161c06940b580fa4f943a680b50b0e0bfc64885e70bc604ec07e8b2a827701f430a83ef016a01f42c3874d27ca0bfc64885e30bce4a5407ecf490f4102d609180a300fa02d4a0f860f0e861d1439e85e71e92122a05ac0a300fa03f49c7832b0276099405a938f043a048c051807d24aa096c577413b80fa028c07e938f065609f403e821d01464f94091874d016a034a07ec21d00fa4f94091874d05c60a2c84d87470e821d1430680d307861454310902681a7426c3a2874125d62bbc05f839a814701f411c80a30e8a1cf47b8824f01a61ea41ca83c881a73dc403e82391b960f22051c0a3024612dc2b4807d047201641a28bab150a06fc06980fd138a552c1e440fd923a076485840d380fa12dc0918345123a2a143b48bab04724f9412284310c1a1d343d493db182606b41e791b125d61c9c1e380e706a20a5a056c0ad036631ea051c07d096e0c340918c9d0a7501f6051807d0c161d3407e828b051e034c9578a450e45034e38b80d281fb028c03e86070e9a1ab48fa87190f1e111c14b40a3814603f41d893150cfa048c25b8dd681fb048c3419315296503861e98b0681474c5409180a32d7a0b12051c68302464c5429d407d9eaa19f403e901306762734341812300b203f42b483471826028c28b8f0b167e10ec5be40a380b2048c33e8683262a03f44e6856900fa404c19d8347006e04ec60980e102ba184c3a281850bce1cf43a1800f045e0d6ca5f8f071ea20c3c6218c470d8a028a09dc13b030d08be3a6901b0c662cdc28a94bf036a4b5a07ec123262a057403e8613139a179c0b9873d0cfa404c19d86831fb2003c043836f0942115404e80fd25290726475904f11da2314822943525fa4e2203eceef07d61a0c0918059069e01f429a8e0a830b42043ce901f03d20dc48c6415d85d65a7a09dcc13045e08cc61281c915b5048e091815d08b21a0ca5d813b057a061493b938d06fe2c720d1c34b07710616341834b030a0ba413d813b0cfa058c38b874d0b0a252c1aa878f06a20f84578848303464d348e583498086445a0c2c6b5027619f49af86830ca609ec5848ba1030a161401b836b0466304c82a8c82830b1a0c1a54163857e51a452e413b88c209ec98a818505d20a5c02c874d261242cc3c78723088e47d432381630276079493f4163a53e09ec174874d08c20a5c8598723030a1e3c22391f50c8e4c541a4816315c24e34216835e86930ba43a68461052e42cc391805904f64a7c0c2878f088e47d4323915d06924c54341802f0d7e0c1c1af94bf19dd118617482970e9a42cc40741858cfa0612091d38d024509ee9c6815d070209ea22cc34b0945113e02c8c3085fb3ec417e4435886a) (q (ReplayFast.packedGroup 6 0x2545a58ca509120f5c22d40958e9611c203fc8b10e9611c43a7803b0e9a1aec972908e80f3007c3a7803b094e172469d82c700f2019c3a7803b0e9a01fc6538ca280ff1d3c01d84a70e96442c1d888f30f720b2423840798e9e00ec03386c50d6e307a00fc74d0e6e1d3c54a80ff00f2020c03f801f2d8e4db40618d0d1a32338c01d828102be26144c589830d8a34ea03cc0ff012a03ac3c680790226041489b91b3056e3392082c0cf17c604143dd4113812a03ac03c80ff152a456483f918518c6006c00c82ef05664bd40a140798e9a1d2c34580950f1a1d343a5874f00f244ec08987cd03e6349a03cca95023e44bc03c87350e761d2c280411f8e9605041a58f5e823b210c0894105917e120c38f40958e961d3454a8221012a07b465f4095812a03f207fc74d0e961a2a04ac74d03161d2c04a40fd8e960d2c66340c38e96274203cc079013103063a68327066613e46838d291a3e34943c992e481331d343a58243012b1a2c66b4079a3820472026c51d0099011602294b1012901362bc8078808b05ac0228095042a2ed2022c09501fe002c0228761009a2f3c33f85e30862134420084f1133a4382026c0ff012a002c298806d012a1d2c8f390610bee03242b28104808b2f4402280671612013436280ff012a08545d080fd001601140608617011a08cc01b878301322f3c0088bd50cc217247e44099809a1b1407f8095042a2e8407e865b1c3602641748bd4808b0114026c0c117b1011607e804d012a479c060811f0186185c0ab836b04da065458f953506ba05fc0224157823e2f54a12890311621aec07e80c102da055a026c11f17aa1aec07e804d284a240ca0888b1262a055e5e7908f146a10ca026c157023e03f4060861706d616ac04a826d163e54d48dc835d01960ae44118493211601344df8aee82db030c0e84157812a047ca58810717a9047e07e80c1012a00440ab811f03fd055e0b68157176905b6584816b01fa185c5da80950022002c1748ae105f24d7c0b6416b812a1d2c830921c82af2c240ab839d0612185c50f839882af0834584809500222f3c32d839d01fa2e84a0892e716f657f4abc88af00da2f2c1b5879881fb02543a580fc81830f1498a941101824c541e240c1812a2d7c1e280110016185c92780110ebe366c1c380c12d7a4c7208dc2ff00f6019a07fc0950e964184a0840fda0c22d7a04cc6910e061e4430b85c90bee1ae404a86890c461a6c7e48233174102565eb811b012a0ec4475904f11da22c40b581570f2203fc07e8bd7127209b498a8bcf012a55e4049836b10f237ac106818b0bf9025607f9315012a2f5a049c093013255e417f836f256642ac0ac902882d703fcaec80fd17ae0f8c5e7874d286e055c07f95d901fa2f5c1f18bcf111e27f487c88eb209e17940fc96bd014a2e845e590f3218213241b584890b422f220abc0ff262a2dca08dc0ff01fa2f5c1f1831481ff2f5c07e941116be26741f180a5179e02dc0e840fd80ce2f5c08d80ff16be03f4885941125ea099412e949d06f60ec447688c51162129c9e6938319b6499c1eb820d17aa10840ae927f245a428c80f411b81fa17dc5b940ff97ae03f488583b111da231445884a700ce177c9e6938307ae0834349802281fb019c5eb83152822005c5ec8bcf17ae03f459d83152822048c5ea84a722de56cc35c88f3058e423421187b9271e0dacac9848900da15e45e588611fee0fbc89e40fd80b22f3a07cc26d0121031e25885790d8645fa05bc1230462019204ac073179d00ee04a803b016e17dc05a83b111da231400b80fe816f031c05b801700763d743b4803b01fa02d407c839105fe180490640fd816a019408d40c7812a031a01dc095002e1dcc07e8095002e00ecb5e81d10b8d04b600b85c681f3025400b80f9025a1ba478b85c6825b03e405b8017016a10d47ae40fd81fa06da07cc095002e03e405a83b111da231407fd38908ce4f5207cc095002e03e407ecb250b8d03e63b98017012a06da069c3051901025604a80d301f2005c3b99315024903e605a80170ee64c548c78687169208da076c07f0126026419b815902ae092a069c095016a0e0c00b8073016a00ecaea4095812a40ec069409581a6005c3b98b25024a034ca8480b72c3a17943a6950904e6544c0ac82ff135a0d843b4857324c641a41cb80d1012a55bc9e940d3816e005c7ae80b718aa034c00b8773069e3142069c0170ee6034c21a945c81a70ec447688f30f7222c40c580d317ca019c5ef80fb15c64f32069c0b70ee6062c1d888ed24660e4447a88a911e61ee43b480f908e20b9c2478223179502de96180b701a603b407f856d016a1e3c00b918f253a1dcc07e40ff8ada02d48c7929d169103f63428a9881db4b0c03980b7111e005caea40d381a6480c05a40d386c21a5c05bc0170b8e4b0c05b8015018f005c9ea40b7802e02d48c793ed0ee60d1c01b855501c102d600b856880971cf43a0804a815f004c4b3404ba4f21e7c93e403b8db23c5c025402b9d3200ec13c8e9e804302bc0634017804200ac00b81230ed60e1c17f8601086a4832047c4a700ce113c6a48b5a80571da459a80170e9a03b48c040178056005c3b9834b128d01dea9887a880574b0c00b93c9005607546a581db294d00ae01580171a964f241c38ddf1202011498181b32689) (ReplayFast.packedGroup 6 0x48d401a80450ee600ec2b48bdf036e575428f81650202005411188ec820343e461f4035808a00d40ef8079000e005c6068b110cf645bc475904f00da149408082e9290643a400a4101969a03fe0039060806b077c58887730d1e011433d8773069600d4707404f8b1e013a00ac00720c2005207ed34d0089037e339804481af024c43c40d58a4e0112069c0070ded030e33c804481830dec00992ab22ce264c17f92f5293a324c5d68159134a4a0204bc6b50d76025a053c3dd008902666b68043216a46ec4169127014e006405c92b6812b019411e408d85fe160203fc1fb234e441a03cc00720b101deb5e8b390bca12ec2b784eb1c2500f684e819c802b2b241b28bb9135250c400a8bed024600f45fa801700ee2dbc0334077959250c41b28bb9002a2fb401e8bf5002e2fdc0918bf3161a19dc03b943a807b048c5f989a9042a002c03f8603174a493c58680670b922fbc0468bf70d7208cc3308fc90f0600da00ad235159200545fa8365177201e402289c117e6002c28b8bdb277e228ca58803c80f32b2400a8bf5286201141b28bb9012a5a145ed40158bee01e400a40958bee26a458681ff0ce6019c1da80c880ff0044005924f02d901e6564800728620ec447688c511621dcc1b28bed1772005c1f192f517ee019c07d825d041a318466d86b508e249dc859911680ef50c41d888eb209e23b446282ff25fa10d45f740618be600b4139830501a60a74496405f800e1e3c2b58bf880470cb4011404f85765a1a003c0070f1a125a01cc40d0089007e2098044800f00e400f84a500ee001a00fc007008a00e400f87270e4633442068413199a373c665400799a6001c3a7874b012a3334022804f1996101c03c8cd0809f334c003804f09f232ea027c0990e9a1d3c6698095199a013c06096b5196e017c00f8cc5000e15d401c874d0e961d3c65f829b00c2095406b81ed19ae1f0401d863125ca33648b2898d0ea611bcabe83a3217d013e30b874d0e9e007c66280070072112c02784450e4e1c8c66883f3199e1214371863100fe117c25a8cc1197e0e7c0c98197240a32f2060c74f0e9a5ad465b801f198a00e43818cbf053620a4150829f054a33046618cd90dae20ea04ac4f5000d01e62e18534800f1cd439c80790a1e001c54b803880f3001c3a5874f00f2334c29a84a5007101e600f8cc50e961d3c2658cb90202572c9908cb7053632fc142872d0089001e6638095197601e466984fd199a017c6688cd508c601fc3a5800719962f0442b834b064a0c9c0608cc8800f01e466980951976334466a846300fe00e4381878d0e9a1d2c3a7853522fa16ac2ea91250936473c66488711982069400340c1803e06941a983130546344204ac12f0072007c39187270e9a1d2c3dd862f0d1501fe00f80df198901e63c685170ba201de3a5874f2af50186030914b197d018600f8cc480735a5c03b8cd6803f018403f801f0e9a1cdc3a580c300c200e403c80950282007c3a6874b08061a3c38e8a432121018601c80790e7601fc39a80c106720ebc04a8141003e1e3439b874b0e9e193420184fd0a12174cabd80611a6e424403b40c3a9ce1c6434740c180f20dec01c409580fe01e401c801f0e6a1cec19e83a92d1101fe03c8039003e1cec03f86370192030404a801f0e723a3c8de87bb00721e343a6874b0e9e32ec65e913f024e4e7434791dd0a69030603f807900721d343a583270182341c0cf8220818301e41938039003e01fc3188d4b0e9a1d2c106819f0d1e0a6406081e0812b0ebc1d692ba80ff01e401c807f075e0c9c04a8d0519fa03243c6814519ae41f4488409580f201fc1938039075e1d343a5818b019201dc54a822103da340467b8145197e41f4673407f80f21d343a58d27031601fc54a92ee80ff1d343a58221061501e63a5834b00f203f43c687cc80f31e343a6874b0e9e049c08e40778e9a1d2c977403980ee01e454a803880f301e43a583470e9a1d3c1108d0703da3b34297803b12f24b941b68d1e80ef01dc03ccc2919d901de39a873b0e9601dc15b82b5140501de01c8a9523de4b7c89b8aa080731d2c3a6868f25de030a00fc74d0e96007c343801f0e9a1d2c5ab80ff1a4e0ebc68283a91a5606643a580791826007c39b810504ee0b8403b80cd2cda01fc28980b11a764d7c5d680951a2e338c686805d0072035408986bd0d9632d2089c2b111f501de07f8079020a349c1d4801f2d3a1cd439d928b00ee49e403f41058e9a1d2c17b40ff803e1d343a58b5701870d3c693407f8e9617246558d3a80f3007c03c807f01fe1d3c01d8737241e02c4082811316d22c4c10880c282271d3c01d801f00f21cdc907826d0161041603f874d180903fe3a6801f0e962d5a03fc01f0e9a1d2c5ab87370e9e00ec00f8079241e02c403f8a9f1a764d7c68b861f25aa34ba061cd0d012b1d3478c407f8e9a1d3c01d801f00fe1d5439b8079241e1a4416387350e722bcc7378d310d56117435a90cb090634cc697850b0782145c04a877510aa23b4479886910fe1ee421483bf22fe323a03fc7370e9e00ec00f8079241e1a4432b807f1a76432c37f848308fe11746978d31078202546348854812b34bc6998bc119ae48f4696407f803e01e432b874f007601fc476857680ff195c39b87550e9e00ec90780b1058e1e34458807f051a))) (q (ReplayFast.packedGroup 6 0x1e40208bf901fe00040028101039201740208c2a80bb0bfc2c384a725ea0deca4e826524fe069c06481e503da0eac0c192770af2322431381870029001607f8001094e45bc47a88a90ea60104002944b04961ad402e923515d901761b580410a3645ac2dc83a115b900162bc82548003129c8b788eb209e1d4c13b8017016a0404184816f0d8254ac29f92d90bfe15fc16b82cb22de23cc40c804106ea20f441f88070166017400080050432096205ac04117f1021e02081c9181902163b98d22802f021458d8087002e5582043c087010a2c6c01d8b250005021e05a808500ca037400182ff0822086c83a80c116aa1dac1c893151196021a060c0dd00060ec447987b9016a10440228065162e03042628b1281bb021401d8b1a810b02d494f80b5010a1d4c06080150af2037403280fb162d037600a85791e2e1ad4ab68490818f146c87c88f5115223b4446887f02cd021606085ab010a005437c8c78810b0304ab680c7018215e463980b50b5643e4860898d092223b447a848908ca0dac35a82b1111a22a496680dd0332076421080850a7a150425c8153226202cc4ac8b051269076686492af00262ad2063c0c10a3643e447688f510fe223445480c718f1070670b801482431a3430740c180822c4402c806c816b0104588408da93a158ca5481a7038101ce17f800f04da5212030c587102209b413380b522ee4fcc21786db0942121a02bc26d00c20b7a020c07303b203fc03c8057011a010401d8121286a0e9406041d987c6023207dc8390089023603983b111da22c4479818b00ae019c07d820d011a0b6c046807300ce015c0c5816f20ce01e400b83b111da092491a8be927820112046c073076223b445880fb041a231403380570bbe062c9e683d70d2602340b79067039250d2046c08d039348d401d408d80f201cc1d888ed116203ec10688c500ce015c2ef818b279a0f5c349800f0ee604841d8818b002a0bfca1a81c903761dbc1b5834f011903061d888eb209e062c86390fd03761ad4107405780ae019c1f182608137076400a405784c2077c1d888ed1162062c00b85f727064b9404d805704c2077c1d888ed11d6413c46282ff25fa03fc1bc8b6880af003c13081df076223ac82788ed118a22c40c58309002e0e7404d827b00ae177c9c195fb0ea61ae43648cdb25b209fc2ba81a503ee10843d984af0a722e3400a405784c2077c02b80c11eb5015e130805703bd09ee04d826103be0ec447688b1031618449c18057173509e62ab8014813701e404d426184c2034c2e34261a46a00eca8e85c72b0201cc141949684231d0c108420f841e005212dcfff0029085e1c0835c82b30564136832105b21abc10b85eb2c610956007801481db03b443c424f813e073414d8417146e2452125c4a70845090e4cc88a684370bfc10d82692a824bd49fd423d8c5618d408e423b9fca3e4c1428eac847314cc11c41af835e011211cd08500164b0c1a242379376154a11ac49d008908c61a68854800f001c9ac4203800e080a117c0070669089e0038a1a8447001c1944211800e1f9a103c0071e9507fe0038a44801b001c00641f9800e414a0f9c007193507b600385cc83c3001c9ae41db800e2cba0ecc007286d07560038e588397001c85941bf800e19120d9c0070c7d06b6003862c833f001c27d4197800e58ea0c9c0072735061e0039286830b001c9304181800e54ba0bfc007122d05f6003881682d7001ca004165800e081a0afc0070799047e0039338823b001c3a44113863e1b5205ac5872af209b413391c508f901c600390e880a31dcc08080b500060d2c028915b1c16016429a4051808a14ac0644003816a456c4d280b5001204043b983eb0ade4f74038800300a2477c26c834b004a1a347074071800e0fac90a85e50d1a01c41f884190eda5932038c07107d60d2c1f28045234e047408992ff046a4d3208ec0071392427c25d85f8816b03fc05a4105800e1e3a05ac1010012011405a80071722179495a803b19e20f9c1eb93c72d7a2dbc030950b29a2147c8b788ed280a21fc78e8104816b040405a83fb11a61dcc004868c816b0404022811f0a3e00243b9914307ae2e4405a86f107de04743bd88ed10fe45fc00a856500b2109426684af24aa009208fc0450202047c02c8aa2823f00243b984710202011405a806717d2001c5c88181091e41645ee411d80ce00243b9810122861a343078745016a31045c88045023a0164238811f058e055e6b1829a823f05f45a5848f193104765c880b518821ddc475904f11da231402c808e816f159400a408f9d023d6c97e8c30801302dc0808065094e48d498a804500b22a8c004903f07ae003c08e877a8013040405b8065094e48d401d9315008a01645518c410eea23cc4608067089e31e40048367226a023a004d3150012207c560411d91da21fc551811e816f040405b81010bca48d401d9315008a0164551811d0ca619f4459877502ae098400a950b29a213240fc4157808a040402c92351546047433e93150ca622cc3ba88ed10fe0f5c007811f802a45fca85411d820217140809235008a0164551811f0d6a00ec620921507ae016494f8779002a23b4475887f209e047208fc5e508620e2c93d411d807645fc5ee89fb17d1044e022834b25fe10e4a3d4105a2fe0052080c073006b) (q (ReplayFast.packedGroup 6 0x52047c55f002902362a58014810f166c00a40818b3e005203fc15b002901f62b3801480e3130c00a4069823e081a02fd3d7027501769c683aa80ab0afc30e403b80761252028c1dd0015013e02793ec8083479c034403d8ec64eba01dc2c1045d00d61b09262802f5b1c2d14005ad7a0742000c07100f201b491a803b2472005491a803b00021da403c806d01fe005c02e952d0aea16f4064400180020154238400180e2005401a800500ce000402440239fa243b4b14400180024c540204001a46a00ec00086910e0600f49778022807b00f400b4041802e48d401d803d8a9a0322002c00508e201a407c805c800b09b402887030082017405280ab007a00d4043800500fe17ac02f82d9041a108414a89cd00fa0b1c9778d4280ff1c0c03f83110329017e136870300a2010402e80ab006a021c052803d0eb624cc00a85eb05b2108404689030f2a15e4024c07900d901060288933002a1c0c136827700924c540008041073a01e40bd80ab22e601b40548035041a15e403f85c105210106381804111620204047842102b20f82020c041262a1c0c40a8091006a463c59280ed00fe2d5c01e820d00be095c002409191ae4c54000826d010e57dc002408180a224cc00a88b1111a023c0408034811f4c54000918f01da565403f408d91621c0c028808d006a463c055807f00ba423c98a8000811b22340288933002a01f4040d23500764994a4c815100da15b45a8407d911a0144499801504da017403c806d25460544959835d06fa1d141bf90ab26120342025c5750af2096a019d65f25f64b62007c0ff0066171ca13803321b20e040078769011a54b2023c12703ce29449f18ebe806700cc02587bd0b660412019c08100fa00cc3b5875f00d206da019c08f010201f401987a7072a01541c080468067020438b80331ea902162ce80448103021404780810e3e1b943938bab23610216048807901021d7c98f8084812301e4040931f1eba02043938949263e0e0486c952d05da552c0564081975602043b489488103020458e408380220882040c0790102020c3de82171eba023e3de80a3272502360ed87a680cb1da43d4405581fe0232019c0652726003c51b84b5021a05cc019809d00aa1152030c15d07260184267408d80ba01a603c80688013048c004834880d3023429a957b060203fc03481271ad902364d2808f2c960232047c2e90246023c39187270d1618bc08282f9008a0d2ca2184dd2699023e174808f01e251fa047c2e903460412046c10502464bd4a4e837b04ca49fc04690a3034e25da000c0011815021e0008096810b0004057407f8002304a03bc00112cd01a60008c1680bf0004229405d800252ca028c00113a1012600089ca808300045e2403d80022ec201dc00117cd00d60008c20802f000456a400580022c62001c2ff023900060028001134a00ea000c0050006000400b8101014a161c01a826d01ae024c4cc8a37211602440588efd082e0f6201ac01702020bfc00080a50ee6000c01e873d0be641d45018035002e04040018001014a1dcc092868b071a0bea01ac03d0e7a1d0c00b810105fe000405286b503020dac01a403d8002005c08080a50ee60bfc001803d003641d402086b5006a0dac3fb4041802e04040018001014a1dcc092868b008100f60008017020202943b9812500061a2c01e80418d5a09c417d403d800a000400b8101014a161c17f86b5006a0dac0c982aa806b01048638b98802f4c54002c017000a000c3b9803500fa1a3201ac001002e485493d800527ca1794a1996bd02ea014200bc041006a000402080a527a9002602191c9026d00162e38001000a02940044005896604b4a6887030006000402094f1169a0164a6485e5020e3c7404340038082000c01a82ff000217ac0c3894f0ede047425780010bd6005401d83b111d6413c476888d0006010460693a500bd000e02c80012d7a014402283b111da223459c876f03160c242f58617000649ec90a843107d22a8c2c4854f02ea31b40fc818519f2461c0f78241000e12bc613801508423c9c7ea8fc10a860a9c3f240038002014459c85eb000650cc002862f04022ce4b5e8033206e06749d64005807a4aba001c00100a2001401d800300d20004028877302120d3a002c3d500ed000e00085eb283e19f465484311022461a000c0050002017400b804900050176000805d00fe15c494e407f8006017400b80010ee601fc97a949d02c2023c04a8084811f4ddc25e81fb230e00cc091868d287901fe001805d002e0014000877325ea161c03f826909822d4cb38407f8006017400b800105fe4bd4a4e837b186a5694a5f83410e7a01fc95a4003800601760288005002e000402e804985fe178c21a81870091017600b92f505fe3dc41bd949d016a0174002800103924d7c04780c10e7a0d0494f94be811f049c1d888eb209e23b446281fb011e087409f838481831dcc09040b5a62a0002059c48f0089017600b8001024600140e48e8100da048c1ce84a700ba003c00a80b300262b1a059c51b076223ac82788ed111a21fc18490eb037627ec6c7936680bb01b4091836716c2031c12a4017802e001400080651eb9005e0e48001002e01740b793150ad210d4a1a938904be4112043c579002901767ae800580b2000600080ff00822d32000c08700ce) (ReplayFast.packedGroup 6 0x2c299806d246a032428b8025158e394c4508367209e2d8440782e924ee1e0c34083b30d6a5aa45f040258002037c0048489001614cc03680c90a2e029c2a6917f110621fc45a88a327564b3455f81bd00a1008e0008019001e002c299806d019248d45858b1b0a9a2aba010c001246a0064008800f0192002c299806d17be3034566854d04a90066000800b0a6601b400480b3019248d45f280191812008498a86c726f6048a010c8870fe24c54000800b0a6601b400480b30192145c91a802080330004064800b0a6601b400480b3246a2f9428b80a70032221c3f880ff00431b1cad08ad2803300040058517246a13548bf809b1f8d0026000821500020064005800909fa13cc0118b1100422c4c33f8024804300040108067001614cc036801900462c440088b1700123f4c91a8b0b00ba13e427980c90a2e1adc2f090ff0d32235c210887f011e4dec8bf804105990086000801900462c44008800b001213e427e84f30a661d8c02785e509a20474589810b0286032c0668e6d124212b437f8b1b00421e0c6244023800248d400c8b0b014e002c299806d0192145c01192db155d0066000805d0016002427c84fd09e614cc3b19235007600f45158c5d1fa638d47218e4d1b3a12b42368143225a00b40138019005e042c6b8811d007e45f471483bd0156185c0f083ff10aa21a4a298e3d08e64d2a055c001001200f4515800b0a6613e401d805d18ba390c2568143225a35c43b184f30216047401f8a37004e39340cb824d01fe02ac06e403f800228ac62e8763246a178c0cb90cd1bc2361411980c4807b00040058533001200ec27e84f30ec648d43c183f921de382470284ad025a050c896810b1ac2047401e8a73032e43346c2843b018900f600080f700161e0c91a803d22fa28dc0d6823d1c0636f47088037077a360c01f81f1046104b610a800081a3029c05792c710bd00ee0008011001e002c00484f909fa13cc09687830d0204f41fc8e091c1a034438b8c0d180a38443c981d300763802068c001001205040058783002214cc91a8e090e3a03447018d932d6a358496d84490952112c88b937905522d8a068c001001614cc91a80a725b612a425089a30552034209ec001025a1a0400587830022002427e8763246a31740cb8e090e3a1c5c62281d32d6a30145f080a71c0504b6000805d0016002427c8a2b18ba3934000800f25b60376000800b0a6601b491a81271ae204142df8579016d0176000800b001213f4279853300da032428b92350ca628ac06e80df018604f400880ff025a4f8c0e2805d1fa104f632980b51812009644b802481bb00043298a2b0016002427e84f301ba02d458b8897004a056206ec001246a2c2c005853300da032428b80111622029c01192db0259017600088a50fda03240058517029d002607f8008808348d458580a7262a2c42004c001001614cc03680c90012010402e924700ea428c416954b027a000400587831c8603c48e18105203e07fc06e80b6827b0004064800b0a6601b4004804100ba20b41d781bd246a049c096813d027604fc4b2413d80020324005853300ba20b491a8127059a2c2c6b590a3248e01b48a980f1001e407c58d854d0101017600080c9001614cc036800900821e0c91a812700ba362c09681c51ab204de09d82cc825b000455780df01862b340088ad280bb00041a1800b0f0648d4093853300da032402191bd22b6456485a91bb003602ec122805d038a2afc557823b04a2094c09d8ede80bb48d409381f5059a3af2020c001246a049c00587630a2e1e1c020916d22b200040638456808300040058533248e428c4168e0922a603c4007801123a6407c04082211c1a04b46de4009800248d409380c9001614cc00481530f56454c70491bd026d00260009235024e002c299806d0192145c3c1834302b600441748009008249fc2968d7b16162abc58880a700450106000800b0f06203c020800905d24e3c007853300da145c91a924700ba470c0d3843f039602dc88b813d059a2c2c8078b1a827b00040058783246a049c09e813b01b9056e0009235024e0324005853302b620b48a981610d8e35aa0b0c00100161e0c91a812702ba0b346b5415d8186390a0add235024e03240ad81b10449056e000800b0f0603248ac91e71b16112405a8efb02b22c5c06f8c0882b3024c0618b10816b02d460880c31625054e0048585129638240d581ec827f356409ec00100161e0c1a183af248e36043f4413b8002030c06f8fc700224f8a09bc169076504b62bc92e48157434c00040a3814638ba052c12d014a02ac70f412d9c5202b471a410182023812092c07f06b5048e05b91e68243079c52b8a6e823f1efc451410d94e6000203bc13d25ad00060008076810302dc040409183720242084c5750af20702083c0ff22a500e68b48dad007236aa080ce0f0156382207dce03015a3812076c071004900ce46b88d5118a413c0194087a3a2042c0a1407781fe01da040c071002a0204043895a81bb39345758d9c81af36b46d580ab1b65031e79081451ea5030692a811c816b1bd40548b1681631dc4001404588360112057c41f008902b620380448157103c02240a98cce0112052c4150089028e2058044813b148402240978812011204ac5190089024e3358044812314dc2d440158ab2)))) (q (q (ReplayFast.packedGroup 6 0x5c11380f4812f02cc036408b830e02f40188035080a03cc0728235246a27fc008860b13c60482034c4ab091901460b78026806b007c014802d00361f740b48031006a32140458051023a48d407380f30482006c09b802d03160e440608651012e03fc09486250499014600f80350482006c0188029190a00b43ee818b02d25a2408e8503012e01943288137006200a400d8051044201a2060c0bd2caa397c84582208117007c01a8137246a27fc880801f026e48d44ff82350116025e282817c8117005c0169235003604ac4dd824c806b005c01a808b0a0a00ec1e8408b803e04dc045923513fd022e11a80f301ce073402c4069817a02ec3188e5f0df9016607f803c8083025c6fb40018ca6000201ac031003600a401687dd02d2030200fc16902f5005e0c380bd0062005c202818b006a038c07780f101d218dc09b923513fe073430b8041044202148548075003e37046a68df50426375200bc18700b201a401a80bd017603c40748235246a27fc00886ff003600a4016929501c600c40b78c5902fe321408e814900e24e6400b808a82ff00b405c814280b303c40748235246a01644ff406981e203a411a8031005a00a400d8169026e27fc25d817e806b03c40748199006a04dc034823513fe12ec0be81b680d302f401880290036242c8df925500d100d60cc8239001e03c407480bd0062101434482350c1606dc01a81488147028c71141bf863e06fa051c0a31c8509468ff814080ef073c28e81668013002403b424d801247f201cc009114d000601c8000808f0024023423984720002125c33f0001090e0048242846f002411b424980123c3a0f1c00903c508fe215800081c30024070401180220002041c083000108f68b4800081b30364000423b85ba0002118c00926dd08be00493d6831f00240c7422b865e0002081c00902050896b048000843b002427f41558012055210dc26b000108661438000842f002421b4215801239a2107c00914a5081e0049160840b00246bb4201801233b20ffc00927a907f66be800083f700244b841f9a10600020f8c00919f507be004845083db002450041eb801229920f4c0091eb9079e004955e826304c400041e5801224ba0f0c00918c9077e00489dc83bb002476641db801258c20ecc0090e21075e0048efc83a3467400041c9801247ba0e2c0090af507060048c4a8377578c00041b9801255720dbc1fd000106d676080008357002482241a780124e220d1c009289106760049154833350b40004195a7a200020c9d3630001062e86f8000830f239400041858012233a0c1c00913210606299800082f71e1400041798efe00020bac77d000105ce3b2800082df1d8c00041698ec200020b3c009176d05860048ac282bb00240f4415b80120bd20a9c0090735052e00481ea829300240f3414780122efa0a2c009178505060048b06827f00245de413b80122f1a09bc67f000104b63408000824700245cf412180120bc208fc783000104663c3800081ef1e2400040d580122d72063d221175102ae30596b480eb01d4048c0ff004501d602480ab00ea024400480c90a3a16ac06381cf25323d8c45181e7111a0372063c0091c7e010c8ad91bd03623aac7c78fe3050a2d72048c0010012012400680c90a3a1e0c0488b07018e010c8ad91bd03622d7411d80090002030c09040c78012031c0004091809202ac064851d00ea03542d581cf2532228c446809101bb0bfc1ad815101b902460008009001a1e0c0f38ebd026e3d9a043c2ab023101d6004800d00ea1e4419281b5010d01d607b807500fe002402485ab01aa032404880bd280e46ec11240dda6ce01fa03ac0090002035402485ab001a008c064807502462b0c87b8ebd01ba0b3409d81d681ef03dc06a80490b56003403a811f0155048e0e281171d79047e00480c9044a16ac184810300863cac7848e871aa503de00480d5009216ac064811f012201f407b8a6d002903de004807d0b561d1caae40918b561e442bc809101ed047e0049407245e089207bc0091df23c940a28f65203a390206ac0c90012012406a8115025a0124091836b01aa049c08a900f00fa03dc03880150aea16d408f8dfc827b00246268bb68247012406480d50012032408a80490246403c096cbb7039e16ea091c0ab01ee504a063c15d018e04865e180df00222ef207bc07f024d017e00480ef00bd037678480dd1ec501ae004806a81bb051c0a48ebc818f00040068e430f0638fa055c009068a0032011c023158d0226102823e810b0024ab0400d801a0322039d10900010036704800100863a944168f5300de50348ad91bb237a3bb47f88f8501763f5c0a580c70112400462e84fd09f21f1418487651fea400c2798857101a0ef423683ff2342185c006803680c34e8c000405d80620142029c0092869014692a8052809f000428b85ad01090106004822125ca08ac1788dba807f00042f2832f00224abc1ab8af3219605e201ec0090b8d00ee0048344805f000400e8d610f0635b2013c2f3000100960048fc70241008e00493a6804300240398a3700c100760618d7080333584005d40d22b246ec85a8ee91dda02f400e80ad080a3baa004c00125b6006401082550002006400780c9001614cc03692350a2e008c0048be915ae16fc05381c525f1002600080090912) (q (ReplayFast.packedGroup 6 0x6600c806b00c20174013401980d6017430b87910d6a023401080350032004402d82210156022c1378081011d022e03580210f22023401a80190022027404586b50c2e02ac110805b00ba023c03180652d6e36fc6cf87230f2607646e4408b811648d46908bde8033017430b86b502420654af592af0bca0eec9af92d50342027405d9235003102eea0e8dd08173250c0a240ab85fe02aa040d35f00ca138c3564035811a01ac02e86530c2e1ad401a81952bd64abc2f283bb26be4b546ee861f010100d6010808d00d61ad402d805d0ca6185c17f80350156020430f8ddd00ca138c21340ab80c237b40af872303921012045d2351615016e8ac91bd0e450086046805b002203e4010405b81161ad4035808d213a0174abc8f1724fa0e3413680a500b632b416f93e7040e26ea052c26d0485023e6db861f1b850236362806680d71b14033802b00d6185c35a8721011a018c9af806504221ab2046c06b02621ad430b808d005605cc7dc879305fa016c08285150e864a92035c06b0d762c5c05492350c2e1e4404740a3814e3e32047cc0917ca029c04780931c5201bc77a40939b3250346b8408f81fe2902035c6c50d6a019caf585e524f605dc8c4806b0862422c10f408d9bda1c7a045c7910341022600b802a800306fc000408782260002040c23b000101ce2ae800080d30f7c0004065864e0002031c323000101860bc800080bb047c000405b864a000201ec31d000100ee00083090075007e07f9235003e04dc096865300f206148519247007a041402d80b7004612c40ff81a7014e4e7c04a806c803f03fc00f81810291016e845826d1cfa481202ad3150d2a07aa016d315049d00a60a88c2d00fd00660b3801915f9005e00b802d0332003c17f8391043606ec91f8743035a0154a844017800200b40cc8323247e0b0c157802900ca005c881402d8002016c10c8323005a13bc032405b800213d418d819f063a019201bc00f04960792016c0010646088c91f402b80760002012c01912862be200dc2771abe503402190b52376456c6788377003602ec13a4019859e0172006d40d1de9002e13b803c8007000411a811f014a028a000c00300020e44001800102e6064c03284f91bc9000e030800301fe002a001c10d0005002e0ff800b091248d400681930a2e024c0688022801b000c11280248017000c0068225012e0092001d235009e002c00192351ac203fc012806d148202cc708886b0019002e00180ff004a456404b800c8007064c000801900b600040fc8011032605cc005915b044243bc7028e0301fa1c5c38e802d1c2237c40018da508de036c15284f909e63834101819b26be0cc401b885d1b05002e02d8011001600ac1378dbd1f063e048ac80ad001900ae00081f9060203f438e80628017016c91a806922b2010c8de882d00de135c099829b0e46002c0b1802b1a3501a600081f9002203f46de871d005a3694124806383960a6a02dc193281a48d4064806d020a03fc2248149045213e48a3401989fa13c400c400380021074001404f81fe049a016c19300020fb40ce400382e6000c0008c5b26aa152200cc17305fe0752000c1930032000411284fd005a078462e816f030204640cb8717000208946d281d3042d00b60c9801909fa00640c98c5d001a3f4c27c84f30002089400880fb0202016c0ba8197006e00b40278087088a201422185d5228e2b62027c00d01f615cc0c48015088a3652016c1a9246a139a000c019032601a491a816f030213f427c84f31fa600b4039804f01fa016c055917d13fe050c06580b9035239b4100816b010200046228d9503be04e40c4404f832601a4016801909e613f40c0816f246a12b403181fb028605ac8be8a37009e311407f81de805b05bc08c80190326060404484ad0286042c03481f303f6018c0168245246a181c62280ff0119022600c819309fa01a408080fd0c0a07cc085814307de0f9c05f9254810f3654047406998ba0062027c19301fa041c0274025a46a009200cc0ff246a022c0308089011a003c00c8d85018a01a41198037010e12547004019824e0062046c12702920b340ef8eba8117018411280898292009403680b3001a456411480c8810f010c823915b233200ac1498d1a80d316fc062836d02c219040b3405d85a62c5a028c5c92c5a022462f40318222043c08e40098062006c0149255010e0144018822b080a033c85e9409237e03340a9816f0022083c00b801b20f617a40168029023a141402e800900d204ac0ae8237007637c2004c0cd0ba215b4004408782e605ec09b8051003600c420290bd010e03340b98017005a54a4282907b0252052c4dd80c8810f17442b681e280a301440b9817b010e004404581210036005c83d82350c1606bc042408b810e005c00d907b046a17a4018802d005200445958051190a082c131815b006200b40148b2b02ad021e028817301ee436c09b83df00a101a601880290036021a00bd201002d01066fa804101b1005e91a8016806b00b4014801b205209cc3564017818202f40188035080a00444ff823501ce005c034808b017200b400d81050f16038c577925104e6004cb23816f011a0592071c0bd006200d420280c1002e01a400781c502e603dc1928c588183061c01a86890182404c02c40c18182112408240c18116) (ReplayFast.packedGroup 6 0x178438788d711b223543dc88c51156413cb2f95e5246250943ca812307ea06942ba81f7277612bc399401da46a04ec00d80110282001c09b8147003201740a2800b02ce179406483bb013a016c0ed8e4a803704ec00d8025047e051c00c8021246a017400e8166804348d40a0813f047e051c32d816701fe00840b080c9024e46f408b8d70804b48d409f8167014e04fc0a2800700ba194c00d800b02761a2400f8031005a235c0128714805b48d40038653028a059c458887f0bf61cbc016809500da034c0f74031a46a001c09f81450ca6002c0b3870f11ae22c443f85fb0e5e00b4017c09d019100b691a84cd02cd006e91a813f001604ec0a0816700ce037c05393cd1162235c00d926d0289006e91a813f00ce050406f8167014e4f3445b88850036062c0a381c1005a007601080c90e3246f400e401ba46a006c0b3402da46a04fc0a080df02ce029c9e688b7110a22bc44f85df2bca048c0b9817b0037032428b9629020a45fc03e8160801748d40a08167058e002c09f801b028e00b40c5812d047e145c39380670912037c05393cd10ca02ba016c00b0276006c0a3801f058e001c0a2865300ba00b403381050ae6015a016d23502ce04fc0538e71004b1224059848d00d9006e09f82c700360514010d235027e05040b380210e4e456491a865b0c2e029c71496b508962ff2010d235019204fc0b3805d014e02741808e25020a5ad45ba400b828200440038145026e002c0a3401b8e06006a005d2350e06001c030805d058e185c0b3800b0472005c0fe929d00da038404a80b31f7603fc226816122a60a6c74b8f430c0e1f440b880a11ad9002e381800a803b0274725400b8c2e002a00dc617000e17dc344400ba46a004c16a814700321d640c182d101aa059c16580070ca600ec09182ff0192005400585dd0b824764a12836b034a55e41ba8067108200cc181870c802b001c02e816d013a06c42e48e4a8027307c16a813a801b03fc128400b96220b5409f4007819200ac91a81d100da003408a80890016001c0de81cf00ee051409d80b300ea45649788014800f48d404881d100da1474005800706d6022417f835906b600a409d801304da51f2009c00b000e0dac17f808903a201b428e835b00522c6c60f813b05aa003408a81ed02de019c0098c1500d2172433083410d6e3fac02f8f68802707440128012801748d40e8806d000e0dac00680890b7e008c7e38103059a002c08b851d28260bfc93c835902c20544033825d05aa1ae403d888b1b0a03b49f1866d01010056090806a800f48d403c806d005605cc00a8be5028a2c5c28e81cf02f6006c00e802101be30242f183bb1b4e00f40318006804348d403c800d0056005400d8fc7022a01cc2b98316803b022460f806d182202d400c8d7f1ed204242e4401b8112307c00f8205105a304405a80191c9d005691a800d00f201b400a8023059a045c28e816105aa02cc01040158056005404285730035005691a8089001a01e40368115002a2fa409d8b1b0a3a0b5401084890ae6027c0c7802c802b48d4006807900da0454018801d005e28e46fe807500fa01c42ba801504f211040c8822f227100be03c8096803b1d64018802f003900c60158173009900be03c804b00d900760068079022a00740de92f0803b01b42db88a1115a413c425879b0d6a1ae4033801d028e009600f92f0803b0e9c16a95cd1625002e91a800b1a35006e0b9804d0242030c3e6806b004a37fa006c1d1246a00ac17f801d001a00bc00d808900da00c4abc816d256602941b5820d006a04f41fb851d042e00a40d5403596223014b19813e806348d4036802b05fe0074006801b153a00c4585814116260d9428e81cf0eb22abc4f38034806348d4006801d00da00ac17f801b00622f8410b851d1e5200d40d54031805e022400685c9003a2a7400d86610362393a00ed235001a006c01780891636007460a8c0d0cc205b403385c90d6e3c1498a8126803b48d402485ab01122c6c017866d003604ec0e782d5003a08540a480551dcd0036044801b001a00ba00ed2350056006c7618f4f024e08741b9400d801a48d40d8804f0039003691a802b05fe161c0b48b1b161601fc006836b28260d64abc825d00ce1ae40408b110bc600c42a74081814e5332006d235161600ac0408b11014e022c037800c811748d400f80731b3238a2040c02b003e178c306945f08d6136c039407f8056161c1958158809b145c0bd402fa46a01fc015802f00c601340a28be5162e006c04e8081029e1fbc42483a7058e06c44644081828a073c024407fa46a00ac17f801b17ca022460f81bd03460744036925f0069013691a802b028a2f940448c1f06d60744036804d08d100be91a802b0112307c5f281a3009a034c036401b83ce48d400d812102de0564110817b0a2e01fc017809302ce04fc0ee80a280ff48d40ac8af916162c440aa80a71fbe3664773401b8056079c0b9812102f6145c03f80d5028201ac168806f003501fe0b981e702f6145c090802f010901ae06a814105a2016a01ac07d0069013617f812521c6037201ad235009a027c03f803500aa06e2017c2d5005e01bc02d402f85aa030c01791bd1dcd001617f80a504da00149598105146e39e495b405b8186036201ac07f00fa0632013c71d03f500860e7822d2531))) (q (q (ReplayFast.packedGroup 5 0xc00c8c0d0022004a001d235000a000c00b806d0472185c00d800918122f9405c80150191002691a801700da007400d801101a62b349f1812701310016054801700da08e430b801d003600140088c0d0032008c0048fe901b21c5ca0686fb1fc63f740568fe080131c6400440058152000c00b806d0472185c00e8c1f003200140ed8009a37a392a002cfe90da20362001c01700da08e430b801d00161c0c16a800700ba000c0028025001201447f44009a46a001c02e820f040208c48af82b50012091a002c0030e06002c33082d5002e01b411c801b181a00841b18ba9000a2d9a012c0030e06001c02e800b05aa005c03682390c2e007434480251fd217242f283bb00b500960018703000e0174005866105aa005c03682390c2e00740ed8fc3111e08cc01295eb00ce1c3c46b88d5118a0d948278ad718722b02012c201041e001c02e91b301d6392a001c703000e017400582d5002e01b411c8617003a006c35a80190d6e303403385e5007e57ac96a935f004a483c0f281d7040e000c22185d8804b3e7430f8fe0802f185c00e800b0b5602a40128011000e017400b86b5005a0b5405986b700ce57ac957935f25aa197c013843f087a39cc020402d804a00440058365262a2b4a00bc0a9004a0044017801d001600ac0648017005a307a017d235004a00440548617003a002c3c88019019200b45f2801503cd00b616a80b30e264a62010c01904660082012c6170036009402e8689001e30343ac8019005900861b68020805b48d400d800f181a16ac00e81f1008e279c04d4025815216ac00e801b000e003c6068759003207c44f380ff016e125c0a4823c8047007400d817b208605ccb1680c71f81007691a801b003a00bc5ef4005800a046a010d08707fa24143988e14803b48d40648eb5013a223c011401b80b2006c00e80ff034500760058365003a006c003865305aa008435c82ad2bee551446b820d118a336c12e832d0072266456040218016019c07f9322803b022407f8052803748d4007801b01be00845f48c15014e1774064809d038e48d40078be922fe58a400e402181be006c010923501922f84053809d246a2f8400581ab258e026c06988a3041201b2010c02100321d6401580c902e6002c06f83a1004a029c04e912b258e22dc3f5885f120622140a680450f2a133409783f50aea04d2012d2350121008691a80190bba037c9a38903116217ec0538090803b026c56b401b825a074406f823f025a007c005806d03d203240e783011b65002e00580d501fe0d9c0b0400b8112050413b813b0016006c0088007028a194c02e8137028e1d6400c801d00ce) (ReplayFast.packedGroup 3 0x7c021806f249607fa004c4a501ad0016000800300360044602812d003e07c40028009001e035c38d88c8801f46f48ad81f48013000c00d8011180a000400281f1005604b4043800f181a007431d806306b602c40a884af13c201c2002d2350022006c0f88003180a00ac09680870192003c6068bdf003a002c0da864b00ca018c75b8575063222943f6814f27c600a41ad40018056000c00d8011180a062c096801f136a0744278840300da07c4004800500021ad432488c9149e325c0414009825a007c8ac91bd22b61c9432181f4800b000c00d8c05003e36d417f81b28007005c0368181002e01b411c801b000a)) (q (ReplayFast.packedGroup 2 0x400d8c0905aa001c02e801d001201b405980751fc600dc60640098002006c0018c05003e001c02e85d90ada07fa002c0c90002001c02e801d0016006c0018c05003e36bc0e180ff15990006001801b00160044602801f025a0324000800500da003c00481c301a62b32007c01b0022000c602800500da) (ReplayFast.packedGroup 0 0x340018001000e001409b800b06ca03fc5674005800a456491a80050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41608 : (runProg 6 (evenMask 217) (s41608,get4 s41608 0) p41608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h64 h76 h84 h90 h93 h100 h102 h107 h118 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s41608 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3472,(R Z7759 u28 28),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R Z4502 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1805 107),(R (R Z5401 u26 26) u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6839 u4 4) u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3710,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,(R (R (R Z4793 u26 26) u76 76) u90 90),Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R Z5700 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2697,Z6929,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z415 65),Z3881,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R Z5067 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2226 107),Z6294,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2877,Z7168,Z2877,Z2877⟩⟩,⟨⟨Z683,Z4231,Z683,Z683⟩,⟨(R u93 Z1583 93),(R Z5248 u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2415,(R Z6756 u4 4),Z2415,Z2415⟩,⟨Z3107,(R Z7523 u28 28),Z3107,Z3107⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3522,Z7810,(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4654,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,(R (R Z5417 u26 26) u90 90),Z1871,Z1871⟩,⟨Z2633,(R Z6857 u4 4),Z2633,Z2633⟩⟩,⟨⟨Z294,Z3758,Z294,Z294⟩,⟨(R u7 Z1135 7),(R (R Z4848 u76 76) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z2059 102),Z5851,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2745 u61 61),Z6988,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z484,(R Z3998 u76 76),Z484,Z484⟩,⟨Z1370,(R Z5119 u84 84),Z1370,Z1370⟩,⟨Z2257,(R Z6538 u28 28),Z2257,Z2257⟩,⟨(R (R Z2926 u118 118) u128 128),(R Z7252 u28 28),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4275 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u30 Z1609 30),(R (R (R Z5315 u26 26) u90 90) u100 100),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2441,(R Z6780 u4 4),Z2441,Z2441⟩,⟨Z3256,(R Z7589 u28 28),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3611,Z7848,(R u1 Z45 1)⟩,⟨Z958,Z4716,Z958,Z958⟩,⟨(R u102 Z1954 102),Z5502,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2657,(R Z6875 u4 4),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z325 71),Z3789,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R (R Z4937 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),(R Z5978 u4 4),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2833,Z7079,Z2833,Z2833⟩⟩,⟨⟨(R u107 Z538 107),Z4094,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1393,(R Z5156 u84 84),Z1393,Z1393⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6715 u4 4),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u121 Z2957 121),(R Z7413 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z765,(R (R Z4300 u26 26) u90 90),Z765,Z765⟩,⟨(R u1 Z1672 1),(R (R Z5348 u26 26) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2484,(R Z6798 u4 4),Z2484,Z2484⟩,⟨Z3372,Z7628,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3654,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1049 u29 29),(R (R Z4765 u76 76) u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1984 7),Z5642,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2673,Z6892,Z2673,Z2673⟩⟩,⟨⟨(R u71 Z361 71),Z3833,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1210,Z4987,Z1210,Z1210⟩,⟨Z2177,Z6090,Z2177,Z2177⟩,⟨Z2857,Z7103,Z2857,Z2857⟩⟩,⟨⟨(R u93 Z644 93),(R Z4166 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5198 u26 26) u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2377 126),(R (R Z6738 u4 4) u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u121 Z3046 121),Z7465,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z804,Z4350,Z804,Z804⟩,⟨Z1732,(R (R Z5377 u26 26) u90 90),Z1732,Z1732⟩,⟨(R u57 Z2518 57),(R Z6816 u4 4),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3424,Z7714,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,(R Z7763 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z4567,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R (R Z5405 u26 26) u90 90),Z1820,Z1820⟩,⟨Z2596,(R (R Z6843 u4 4) u28 28),Z2596,Z2596⟩⟩,⟨⟨Z268,Z3727,Z268,Z268⟩,⟨(R Z1099 u54 54),(R (R (R Z4797 u26 26) u76 76) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2030,(R Z5705 u100 100),Z2030,Z2030⟩,⟨(R (R Z2715 u84 84) u100 100),Z6942,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z424 65),Z3885,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),Z1341,Z1341⟩,⟨(R u107 Z2233 107),Z6366,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2888,Z7197,Z2888,Z2888⟩⟩,⟨⟨(R Z699 u94 94),Z4251,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1588,(R Z5256 u100 100),Z1588,Z1588⟩,⟨(R u107 Z2428 107),(R Z6761 u4 4),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨(R Z3120 u128 128),Z7534,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,Z7820,(R u65 Z29 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4671,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1897,(R Z5447 u100 100),Z1897,Z1897⟩,⟨Z2642,(R Z6861 u4 4),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z308 7),Z3762,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),(R Z4885 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z2072 102),Z5860,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2764,(R Z6999 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4022 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1376,(R Z5126 u84 84),Z1376,Z1376⟩,⟨Z2261,(R Z6566 u28 28),Z2261,Z2261⟩,⟨(R u57 Z2939 57),(R Z7297 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4284 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1637,(R (R Z5321 u26 26) u90 90),Z1637,Z1637⟩,⟨Z2451,(R Z6785 u4 4),Z2451,Z2451⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7593 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),(R (R Z4733 u76 76) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1961 102),(R Z5588 u100 100),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2661,(R Z6879 u4 4),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z329 71),Z3806,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1184,(R (R Z4944 u26 26) u90 90),Z1184,Z1184⟩,⟨Z2136,(R Z5994 u4 4),Z2136,Z2136⟩,⟨Z2840,Z7083,Z2840,Z2840⟩⟩,⟨⟨Z553,(R (R (R Z4125 u26 26) u84 84) u90 90),Z553,Z553⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5178 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2325,(R Z6720 u4 4),Z2325,Z2325⟩,⟨(R (R u121 Z2964 121) u125 125),Z7437,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z774,(R (R Z4304 u26 26) u90 90),Z774,Z774⟩,⟨(R u65 Z1695 65),(R (R (R Z5353 u26 26) u90 90) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2491,(R Z6803 u4 4),Z2491,Z2491⟩,⟨Z3380,Z7632,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3663,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u93 Z1054 93),(R (R Z4772 u76 76) u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1992 7),(R Z5667 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2677,Z6896,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z365 71),Z3854,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1223,(R Z4995 u100 100),Z1223,Z1223⟩,⟨Z2186,(R Z6130 u28 28),Z2186,Z2186⟩,⟨Z2862,(R Z7129 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z654,(R Z4172 u84 84),Z654,Z654⟩,⟨(R u30 (R (R Z1521 u26 26) u29 29) 30),(R (R Z5203 u26 26) u90 90),(R u30 (R (R Z1521 u26 26) u29 29) 30),(R u30 (R (R Z1521 u26 26) u29 29) 30)⟩,⟨(R u126 Z2386 126),(R Z6742 u4 4),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7488,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z808,Z4364,Z808,Z808⟩,⟨Z1746,(R (R Z5381 u26 26) u90 90),Z1746,Z1746⟩,⟨(R u121 Z2542 121),(R Z6821 u4 4),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3430,Z7729,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3505,(R Z7768 u28 28),(R u1 Z17 1)⟩,⟨Z877,Z4579,Z877,Z877⟩,⟨Z1826,(R (R Z5409 u26 26) u90 90),Z1826,Z1826⟩,⟨Z2610,(R (R Z6847 u4 4) u28 28),Z2610,Z2610⟩⟩,⟨⟨(R u102 Z286 102),Z3738,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1114,(R Z4834 u76 76),Z1114,Z1114⟩,⟨Z2048,Z5778,Z2048,Z2048⟩,⟨Z2719,Z6958,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z431 65),(R Z3927 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1361,(R (R (R Z5082 u26 26) u84 84) u90 90),Z1361,Z1361⟩,⟨(R u107 Z2239 107),Z6406,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7212,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4261 u26 26) u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u93 Z1592 93),Z5276,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u107 Z2432 107),(R Z6766 u4 4),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3211,Z7558,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,Z7828,(R u65 Z33 65)⟩,⟨Z924,Z4683,Z924,Z924⟩,⟨(R u102 Z1902 102),(R Z5451 u100 100),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2646,(R Z6865 u4 4),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z316 7),Z3776,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z4908 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z5869,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7032,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z496,(R Z4042 u76 76),Z496,Z496⟩,⟨Z1381,(R (R Z5133 u84 84) u100 100),Z1381,Z1381⟩,⟨(R u107 Z2271 107),Z6666,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u57 Z2946 57),(R Z7361 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4288 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1653 u94 94),(R (R Z5325 u26 26) u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2463,(R Z6790 u4 4),Z2463,Z2463⟩,⟨Z3321,Z7598,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z974,(R Z4745 u76 76),Z974,Z974⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5597 u100 100),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨Z2665,Z6884,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z333 71),Z3824,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1195,(R (R Z4948 u26 26) u90 90),Z1195,Z1195⟩,⟨(R Z2160 u58 58),(R Z6010 u4 4),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2849,Z7090,Z2849,Z2849⟩⟩,⟨⟨Z599,(R Z4131 u84 84),Z599,Z599⟩,⟨(R u93 Z1484 93),(R Z5185 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2334,(R Z6727 u4 4),Z2334,Z2334⟩,⟨Z3018,(R Z7444 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z780,(R (R Z4308 u26 26) u90 90),Z780,Z780⟩,⟨(R u65 Z1703 65),(R (R (R Z5358 u26 26) u90 90) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2501 u128 128),(R Z6807 u4 4),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3386,(R Z7648 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3689,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1064 93),(R Z4782 u76 76),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1997 7),(R Z5686 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2681,Z6900,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z369 71),Z3861,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1230 u84 84),Z5037,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u107 Z2217 107),Z6158,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z2866,(R Z7135 u28 28),Z2866,Z2866⟩⟩,⟨⟨Z663,(R Z4182 u84 84),Z663,Z663⟩,⟨Z1563,(R (R Z5207 u26 26) u90 90),Z1563,Z1563⟩,⟨(R u126 Z2393 126),(R Z6746 u4 4),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7502 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4446,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R (R Z5393 u26 26) u90 90),Z1758,Z1758⟩,⟨(R u121 Z2550 121),(R (R Z6829 u4 4) u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3439,(R Z7743 u28 28),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3512,Z7799,(R u65 Z21 65)⟩,⟨(R Z889 u26 26),Z4635,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1835,(R (R Z5413 u26 26) u90 90),Z1835,Z1835⟩,⟨Z2619,(R Z6852 u4 4),Z2619,Z2619⟩⟩,⟨⟨Z290,Z3753,Z290,Z290⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z4842 u76 76) u100 100),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2053 u38 38),Z5844,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6972 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z461 u26 26),(R Z3974 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1365 u28 28),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2253,Z6486,Z2253,Z2253⟩,⟨Z2911,Z7240,Z2911,Z2911⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4266 u26 26) u90 90) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1598,Z5302,Z1598,Z1598⟩,⟨Z2437,(R Z6772 u4 4),Z2437,Z2437⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7578 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,Z7838,(R u1 Z41 1)⟩,⟨Z940,Z4700,Z940,Z940⟩,⟨Z1914,Z5471,Z1914,Z1914⟩,⟨Z2651,(R Z6869 u4 4),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z320 71),Z3783,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R Z4916 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),(R Z5958 u4 4),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2827,Z7068,Z2827,Z2827⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4058 u26 26) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1389,(R Z5151 u84 84),Z1389,Z1389⟩,⟨Z2306,Z6702,Z2306,Z2306⟩,⟨(R u121 Z2952 121),Z7402,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4295 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5344 u26 26) u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2479 u64 64),(R Z6794 u4 4),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3335,Z7615,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z88,Z88⟩,⟨(R (R Z994 u4 4) u28 28),(R (R Z4751 u76 76) u84 84),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5633,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2669,Z6888,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z338 7),Z3828,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1203,Z4959,Z1203,Z1203⟩,⟨Z2166,(R Z6026 u4 4),Z2166,Z2166⟩,⟨Z2853,(R Z7097 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u93 Z631 93),(R Z4149 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5191 u84 84),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2344 u125 125),(R Z6733 u4 4),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u57 Z3029 57),(R Z7451 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z794,Z4330,Z794,Z794⟩,⟨Z1714,(R (R (R Z5362 u26 26) u90 90) u100 100),Z1714,Z1714⟩,⟨(R Z2506 u128 128),(R Z6812 u4 4),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3413,(R Z7693 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3694,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),Z1077,Z1077⟩,⟨(R u71 Z2013 71),(R Z5693 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2685,Z6917,Z2685,Z2685⟩⟩,⟨⟨(R u1 Z389 1),Z3866,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R (R (R Z5057 u26 26) u84 84) u90 90),Z1235,Z1235⟩,⟨(R u107 Z2222 107),Z6182,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z2873,Z7164,Z2873,Z2873⟩⟩,⟨⟨(R Z674 u46 46),(R (R Z4190 u26 26) u90 90),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1579 u29 29),Z5237,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2404,(R Z6750 u4 4),Z2404,Z2404⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7517,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4486 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1787 u43 43),(R (R Z5397 u26 26) u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2576,(R Z6834 u4 4),Z2576,Z2576⟩,⟨Z3447,(R Z7752 u28 28),Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3475,(R Z7760 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z4510 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1808 107),(R (R Z5402 u26 26) u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6840 u4 4) u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3712,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 Z1087 30),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2022 71),(R Z5701 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2703,Z6935,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z418 65),Z3882,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z5072 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2228 107),(R Z6310 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2878,Z7171,Z2878,Z2878⟩⟩,⟨⟨Z689,Z4236,Z689,Z689⟩,⟨Z1584,(R Z5250 u100 100),Z1584,Z1584⟩,⟨(R Z2423 u43 43),(R Z6757 u4 4),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3117,(R Z7524 u28 28),Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3524,Z7812,(R u65 Z26 65)⟩,⟨(R Z913 u84 84),Z4663,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1885,(R Z5431 u100 100),Z1885,Z1885⟩,⟨Z2634,(R Z6858 u4 4),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z302 7),Z3759,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1137 7),(R Z4861 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2064,Z5854,Z2064,Z2064⟩,⟨Z2757,Z6990,Z2757,Z2757⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4002 u76 76) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1372,(R Z5120 u84 84),Z1372,Z1372⟩,⟨Z2258,(R Z6554 u28 28),Z2258,Z2258⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7255 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4276 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,(R (R Z5317 u26 26) u90 90),Z1614,Z1614⟩,⟨Z2443,(R Z6782 u4 4),Z2443,Z2443⟩,⟨Z3257,(R Z7590 u28 28),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3612,Z7851,(R u65 Z62 65)⟩,⟨Z961,Z4722,Z961,Z961⟩,⟨(R u102 Z1955 102),Z5504,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2658,(R Z6876 u4 4),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z326 71),Z3801,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R (R Z4939 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5982 u4 4),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z2834,Z7080,Z2834,Z2834⟩⟩,⟨⟨(R Z540 u76 76),Z4104,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1427,(R Z5169 u84 84),Z1427,Z1427⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6716 u4 4),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u121 Z2961 121),Z7419,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z770,(R (R Z4301 u26 26) u90 90),Z770,Z770⟩,⟨(R u65 Z1689 65),(R (R Z5349 u26 26) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2485,(R Z6799 u4 4),Z2485,Z2485⟩,⟨Z3373,Z7629,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3656,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1050,(R (R (R Z4768 u26 26) u76 76) u90 90),Z1050,Z1050⟩,⟨(R u7 Z1986 7),Z5651,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2674,Z6893,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z362 71),Z3835,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1212,Z4988,Z1212,Z1212⟩,⟨Z2180,Z6094,Z2180,Z2180⟩,⟨Z2858,Z7107,Z2858,Z2858⟩⟩,⟨⟨Z647,(R Z4167 u84 84),Z647,Z647⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5200 u26 26) u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2380 126),(R Z6739 u4 4),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7479,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z805 u76 76),Z4358,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1734 u38 38),(R (R Z5378 u26 26) u90 90),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2535 121),(R Z6817 u4 4),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3425,Z7723,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3500,(R Z7764 u28 28),(R u1 Z14 1)⟩,⟨Z859,Z4570,Z859,Z859⟩,⟨Z1821,(R (R Z5406 u26 26) u90 90),Z1821,Z1821⟩,⟨Z2602,(R (R Z6844 u4 4) u28 28),Z2602,Z2602⟩⟩,⟨⟨(R Z269 u38 38),Z3733,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1103,(R (R (R Z4798 u26 26) u76 76) u90 90),Z1103,Z1103⟩,⟨Z2035,(R Z5706 u100 100),Z2035,Z2035⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6949 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3895 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1352,(R (R (R Z5078 u26 26) u84 84) u90 90),Z1352,Z1352⟩,⟨(R u107 Z2236 107),Z6390,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2897,Z7203,Z2897,Z2897⟩⟩,⟨⟨(R Z701 u94 94),Z4252,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1589,(R Z5257 u100 100),Z1589,Z1589⟩,⟨Z2429,(R Z6762 u4 4),Z2429,Z2429⟩,⟨(R Z3123 u128 128),Z7536,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,Z7823,(R u65 Z30 65)⟩,⟨Z917,Z4674,Z917,Z917⟩,⟨(R u102 Z1898 102),(R Z5448 u100 100),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2643,(R Z6862 u4 4),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z309 7),Z3763,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R Z4886 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2076,Z5864,Z2076,Z2076⟩,⟨(R (R Z2766 u118 118) u125 125),Z7027,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4026 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1377,(R (R Z5128 u84 84) u100 100),Z1377,Z1377⟩,⟨Z2262,Z6594,Z2262,Z2262⟩,⟨(R u57 Z2940 57),Z7302,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4285 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1638,(R (R Z5322 u26 26) u90 90),Z1638,Z1638⟩,⟨Z2454,(R Z6786 u4 4),Z2454,Z2454⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7594 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z968 u84 84),(R (R (R Z4735 u26 26) u76 76) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u102 Z1963 102),(R Z5591 u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2662,(R Z6880 u4 4),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z330 71),Z3808,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1189,(R (R Z4945 u26 26) u90 90),Z1189,Z1189⟩,⟨Z2151,(R Z5998 u4 4),Z2151,Z2151⟩,⟨Z2842,Z7084,Z2842,Z2842⟩⟩,⟨⟨Z559,(R (R (R Z4126 u26 26) u84 84) u90 90),Z559,Z559⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5180 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2328,(R (R Z6721 u4 4) u28 28),Z2328,Z2328⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7439,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z775,(R (R Z4305 u26 26) u90 90),Z775,Z775⟩,⟨(R u65 Z1698 65),(R (R (R Z5355 u26 26) u90 90) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2493,(R Z6804 u4 4),Z2493,Z2493⟩,⟨Z3382,(R Z7633 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3665,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1056,(R Z4774 u76 76),Z1056,Z1056⟩,⟨(R u7 Z1993 7),(R Z5671 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2678,Z6897,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z366 71),Z3858,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1224,(R Z5001 u100 100),Z1224,Z1224⟩,⟨Z2187,Z6134,Z2187,Z2187⟩,⟨Z2863,(R Z7130 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u30 Z655 30),(R Z4177 u84 84),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1553,(R (R Z5204 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6743 u4 4),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨(R u121 Z3057 121),Z7490,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z809 u76 76),Z4367,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u102 Z1755 102),(R (R Z5390 u26 26) u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u121 Z2544 121),(R Z6822 u4 4),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3433,Z7732,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,Z7780,(R u1 Z18 1)⟩,⟨(R Z885 u26 26),Z4582,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1829,(R (R Z5410 u26 26) u90 90),Z1829,Z1829⟩,⟨(R Z2611 u118 118),(R Z6848 u4 4),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z287,Z3739,Z287,Z287⟩,⟨(R Z1123 u94 94),(R Z4835 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2049,Z5782,Z2049,Z2049⟩,⟨Z2731,(R Z6961 u28 28),Z2731,Z2731⟩⟩,⟨⟨Z436,Z3947,Z436,Z436⟩,⟨(R Z1362 u28 28),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2240 107),(R Z6410 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2903 u64 64),Z7214,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z705,(R (R Z4262 u26 26) u90 90),Z705,Z705⟩,⟨(R u93 Z1594 93),Z5289,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u107 Z2433 107),(R Z6768 u4 4),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3231,Z7559,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,Z7830,(R u65 Z34 65)⟩,⟨Z926,Z4691,Z926,Z926⟩,⟨(R u102 Z1903 102),(R Z5452 u100 100),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2647,(R Z6866 u4 4),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z317 7),Z3778,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),(R (R Z4909 u84 84) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2091 57),Z5871,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2771 u125 125),Z7039,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z499,(R Z4046 u76 76),Z499,Z499⟩,⟨Z1384,(R (R Z5135 u84 84) u100 100),Z1384,Z1384⟩,⟨(R u107 Z2274 107),Z6682,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7393,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4291 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5326 u26 26) u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2472,(R Z6791 u4 4),Z2472,Z2472⟩,⟨Z3323,Z7601,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z977,(R Z4746 u76 76),Z977,Z977⟩,⟨(R u102 Z1972 102),Z5610,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2666,Z6885,Z2666,Z2666⟩⟩,⟨⟨Z334,Z3825,Z334,Z334⟩,⟨Z1197,(R (R Z4949 u26 26) u90 90),Z1197,Z1197⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6014 u4 4),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2850,Z7091,Z2850,Z2850⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4142 u84 84) u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1485 93),(R Z5186 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2336,(R Z6729 u4 4),Z2336,Z2336⟩,⟨(R u57 Z3019 57),(R Z7448 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z782,(R (R Z4311 u26 26) u90 90),Z782,Z782⟩,⟨(R u65 Z1704 65),(R (R (R Z5359 u26 26) u90 90) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2503 u128 128),(R (R Z6808 u4 4) u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3388,(R Z7650 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3690,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1067 93),(R Z4783 u76 76),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2007 71),(R Z5687 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2682,Z6903,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z370 71),Z3862,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1231 u84 84),Z5038,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u107 Z2219 107),Z6162,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z2868,Z7148,Z2868,Z2868⟩⟩,⟨⟨(R u30 Z664 30),(R Z4184 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1571,(R Z5210 u100 100),Z1571,Z1571⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6747 u4 4),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3071,Z7508,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z817 1),Z4450,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1762 u100 100),(R (R Z5394 u26 26) u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2551 121),(R Z6830 u4 4),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3441,(R Z7746 u28 28),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3515,Z7801,(R u65 Z22 65)⟩,⟨Z897,Z4638,Z897,Z897⟩,⟨(R Z1842 u4 4),(R (R Z5414 u26 26) u90 90),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨Z2620,(R Z6853 u4 4),Z2620,Z2620⟩⟩,⟨⟨(R u102 Z291 102),Z3754,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z4843 u76 76) u100 100),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z2054 u38 38),Z5845,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6978,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z462,(R Z3983 u76 76),Z462,Z462⟩,⟨(R Z1366 u28 28),(R (R (R Z5087 u26 26) u84 84) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2254,Z6502,Z2254,Z2254⟩,⟨Z2914,Z7241,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4267 u26 26) u90 90) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1604,Z5307,Z1604,Z1604⟩,⟨(R u107 Z2438 107),(R Z6774 u4 4),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7583,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3603,Z7844,(R u1 Z42 1)⟩,⟨Z942,Z4702,Z942,Z942⟩,⟨Z1923,Z5486,Z1923,Z1923⟩,⟨Z2652,(R Z6870 u4 4),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z321 71),Z3784,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),(R Z4918 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5962 u4 4),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2830,(R Z7072 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4059 u26 26) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1390,(R Z5152 u84 84),Z1390,Z1390⟩,⟨Z2310,Z6710,Z2310,Z2310⟩,⟨(R u121 Z2953 121),Z7409,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z754,(R (R Z4297 u26 26) u90 90),Z754,Z754⟩,⟨Z1659,(R (R Z5345 u26 26) u90 90),Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6795 u4 4),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3337,Z7623,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3649,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z996 u4 4) u28 28),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R (R u102 Z1976 102) u118 118),Z5634,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨Z2670,Z6889,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z342 7),Z3829,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1205,Z4964,Z1205,Z1205⟩,⟨Z2171,Z6030,Z2171,Z2171⟩,⟨Z2854,Z7099,Z2854,Z2854⟩⟩,⟨⟨(R u93 Z635 93),(R Z4150 u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5193 u26 26) u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2345 u125 125),(R Z6734 u4 4),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u57 Z3031 57),(R Z7452 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z798,Z4342,Z798,Z798⟩,⟨Z1720,(R (R Z5374 u26 26) u90 90),Z1720,Z1720⟩,⟨Z2507,(R Z6813 u4 4),Z2507,Z2507⟩,⟨Z3415,(R Z7695 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3696,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1078 30),(R (R (R Z4789 u26 26) u76 76) u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2016 71),(R Z5696 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2686,(R Z6922 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u1 Z392 1),Z3868,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),(R (R Z5061 u84 84) u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u107 Z2223 107),(R Z6194 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z2874,Z7165,Z2874,Z2874⟩⟩,⟨⟨Z679,(R (R Z4191 u26 26) u90 90),Z679,Z679⟩,⟨(R u93 Z1580 93),Z5239,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2405,(R Z6751 u4 4),Z2405,Z2405⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7518,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4490 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R (R Z5398 u26 26) u90 90),Z1788,Z1788⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6835 u4 4),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3452,(R Z7753 u28 28),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3489,(R Z7761 u28 28),(R u1 Z10 1)⟩,⟨(R u65 Z853 65),(R Z4511 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1814 u100 100),(R (R Z5403 u26 26) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2589,(R (R Z6841 u4 4) u28 28),Z2589,Z2589⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3713,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R (R Z4795 u26 26) u76 76) u90 90),Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R Z5702 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2713 u100 100),(R Z6936 u28 28),(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u65 Z421 65),Z3883,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u107 Z2230 107),Z6342,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2884,Z7172,Z2884,Z2884⟩⟩,⟨⟨Z691,Z4240,Z691,Z691⟩,⟨Z1585,(R Z5254 u100 100),Z1585,Z1585⟩,⟨(R Z2426 u43 43),(R Z6759 u4 4),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨(R Z3118 u128 128),(R Z7526 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3528,Z7813,(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4666,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1893 u38 38),Z5441,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2635,(R Z6859 u4 4),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z304 7),Z3760,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R Z4883 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z2070 102),Z5855,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2758,(R Z6996 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R Z488 u76 76),(R Z4010 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1373,(R Z5121 u84 84),Z1373,Z1373⟩,⟨Z2259,(R Z6558 u28 28),Z2259,Z2259⟩,⟨(R Z2929 u128 128),Z7284,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4282 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u30 Z1620 30),(R (R Z5319 u26 26) u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u107 Z2444 107),(R (R Z6783 u4 4) u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7591 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,Z7852,(R u65 Z63 65)⟩,⟨(R Z964 u84 84),Z4726,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1957 102),Z5505,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2659,(R Z6877 u4 4),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z327 71),Z3803,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z4940 u26 26) u90 90) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5986 u4 4),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2836,Z7081,Z2836,Z2836⟩⟩,⟨⟨Z547,(R Z4123 u84 84),Z547,Z547⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5175 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2321 u61 61),(R Z6717 u4 4),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u121 Z2962 121),Z7421,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z771,(R (R Z4302 u26 26) u90 90),Z771,Z771⟩,⟨(R u65 Z1692 65),(R (R Z5350 u26 26) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,(R Z6801 u4 4),Z2487,Z2487⟩,⟨Z3375,Z7630,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3658,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1051 93),(R Z4769 u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1987 7),(R Z5665 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2675,Z6894,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z363 71),Z3837,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1217,(R Z4992 u100 100),Z1217,Z1217⟩,⟨Z2183,Z6098,Z2183,Z2183⟩,⟨Z2859,Z7124,Z2859,Z2859⟩⟩,⟨⟨Z652,(R Z4168 u84 84),Z652,Z652⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5201 u26 26) u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6740 u4 4),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R u121 Z3048 121),Z7480,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z806 u76 76),Z4359,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u102 Z1743 102),(R (R Z5379 u26 26) u90 90),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2538 121),(R Z6818 u4 4),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3427,Z7725,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R Z7765 u28 28),(R u1 Z15 1)⟩,⟨Z864,Z4575,Z864,Z864⟩,⟨Z1823,(R (R Z5407 u26 26) u90 90),Z1823,Z1823⟩,⟨(R Z2607 u118 118),(R (R Z6845 u4 4) u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R Z270 u38 38),Z3735,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1105,(R Z4832 u76 76),Z1105,Z1105⟩,⟨Z2036,(R Z5707 u100 100),Z2036,Z2036⟩,⟨(R (R Z2717 u84 84) u100 100),Z6955,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3903 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1353,(R (R (R Z5080 u26 26) u84 84) u90 90),Z1353,Z1353⟩,⟨(R u107 Z2237 107),Z6394,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7204,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4254 u26 26) u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u93 Z1590 93),Z5274,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2430,(R Z6763 u4 4),Z2430,Z2430⟩,⟨(R u126 Z3205 126),Z7544,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,Z7825,(R u65 Z31 65)⟩,⟨Z919,Z4676,Z919,Z919⟩,⟨(R u102 Z1899 102),(R Z5449 u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2644,(R Z6863 u4 4),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z310 7),Z3764,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1146 7),(R Z4895 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u100 100),Z5866,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7029,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4030 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1378,(R (R Z5131 u84 84) u100 100),Z1378,Z1378⟩,⟨(R Z2264 u43 43),Z6622,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u57 Z2941 57),Z7303,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4286 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1640,(R (R Z5323 u26 26) u90 90),Z1640,Z1640⟩,⟨Z2459,(R Z6788 u4 4),Z2459,Z2459⟩,⟨(R Z3263 u125 125),(R Z7595 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,(R Z4736 u76 76),Z969,Z969⟩,⟨(R u102 Z1965 102),(R Z5592 u100 100),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2663,(R Z6881 u4 4),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z331 71),Z3821,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1191,(R (R Z4946 u26 26) u90 90),Z1191,Z1191⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6002 u4 4),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2843,Z7086,Z2843,Z2843⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R (R (R Z4127 u26 26) u84 84) u90 90),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5181 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2330,(R Z6723 u4 4),Z2330,Z2330⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7440,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z776,(R (R Z4306 u26 26) u90 90),Z776,Z776⟩,⟨(R u65 Z1700 65),(R (R (R Z5356 u26 26) u90 90) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2495,(R Z6805 u4 4),Z2495,Z2495⟩,⟨Z3384,Z7639,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3668,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u93 Z1058 93),(R Z4780 u76 76),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1995 7),(R Z5680 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2679,Z6898,Z2679,Z2679⟩⟩,⟨⟨(R u71 Z367 71),Z3859,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1228,Z5015,Z1228,Z1228⟩,⟨Z2188,Z6150,Z2188,Z2188⟩,⟨Z2864,(R Z7132 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z657,(R Z4178 u84 84),Z657,Z657⟩,⟨Z1560,(R (R Z5205 u26 26) u90 90),Z1560,Z1560⟩,⟨(R u126 Z2390 126),(R Z6744 u4 4),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7491 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z810 u76 76),(R Z4422 u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1756 102),(R (R Z5391 u26 26) u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u121 Z2547 121),(R Z6824 u4 4),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3434,(R Z7736 u28 28),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3509,Z7792,(R u65 Z19 65)⟩,⟨Z887,Z4587,Z887,Z887⟩,⟨Z1830,(R (R Z5411 u26 26) u90 90),Z1830,Z1830⟩,⟨(R Z2612 u118 118),(R Z6849 u4 4),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u102 Z288 102),Z3750,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z4839 u76 76) u100 100),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2050,Z5835,Z2050,Z2050⟩,⟨Z2735,Z6965,Z2735,Z2735⟩⟩,⟨⟨Z440,Z3955,Z440,Z440⟩,⟨(R Z1363 u28 28),(R (R (R Z5084 u26 26) u84 84) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2241 107),Z6438,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7217 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4263 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1595 93),Z5291,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u107 Z2434 107),(R (R Z6769 u4 4) u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7562,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z7831,Z35⟩,⟨Z928,Z4696,Z928,Z928⟩,⟨(R u102 Z1905 102),(R Z5453 u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2648,(R Z6867 u4 4),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z318 71),Z3780,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),(R Z4911 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2093 57),Z5872,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2825,(R Z7058 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z514,(R Z4049 u84 84),Z514,Z514⟩,⟨Z1385,(R (R Z5136 u84 84) u100 100),Z1385,Z1385⟩,⟨(R (R Z2294 u76 76) u100 100),Z6690,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u121 Z2949 121),Z7398,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4292 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R (R Z5340 u26 26) u90 90) u100 100),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6792 u4 4),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3326,Z7603,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z983,(R Z4747 u76 76),Z983,Z983⟩,⟨(R (R u102 Z1973 102) u118 118),Z5615,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨Z2667,Z6886,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z336 7),Z3826,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1200,(R (R Z4950 u26 26) u90 90),Z1200,Z1200⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6018 u4 4),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2851,Z7094,Z2851,Z2851⟩⟩,⟨⟨Z621,(R (R Z4143 u84 84) u100 100),Z621,Z621⟩,⟨(R u93 Z1487 93),(R Z5189 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2339,(R Z6731 u4 4),Z2339,Z2339⟩,⟨(R u57 Z3020 57),(R Z7449 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z787,(R (R Z4312 u26 26) u90 90),Z787,Z787⟩,⟨Z1706,(R (R (R Z5360 u26 26) u90 90) u100 100),Z1706,Z1706⟩,⟨(R Z2504 u128 128),(R Z6810 u4 4),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3390,Z7683,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z194,Z3691,Z194,Z194⟩,⟨Z1072,(R (R (R Z4784 u26 26) u76 76) u90 90),Z1072,Z1072⟩,⟨(R u71 Z2010 71),(R Z5688 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2683,Z6905,Z2683,Z2683⟩⟩,⟨⟨Z386,Z3863,Z386,Z386⟩,⟨(R Z1233 u84 84),Z5039,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u107 Z2220 107),Z6166,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z2869,Z7150,Z2869,Z2869⟩⟩,⟨⟨(R u30 Z666 30),(R Z4187 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R Z1574 u29 29),Z5212,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2401,(R Z6748 u4 4),Z2401,Z2401⟩,⟨(R (R Z3092 u58 58) u64 64),Z7510,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4474 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R (R Z5395 u26 26) u90 90),Z1765,Z1765⟩,⟨Z2556,(R Z6831 u4 4),Z2556,Z2556⟩,⟨Z3445,(R Z7749 u28 28),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,Z7808,(R u65 Z23 65)⟩,⟨Z909,Z4639,Z909,Z909⟩,⟨(R Z1843 u4 4),(R (R Z5415 u26 26) u90 90),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2623,(R Z6854 u4 4),Z2623,Z2623⟩⟩,⟨⟨(R u102 Z292 102),Z3756,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1129,(R (R Z4844 u76 76) u100 100),Z1129,Z1129⟩,⟨Z2055,Z5846,Z2055,Z2055⟩,⟨(R (R Z2743 u54 54) u61 61),Z6980,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z465 u26 26),(R (R (R Z3986 u26 26) u76 76) u90 90),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1368,(R (R Z5115 u84 84) u100 100),Z1368,Z1368⟩,⟨Z2255,Z6526,Z2255,Z2255⟩,⟨Z2923,Z7243,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4268 u26 26) u90 90) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,Z5311,Z1606,Z1606⟩,⟨(R u107 Z2439 107),(R Z6777 u4 4),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3254,Z7584,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3609,Z7845,(R u1 Z43 1)⟩,⟨Z943,Z4704,Z943,Z943⟩,⟨(R u102 Z1951 102),Z5492,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2655,(R Z6872 u4 4),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z322 71),Z3786,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R Z4919 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),(R Z5970 u4 4),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2831,Z7077,Z2831,Z2831⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4060 u26 26) u90 90),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1391,(R Z5154 u84 84),Z1391,Z1391⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6713 u4 4),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u121 Z2955 121),Z7410,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z758,(R (R Z4298 u26 26) u90 90),Z758,Z758⟩,⟨(R u1 Z1663 1),(R (R Z5346 u26 26) u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2481,(R (R Z6796 u4 4) u28 28),Z2481,Z2481⟩,⟨Z3339,Z7625,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3651,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R Z4755 u76 76) u84 84),Z1023,Z1023⟩,⟨Z1977,Z5635,Z1977,Z1977⟩,⟨Z2671,Z6890,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z343 7),Z3830,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1206,Z4985,Z1206,Z1206⟩,⟨Z2173,Z6066,Z2173,Z2173⟩,⟨Z2855,Z7100,Z2855,Z2855⟩⟩,⟨⟨(R u93 Z637 93),(R Z4162 u84 84),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5195 u26 26) u90 90),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2346 u125 125),(R Z6735 u4 4),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u57 Z3033 57),Z7463,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z799,Z4346,Z799,Z799⟩,⟨Z1726,(R (R Z5375 u26 26) u90 90),Z1726,Z1726⟩,⟨(R u57 Z2509 57),(R Z6814 u4 4),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3417,Z7708,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3707,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R (R (R Z4791 u26 26) u76 76) u90 90),Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R Z5698 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2693,Z6927,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z398 1),Z3875,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1251 57),(R Z5063 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u107 Z2224 107),Z6226,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z2875,Z7166,Z2875,Z2875⟩⟩,⟨⟨Z680,(R Z4207 u100 100),Z680,Z680⟩,⟨(R u93 Z1581 93),Z5244,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2409,(R Z6753 u4 4),Z2409,Z2409⟩,⟨Z3105,Z7520,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z845 65),(R Z4494 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1790 u43 43),(R (R Z5399 u26 26) u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6836 u4 4),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3469,(R Z7755 u28 28),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R Z7762 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z4562,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R (R Z5404 u26 26) u90 90),Z1819,Z1819⟩,⟨Z2590,(R (R Z6842 u4 4) u28 28),Z2590,Z2590⟩⟩,⟨⟨Z247,Z3715,Z247,Z247⟩,⟨(R u30 Z1090 30),(R (R (R Z4796 u26 26) u76 76) u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2024,(R Z5704 u100 100),Z2024,Z2024⟩,⟨(R Z2714 u84 84),Z6941,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u65 Z422 65),Z3884,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u107 Z2232 107),(R Z6362 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2885,(R Z7192 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z693,Z4248,Z693,Z693⟩,⟨Z1586,(R Z5255 u100 100),Z1586,Z1586⟩,⟨(R Z2427 u43 43),(R Z6760 u4 4),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨(R Z3119 u128 128),(R Z7529 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,Z7818,(R u65 Z28 65)⟩,⟨(R Z915 u90 90),Z4670,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1894 u38 38),(R Z5444 u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2640,(R Z6860 u4 4),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z306 7),Z3761,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),(R Z4884 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z2071 102),Z5856,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2761,(R Z6997 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4018 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1375,(R Z5125 u84 84),Z1375,Z1375⟩,⟨Z2260,(R Z6562 u28 28),Z2260,Z2260⟩,⟨(R (R Z2930 u118 118) u128 128),Z7288,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4283 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5320 u26 26) u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u107 Z2446 107),(R Z6784 u4 4),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7592 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),Z4727,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1959 102),Z5508,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2660,(R Z6878 u4 4),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z328 71),Z3805,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R (R Z4942 u26 26) u90 90),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5990 u4 4) u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z2839,Z7082,Z2839,Z2839⟩⟩,⟨⟨Z550,(R Z4124 u84 84),Z550,Z550⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5176 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2323,(R Z6719 u4 4),Z2323,Z2323⟩,⟨(R u121 Z2963 121),Z7436,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z773,(R (R Z4303 u26 26) u90 90),Z773,Z773⟩,⟨(R u65 Z1694 65),(R (R Z5351 u26 26) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,(R Z6802 u4 4),Z2489,Z2489⟩,⟨Z3376,Z7631,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1053,(R Z4771 u76 76),Z1053,Z1053⟩,⟨(R u7 Z1990 7),(R Z5666 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2676,Z6895,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z364 71),Z3839,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,(R Z4994 u100 100),Z1222,Z1222⟩,⟨Z2185,Z6114,Z2185,Z2185⟩,⟨Z2860,Z7126,Z2860,Z2860⟩⟩,⟨⟨Z653,(R Z4170 u84 84),Z653,Z653⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5202 u26 26) u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2384 126),(R Z6741 u4 4),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u121 Z3055 121),Z7481,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z807 u76 76),Z4362,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u102 Z1744 102),(R (R Z5380 u26 26) u90 90),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2541 121),(R (R Z6819 u4 4) u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3428,Z7728,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3503,(R Z7766 u28 28),(R u1 Z16 1)⟩,⟨Z871,Z4578,Z871,Z871⟩,⟨Z1824,(R (R Z5408 u26 26) u90 90),Z1824,Z1824⟩,⟨(R Z2608 u118 118),(R (R Z6846 u4 4) u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R Z271 u38 38),Z3737,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1108,(R Z4833 u76 76),Z1108,Z1108⟩,⟨Z2047,Z5776,Z2047,Z2047⟩,⟨(R (R Z2718 u84 84) u100 100),Z6957,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z430 65),Z3915,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R (R (R Z5081 u26 26) u84 84) u90 90),Z1358,Z1358⟩,⟨(R u107 Z2238 107),Z6398,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7206,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4255 u26 26) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u93 Z1591 93),Z5275,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2431,(R Z6764 u4 4),Z2431,Z2431⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),Z7557,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3551,Z7826,(R u65 Z32 65)⟩,⟨Z921,Z4679,Z921,Z921⟩,⟨(R u102 Z1900 102),(R Z5450 u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2645,(R Z6864 u4 4),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z315 7),Z3775,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z5868,Z2083,Z2083⟩,⟨(R (R Z2769 u118 118) u125 125),Z7030,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z493,(R Z4038 u76 76),Z493,Z493⟩,⟨Z1379,(R (R Z5132 u84 84) u100 100),Z1379,Z1379⟩,⟨(R u107 Z2269 107),Z6646,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u57 Z2945 57),(R Z7322 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4287 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1649,(R (R Z5324 u26 26) u90 90),Z1649,Z1649⟩,⟨Z2461,(R Z6789 u4 4),Z2461,Z2461⟩,⟨Z3319,(R Z7596 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,(R (R Z4739 u76 76) u100 100),Z971,Z971⟩,⟨(R u102 Z1968 102),(R Z5596 u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2664,(R Z6883 u4 4),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z332 71),Z3823,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1193,(R (R Z4947 u26 26) u90 90),Z1193,Z1193⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6006 u4 4),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2848,Z7087,Z2848,Z2848⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5184 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2332,(R Z6724 u4 4),Z2332,Z2332⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7442,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z777,(R (R Z4307 u26 26) u90 90),Z777,Z777⟩,⟨(R u65 Z1701 65),(R (R (R Z5357 u26 26) u90 90) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2498,(R Z6806 u4 4),Z2498,Z2498⟩,⟨Z3385,Z7641,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3670,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1060 93),(R Z4781 u76 76),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1996 7),(R Z5685 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2680,Z6899,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z368 71),Z3860,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1229 u84 84),Z5036,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2216 107),Z6154,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z2865,(R Z7133 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u30 Z658 30),(R Z4179 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1562,(R (R Z5206 u26 26) u90 90),Z1562,Z1562⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6745 u4 4),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨(R u121 Z3059 121),Z7499,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z811,Z4442,Z811,Z811⟩,⟨(R u102 Z1757 102),(R (R Z5392 u26 26) u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u121 Z2548 121),(R Z6825 u4 4),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3437,(R Z7737 u28 28),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3510,Z7798,(R u65 Z20 65)⟩,⟨(R Z888 u26 26),Z4627,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1832,(R (R Z5412 u26 26) u90 90),Z1832,Z1832⟩,⟨Z2613,(R Z6851 u4 4),Z2613,Z2613⟩⟩,⟨⟨(R u102 Z289 102),Z3752,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z4841 u76 76) u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2052 u38 38),Z5837,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2738,Z6967,Z2738,Z2738⟩⟩,⟨⟨Z453,Z3963,Z453,Z453⟩,⟨(R Z1364 u28 28),(R (R (R Z5085 u26 26) u84 84) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2242,Z6442,Z2242,Z2242⟩,⟨Z2910,Z7227,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4264 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1597,Z5298,Z1597,Z1597⟩,⟨Z2435,(R Z6771 u4 4),Z2435,Z2435⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7568 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3577,Z7834,(R u1 Z40 1)⟩,⟨Z938,Z4698,Z938,Z938⟩,⟨Z1911,Z5466,Z1911,Z1911⟩,⟨Z2649,(R Z6868 u4 4),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z319 71),Z3782,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z4914 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),(R Z5954 u4 4),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2826,Z7064,Z2826,Z2826⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4057 u26 26) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1388,(R (R Z5137 u84 84) u100 100),Z1388,Z1388⟩,⟨Z2295,Z6694,Z2295,Z2295⟩,⟨(R u121 Z2951 121),Z7400,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4294 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5342 u26 26) u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6793 u4 4),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3328,Z7613,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z87,Z3645,Z87,Z87⟩,⟨(R Z992 u28 28),(R Z4748 u76 76),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R u102 Z1974 102) u118 118),Z5632,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨Z2668,Z6887,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z337 7),Z3827,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1201,(R (R Z4951 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2164,(R Z6022 u4 4),Z2164,Z2164⟩,⟨Z2852,Z7096,Z2852,Z2852⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4144 u84 84) u100 100),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1490 93),(R Z5190 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2342 u125 125),(R Z6732 u4 4),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u57 Z3022 57),(R Z7450 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z788,(R Z4322 u100 100),Z788,Z788⟩,⟨Z1712,(R (R (R Z5361 u26 26) u90 90) u100 100),Z1712,Z1712⟩,⟨(R Z2505 u128 128),(R Z6811 u4 4),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3412,(R Z7692 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3692,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R (R (R Z4786 u26 26) u76 76) u90 90),Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R Z5692 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2684,Z6906,Z2684,Z2684⟩⟩,⟨⟨Z387,Z3864,Z387,Z387⟩,⟨(R Z1234 u84 84),Z5048,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u107 Z2221 107),Z6178,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z2872,Z7163,Z2872,Z2872⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4189 u26 26) u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R Z1575 u29 29),(R Z5235 u100 100),(R Z1575 u29 29),(R Z1575 u29 29)⟩,⟨Z2403,(R Z6749 u4 4),Z2403,Z2403⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7512 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z828 1),(R Z4485 u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1771,(R (R Z5396 u26 26) u90 90),Z1771,Z1771⟩,⟨Z2560,(R Z6832 u4 4),Z2560,Z2560⟩,⟨Z3446,(R Z7750 u28 28),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3521,Z7809,(R u65 Z24 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4650,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1844 u4 4),(R (R Z5416 u26 26) u90 90),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2632,(R Z6856 u4 4),Z2632,Z2632⟩⟩,⟨⟨(R u102 Z293 102),Z3757,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1132 7),(R (R Z4845 u76 76) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z2058 102),Z5847,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6982 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z473,(R (R (R Z3988 u26 26) u76 76) u90 90),Z473,Z473⟩,⟨Z1369,(R Z5117 u84 84),Z1369,Z1369⟩,⟨Z2256,(R Z6534 u28 28),Z2256,Z2256⟩,⟨(R (R Z2925 u118 118) u128 128),Z7244,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4274 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u30 Z1608 30),(R (R Z5314 u26 26) u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u107 Z2440 107),(R Z6779 u4 4),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3255,(R Z7588 u28 28),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3610,Z7847,(R u1 Z44 1)⟩,⟨Z954,Z4711,Z954,Z954⟩,⟨(R u102 Z1952 102),Z5498,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2656,(R Z6874 u4 4),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z324 71),Z3787,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R (R Z4921 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),(R Z5974 u4 4),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2832,Z7078,Z2832,Z2832⟩⟩,⟨⟨(R u107 Z535 107),Z4070,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1392,(R Z5155 u84 84),Z1392,Z1392⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6714 u4 4),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u121 Z2956 121),Z7412,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z762,(R (R Z4299 u26 26) u90 90),Z762,Z762⟩,⟨(R u1 Z1666 1),(R (R Z5347 u26 26) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2482,(R Z6797 u4 4),Z2482,Z2482⟩,⟨Z3341,Z7626,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3653,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1044 u29 29),(R (R Z4761 u76 76) u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1981 7),Z5636,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2672,(R Z6891 u28 28),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z344 7),Z3831,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1207,Z4986,Z1207,Z1207⟩,⟨Z2175,Z6070,Z2175,Z2175⟩,⟨Z2856,Z7102,Z2856,Z2856⟩⟩,⟨⟨(R u93 Z641 93),(R Z4163 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R Z5196 u26 26) u90 90) u100 100),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2347 u125 125),(R Z6737 u4 4),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u121 Z3045 121),Z7464,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z800,Z4347,Z800,Z800⟩,⟨Z1727,(R (R Z5376 u26 26) u90 90),Z1727,Z1727⟩,⟨(R u57 Z2512 57),(R Z6815 u4 4),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3422,Z7710,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3708,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u30 Z1081 30),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2019 71),(R Z5699 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2694,Z6928,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z402 1),Z3880,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5066 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2225 107),(R Z6254 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z2876,Z7167,Z2876,Z2876⟩⟩,⟨⟨Z682,Z4227,Z682,Z682⟩,⟨(R u93 Z1582 93),Z5246,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2411,(R (R Z6754 u4 4) u28 28),Z2411,Z2411⟩,⟨Z3106,(R Z7522 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z847 65),(R Z4496 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1791 u43 43),(R (R Z5400 u26 26) u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2584 u58 58),(R Z6837 u4 4),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3471,(R Z7757 u28 28),Z3471,Z3471⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41608 ok41608)
