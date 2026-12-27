import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s26971 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85770966892555) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 12885426228) (lf 1351717) (lf 1351717)) (node (lf 121510062301387) (lf 6124985642184786214924) (lf 121510062301387) (lf 121510062301387)) (lf 16175177901)) (node (node (lf 79174032212100) (lf 1117019160754192486) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062946280693907596) (lf 1144046255204073524) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 117112149942421) (lf 8121147479)) (node (node (lf 1543675923) (lf 8633995046589074866204) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 125359358771296) (lf 135802505339063) (lf 135802505339063)) (lf 999920078253801626) (lf 3211535)) (node (node (lf 14698143899) (lf 16107044904) (lf 14698143899) (lf 14698143899)) (node (lf 4765294659) (lf 1103503963892465676) (lf 4765294659) (lf 4765294659)) (lf 15772475619) (lf 3260753))) (node (node (node (lf 1335429) (lf 9328558120) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 15033172020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707854109071898132620) (lf 7969687071156861091852) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140203907735787)) (node (node (lf 112709673787525) (lf 8264916049926136627228) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819243183) (lf 117660629778496) (lf 12819243183) (lf 12819243183)) (lf 122610110881943) (lf 2039929)) (node (node (lf 10182981046450943836164) (lf 8486484144393913319452) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 136355146301546) (lf 16711622839) (lf 16711622839)) (lf 69825498701915) (lf 3195163)) (node (node (lf 990878240020267148) (lf 864785690750517292) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940565910645915652) (lf 1103512760522489876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7449927719) (lf 3490139))) (node (node (node (lf 2483101701) (lf 123154362794036) (lf 2483101701) (lf 2483101701)) (node (lf 2751782921) (lf 1144030862041055284) (lf 2751782921) (lf 2751782921)) (node (lf 12396716465226540220432) (lf 828759099465662500) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 62129856716849)) (node (node (lf 385055) (lf 1053928081825628188) (lf 385055) (lf 385055)) (node (lf 62125695639569) (lf 8043744292016778559552) (lf 62125695639569) (lf 62125695639569)) (lf 66526426882133) (lf 140204310388959)) (node (node (lf 12282224791) (lf 9371999917527620468764) (lf 12282224791) (lf 12282224791)) (node (lf 434205) (lf 8855491117547673960538) (lf 434205) (lf 434205)) (lf 140202699612375) (lf 3211569)) (node (node (lf 14966579351) (lf 8412580083304722071596) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106338197510) (lf 134702523793446) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7584145509) (lf 3359083))) (node (node (node (lf 7231862348606289805445) (lf 15435874315) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131685) (lf 1053965465221333044) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 999903583229689918) (lf 14295916739) (lf 14295916739)) (lf 2007267)) (node (node (lf 3288473613) (lf 8633941003393546321948) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 126458065109076) (lf 3691421747) (lf 3691421747)) (lf 1794139) (lf 3350935)) (node (node (lf 1777813) (lf 128649974415400) (lf 1777813) (lf 1777813)) (node (lf 140200686117023) (lf 1103486371437723656) (lf 140200686117023) (lf 140200686117023)) (lf 15101321437) (lf 3342661)) (node (node (lf 1843393) (lf 8265105209906579554348) (lf 1843393) (lf 1843393)) (node (lf 129206375243971) (lf 1103512763743715396) (lf 129206375243971) (lf 129206375243971)) (lf 13355938164155175485482) (lf 3252619)))) (node (node (node (node (lf 548869) (lf 774704907143184412) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 981890277923356724) (lf 55528894308389) (lf 55528894308389)) (node (lf 130305886871749) (lf 7010429357724455305228) (lf 130305886871749) (lf 130305886871749)) (lf 1957999)) (node (node (lf 614411) (lf 864776894657396764) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 125356540198966) (lf 3288719403) (lf 3288719403)) (lf 9003002018649834406084) (lf 8523800631)) (node (node (lf 10403094675) (lf 8043735265026314502172) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 136354475212896) (lf 105015642841239) (lf 105015642841239)) (lf 14832853205) (lf 3326223)) (node (node (lf 15944730714125) (lf 1117009263874179112) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 1103472078591655956) (lf 13624713411) (lf 13624713411)) (lf 15772442787) (lf 3391829))) (node (node (node (lf 1335431) (lf 116557292929064) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 16107044916) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 855785093665898508) (lf 5436465223) (lf 5436465223)) (lf 140203907735727)) (node (node (lf 95118293049477) (lf 9150359765465805717532) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 126456722931776) (lf 16040452267) (lf 16040452267)) (lf 118211661586583) (lf 1121531563521802424)) (node (node (lf 14295474325) (lf 9371927859933582409756) (lf 14295474325) (lf 14295474325)) (node (lf 12819259547) (lf 139654620758136) (lf 12819259547) (lf 12819259547)) (lf 69825364451415) (lf 3162407)) (node (node (lf 6375596059) (lf 981879282806980652) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 1103500666028621846) (lf 125908377247941) (lf 125908377247941)) (lf 131407143526567) (lf 3277151))) (node (node (node (lf 4630618117) (lf 128651921014836) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 1053959967663112244) (lf 1400875) (lf 1400875)) (node (lf 132505178579089) (lf 828759099599880230) (lf 132505178579089) (lf 132505178579089)) (lf 132507191877809)) (node (node (lf 1187979) (lf 7084369465202851627036) (lf 1187979) (lf 1187979)) (node (lf 106114751783085) (lf 8634103152771341254720) (lf 106114751783085) (lf 106114751783085)) (lf 1549304248486510676) (lf 140204243271902)) (node (node (lf 118209782210711) (lf 94561490010152) (lf 118209782210711) (lf 118209782210711)) (node (lf 69823350956063) (lf 9150639026026098540640) (lf 69823350956063) (lf 69823350956063)) (lf 1144037465621479638) (lf 3424565)) (node (node (lf 15100797085) (lf 116559775957036) (lf 15100797085) (lf 15100797085)) (node (lf 127008023044291) (lf 1103512761730449446) (lf 127008023044291) (lf 127008023044291)) (lf 7584145449) (lf 3506539))) (node (node (node (lf 319495) (lf 16644137080) (lf 319495) (lf 319495)) (node (lf 3020251149) (lf 1035953265466703924) (lf 3020251149) (lf 3020251149)) (node (lf 14430134419) (lf 1071965575314260038) (lf 14430134419) (lf 14430134419)) (lf 2023635)) (node (node (lf 5436219409) (lf 116558702215196) (lf 5436219409) (lf 5436219409)) (node (lf 1466531) (lf 139652204838996) (lf 1466531) (lf 1466531)) (lf 1558295504352788506) (lf 3178761)) (node (node (lf 1777801) (lf 12214255656) (lf 1777801) (lf 1777801)) (node (lf 17114325167) (lf 1103464381473275916) (lf 17114325167) (lf 17114325167)) (lf 123709890961617) (lf 3260743)) (node (node (lf 2885984291) (lf 8412724198492798189612) (lf 2885984291) (lf 2885984291)) (node (lf 1053954476615417994) (lf 1103512764146368586) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 131407411765419) (lf 3449251)))) (node (node (node (node (lf 548875) (lf 864776899422322716) (lf 548875) (lf 548875)) (node (lf 94569074278532) (lf 1053947873035026484) (lf 94569074278532) (lf 94569074278532)) (node (lf 121510062301381) (lf 7674512144379207122956) (lf 121510062301381) (lf 121510062301381)) (lf 69826438324327)) (node (node (lf 1663115) (lf 1080949679992406044) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 9371909859828724056118) (lf 3154468903) (lf 3154468903)) (lf 9003002018649834291348) (lf 16712130775)) (node (node (lf 12013723795) (lf 9150539909450900865052) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 131956697071716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101305037) (lf 3326229)) (node (node (lf 10537361557) (lf 1035953265466703912) (lf 10537361557) (lf 10537361557)) (node (lf 14161600707) (lf 134702523645972) (lf 14161600707) (lf 14161600707)) (lf 125909316706469) (lf 3178841))) (node (node (node (lf 1597579) (lf 139646432772107) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 1035940071326974004) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989323) (lf 828753600833699860) (lf 6375989323) (lf 6375989323)) (lf 1144046262788374758)) (node (node (lf 7526974222789667537028) (lf 10469408796) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959783715651750) (lf 139650862661696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9076798002144061571270) (lf 2007261)) (node (node (lf 10256632915856606773254) (lf 9150593952646429409308) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12752142490) (lf 8265123246295321624660) (lf 12752142490) (lf 12752142490)) (lf 105784551419033653416149022) (lf 3309863)) (node (node (lf 1302683) (lf 1053936877918650412) (lf 1302683) (lf 1302683)) (node (lf 1026937276964839618) (lf 1103473179177041956) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 131407143297191) (lf 3408225))) (node (node (node (lf 11074084997) (lf 12886007872) (lf 11074084997) (lf 11074084997)) (node (lf 11745468587) (lf 1008926169741606964) (lf 11745468587) (lf 11745468587)) (node (lf 1080987069898653840) (lf 909828290939273254) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1085498367919390896)) (node (node (lf 1302667) (lf 105563585773596) (lf 1302667) (lf 1302667)) (node (lf 132504104607917) (lf 123158993305676) (lf 132504104607917) (lf 132504104607917)) (lf 136903762043093) (lf 1148553160883421374)) (node (node (lf 12416376981) (lf 1035922479140667432) (lf 12416376981) (lf 12416376981)) (node (lf 12953575607) (lf 9150666050922397696102) (lf 12953575607) (lf 12953575607)) (lf 1144036915530088606) (lf 3244351)) (node (node (lf 1286289) (lf 126455380754476) (lf 1286289) (lf 1286289)) (node (lf 1035945575395639430) (lf 134702926594110) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8120999977) (lf 3309935))) (node (node (node (lf 1368199) (lf 1008922874092453972) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 1144039658134208564) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 8191327257303536304202) (lf 1744981) (lf 1744981)) (lf 1728691)) (node (node (lf 14026940557) (lf 125354795368476) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 126458199326806) (lf 1499191) (lf 1499191)) (lf 121510733439179) (lf 3293449)) (node (node (lf 1269787) (lf 1116998268757737512) (lf 1269787) (lf 1269787)) (node (lf 9371810785588483047582) (lf 1103475376589717516) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1013431976714764496) (lf 3195211)) (node (node (lf 12013838499) (lf 9150611975841031946284) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 828753600028393480) (lf 1679437) (lf 1679437)) (lf 1062978719843958954) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008892087498440732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 13690830900) (lf 125355869642884) (lf 125355869642884)) (node (lf 130306155323533) (lf 5682272791614206427148) (lf 130306155323533) (lf 130306155323533)) (lf 110621361578709332567638062)) (node (node (lf 81000833945388945089052676) (lf 94568469331996) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 9150593966940080570422) (lf 7449468967) (lf 7449468967)) (lf 48934106488855) (lf 17114783927)) (node (node (lf 7748434236364146507923) (lf 8634040082585348653084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 131956831289446) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832738461) (lf 3277079)) (node (node (lf 121506572230797) (lf 1117019159478976552) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 1103492969312894996) (lf 1613893) (lf 1613893)) (lf 9003074083391570215076) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 1105972) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 1026937269984591924) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449862223) (lf 999900282413105174) (lf 7449862223) (lf 7449862223)) (lf 1144045712696983726)) (node (node (lf 253969) (lf 981870486713958428) (lf 253969) (lf 253969)) (node (lf 26941055115281) (lf 8486457142587358347328) (lf 26941055115281) (lf 26941055115281)) (lf 9076798002144061472918) (lf 69826438225983)) (node (node (lf 84023517546408279781031942) (lf 8634112140179386712092) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 532533) (lf 8855491114249139077204) (lf 532533) (lf 532533)) (lf 140202833862875) (lf 3244331)) (node (node (lf 10671579287) (lf 9150404810258172526636) (lf 10671579287) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 1103490771363348516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1071983720075411622) (lf 3375461))) (node (node (node (lf 13221601413) (lf 1116998270033264704) (lf 13221601413) (lf 13221601413)) (node (lf 11745452195) (lf 1080983764853276724) (lf 11745452195) (lf 11745452195)) (node (lf 6107603027) (lf 1071957877524906022) (lf 6107603027) (lf 6107603027)) (lf 974931)) (node (node (lf 1433759) (lf 8043645193033766928412) (lf 1433759) (lf 1433759)) (node (lf 1080961229026328720) (lf 136353133035596) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15101272277) (lf 3227907)) (node (node (lf 14563860617) (lf 119852807651368) (lf 14563860617) (lf 14563860617)) (node (lf 106115691372719) (lf 1103464381204840456) (lf 106115691372719) (lf 106115691372719)) (lf 193520556818520) (lf 3178821)) (node (node (lf 15100780689) (lf 8412670155297269645356) (lf 15100780689) (lf 15100780689)) (node (lf 99739700883462732043010058) (lf 134704671424600) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 61030076604459) (lf 3359091))) (node (node (node (lf 1188959098322862084) (lf 1117010364392734806) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 130304007577741) (lf 1080992560946430004) (lf 130304007577741) (lf 130304007577741)) (lf 1531272257522516036) (lf 2007253)) (node (node (lf 1450129) (lf 136349911810076) (lf 1450129) (lf 1450129)) (node (lf 11437512780695877238806) (lf 123159932829786) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 122610245001371) (lf 3244301)) (node (node (lf 10671595675) (lf 15033172008) (lf 10671595675) (lf 10671595675)) (node (lf 12953575601) (lf 1103490769752735756) (lf 12953575601) (lf 12953575601)) (lf 15504023779) (lf 3490125)) (node (node (lf 15235080355) (lf 12214255668) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 8191327221019652587528) (lf 44535388872717) (lf 44535388872717)) (lf 15906726093) (lf 3408255))))) (node (node (node (node (node (lf 90117) (lf 9060122635) (lf 90117) (lf 90117)) (node (lf 29139809902627) (lf 918839882200645684) (lf 29139809902627) (lf 29139809902627)) (node (lf 130306155323595) (lf 6272559594774731063308) (lf 130306155323595) (lf 130306155323595)) (lf 15906676941)) (node (node (lf 106507) (lf 1117024658312331376) (lf 106507) (lf 106507)) (node (lf 1062944631225090188) (lf 1144050653250650164) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 121510599237829) (lf 8121147447)) (node (node (lf 1812111379) (lf 9150503880653881835548) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 126458870415456) (lf 101717107859607) (lf 101717107859607)) (lf 990912328639266970) (lf 3244303)) (node (node (lf 14698111123) (lf 16643981352) (lf 14698111123) (lf 14698111123)) (node (lf 5033730115) (lf 1103512759985618956) (lf 5033730115) (lf 5033730115)) (lf 15504007363) (lf 3293521))) (node (node (node (lf 1597573) (lf 100059182333963) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 15301640244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854107422429315212) (lf 8191048000041778364428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192090799)) (node (node (lf 95118293082253) (lf 8412490002516081475612) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 119859653066816) (lf 16040468655) (lf 16040468655)) (lf 135804250415303) (lf 206716307161176)) (node (node (lf 10537312403) (lf 8634058096983858167836) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 139653681234026) (lf 16711688377) (lf 16711688377)) (lf 69825498701911) (lf 3244315)) (node (node (lf 1302559) (lf 11543150636) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 1103472078725873686) (lf 117111747289283) (lf 117111747289283)) (lf 6912794663) (lf 3162463))) (node (node (node (lf 4630585349) (lf 125353386082356) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 981902372551442484) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396716473473078771728) (lf 855785095276511268) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 7583965233)) (node (node (lf 647199) (lf 1080949679992504348) (lf 647199) (lf 647199)) (node (lf 91880723694654925561987088) (lf 8634058116775067467840) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 66526963769431) (lf 140204310388927)) (node (node (lf 14429708439) (lf 9150666010240467468316) (lf 14429708439) (lf 14429708439)) (node (lf 368669) (lf 9371999951612480929882) (lf 368669) (lf 368669)) (lf 122610245099679) (lf 3244337)) (node (node (lf 14966841503) (lf 8486367059599694495788) (lf 14966841503) (lf 14966841503)) (node (lf 12027736550504384708614) (lf 1103490771497566246) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 8121016421) (lf 3391851))) (node (node (node (lf 1105927) (lf 15436177510) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 1080987063388209204) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 972885284000301124) (lf 14295916691) (lf 14295916691)) (lf 2007251)) (node (node (lf 5435957261) (lf 8855301932278463594524) (lf 5435957261) (lf 5435957261)) (node (lf 1499315) (lf 128657088397396) (lf 1499315) (lf 1499315)) (lf 52232909840411) (lf 3514795)) (node (node (lf 14563844233) (lf 131948911951912) (lf 14563844233) (lf 14563844233)) (node (lf 12819292335) (lf 1103489669972656136) (lf 12819292335) (lf 12819292335)) (lf 123710025179345) (lf 3162439)) (node (node (lf 1008911880251736208) (lf 8412697176895033917484) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 129207314784459) (lf 1103512763877933126) (lf 129207314784459) (lf 129207314784459)) (lf 130307900334283) (lf 3375481)))) (node (node (node (node (lf 155655) (lf 85770967089180) (lf 155655) (lf 155655)) (node (lf 55528894341157) (lf 1008911876090232884) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713566560397) (lf 7231790286609372577804) (lf 112713566560397) (lf 112713566560397)) (lf 62129856929895)) (node (node (lf 1155211) (lf 10469310492) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 126456051843126) (lf 3288719399) (lf 3288719399)) (lf 9003002018649834406036) (lf 7986798647)) (node (node (lf 12013707411) (lf 8265096193911231774748) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 139653010145376) (lf 100617327796375) (lf 100617327796375)) (lf 14832853197) (lf 3178773)) (node (node (lf 1946378261) (lf 1117010363385823272) (lf 1946378261) (lf 1946378261)) (node (lf 14161584323) (lf 1103473178103300116) (lf 14161584323) (lf 14161584323)) (lf 1876069) (lf 3424597))) (node (node (node (lf 1597575) (lf 117656804573224) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 16643981364) (lf 127005875364007) (lf 127005875364007)) (node (lf 6376005711) (lf 936849886958714892) (lf 6376005711) (lf 6376005711)) (lf 140203773485287)) (node (node (lf 112711552835717) (lf 9371720694350722990108) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 128655746220096) (lf 12819226791) (lf 12819226791)) (lf 135804653068487) (lf 1121531563521802424)) (node (node (lf 14295408773) (lf 8412724189696705167388) (lf 14295408773) (lf 14295408773)) (node (lf 12819194011) (lf 8043744303011894837332) (lf 12819194011) (lf 12819194011)) (lf 69825364451407) (lf 3211559)) (node (node (lf 4228112407) (lf 1008900880973856812) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289221) (lf 134702523695130) (lf 117111747289221) (lf 117111747289221)) (lf 127008828350631) (lf 3318163))) (node (node (node (lf 4630683653) (lf 136348770959412) (lf 4630683653) (lf 4630683653)) (node (lf 10994466657705893576714) (lf 1080981565829988404) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 132506252353681) (lf 855785095410728998) (lf 132506252353681) (lf 132506252353681)) (lf 132507057660081)) (node (node (lf 1187975) (lf 100066027552796) (lf 1187975) (lf 1187975)) (node (lf 132503030849709) (lf 8634112159970596012096) (lf 132503030849709) (lf 132503030849709)) (lf 1549304248956297302) (lf 140204243271870)) (node (node (lf 7896026205551422750854) (lf 11543085096) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11732417495893667069982) (lf 8855473108646722584676) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1008928926708973726) (lf 3359031)) (node (node (lf 1581215) (lf 119858310889516) (lf 1581215) (lf 1581215)) (node (lf 117661100425350) (lf 1103489672254357546) (lf 117661100425350) (lf 117661100425350)) (lf 8121016361) (lf 3162479))) (node (node (node (lf 581639) (lf 963886877550231636) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 1053967664244621364) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 972888582535184458) (lf 14698569923) (lf 14698569923)) (lf 2023603)) (node (node (lf 9731940489) (lf 117658213859356) (lf 9731940489) (lf 9731940489)) (node (lf 1466515) (lf 119861129461846) (lf 1466515) (lf 1466515)) (lf 122610379350227) (lf 3211529)) (node (node (lf 1777849) (lf 1116992771199516712) (lf 1777849) (lf 1777849)) (node (lf 17114325151) (lf 1103466580496564236) (lf 17114325151) (lf 17114325151)) (lf 15101305049) (lf 3293511)) (node (node (lf 2886000675) (lf 8634085127377715462188) (lf 2886000675) (lf 2886000675)) (node (lf 1053962173263995018) (lf 5460866824533992112136) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 1071986469458690250) (lf 3506553)))) (node (node (node (node (lf 286739) (lf 10470088732) (lf 286739) (lf 286739)) (node (lf 125355869642914) (lf 1080969471201902644) (lf 125355869642914) (lf 125355869642914)) (node (lf 130306155323589) (lf 7969660049559096819724) (lf 130306155323589) (lf 130306155323589)) (lf 69826438324303)) (node (node (lf 1155085) (lf 774704901304713244) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 8486484158687564480566) (lf 4228243499) (lf 4228243499)) (lf 1761367) (lf 16712130743)) (node (node (lf 14161207443) (lf 9371900838335818137628) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 136354743648356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15101304989) (lf 3162391)) (node (node (lf 10537361549) (lf 1080989262411497512) (lf 10537361549) (lf 10537361549)) (node (lf 15235342531) (lf 1103486372243030036) (lf 15235342531) (lf 15235342531)) (lf 1099008066820260036) (lf 3227993))) (node (node (node (lf 1335443) (lf 94567328546860) (lf 1335443) (lf 1335443)) (node (lf 1035927981531652230) (lf 1053954470104891444) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731147) (lf 7674755343157132083220) (lf 7449731147) (lf 7449731147)) (lf 1080995317913796782)) (node (node (lf 7527046280383705464964) (lf 918820090991247388) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 8043735284817523802176) (lf 1450033) (lf 1450033)) (lf 8191327264458147414166) (lf 1941725)) (node (node (lf 10256777031044682629126) (lf 8634103132980131954716) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12752076954) (lf 8412724220483030745172) (lf 12752076954) (lf 12752076954)) (lf 105785658228184424395685918) (lf 3326247)) (node (node (lf 1302679) (lf 1116987273641361452) (lf 1302679) (lf 1302679)) (node (lf 954875284410613892) (lf 134702523777060) (lf 954875284410613892) (lf 954875284410613892)) (lf 135805189808295) (lf 3440993))) (node (node (node (lf 13221568645) (lf 12886040640) (lf 13221568645) (lf 13221568645)) (node (lf 129204361732267) (lf 1026940568519524404) (lf 129204361732267) (lf 129204361732267)) (node (lf 131956429430928) (lf 936849888703545382) (lf 131956429430928) (lf 131956429430928)) (lf 132507124760752)) (node (node (lf 1433739) (lf 7527136358968959959068) (lf 1433739) (lf 1433739)) (node (lf 132503030833297) (lf 125358016593996) (lf 132503030833297) (lf 132503030833297)) (lf 14564384981) (lf 3162371)) (node (node (lf 1237129) (lf 1116987273641295912) (lf 1237129) (lf 1237129)) (node (lf 12953575599) (lf 9150666053121420951658) (lf 12953575599) (lf 12953575599)) (lf 1843297) (lf 3277119)) (node (node (lf 1581213) (lf 131952938975276) (lf 1581213) (lf 1581213)) (node (lf 1663051) (lf 134703329247300) (lf 1663051) (lf 1663051)) (lf 8121098281) (lf 3342703))) (node (node (node (lf 1630343) (lf 1117009265149542484) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 1053968763756265524) (lf 97318390292621) (lf 97318390292621)) (lf 48933972369429) (lf 1108019663920054450)) (node (node (lf 1187977) (lf 126454307012636) (lf 1187977) (lf 1187977)) (node (lf 34638307581975) (lf 128657222615126) (lf 34638307581975) (lf 34638307581975)) (lf 121510733373595) (lf 3326217)) (node (node (lf 10404098780955983101962) (lf 14227767336) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1581121) (lf 134702523580428) (lf 1581121) (lf 1581121)) (lf 1859683) (lf 3244363)) (node (node (lf 15235063971) (lf 9150638997438796218412) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 828759097586614280) (lf 44535388921925) (lf 44535388921925)) (lf 1071985919098699946) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 1116978478823964700) (lf 1106053) (lf 1106053)) (node (lf 56628540153895) (lf 14227767348) (lf 56628540153895) (lf 56628540153895)) (node (lf 121509793800333) (lf 6493947545257412608012) (lf 121509793800333) (lf 121509793800333)) (lf 110621361578709332299202606)) (node (node (lf 81000834017446539126980612) (lf 7527046286976412385308) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 9371981917422762115126) (lf 7449600047) (lf 7449600047)) (lf 52232641372183) (lf 16577781975)) (node (node (lf 1220629) (lf 9150548916650155622428) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 136354877866086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8265136760400524181660) (lf 3293463)) (node (node (lf 10537312397) (lf 1117024657037197352) (lf 10537312397) (lf 10537312397)) (node (lf 55531042086981) (lf 1103496267847827476) (lf 55531042086981) (lf 55531042086981)) (lf 1099008066820014244) (lf 3391835))) (node (node (node (lf 1089541) (lf 1138740) (lf 1089541) (lf 1089541)) (node (lf 2751782949) (lf 1053958868151468084) (lf 2751782949) (lf 2751782949)) (node (lf 1712209) (lf 828753601236353050) (lf 1712209) (lf 1712209)) (lf 1974385)) (node (node (lf 385041) (lf 1008892084880834588) (lf 385041) (lf 385041)) (node (lf 62125695672361) (lf 8634031095177303195712) (lf 62125695672361) (lf 62125695672361)) (lf 9076798001593970114710) (lf 1720444884563640414)) (node (node (lf 10671546515) (lf 9371981903129110954012) (lf 10671546515) (lf 10671546515)) (node (lf 532525) (lf 8855446079352376918102) (lf 532525) (lf 532525)) (lf 123710025195679) (lf 3309867)) (node (node (lf 12819095707) (lf 105564659515436) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276964839556) (lf 1103496268921569316) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1108012517094375590) (lf 3391845))) (node (node (node (lf 11074183301) (lf 15301927012) (lf 11074183301) (lf 11074183301)) (node (lf 15772016811) (lf 1117012562409111604) (lf 15772016811) (lf 15772016811)) (node (lf 6107619411) (lf 999900283755282474) (lf 6107619411) (lf 6107619411)) (lf 811091)) (node (node (lf 783713206245867654) (lf 8265006121918684200988) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 8855301943827497320592) (lf 117661971955796) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 16711885013) (lf 3260675)) (node (node (lf 14564139159) (lf 123151745187880) (lf 14564139159) (lf 14564139159)) (node (lf 106115691372703) (lf 1103472077786349576) (lf 106115691372703) (lf 106115691372703)) (lf 193520556769360) (lf 3195205)) (node (node (lf 15101075613) (lf 8486457131592242069548) (lf 15101075613) (lf 15101075613)) (node (lf 99740291179273090748661770) (lf 1103500668712976446) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1630363545429098570) (lf 3391859))) (node (node (node (lf 9740061023700435124228) (lf 1117010364661170262) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739076749) (lf 1117021358502264884) (lf 130303739076749) (lf 130303739076749)) (lf 1531272257522515988) (lf 2023543)) (node (node (lf 1712273) (lf 139648446742556) (lf 1712273) (lf 1712273)) (node (lf 101717107957927) (lf 125358956118106) (lf 101717107957927) (lf 101717107957927)) (lf 120410684874907) (lf 3260685)) (node (node (lf 10537361555) (lf 15301640232) (lf 10537361555) (lf 10537361555)) (node (lf 12953526449) (lf 1103492968776024076) (lf 12953526449) (lf 12953526449)) (lf 15772459235) (lf 3178833)) (node (node (lf 12013887651) (lf 1026920777309929524) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920104516) (lf 5534689831825006821388) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 15906726061) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 85770966990876) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 954868679756480564) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724082829) (lf 6493920523659648335884) (lf 114912724082829) (lf 114912724082829)) (lf 15906676909)) (node (node (lf 221195) (lf 774704900767809564) (lf 221195) (lf 221195)) (node (lf 1062946280693858444) (lf 105565330604086) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 119311307415701) (lf 8523800679)) (node (node (lf 1812127763) (lf 9371864809538799108124) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 128657893703776) (lf 135802102669479) (lf 135802102669479)) (lf 999919527894007962) (lf 3260687)) (node (node (lf 8043492070650799079562) (lf 17046683688) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 1103464382010146836) (lf 5033746499) (lf 5033746499)) (lf 15504007331) (lf 3342673))) (node (node (node (lf 1138823) (lf 105562444922920) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952419553286) (lf 15435874356) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707854109071898083468) (lf 8781343810401557757964) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140203907735783)) (node (node (lf 112710479126669) (lf 8486276978811053899804) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 123158187999296) (lf 11745452199) (lf 11745452199)) (lf 119311441649815) (lf 136905708437720)) (node (node (lf 14295408787) (lf 8855419025868775440412) (lf 14295408787) (lf 14295408787)) (node (lf 136352328261814) (lf 136355548954736) (lf 136352328261814) (lf 136352328261814)) (lf 69825498701855) (lf 3277083)) (node (node (lf 2080595991) (lf 918828887084269612) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 1103473178237517846) (lf 125907840311491) (lf 125907840311491)) (lf 61029808136231) (lf 3211615))) (node (node (node (lf 1409392645) (lf 125353654517812) (lf 1409392645) (lf 1409392645)) (node (lf 2751766537) (lf 1008923970718318644) (lf 2751766537) (lf 2751766537)) (node (lf 132506252353741) (lf 972878685588357156) (lf 132506252353741) (lf 132506252353741)) (lf 1657386792661942320)) (node (node (lf 647215) (lf 1116978477548339228) (lf 647215) (lf 647215)) (node (lf 91882494582086001678942224) (lf 8486511185782886891584) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 66526963769429) (lf 140204310257855)) (node (node (lf 14429905047) (lf 9372026939125384740892) (lf 14429905047) (lf 14429905047)) (node (lf 1564735) (lf 9150612004428334268512) (lf 1564735) (lf 1564735)) (lf 140202699612319) (lf 3309873)) (node (node (lf 1302685) (lf 9150449846254446313516) (lf 1302685) (lf 1302685)) (node (lf 12027736550504854511622) (lf 1103496269055787046) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 6913040425) (lf 3441003))) (node (node (node (lf 73735) (lf 16107266160) (lf 73735) (lf 73735)) (node (lf 3020251173) (lf 1117015860944044084) (lf 3020251173) (lf 3020251173)) (node (lf 14698602707) (lf 972886383511928902) (lf 14698602707) (lf 14698602707)) (lf 2007219)) (node (node (lf 3288473609) (lf 9150449837458353291292) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 131955623329876) (lf 12282388643) (lf 12282388643)) (lf 1558297154224275530) (lf 3547567)) (node (node (lf 14564139157) (lf 136347495333928) (lf 14564139157) (lf 14564139157)) (node (lf 12819292319) (lf 1103500665089097736) (lf 12819292319) (lf 12819292319)) (lf 15101321433) (lf 3211591)) (node (node (lf 1335331) (lf 8634058105779951190060) (lf 1335331) (lf 1335331)) (node (lf 129207314768067) (lf 1103496271471706186) (lf 129207314768067) (lf 129207314768067)) (lf 131407411962059) (lf 3408249)))) (node (node (node (node (lf 155659) (lf 85771235524636) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 1026926274868150324) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793849485) (lf 7305577262904345001996) (lf 121509793849485) (lf 121509793849485)) (lf 69826572574827)) (node (node (lf 1269899) (lf 1008892084880736284) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 131953610063926) (lf 4228259887) (lf 4228259887)) (lf 9002984002601856041108) (lf 17114800375)) (node (node (lf 14161191059) (lf 8634031075386093895708) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 126459138850916) (lf 105015642742935) (lf 105015642742935)) (lf 14832853149) (lf 3195157)) (node (node (lf 1946378253) (lf 1117012562409111592) (lf 1946378253) (lf 1946378253)) (node (lf 15235326147) (lf 1103475377126588436) (lf 15235326147) (lf 15235326147)) (lf 6778560549) (lf 3473749))) (node (node (node (lf 1204363) (lf 126452897726504) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 17046683700) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449747535) (lf 972878683977744396) (lf 7449747535) (lf 7449747535)) (lf 131407411994799)) (node (node (lf 112711552966797) (lf 819740897712701468) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 131954281152576) (lf 16040452263) (lf 16040452263)) (lf 122609976533143) (lf 136905573990584)) (node (node (lf 954848892909928580) (lf 8634085118581622439964) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12013887643) (lf 8265105231896812109908) (lf 12013887643) (lf 12013887643)) (lf 69825364451359) (lf 3227943)) (node (node (lf 6375596055) (lf 1026915279751774252) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311429) (lf 1103489671180615706) (lf 125907840311429) (lf 125907840311429)) (lf 135805726941383) (lf 3342687))) (node (node (node (lf 9463472261) (lf 139647037456436) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 1117010363385823284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123159329734800) (lf 882806693175001126) (lf 123159329734800) (lf 123159329734800)) (lf 132507124990160)) (node (node (lf 1302673) (lf 7527091322972686172188) (lf 1302673) (lf 1302673)) (node (lf 132504104607919) (lf 9150639008433912496192) (lf 132504104607919) (lf 132504104607919)) (lf 1549304248956297300) (lf 140204243140798)) (node (node (lf 1237141) (lf 918828887084204072) (lf 1237141) (lf 1237141)) (node (lf 96114251527134608588390430) (lf 9150621013826612281444) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1144037465621479582) (lf 3424567)) (node (node (lf 1843359) (lf 123156845821996) (lf 1843359) (lf 1843359)) (node (lf 126457193447558) (lf 1103496269324222506) (lf 126457193447558) (lf 126457193447558)) (lf 8121098341) (lf 3260783))) (node (node (node (lf 1122439) (lf 963886877818667092) (lf 1122439) (lf 1122439)) (node (lf 3288702989) (lf 1080989262411497524) (lf 3288702989) (lf 3288702989)) (node (lf 14698569875) (lf 999917876880851032) (lf 14698569875) (lf 14698569875)) (lf 1859795)) (node (node (lf 1187981) (lf 119857237147676) (lf 1187981) (lf 1187981)) (node (lf 3557072917) (lf 123159664394326) (lf 3557072917) (lf 3557072917)) (lf 122610379350219) (lf 3227913)) (node (node (lf 14564139145) (lf 12885426216) (lf 14564139145) (lf 14564139145)) (node (lf 140200551833775) (lf 1103472078054785036) (lf 140200551833775) (lf 140200551833775)) (lf 15101305041) (lf 3342663)) (node (node (lf 11208532131) (lf 9150593961442522431532) (lf 11208532131) (lf 11208532131)) (node (lf 8634058123378647646346) (lf 5682227753418909384712) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1071986469458690218) (lf 3539321)))) (node (node (node (node (lf 548883) (lf 954848891969896476) (lf 548883) (lf 548883)) (node (lf 125355399856260) (lf 1116998268757737524) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912724033677) (lf 8191020978444014092300) (lf 114912724033677) (lf 114912724033677)) (lf 110621361578709332567834670)) (node (node (lf 42334217805837) (lf 6715389547731715719196) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468971) (lf 8634058111277509328950) (lf 7449468971) (lf 7449468971)) (lf 52232775721031) (lf 17114783975)) (node (node (lf 12013756563) (lf 8043744272225569259548) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 139653278580836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832804045) (lf 3211543)) (node (node (lf 14832345243) (lf 1117018059967332392) (lf 14832345243) (lf 14832345243)) (node (lf 14161633475) (lf 1103489670777962516) (lf 14161633475) (lf 14161633475)) (lf 1099008066820260004) (lf 3277145))) (node (node (node (lf 1597587) (lf 1026915282369413164) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 981901273039798324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989319) (lf 828752501456273430) (lf 6375989319) (lf 6375989319)) (lf 1144046262788374702)) (node (node (lf 7527046286980976582794) (lf 954848888547082268) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941189365801) (lf 8265096213702441074752) (lf 26941189365801) (lf 26941189365801)) (lf 9076798002144061571222) (lf 16376496348)) (node (node (lf 10256777044238822162438) (lf 8855464061865049227292) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11946770586) (lf 8855446078252865290324) (lf 11946770586) (lf 11946770586)) (lf 105785658223678075989245982) (lf 3162411)) (node (node (lf 1564831) (lf 1144008871808237612) (lf 1564831) (lf 1564831)) (node (lf 1026932878448541828) (lf 1103486373316771876) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1108016365720846534) (lf 3490145))) (node (node (node (lf 10000375941) (lf 1026926277485690944) (lf 10000375941) (lf 10000375941)) (node (lf 11611234467) (lf 1035947767908483124) (lf 11611234467) (lf 11611234467)) (node (lf 1728595) (lf 972878685722574886) (lf 1728595) (lf 1728595)) (lf 132506990543024)) (node (node (lf 1302663) (lf 7822284264148849655836) (lf 1302663) (lf 1302663)) (node (lf 132504104607889) (lf 126457528238156) (lf 132504104607889) (lf 132504104607889)) (lf 136904298930391) (lf 3187075)) (node (node (lf 1515671) (lf 105557411659816) (lf 1515671) (lf 1515671)) (node (lf 12953575583) (lf 9372026982006338224234) (lf 12953575583) (lf 12953575583)) (lf 53332690018385) (lf 3309887)) (node (node (lf 1843357) (lf 136350985551916) (lf 1843357) (lf 1843357)) (node (lf 58829979623499) (lf 134703731900490) (lf 58829979623499) (lf 58829979623499)) (lf 1925227) (lf 3375473))) (node (node (node (lf 1122313) (lf 1008923973335646294) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 1080990361923141684) (lf 95119232770189) (lf 95119232770189)) (lf 46734814781461) (lf 2040053)) (node (node (lf 11879456905) (lf 128653330300956) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578662) (lf 136353804124246) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 122610245066955) (lf 3178765)) (node (node (lf 85232590831888008332066826) (lf 14362001448) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691389105) (lf 1103486371706159116) (lf 106115691389105) (lf 106115691389105)) (lf 7181475939) (lf 3342667)) (node (node (lf 11476983971) (lf 9371999926323713490988) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 855785093397463048) (lf 44535388921869) (lf 44535388921869)) (lf 16175177963) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 94567328481320) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 14362001460) (lf 56628540203047) (lf 56628540203047)) (node (lf 130305886822541) (lf 7305604284502109274124) (lf 130305886822541) (lf 130305886822541)) (lf 110621361574202983892762670)) (node (node (lf 81000834017453136196747268) (lf 7822194192156302082076) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11879702699) (lf 112163071557696) (lf 11879702699) (lf 11879702699)) (lf 119311441748167) (lf 16577781943)) (node (node (lf 46732801187861) (lf 8265123215508996046876) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526455) (lf 139653412798566) (lf 12953526455) (lf 12953526455)) (lf 1826911) (lf 3326231)) (node (node (lf 14832345237) (lf 1144050653250650152) (lf 14832345237) (lf 14832345237)) (node (lf 11953868503918561476612) (lf 1103500665894404116) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1892455) (lf 3440987))) (node (node (node (lf 872488965) (lf 116557292929076) (lf 872488965) (lf 872488965)) (node (lf 26940786663433) (lf 1080980466318344244) (lf 26940786663433) (lf 26940786663433)) (node (lf 62128917192781) (lf 972878684917268506) (lf 62128917192781) (lf 62128917192781)) (lf 7584211025)) (node (node (lf 647185) (lf 1026906483658752028) (lf 647185) (lf 647185)) (node (lf 62125695672337) (lf 9150539929242110165056) (lf 62125695672337) (lf 62125695672337)) (lf 1777753) (lf 1720444884563640382)) (node (node (lf 12282159251) (lf 8855491083462813499420) (lf 12282159251) (lf 12282159251)) (node (lf 532509) (lf 8855464095949909688410) (lf 532509) (lf 532509)) (lf 140202833862871) (lf 3326251)) (node (node (lf 14966579355) (lf 8043645201829859950636) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 1103503965503078436) (lf 1630279) (lf 1630279)) (lf 1108016365720617126) (lf 3424613))) (node (node (node (lf 13221666949) (lf 15301959780) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 1144034160575987764) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430150867) (lf 1071957878195994672) (lf 14430150867) (lf 14430150867)) (lf 1666396739890462770)) (node (node (lf 1187857) (lf 8412580074508629049372) (lf 1187857) (lf 1187857)) (node (lf 1080969475564880016) (lf 123159530176596) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 16711950553) (lf 3285391)) (node (node (lf 1220745) (lf 125351036878888) (lf 1220745) (lf 1220745)) (node (lf 140200686117047) (lf 1103473177297993736) (lf 140200686117047) (lf 140200686117047)) (lf 123710025212121) (lf 3227973)) (node (node (lf 1581201) (lf 8634031084182186917932) (lf 1581201) (lf 1581201)) (node (lf 99740291233317385788735498) (lf 1103496271069052996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1630363545428901930) (lf 3424627))) (node (node (node (lf 1188972292462395396) (lf 1117015862219309152) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 792728653582860428) (lf 1144042956669141044) (lf 792728653582860428) (lf 792728653582860428)) (lf 1531272257522401300) (lf 8523817079)) (node (node (lf 14027202705) (lf 7896125283639350624284) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 131956025983066) (lf 105015777091751) (lf 105015777091751)) (lf 999920078253867210) (lf 3326221)) (node (node (lf 120407060603027) (lf 15435874344) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115624272048) (lf 1103496267310956556) (lf 106115624272048) (lf 106115624272048)) (lf 15369789635) (lf 3211601)) (node (node (lf 15235113123) (lf 1053942375476805684) (lf 15235113123) (lf 15235113123)) (node (lf 1495237412451287052) (lf 5682263784414951669772) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16175177957) (lf 3473791))))) (node (node (node (node (node (lf 286725) (lf 774704906874748956) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 963875879145439284) (lf 55528357437477) (lf 55528357437477)) (node (lf 121509793849541) (lf 828743704692031500) (lf 121509793849541) (lf 121509793849541)) (lf 15906480301)) (node (node (lf 352267) (lf 85765396955164) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 119858981978166) (lf 1433647) (lf 1433647)) (lf 121510330671253) (lf 8523800663)) (node (node (lf 10134659219) (lf 7896161312436369653788) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 131956428636256) (lf 105015642841255) (lf 105015642841255)) (lf 15101305051) (lf 3293455)) (node (node (lf 1286173) (lf 1008922871206674472) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 1103466581033435156) (lf 13356277955) (lf 13356277955)) (lf 15772442819) (lf 3375445))) (node (node (node (lf 1204359) (lf 1138728) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 15704342580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465227) (lf 828753600296828940) (lf 5436465227) (lf 5436465227)) (lf 132507192058031)) (node (node (lf 112711552868493) (lf 8633850931400998748188) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 125357211287616) (lf 12819226795) (lf 12819226795)) (lf 122609976631495) (lf 136905708437688)) (node (node (lf 10537312389) (lf 9150566931048665137180) (lf 10537312389) (lf 10537312389)) (node (lf 12819259563) (lf 139654083887216) (lf 12819259563) (lf 12819259563)) (lf 52232909938767) (lf 3293467)) (node (node (lf 4228112411) (lf 954857684640104492) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 134702523662358) (lf 125908377182403) (lf 125908377182403)) (lf 131407143526599) (lf 3244383))) (node (node (node (lf 2483134469) (lf 126453166161972) (lf 2483134469) (lf 2483134469)) (node (lf 3288670217) (lf 1026938369496236084) (lf 3288670217) (lf 3288670217)) (node (lf 123709085556881) (lf 828755801064947750) (lf 123709085556881) (lf 123709085556881)) (lf 132507192107185)) (node (node (lf 81605370723245044590002182) (lf 1144000075715215388) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494649641645491159056) (lf 8634085138372831739968) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 1549291054346977364) (lf 140203773386943)) (node (node (lf 118209782145171) (lf 9372062967922403770396) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823350956087) (lf 9150621011627589025888) (lf 69823350956087) (lf 69823350956087)) (lf 140202699579551) (lf 3326257)) (node (node (lf 12953313437) (lf 9371810775139363586092) (lf 12953313437) (lf 12953313437)) (node (lf 98531217821735768159698950) (lf 1103500667102363686) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8121098343) (lf 3457387))) (node (node (node (lf 188423) (lf 16644104312) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 1144037459110920244) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 999907981276201030) (lf 14430134467) (lf 14430134467)) (lf 2023651)) (node (node (lf 5435957257) (lf 9371810766343270563868) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 136353669906516) (lf 12282388627) (lf 12282388627)) (lf 1558297154224275482) (lf 3383707)) (node (node (lf 1515657) (lf 139646432870440) (lf 1515657) (lf 1515657)) (node (lf 17114325175) (lf 1103463281961631756) (lf 17114325175) (lf 17114325175)) (lf 15101321425) (lf 3227975)) (node (node (lf 2617548835) (lf 9150566939844758159404) (lf 2617548835) (lf 2617548835)) (node (lf 981896882577490058) (lf 1103503968053215306) (lf 981896882577490058) (lf 981896882577490058)) (lf 131407411962027) (lf 3424633)))) (node (node (node (node (lf 286731) (lf 819740903148535836) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 1035933474257109044) (lf 125905692565637) (lf 125905692565637)) (node (lf 130305886871693) (lf 7453151215494289850380) (lf 130305886871693) (lf 130305886871693)) (lf 69826572574823)) (node (node (lf 1400971) (lf 1026906483658653724) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 9150548930943806783542) (lf 7449485359) (lf 7449485359)) (lf 9003002017000365523092) (lf 16712130791)) (node (node (lf 10403111059) (lf 8855392004271011168284) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 128658162139236) (lf 135802505322647) (lf 135802505322647)) (lf 15101305045) (lf 3227925)) (node (node (lf 1946329101) (lf 1117015860944044072) (lf 1946329101) (lf 1946329101)) (node (lf 13624729795) (lf 1103478675661520916) (lf 13624729795) (lf 13624729795)) (lf 1603336999258325028) (lf 3490133))) (node (node (node (lf 1335435) (lf 136348770959400) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 1026932871938015284) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302214727) (lf 8191048004439824875540) (lf 5302214727) (lf 5302214727)) (lf 140203773485231)) (node (node (lf 6346382602072256233604) (lf 864776894657495068) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 136352327729216) (lf 16040583343) (lf 16040583343)) (lf 135804116066455) (lf 2007277)) (node (node (lf 1237015) (lf 8855446047466539712540) (lf 1237015) (lf 1237015)) (node (lf 12752142506) (lf 8855401042256591503444) (lf 12752142506) (lf 12752142506)) (lf 69825364418639) (lf 3260711)) (node (node (lf 6375858207) (lf 1035922479140732972) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 1103496268250480666) (lf 125908377182341) (lf 125908377182341)) (lf 135805726941351) (lf 3375457))) (node (node (node (lf 10000343173) (lf 1116992772475125814) (lf 10000343173) (lf 10000343173)) (node (lf 10994736874783047434250) (lf 1144031961552699444) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131955422757008) (lf 891813892429758502) (lf 131955422757008) (lf 131955422757008)) (lf 132507124990128)) (node (node (lf 1433745) (lf 9371765730346996776988) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 9371999937318829768768) (lf 106114751766673) (lf 106114751766673)) (lf 123709622509781) (lf 140203706269886)) (node (node (lf 10134659209) (lf 1026915279751708712) (lf 10134659209) (lf 10134659209)) (node (lf 11732696719070564040734) (lf 9150666049822886068324) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 1144037465621446814) (lf 3522871)) (node (node (lf 15101075615) (lf 125355869110316) (lf 15101075615) (lf 15101075615)) (node (lf 126458200121478) (lf 1103500667370799146) (lf 126458200121478) (lf 126458200121478)) (lf 7584129065) (lf 3285391))) (node (node (node (lf 1237127) (lf 1008922873824018516) (lf 1237127) (lf 1237127)) (node (lf 3020201997) (lf 1117018059967332404) (lf 3020201997) (lf 3020201997)) (node (lf 8043744303020015894674) (lf 8191327255104513048646) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1859763)) (node (node (lf 11879456909) (lf 123155772080156) (lf 11879456909) (lf 11879456909)) (node (lf 1387137825643986964) (lf 125358687682646) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 122610379350171) (lf 3260681)) (node (node (lf 972878684649324680) (lf 954868679756480552) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 140200551833759) (lf 1103473177566429196) (lf 140200551833759) (lf 140200551833759)) (lf 15101272273) (lf 3162443)) (node (node (lf 11476967587) (lf 8486529189186280128556) (lf 11476967587) (lf 11476967587)) (node (lf 1053962173196812426) (lf 828752500516749320) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1071986469458493610) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 963856091224653852) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 1144019866924613684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301325) (lf 8781316788803793485836) (lf 121510062301325) (lf 121510062301325)) (lf 110620845065368920025317422)) (node (node (lf 80999653353768227677749252) (lf 7084324429206577840156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 9150566945342316298294) (lf 4228243495) (lf 4228243495)) (lf 52232775720983) (lf 17114783959)) (node (node (lf 14161240211) (lf 8265105201110486532124) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 128658296356966) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14832803997) (lf 3227927)) (node (node (lf 86322065875085) (lf 1080990361923141672) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 1103490770289606676) (lf 15235375299) (lf 15235375299)) (lf 1099004218327990436) (lf 3342681))) (node (node (node (lf 1597603) (lf 105562176487476) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 1008922871206674484) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731143) (lf 828753600967917590) (lf 7449731143) (lf 7449731143)) (lf 1144046262788341934)) (node (node (lf 139275) (lf 963856087936040988) (lf 139275) (lf 139275)) (node (lf 35737416605737) (lf 8412670166292385923136) (lf 35737416605737) (lf 35737416605737)) (lf 9076770979996205891734) (lf 2089087)) (node (node (lf 10256777044239291965446) (lf 9371972895929856196636) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 104465551409306) (lf 9150611997831264501844) (lf 104465551409306) (lf 104465551409306)) (lf 123710025195735) (lf 3195179)) (node (node (lf 1826975) (lf 8264961094718503436332) (lf 1826975) (lf 1826975)) (node (lf 1026937276495052932) (lf 1103489671851704356) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1108016365720846502) (lf 3514795))) (node (node (node (lf 11074117765) (lf 1035933476740448320) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 1053962166686400564) (lf 15772000427) (lf 15772000427)) (node (lf 5839167571) (lf 999900283486847014) (lf 5839167571) (lf 5839167571)) (lf 974947)) (node (node (lf 1433735) (lf 7896071240443822080028) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 131955086458956) (lf 864788446912544912) (lf 864788446912544912)) (lf 16711885015) (lf 3195139)) (node (node (lf 1777815) (lf 426024) (lf 1777815) (lf 1777815)) (node (lf 17114341567) (lf 1103463281693196296) (lf 17114341567) (lf 17114341567)) (lf 1585320401457315920) (lf 3350935)) (node (node (lf 12953297041) (lf 139649520484396) (lf 12953297041) (lf 12953297041)) (node (lf 58829979639883) (lf 134704134553680) (lf 58829979639883) (lf 58829979639883)) (lf 61030076801067) (lf 3482023))) (node (node (node (lf 9740061023700435124228) (lf 1008923973604081750) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390243469) (lf 1144040757645852724) (lf 97318390243469) (lf 97318390243469)) (lf 48933972254741) (lf 2007269)) (node (node (lf 14026940553) (lf 131951865233436) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578646) (lf 139652339056726) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 122610245066907) (lf 3195149)) (node (node (lf 10404368998033136959498) (lf 14630469672) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953575609) (lf 1103489670241091596) (lf 12953575609) (lf 12953575609)) (lf 7181492323) (lf 3391821)) (node (node (lf 12013854883) (lf 864791188308672564) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 972878683709308936) (lf 42336231399437) (lf 42336231399437)) (lf 15906726117) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 9060122664) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 14630469684) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854109071898132676) (lf 7674539165976971395084) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507192090855)) (node (node (lf 95117487743109) (lf 7895981168451274506268) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702695) (lf 116561118134336) (lf 11879702695) (lf 11879702695)) (lf 122610110881991) (lf 16577650871)) (node (node (lf 10182836931262867980292) (lf 8412697168098940895260) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136902151184567) (lf 131957099724906) (lf 136902151184567) (lf 136902151184567)) (lf 53332690034775) (lf 3162395)) (node (node (lf 14832345229) (lf 819749693805723692) (lf 14832345229) (lf 14832345229)) (node (lf 11953940561512599404548) (lf 1103503964429336596) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7449927751) (lf 3473755))) (node (node (node (lf 1409359877) (lf 117656804573236) (lf 1409359877) (lf 1409359877)) (node (lf 3288670247) (lf 1117009263874179124) (lf 3288670247) (lf 3288670247)) (node (lf 12396644407632502292496) (lf 828753601907441700) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 7584210993)) (node (node (lf 647179) (lf 1035913683047710748) (lf 647179) (lf 647179)) (node (lf 62126769446953) (lf 9371900858127027437632) (lf 62126769446953) (lf 62126769446953)) (lf 53332287348821) (lf 1720444884563509310)) (node (node (lf 14429642899) (lf 9150638988642703196188) (lf 14429642899) (lf 14429642899)) (node (lf 434221) (lf 9150621008329054142554) (lf 434221) (lf 434221)) (lf 123710025162911) (lf 3178801)) (node (node (lf 12819095703) (lf 8265006130714777223212) (lf 12819095703) (lf 12819095703)) (node (lf 12027664488512300269574) (lf 1103512761596231716) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 9076870067985174806694) (lf 3506533))) (node (node (node (lf 13221798021) (lf 15436144742) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 1026943867054456884) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 891817192172601406) (lf 14698586323) (lf 14698586323)) (lf 2023669)) (node (node (lf 1140957193) (lf 8486367050803601473564) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 125358553464916) (lf 1466419) (lf 1466419)) (lf 1117015867454570708) (lf 3318163)) (node (node (lf 1515669) (lf 126450682724392) (lf 1515669) (lf 1515669)) (node (lf 140200686117039) (lf 134702523547656) (lf 140200686117039) (lf 140200686117039)) (lf 123710025212113) (lf 3260741)) (node (node (lf 1843345) (lf 9150539918246993887276) (lf 1843345) (lf 1843345)) (node (lf 120410282221763) (lf 1103503967650562116) (lf 120410282221763) (lf 120410282221763)) (lf 1630361895557480490) (lf 3506547))) (node (node (node (lf 1188972292932182022) (lf 1053968765702455398) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1062946280693907620) (lf 1117024657037197364) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 119311307530437) (lf 8121147495)) (node (node (lf 1204243) (lf 8486421093999130017820) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 139652607492186) (lf 105015777091735) (lf 105015777091735)) (lf 999920078253867162) (lf 3162383)) (node (node (lf 14698127515) (lf 15704342568) (lf 14698127515) (lf 14698127515)) (node (lf 1597507) (lf 1103500665357533196) (lf 1597507) (lf 1597507)) (lf 15369789603) (lf 3244369)) (node (node (lf 8338730055520019054755) (lf 1116992771199516724) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082885) (lf 6051198665889813790732) (lf 114912724082885) (lf 114912724082885)) (lf 16175177933) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p26971 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8d2118c071046108be038822e846701c4119425d811e0972245c6790915052e037814a8163022c05840af811602ba05ac08b0169164e33b85928b3719dc2cd45978cee165a2ccc6770b31124633c8490891b19e424644898cf21222247c679091d020603680808d4f19d435346a98cea1aa259ac08d166906160468184879f01cc1e74da38d1e1a926d0c38f195532660288c9898eb01c463a4d9f855e036a6cec5870071351e303841e8ea7069c03482f31a8d14ae2b38ca48a4f149c69981390a561c6c3aa834e8a4f14a42938753069d0f4603983d09b3715342a784650a0536662fd82809b2f188436747558f561d523bac7570ee91c7e3f7871e9b2b042401c4d938d4a0c926c8c1b301b5363e09e81189abf0aa431c470580da014404040c78e0a031a68cc0fd01b51c5e68c809a8e07019406380650e061f8438b8d5f0261363632084409b17021c6994d898ec61ba236fc06501121b7c6b74d878e421d926c2c3851ac1346e68d80c699ff0a4467f4d838eca1dc63f887709b03023c14e80da87d702441f546ff80ca01ee06386ff0fde1ba403d8007043135fe16980da9afb01946be4d1d818e34740994767818e1bfc38187ef0fc21ba43b38d7d80f200241df4d7b80e20a7c06d4d79888a19526bbc2f30e6135d61798d329ae700f404d4d718dda1ce26b7c42700ca0e141e04d6d80ca0f026b5c77b088135a607786549acf112406d4d658552358e2dd86388e131c240634d618bb20f726afc2f104593576376877e9ab71bfc0634219843208823a9c753018d1f6e3f987db0cb935660328239008201da6abc6ed0e85348e20a844c9a1f01940218078869b068c06680d90d72186c1a6863b06e60b72398c0651a461eac398821f0026001c6874d2380ca1bc438d8d229a37346c11247538e0a1f3c3a94d559a3e1c8a39dc7ab0e75354e15186388ebb1f843ae476d8eae1db268ccd19018d354602b82751a9f07bc10847018e02031a6a6c2a30c991c960f687249a97019406f809700f2352637686f89a8f04140984cf780e233da6a2c45908f1092e043824a9a871e143ab86fc9a63022c07782771a61350614f822c99ef0a7c67b47b38f66156269fc7f90f371fcc3cd4d3d9a3e1ce23f3c7e90fcd1c1e38380c68f131fcc3c44d3b8d0e148c35f47f58fee1fd4676470d8e1a1fc4375472981d61ca239ac7ef0e6934e62b184b69a6f0dcc1634d3583d61694113472d8fc21cb2376c7e10dd934ce03380c71a3a04e23a0c38908491cde39b874105891bde3f886f699fb33f41624d078cba341c3dc4d3180ae02ba693c08700d207ac693824d0e5634be3f887369a37346c3964d2d80d2349a68cc6ff0fde1bd2394c08b009a02ba370c04d009e068236fc76d018e1b8438446d58e521cc436a86df0dd21dac68c4d2b8e06031a68ccd1900f534a63f087669a4f07ac1104d25870a126c1e34d2380ee001409847418fe21d02690c09101b51b7636e80c69a3f1f8438b4d1d8e2e346e3f087028dbb1b7438247458dbe1d1268cc00907811c4e3f7871299f701dc0638cfb0dd11c96155807105fa08b238cc7cf0e491b7636e87190261342e68587289a2f06940984d1585560c5a689c7ef0e511c863f887208ec71fbc3b14d118e321f3c3974d0f826201dc686c7131a171fbc3744d098fe21c32683c7f70fb10fbe04883ee9a0b1b7c3984d038bb634063fc87c38fe61f0a10cc731018e1b7c38342138426008410c4cff83d6087a67ec0c70e7e33ee3f786fe99f301c41558cf783da08b267ac02319e700dc1084c9180a632423a7c6250d951b96372874e99e319e426886a883f307dc0fc86728dc711ec3c786a30dc61faa373c6e70fe933be0a28316814b02942124ced8cfa1afa373c6e70fc61a8a675c6930cea0c7c3544ce98cfa1a8a673ccaf007133963c5847a99c71a2435f474b8fee1d2a670c67908ba134c28b81290915337e21d864c99bb0d044514cdb88b211ea66cc69119af135c35247dd8fba19723c5c7e90f15335634686ca99a71e1c3ccc7f70f3133463cc87f70fc5333e07c82d68d4b19d43524ccd8cba1e743f487dc8e931fa43a44ccb85aa0b3406d4cc9854a0972663c5f90a160f8c20f47d58fea1fdc3ea47b38fce1fa43d94cc58d120d1c17a4cc388ae11e2660c01f006a0eca65fc1f103de0cd265ec331066a023c0f782a704b932ee1ab8330997312b42538118996f0e3c1f34cb581220e3c1f743cd858a1ca43f7873e83830704256854a879701cc1e6869b079500060048005000210a424c83bf026632ce3b48cb18f9e1c62657c1f103e619ca656c073079932ae03983ca99531a343488548994f14442104ca5836e152a355c68f0d55328e01a812c8f471fbc3d14ca18a221092356c6750d59327e33a868d0d5132762b38452993703640f14c9980da03d404044b9854618da1f3c09107cd12ce25c86690965325e2b686b4992b157c35a4c8b81220e246454c9380e60e1c1e64c9180da03dc0404c8f836e159c2a64c8d80da0f32645c3ff07cd32263038c878cc6321628c86b48f771fcc3dd4c838cc6181c640c5110d6931fe1ea84e898fb16c463a4c7b8d7a31e63f18b3b8fee1fd259ac11703092cbe5978b3509822cea597c4c3098a2cba63bc6830d45118e2308463007131d60fa82a5046931ce28f845b09c9) (q (ReplayFast.packedGroup 6 0xa9c06d4ecd996a32dc765c5f90bd93b26155822c8e1b11dc38680789d8f04040828bfc8e1b1c340904ec5883202cc30084509a3b019c68e4d55834a05cc6aa81329d87017c01c4ec183d2099c1254ebf8b063af634e86729d770b3c3038eb9814e0a0275bc28903d209841264eb5886e167c1e04eb38c820b1a758c4a51d5f06e4087814a879f127c1e74ead868a092419746578f421ffc3cf87c70c1a176c32b86ba9d5703bc0594ea986a20b8c197496392c63aa44b285cf14dd3aa62e985cd12b9258e53f89630ba229b2752c3231d493a9e19184db0d593a9626e86ac9d4712fc2918d3b1d4315643da87fe9d3f1e2c3fd4e9d88ca13fa74dc66d0b253a6615383709d2f117c2444e9586461aa2749c38f19593a4630286b49d1f17f432a43bb8bf61ad21d8c3b100460eea746c0f101653a2e02c840b1d130e241d94e878a421562742c50908be122a741c45f091d3a0633b86b49cff182435d4e7d828a39ee34f84ba9cf31a7c18a4e7788ba123273ac7c70bbd39ce33685950b26017c1c583b29ce311742454e6f8d3e051418a4e6d84ae0cd2371c4c10dc539ae30685dc9cd315ec2f54e678cca1ad2732c50b07c613f2731c4c519d139862be85929cbf1a7c0a284d3096939762bf803899cb33943ce4e5b8fca1a8a72cc50d1caf05fc27f4e558afe15f401c4e53898a11e41cc84250876156a6bfc2cb1afd394632f86b483b318a406d41c983b2072406d4e4f8252122a726c2570bd9392e16886549c93095c1974e4783de0972722c7e70f891b1636283309c871e743f386a29c8315d42ef44e988b213a271fc6970da138f6034876b1a523414695800f044138ee04484330f9538e604580ed01b538de00f82109c6b142c2814e33870e32aa718c059016138be1f583ef071232826f4c0fb1bd1385e1e08d8900ed13de0d884a71c2e13dc0ec854a9c5b06dc715c0fb01b538a633b82149c4f010c072824700ed38962c085ea9c47010c1e08e219b1201e270fc04d0161387615186490c65386e23284fc9c33181c2114e1789ee2cd231bc0cf0c6e160431a4e158c7a167c30b4e138d2e1b2a708c1ab05e604c2707c387095a32aa6e9c0e300920fe404d4d9d8bee374a39bc26103d21cda18cc29103d60bcc18c45698ad21ad22d6c5891b39169e2d385ad0ce5383632482dc9c171454704c6790d69381e28b86b487270e4c1c886729c0b168c03e8e039a1608823a9c2f30ea6344410f4daf9ac20eca13cc2791b5d38063e7879d09c934f669e824e86330c641274dff854203e41bc82d69bfb079c6ac8d0b043d37ee01e83f900f237e66a480989bef17e42f84df58af6164a6f9c5f51be318842f74def85460b5a6c8c06f1b21192e32586b49bdb0a546954deb89c205da6f4c56703c5379e1b88de585c60cd26f1c35501b5378615081c31a31377e0e18d9e9bbb0e041df4ddb80be0eca6ecc1bf00de367a187c30f061219ca6ebc28b0b4218fc30b4dd5895a0f3a6e9c57b0be137462fa85f09b9f1b1c31b4dcd8e3e05d26e5c3f90131372628a848a9b8f04cc6888226803304cc65880189b8b0e1c1d94dc3806e0ed26e0c6750d690f3614585a10c7e0f341104dbf8e261c2a6dec49b027135ae3e58d6a8c6f0abc31b4dbb88ee04826dcc187025936de3d586189b6b0e1c1e84db3892616741e84db18d8e154213dc27b0d69085e65782169a6b039469a431986321ce26d7c41901651cde1448737049936b62fc86b49b571b1c15783709b53105c35a4da7812e349c37c4d858dda01fa6b9c387076d35b60cf86b49ac30e341c586729ab7015c13d841d0165352e0d487ca9a6b190421684408a7b1a5c29e86c89a4f1bb403b4d258f6a155a68dc0fb08990c663968cfe86230c4433583188e0701c43814527835e149a1a6c43906991c5e0418716843301a410c4ca380d2346a3fbc05d19451fce0748d8c8dbf10bc36f46d580d61b523f8c0e7087d1fbe0448d608fd302246c247e180d634d23efc4311a491f760418d4a8fb301cc68c47d7885235b23e9c0831ae51f461488d2680ef019403b407d80ca01f203cc06500f101fe032807e82e702140b9421f80d2087a04dc08301350276041809c849b021c1264175810a05d20bbc08502ed0f0e03583c2878301ac1e040978106025a1edc08907b50efe03583be878f01ac1e343c580d60f12111c0690445089e0348226844301a4110422580d2089209cc067027104ce0338132826b019c09a413780ce04da098c06702610f6604483d88133020c04c424f810e093a1eec08907b91f3e3f487dc8e9b1fa43a647bd8fd21ef23bbc7f30eed1b663f086d88f271f843c9470f8fc21c3a3e5c7ef1ab51b4e3f786d28f6f1fbc3e5476f8fde1dba3dac7b70f691e863db87a08f1f1edc3c747798f6e1de23e3c7d70f8d1b6e3fb86da8f831fdc3e047578eae1f4a3d6c7570f591e5e3ab87968f0b1d5c3c247618eae1d823d5c7ab0fa11ea63e787a88f2b1f3c3ca46d78fe21b5a3adc7f10eb519763ef865c8db71f6432e40198db6006236cc6d900311b5e36b80188da71b4c00c4da5834e0a4c1a54cff80d233fa68bc10500ce345a6a0c0711a8133c63488cf09993023c66446ab8cea1aaa64ec0fb193902ce04580b28b2b19dc2ca4c7d80e231f2116c07104590fa604883e887db02441f6423580e2) (ReplayFast.packedGroup 6 0xa847774ef7836e3bda6aac1051aa937ee0718dfaa0570a4c12547ef88661fba3f4c42f0fd11f8614a87e08fbf01ac3ef47dd807a1f72809c50920253f6e2138fda9f8f06f47e34f958a323e52799c5fb1e653ca61918f289daf0ab476b5029868e338a6d5c1c31b553b962868ee49bd306dc6f4427981e209e23e9c0df0fa539a62fb8e68857b013415e502786463c2a72bc3eb07d20e5472b50258b4a1b52811c02307d14086359901f82fe407627f86710669406e067825d006e0fa280cc2a901b5405e24f8e32a02b19ac197501382fe3f7a808c6a70d4a16dc2da82ab05fa127c7198597201f07b4116500d85c60c4a721ce4318e5402e14f82329c4300cc00f82148ecf1d9c00180111c4140261bd81e2a00f07b41184e179c8a1a8a111ce170445401633785baa00715ec2fb85949dbf3b7c2f6500181ca1b527ffc38107853ff607880b49ff70aa42f486328dab385c36a4ff983861b1c2a6473d83d61cf27fbc5411d393fd602d812c9dc70e6c7714ff386820d0c4d94ff18a1e122a7f7cb17163a182c5914b178c1e183458b4fed8d3a3fae2bc85b49fd33fa42e385d312f93fa64c185c916353f9e07a82dc9fcb0cd41388cbc9fc7288c56f811d11e13f8658985d312f5369e01e8da69c3f03ac70f4fdf88be13fa7eec6731ac216162c280389fb70e0c1f983d8999307d46644da781be369a447c88f1fb6224c10488a29fb7081410388bc911f2214447820b110d3f662898fa49faf06fc1b84fd584ae09fa7e9c29f045d21d602c80ae90df21d443784c310d521d626284c110e93d8e2d28f629fa3064c0584fcf832606127e6c67719011b9e37386ba9f47079c7d14fcb8ac63f26270854a9f8f13e40c248298422166240fc50b030920164148805023a207a7e2c4070d693f0e0d6849b0265120e24186b49f830ffc6458fbf9d0a0eca7dec33b058938a62858420977301cc00d80291c522ee27ddc69f06353ee6022818902413ede38787229d3714541d48e9b091d3ed603980710d3616ea7d9c69b09753ec6135809a9f5f01cc037866d0cce12ea7d6c66b09753eae34086a29f531ba403b4fa783d60862696c2911a5937f611c8dfc9f4b180435a4fa3846e3d9a420c02b003619e433b83b6903320641a088409f431da46948cb11a5600340994f9f8af216527cec66d0cce12da7cdc2971aed16f624386b48b7316f433385b89f331454738441d883a1ad27cbc67d0d753e5630380ad08493de634a8f789f2700ac7c54f91870a0f62778c1a51de13e3e64281849f1b142435a4f8b8bfe17d41f44e17802e001c70b4f818d1a1a9a7bfcf7306461a9c3478f8110be3dfc03885a318ad3e261f883b89f0f17f42c94d59808601e41cf875b0dd50c7e349831f0d4d08766ac86e9043a1f2a711c3811c45355e6ab82c49f0303543488f809f0b1d6c1ce4f838d1a1a927c0c68d0a9d3dfe0398c669ef73dec35f4f7d8d763dee69287fe9ef301cc03886250b79383606b80cb1c193dde13882d69eeb143435a4c41847a08e46204f7390a23dc619c88389edf15e42dd4f6d805208527b5c4f307cd35f637787691af93da634f83929ecf0a2c10c46d58daa08820ffc66d0ce207fa7b2c2e306613d8e14c82209ec310fc693cd270efd3d7e21383f307b20e743ae87729ebb033c36386389eb7102c7acc38907cd3d5e081818902e93d5634c86ca9ea707e41164f51815e32140594f4f89c605da7a6c1a5020a04e27a5c0ed032602ba7a4c3970ce51f4627c8cb68e7b0a4411342c1835604e215ec0eb01010ae604485d903d60ae410c82210fa21ccc15e87570c2d0ae615c824d0e7a34bc3ab87010582185a15cc2bb05723c7e78f86169e8f3d0c3394f459c7238ba7a1c5e51e830e5c1f44f3f8f8e1e7a017c071045e00bc06d4f3d8c4a3cee34a86c89e73117432dc69f0ce519660da8ece8caf148432b865b0cb2176c68086ba8caf148432b8f3088eb196c23a858e9e6f15e42c94f358ef21efa744c5950b26017c7444f338af6094c2f64f318a421392797c60b0aee176a796c607015a0a02795cc4718a2176462c4881910217244174f2989b61aa2701ce0300ed1d3e34a874e9e4f1a3c3534f25805e08b226ac4d51e1d1b962fa86e49e47022c00e808f005e0854141427d8116023c140827d0c0a1fb2789c08b011e0b447894f218866186c78fc7ab0e0d3c761ea84e49e371a443524f17812202342848f169e330f542ef4f1788be140a78ace2905053c4e30082809be30a0c3f6c01d005e0852372c091011e37c217bc68305ee1a8c37287ec9e2314842734d49807a01e46a487d29e1f1a443544f0d8f9e1fea785c69109ae1aa2784c2a503ea08ba783cd0d02613c1614f8ef89e0701640594f0183f607f43394eff98e6130c28f8efd8f361ec42ac4efb810e0a243834ef983da08ba6c1c42f070a0f1c6c183dc9def15942a74ef581f20dec16b4ef388660e142d283c69de3041468e45338aaa14ca777c0f91ddb06d406d4eeb81f23ba60db80da9dcf173458c47f58fea1f8a772c4651cad3b8e2ba858e9dc33b3c06d808d0669388671083be9dbf17cc2fc83e69dbb03ec0768c109db70fd404c4ed989c60f6276bc5b104693b560d2810502e53b4e15082d69da335742204d9385e20ddc0b5866b1b2536ee0258dba8c33176430c4ecf811e))) (q (ReplayFast.packedGroup 6 0x247a493c9270cae251a492c341128a249449a493da06a40cc49e8341127e1734499493d96aa2d0449e8b5320e211642628ce499fb29e467e8a35121f243c5204cfd99fa297c53285cd14c533f667e8d3f0b9a294c32b8a709ceb13a40c5847a9a7f296c32b8a8299fb29645408a6d167b39d48384a7994f629ac2e68a7894ef20f45ae835720820cf44618a75918a29562e688bc93fb2d741ab8810927741ec81f4929868a05c419849138af2238247ac2dd19f9233e19c8aba911b1f3c16f83308d170c8c353460f94c229e453e8a3b14ae29cc29090711a7e1a1430786ba8bc319d435a851120ce09541288cb504920f4c47a831f121222342f08341122624dc4a2893b1252233c2ba8f2f08b20b84345903692130c7c83a488d911a29d42ee87c90f42242451a890f947a195c51b4909944241c45298a550b822962446ca8114e2170453b45e1911a17841a0890f121122361a0892b111a173c49745e18bc2195c1a0891f0b8224822f0c925167a2d2c8388f3f0bc124962ba85df06821f24839892491eb19d435a851120ce09541288cb507a627f41a088f493fb298453c8a7d1476295c22c85211e621e843ff831f13fa1a2435d860f14e641d611685b8a0bb03f416e4b3986ca0c5217fc06320d619d435a8511081a0bfa470c68f0b690bfe83a83ef00460e241cb906704aa094465a824907a6164c10a828505ba033417f881120ba2e3a408c8e11021238e1a0833911c524f649e811d167141ee1a0833911cd41d61f7802b20ea0b3c0e58d80a0f318343088b1885f3086c17c50779212244c487c657121d2cae2908523165529d6306861114e941d61f7802b04a2024483a835506460df283ac1dd01b5419e33a83ef072a0e5c8334adb89862b6a839c7a120e3116479842ff89ae0bfa837c03905d641b6234867285ff1a4435484b3096219c459a833105fe0dc2669ca5714c229ec53e8459098a3cc46698478a0d7018c834505d8672417483585750bbe0d043e488d911ae1e84639506b86822372833c68d20cd41a68298a05940a2e3a833c673064e1b32832c25101b619640d98fad066141461b588149dff1ad432c9050903320644218339068223644728eff11ad206640c8a01067a22e44628eff116d35ae0748d6a92c32584502c33920b525861e98961140a0cf4831c8c520c322f42e8888692c3258453585d114f5417e1f78397072a19d45ac8dc10ce610043478d5f0c9941761a088da8dc7115c371505b8682234282cc3ef20af008c10a4a05940a41565048a0d09d239d62ba8e750f3d414e128809105a20fbc01580350712413c82990550802195282ac6b5084a19942248de30661414e04880a7081a036c35a835520a31994198504f83620612031d04b00c5072615381c8a09b0b3c142504b8a1605fc64484fe8feb1fd435145e18aee18442f0504983de1662031c063208d2c5e58b8b1e8dc7047437150478a16411627f90438cc61ad2371c6810dc5284e461833d14253a8e5308a3b14fa3a8c5244837906e31da820ca0d142a17345094a0794163a8c503503f918e0cf450b503d875a40ee107859880c739440315039973e2e4c35c8ba09ca30f7c04881e1101609540c1850b1ca140de3e787c49dcf06c406d4e51a06200e4223880f814e203a42dc42500be0a12421c3410672236a40cc8bb067a282a40ace510d99018e031850b06561ad432f86cd102a28dc1a0890a902b19dc33a82550656060c031885b07be024412f9037103240c401c80dd01fa03dc22482851dce016c40a884312c540de33b867504aa060c031885b0a160f7c0488425103240c401c805f050a0b4c4b1883d868220f281ac341121940be2628b129a4b0ce45574cfd842a0a1246accfd06820ce446a4cfd916a0cf45024b8f9402284619e88b09023230419e8a10901720444054b618552193a5aec6cf0d9a1a547fd4b598d1a1b3257ac1090259213626284bf15e921260d881e280c7216c27d850b07be0924048825f03060cb419582550d6a197c3668063206200e407d880e908719d408e883d911623dc2e988f8902b2e7c5c98b5717422e3c0d78065048e0a6c21c863f19f9203e212805f01f20a12031c6770cbe19d41e983f1003601bc0388073025a0c6c25d8b5d08760ffc41e806306822052031c07300e201b4031880f108604745ac4843973e2e4c5ca8b8b172e2d5c0d78049052e10d406f8716901f01c40378b7516ce2da45b7811d05e6203a41ec83d108621348178849107e15d42ef85231a4a1f225aec84108492d66038806f00da1f744078b6116ba0bcc5ac485b8a161014053885aa0670d04496503184a2060406d485b9d0209cc42d481186820ce4408485b81221ad433a865f0cc2195442d903091c30ce41a088e09dcf0aa431a485b86561b341be81b1063a094412a822d0c6a036c03985bf10b63b9c43350318302078a817c4c5097e2932816c5d112a92f661928bd89c8b131451548379c8a177a405c80b067a20da7b0c0e71ec138161208e049e2b1abc78a4d7d81ce35f27afc3831ebd3ace0748eb28a6710ac2994e15886e38523a9c2970ea50f3611f83cca01310b43f946df81ce1b7a7eac0f920113ee62fd8fd49f63040c7dc4047808e3ec232bc60d0cad3d3e0d48f4e9e7319e479c4ec581e23b12773c5c31dcd372e0718dca9ddf) (q (ReplayFast.packedGroup 6 0x23761b386990d99234e40088d512c2092405f880107a6204419c834111ba234c72087c50f7a3b8c104888894b30e6c661496190022e3a495c47d031e0ff248fc2e31d7d245e1c783e8918719c419848018a1a05660bf9044817f142c031901f016f056405b8801080e02fa05bc06302b21d044fe809110021034200828105060b2c71080b7118623d40dd83ef197e415a47ac1851bcd230e19782e920b102de446836b016d223680a86cc837306e40dd81bf1f5a0cd20dcc32f066619ac0dc84ba90b7130448b481985c60d94197480182b2200403181b514da0cca400c0631002203e733833490030564531474185a209fc140840d04f60fbc3328035066a178619781bb030905662858e8102b102de6bf8741016d0566048806307be142c80e81590302060c4058d7f016e178413f828103e210141978741855e19422f0cd7f007202ac14041598a16024435a82d11d76198c332827f050213fc19780ab03020d4c7b680da816f35fc75c80da80c702dc4958062816f412c031c24901220f4c12880630a22370405b89fd0bc20564222844701b629dc0e7888c8bc33f34031415982b2018c05b89fd0a223bfc0538e2e82b3018c05b89fd04a206c47a240b79ca2411a031c0630cee02dc20086b4816f02dc203880100c602fe1f783970b2502de031880107de0e5c1c48a7880c72004031840120d237044614063900232d41288063010a020c40780bf118619d4833863502b2029c60f8c250d6a18f405b4159817e094440088c320ce18d433a880f0bc232d4031808501061ad420680b7183e309432082dd183502fe4078801196a018c31d80b710320fbc0538740816f02dc00880bf010a020c1f8840d183a307c61184410efe34a437683bf092a126c6108c19016e000c042808302b201e45f64819901e17844008dc107de0e544fe8cb501220f4c8328818901f1784400825504a20cac52c8803101e216c20688f49187200412483d314ee247a42dc24907a61ad45ae8675123d203e2f0880106560cb4031808520be09244b04803819a298a2f0c80107a6092482988c3123e094431a85e09003411c03188030122200407d90309007411c0c1850b07be09540488803101600e440790309007411c0c1850b07be09540318091100200e481880ab059e216a400c8030682200253fc14d096524d649a88e294f3166413a842494eb0244244848b07123652536c1b114c7061401a83ee94b3008c1f74a558712136c24442f7897a3a52031c2f700c624aa526c4c51615177e26285de85df0b841774a4b86722b3a51ec339159928e619c8ab6946b11142b8447b88b211ea507c5750bbf385c2ef49fd80560fba4acc339158524b634483470d7924ae128809107de00ac1c48f9501f6249e0e280da924b09444874921888a193248eca6f15062cf453249158ba22562487c51901220fbc01583891f2a112406d86b502f21994274c1b5066111ee35187e50f121e6c23d84e9023605c40d0490d8a323a0246cc4590a3241c43ce879b0f161ec4729483da0e214843d087ff0d751ff634d84b08bbb0e5c45c42ff83fa07bc2ca42f780c632d412483d304a241ac17f883d0cee0bdc31a85dd19021ff41a0892512191ff651a890f1475177633b88d9124e17744958c81068224b4735860d0cfa1f1c3fe86bb122a195c4774915923a148c2e389151242251e34d8fea925b0d0447d492b86822504491867b190224b22eec6770bba32044954945917e0cf4507492b945a287c32b8a208bbb19dc64085dc924f24ac1a0893f124e3204498492b94f634fc6408a6491b319dc49588d9068223da46ccc8111b124ae4958a7e9287131458249378cda199c25848d99502298c52c867b898a148477e90708c1f06e408781848bbb183c66983991e6d0bde33b83d3118632044fe85dd06820ce442188d511ca236422c893705ee1b4471f867b0d321a5446b88c911be31cc170857719990bde262834506ce2324170868305ee1a8c3f2879b09d231cc6aa49379ff60fbc2bc88b98712164a2eec9fd1186238c46a86771902230c12a8251196a09241e98a13128622e445d84c50bba1a5c34c88b7115a31cc6688c768bbb32d412483d30bba1b441b388ad18ee1f943e18f2f0bbe24dc45f45dd8cee09241e986091ff617741f785790f8a0e543f3867318ee0b8c4564943867a282c50484c5127a3cbc2ee85df141e182449bc573126d24f622c87c50f921e2c3d08e74926f1a542df86d106ce08b2461c35716b920f617f906b00c632d41e98a771079223640888c3111a24d41a083390b9a237249ac34106722392446c8d5207e39ac30687c50f8e1ff4471867d0d7a0d14446833d14a922365068a0920aa15d422c81711119238e462833d1429230e4718a12907b092448f85110d6a199432f883d118524be1a88f6492570d044a148c3923e29e44618a3d147e173451c48c39906230c53a8c83125624bc49a8e6b0c1a19f43e487c70f421ff427489290d7924d62e68a70925f1734529492b94b62a0c22c8e6b0f8a1f243c587a109d213940c5852908f624ac52648c394b22a044618a6d08b215d42ef87c50f921e2c3d084e909ca062c294847b149624ae25e84b0923f33f449e891f0682249683b890a923f247c1a0893112561734497491f924a0d04493891f0cae173449b491f8b9a) (ReplayFast.packedGroup 6 0x2fc3f383fc911f353432a48439aa619523f3c3fb0a163a043f3480789f619ca3f3c7e7111e0fec05f850b02b2142c403833f1b8222a2403cdc111891f9e44783fb017e25143f3850b02b2210a3f3c945111e0fec28580bf012225843f3844502b20cfc4038947112d1f9e4b08945111e0fec28580bf02b2142c04883d3067e201c44b86b50cc6199427f818119961f9c124832f06a6359c32a491992323aa24b0c339128b223c4a283fa928f19540e78cca928b142c0ac88b09233092450748fd8676268a45bc8b70bb5239634f81450969223e05f83fb0682223c28588d70e970d0c3a548a78d1a1b221fdc0bf07f6239447e8815114e228a481c33f112d23f6453881511cf224c19d88ae917702fc45d48e5817e0fec45dc341102a177a3ddca310b8628ba278c9ad0b8626ba1fdc3fb11ca02fc27888bb0baf227445a44f187f6239405f88bb09e2210c05f85d70f75238619f88a891470cfc19c88968f7702fc1fd88e5117613c448b88e709e2245c19f889b114622a445583391b82225c2798ea90f760cd419988950ff219bc1a286890d7a182430888e11149239e19f88e51136228c455867d0b8622943dd87e50d4612f42608acf113d1eee3dd877889e3224c2eb9061118a19d448b833b1b8222bc27884f31d520cd4199866b0cde0d4c35383751ea6358c32748e58a1a407a45dc0bf117620de1a0883691b70e547a448bb868202fc2eb88ba85ef00dc01182f6918f15dc30885da91770fec48b80bf07a6231c46d84f306660cd41a2866f05c6223c2ba83431fe626d44cf86891176182430888e1135d236e46380bf11af37047f948c981fa0b5a463c0bf105122ee68186bc916f1824326488f868626b22efc33d0bbd0fee05f83fb111e22ec45b48c1867e277245dc801113b0cfc44e48b7916a229e2868e56911f0d0405f83fb07fb0d0c4d343fb817e175c12483d307f62004444880107fa1e2c72087c5067e1ef444d8779911e3b8a1fec8b3112622f41cd8e4104df1f143e487bd0ef23b8c13783fc91132304421c33f114d1f9e3c58e41067e1f1445588a10fce398a3c5c33f11450fee05f88430bae408c1248187025a22241a0883707a60d0c7f989ad134a3704720839b0a0e13cc3e287c913561e2c3bc83fd07f606340c78c2f0aaa11f2444c341105120de1a189b090530d0c3bbc9ad0e9717444a445df868626822ebd02307d200dc17bc397071220a20dcc057016102fe04880bf10020bdc46d81b91b8213cc19a866f05d2175c06683e900460e2405882830b2608520dcc1b9017e200417b88c711a906e605f82f71002236c0dc888d06d602442ebc3e9005635fc71c8280837306e405f880105ee231c2eb88d11176234c33b833920c5175e05f880105ee231c19e82f9868228020dcc0bf10020bdc463881105ee02fc40088c70aa6240c46d88b7122e1ddc41b88e711ca22bc444867d098a1a8c3f18b3b0e96177c464832505c2175c46b81b906e20cbc33584bb11fa04bc17c88de91b7033c16583e90502008c05845d7967619f422b85230db63e5c2eb8c5a918f0b4413f828100ae02c40788654916f19c427d83348bbf239433e82e3066a0cbc27d83451a761af446b86110bbe237a41bc8370672231241bc4c50672231c33e86a30fc62cec41b88ad068e24b469d86090c2222dc4a388be906f0b8c19a832f09f60d1469d86bd116e18442ef88be8eef0bdc48180bf122e200419e8919068213141e98a171406255441b89f718ee1f943bb83991e6e236a41bc2e3066a13ec41b88db8b96251245dc8db067222ea481c801120624d248cc3411429240e40089191206418248cc33d068224268168a0c920b182466f49038672234247fcee31e6a0ff241bc2e3065e0d1450385df8d3a051425d42f7817e200417b867711a623fc4b0881511aa204449a8f3d11ba09241e989030bbe22b445d8837117d240e1a088dd1e7a09241e9833d128a282c4fb88378aee131441b48ff85ee02fc47e8a7904e23d042ca4843806a0fa22efc5df0672237a2efc5770cfe177c42148fd8af2164c474c38907d1234e28386b4919b11b40c184fe85ef2334469881505ee20041a088e8919b234c40a82d104aa094405f88cd1b8213cc497890914f1233651988d3102a0bdc1688249017e245c40083d3119a23f41cd88ff127e250433e85c31272240c35187e50f1211f41768900920712f42608acf1231240635187e50f761e2423a847891ff234c40a834105ed23f61a08900919b39041a087c50f921ef43bc8ac30fce15d448189050cfa170c47f8a49119a0b843e786a308aa115c25e87fd11f929261a8831d06f9242648b89089467234c40a82f7100224ae1a088f0902b0d5c40a86cd09e619ac65d42f791a6288c50d80bf122e200456588c114fa28cc1cd892b14f6370428384f109e6298417b8a7292131a3c540890885ef0bdc25f8691149129ce5308a3314fa2304168891707a61ddc3d88a7306fa0cc4335855902aa148c25d8a4894e70d148138ea292570e6c33e85c314e624ac25e84c114922b3e23287fc92570f4c72d87778eee1e244954acb85a209241e98e410f8a1f243de877914322b0e1cd8ee307fa0804049828495033d0c1168d6494f3357c3274a778b862b2a536c5c31289298e2e18a7292c319d43468b591b821b2419384f11e8d)))) (q (q (ReplayFast.packedGroup 6 0x17fc642881087f7029405b8f3d03920fec5668a7715910fee05b8f3d014a0ce45358a6314f5018e03183fa839302fc239806380c60faa052c0bf014a0ff405b865d0bfe018c0e443fb8bfa09a2052c0a5017e17f432e83fb04d1029605b80bf0cba17fc0318473014a19d464282ed8bae177c47340a585da02fc05b865d00c611cc4fe83ef006e0e2423d862904ba02942ebc3390682240a052c5ff190a1464446866520a23b8422480a488f70fbc01b847a85db02fc05b865d00c60bb4239c3570d9e2234314847307dd0bb605f80b70cba0bb403185ff1e7a27f404883ef006e0e242eb862904ba22341b580db089219ec052c519014919ee53688e28baf02fc1f78037016e1974031847b8bfe27f404886cf0d920da41b5866b0cbe036c12e8c8510060cd2031c5ff017e27f4048877900c641446bf42ed91ba3cf41e98a5f14de294c53489fb098a15dc33f8e43148e1a5c364860918ee1f943e185da816f02dc05f85ff07d5099619f89ee816f02fc17680b70cea099423d8889190a0faa23dc0bf016e19d43c740b78bae02fc05b83fd039102de05f826505da175c33d87a1016e29ec49f81db147902de05f83fd07a619f41f58511016e02b42b884bd08f51e8652b892303b6256233dca7d1282076c52545d785da02fc2eb867a8f3f15fc824467b87a61efc3e4879f0f4219ec5a447a18fb619f48388521098a1e843cd87ff0f621f9e35d89050aad1e7e3cf87c88fb70cfc4f547c993ca0cfc52b47bf94fa0cfc4fa467b8cf60cfc4f9479f94f619ec53042ed85da02fc1f5879f080237023cfc675196a1934447863907de1a3c01b8395072e247c11685ba8f1f1ad41f587798a3202da3bbc6770d6a14441f542ed8bae0bb405f865d088a07264fe809107de38bc01180ed1ea23d2c0578665066a0724198465d817e0faa278c05f076d0bb605f82ed09e209a227dc6110d0a1aea278c2ed017e0fec1f683971d110fee48680b685db099405f83d30bae1ddc1fd84f109f61de43c784590cba0cfc176465d8aea1e7c3d087c71c820cfc1248ea913720b84344865c8f1f0cfc4f34779867e27c227dccb507a619f427d877908b21e3c1f5833f1142321c28c86b50cbe1efc25e84c1096227823dfc575123226dc3ddc2e10fb6396a3bcc33f139513ee27d867b067e27a227dc33f13c513c61fd83d309e229bc52d8a65123a15d422c90710a4209243ce87a11d521ffc4ff8ce30d120d1427d87ce89e30f4c1f58779122a13c43c7c4590aea19f483885210f3a1e7c3d087cf0f8e1ffc16f8e411d5a33b23bcc67d07a622f45298a5f20e2148446c87a1080a1ffc73f864c87f70fec19f89d687f729c41fd8a828eef175c05f83d30eee1de43c78339067e26fc33d89c48f1f0ce419f89bc8ef31de4500878f0cf60cec4d9478f867626aa3bcca09067626a23bbc77706720cfc4e34777936a0cec50b474b924a3cb2031c0b700c63cb22ebc0bf07d602fc05b80631e5a0b2c48744fb85be0cba278c5d112b50fee2e8896684cb0fec132883688e700dc12e43fd888a0faa1fdc187017e02dc1f5426586820992176c9e720e227b2132c187017e0f4c17683eb016e0fec2ba834311ae26d42008265116d0fee05f82ed07d6061c05b834311ae26b420084070c9a3cdc42142ed830e02fc1f580b70e960bb2132c34313521f2449e87a1097a099417bc51114690bb60c380bf07d602dc1a189ad04d30bdc1f74265935241c44d54159830a23d419940bf84ca02fc2ff85d702b209a4300889c84df182432942698682099605f86010bfe175c0ac89a7068622d20acc0bf0bfe17f435986af04ca3cf417685d702b2289c1a08933127e170c49c4159817e17fc13286b302b20fec1ab86af05da09a4137833f0c020ff419c89c487fb3cf430083fd0672170c4e143fd8bfa180419c89c084df1acc0ac83fb06ae1abc2ff82ed1e7a17f430083d307fa09bc19d8a1484df11cc3dd833b04de22bc7208249204111ce19d8a0c87fb13c44d943fb8bfe3e4c30080910d9e2234314901b01b50bb63468b590d920fa47a1839509fe0ca43394269817e09941a083430c0209a44d98b5906ae177a134c6010bfa3cf42784265817e17fc30085d704ca2224300883684cb099419f8265017e18042ff85d704d20ff41fd8777115602fc3008339112e0bb434588a885db02fc30086af1f2617fc35988cd0672225c27d88950d120b841cd8575122e0bb423987b90f7e1b6c3c7845508ae11f444f84bd0ff911ce05f86010bfa1de2176c39b0aea0bb44808ee308e6341a3bbc34104c90fee05f86010bfe175c1fd826487fb02fc30085ff0bae09942fe8cdc84d317f430083d304d20ff41a088a50fce22aa1fec5ff0c020fee1a0889a84d317f43008cdc84cb02fc2ff85d70bfa0f4c1fd83fd0eee0e6c1378e4104d2099447f426f873609ba3f3c8c70f8a1ef43bc47778bfe0d0c45944fb8d3a02444978ea909f6408c780891f00710fee05f86010bfe175c44983fb067a26843bb89b30d171a3c3454777817e18042fe87768baf1acc72b43fd868622f21fdc6010bfa26b44d785c5129105660c0836b09fe19a436640bf87f6142c74083fb07fa02fc2eb850b02b220544518f3d117a22fc2e288868baf22ec1fec3fd0fce0fec28580bf02b2175a4a2c59b0b2a0eb472e43fd8682) (q (ReplayFast.packedGroup 6 0x35c51a489b913600e252cc13f0231295e234811894ab17f47304a4f8bfa19dc7038a4e94a7187c73449d18b962742527c94900b202b41d985fd0cee274c051857d0b2a09dc526c44d0ca9292e34e82e50ce5290619c8a4094930ce44ab4a47807e01e2521cb1d0b962612520ca411a8a29724fac9f517de310461f49cd8d3e41b24e4c9cd098a272251cc57b0be2353c2ca42e585ca28e251ec69f028a28ee65684b6945b033c31c49f5945a27d251cc2e7007128d631c865294670ab4117490d8cfa243215cc29905711b9e33e86e693ef2cac4fb4a31876628be2be85948c232b1c3088ac4945b090c11b8bf0942f1a7c23482e70ce528565588a0f867228b2506c965067225c2505cb29149a2ba2504c9fb067222ca503c69f19dd280e5fb8da7185927f6338831293f72abc54f84c5154927de5968529166127d66248c4117e51d9e035876693e71d343fd49ef8a2637024f6c10b021a19ca4f5c5fb1b8127a60db854e924f074449349dd93ba31241208bf293cf146470c493f8d2624fa4f2c21b1989278e4c7821b168d278623684fe93bf14fc0a484ba93bb08fc1238bf08d871b0c33949db82f2066406d82a3050122e62fd89d9117219dc2fd8c8493b319dc7ba49d786a6378a45cc2570af617ec2f888b907cd274e28986b493970a7416c49c795c6130457949c588061ad24e1c69b0b6d27060bf8502937f09ac6d349bd819e03341b849bb88963b822edc5750bb526e62e885cd130126de1508370936b1a742db49b188b2115c56049af87362b624d6c5371dc926ae2e7898293531dc43be49a786d218a4365482986d220a41974447888e036a4d2c69b0ce616162c18584934305fc19844e78d363f72052c7e50fc61e6c59d80a509cd1a1e3c486868feb19f43fa47cf85c21a243e744258bfe10924cfcd43087d25be22c87ba92cf189479e864f1bc219323ddc6830f7525862ff8c8492b70e6c5684959818e1ea4298477785c61ddc806493d8a2e24f24a4c1d30e8124f679486691279251e25f8a5892831464239493f86421a9a49ec12909b6122a3ffc5210ffd236e46d83ee927301cc06d4933867e273a494ca2306722a9a492c4d11f051d063a088fd867223f23a0c7411401248e1c983d0923b153425a4919855a3d4a48ac593121f017c108490d98f61a8a482c5792021240e304851d114d1b3e709854b0d9d1a1e3d887f90d0d240623386728fcf34243b246878d0e148c3f348ff86463e0247accf30765239e0da88e3866a3a6419848e18c1a1a2435d48d98a1a1f0a2cbc5790b2d235e2fe8f9e91ab17f42cd48158d2e20520d0c1a101da02ca467c1451f75231e01080370765231619f83391375230633b85791d7922ee22c8f10916f2b842e58972916b150477248b39442391450d48a9811a009444a484d9152213456d8ae69157222419748a995ba2c242608aec914732ac2dc467f8cfa1a0c33f8a9a9143136c7c1489f887a286244ec89d14ba147c527489d8a461484521489b81aa15347d748979452174c4ab489586620ccc047888891270234047833291130ba41758038910b0a5c6fe4837853a0972414c2a90d9520561ab86cc9023180c2c9465787aa195a356c3230d59200e19f89d28fff148c56047fd86a20c7480647db995616ea3e4c5170f8717f474047bf8c060ea42c947a1855a18d23cfc2e306ce0cc23c7c2e306ce0cba33dc03905d23f7232ec055015d11ce2ff8dc088bf083c106803880c7018c32e806308be1424239867b14aa0fa233dc0630a1219ea3c5c29f0c9d1de6105820912a51dde664832e8e970cd419882a704b919762df83ea88e711cc32e83ea8e830cfc4dd467b8bfe382232ec0630b7f17fc705447b8cde0cba239c0630cf2142480986b50c0211cc23d8ff3118911ee23980630a1219e435a860120260d04470447380c6142433c86b50bfa404c239906108e6018c28486790d6a17f4300882888e7018c33c85090d6a17f4300901306821e2c19f85d111090e5e2fe8f3683931a6c33940bf8cf218047c640a5925233b2031c0a500c628ec46080a500c628ec05f865d08f6233a031c4730cba17fc03180bf13fa32d4048867b039237042008741111e0fbc01b83970b7d1d062ff8dc10802193431c83ef006a1d2a33dc65d0bfe018c33a8c85014a2352239c65d0bfe018c33a87790d6909a62fe864c816f19d417186930ce5018e05f8063016e17f41f5847b04d10fee3cf825c816f018c05280bf0cba0fec23d8473017e17fc23d81c913fa32d404880b707de00dc01a83970e961d0422484011cce19ea3a5c0d906a60aa419783330cca3e3a3a0c5ff0c7216fe12e8ea90caa0b546a0867b0cd616ea05bc0bf0bfe11ec05289fd196a02442df844908020fbc35a8037072e199432f867b06a60cbc66480b68cf7036c12e8355065d16fe2ff864c816f16fc05b447b8bfe11ec829874088f70b442ff874a88e70cfc4ef40b7867e27642e189da80c7029405f80b70cf62af403180a51e7a2ae42e18ab6816f029405f83d308f611cc33d8ab3157e2ad429083eb0eee02dc55c47778bfa15e42c983a507dd19ee19c83fa88f702941fd847b06722af405285d112dd177e171833688f7029451c83fa88e717f43bb43fb814a286a05bc8c71a0213ea052c0bf016e018c05280b7039202fc1fd867507d6) (ReplayFast.packedGroup 6 0x4140994c6b8a1e3822632c10502e9318e270818498b7168c36a4c458932131a620c385085e0f0261ec03d00f130be066844e985b044c0a54c29803e00d41da431998122fec600831918051bf63b086fc984b18142c948fb91f623bc29088ec984707d4152822c98430e3c1e84c1f8022005c10c4abb8bee2aea60ec60104fd306e1f18e3484670ab41194c198a123fda5fcc0e51aae01da5fbc58305ca281a5fac42708812fce3ed82290421160e2c183c90b751afe78686be97db14346e04b8f8a6205d439087a496bb0f9427e4b5580be29ca5a9c06f112a043c01c4b49851640025a3c1b1011a38aa0cbc19703092d060328cfa967b06b424b8a6c966310d46ee4b2d885212646ee4b2b81ee01b40e180da96130e3c65a8ecd0b020f42582c08f054a036a579c42f070a0efa574c10f1f8d2b8e2028ffd0162008c02b8fb907d11c3601f870c95b706b46de4acf870211dc1ce4acd81e21014058802307cd2aee2bd85ec957318843274ab78c4217b255ac5091fbd2ace0728076952b160451e48c382fe230a362c66b0cd205fc3628e58952731942d18c549507145c7274a718bd20fa252ccfa51291294e30082d10c9d290651e825708f528f62fd8e4c87fb0fac2ff83fd1c5d28ee2d88a32946310a46be4a2f851e3aca4f3c5f5159902b605689e6938314344e04a158c0e40f2023c0e1008d280e2838ace93c314344f040618c0a0182190c5091d2d08763498321128501a6034821c8a4f019c293434d85360d324fdc0891e411b7603386dc93ef019c7d049058d1e24124edc72f0dde01dc0038220938f021477842c9859e0b2406d49b18bfa259c3a7494389ba1aa2480c05d076520a636582a910520ccc08a818489b313647f848a98d961b3444dc37d10a30a8c775436186c20d7c06d4843908619323ffc9c70a6e250c57147c98a42338a051c0a320991b7e0458091084519fe04680910a05051e0a38a3a8c230b944e645af8cd219ac08c4559811a023c06880d31bce22a227dc0eb016511562be83a70b250656518859a824f16bc33940a98d3a16ea030c57f041a1652015c7c901521f0c03085790bfa3a24529839712923e7c10783b3070e39cc33b8513005600c448f812703a22932093c2d304e233dc2dd85b90cd6276c7f241238b4625f2030c06103a628d2030c061015314643e1406180c21f0a052c57f14f902762f4864c80c30184289850d1292097c0548187117202941f5812309be15244268c2d18d6318c636804907ee02741c184310dea1dbc1ec84e3032a30f2091c949014a049c107820d1f0e144c286866f0afa048c564889a87db00e40bd8894824f029446a41238cde19b40bd812314b102964a488b900c2144c12f80a90bfa061c052857d024e137c4268c2d0b2a2adc64c87dd17ed049e1cc8949117201840e985130a1a097c05485fd07da2adc1658c991e0a049c5438a150cfe1a8c3f18b3b0fca1e240c38559116e2a0c6a286090c9a2af41b88455068e1ae454984fb1529156645b8d4515450fb62fe8a2f014b0e6403081d30a2614344a4825f015217f40c383b3041e014c1418f090ab2282c55880a509be049c33f83ed0d4515660e98513141217f44a480a90766083c1418f0900a614341cc806103a6144c12f818719d21f943c480a509be049c45b8d4515462a0c3048a7088ab30a46258bf50482369a093c2e3140d02965fb8c45140608e462a406183a6285405285fd1cc2049c4a488b903a60c940528513015217f40308ab705c606547f240619ee20182093c9491172074c19280a50a26143405485fd13f621440938e6108a9117e34f890088ab0b8c564845f00c1049e67487eb0f6a0b8c0bd8123027a0cc408c834508d2243422a861080c30b8c56482830b3209543368061007205ec0918d8e80c3049c0b3806087db1f943c48a40814b02940e986770ab20fb45074559864a0b8c6b08301032a0cc21f6c949117202941cc81d3064a144c28685fd07660fb40298e73147a0f44426854909be33a43f287890ab20ce451b8d4514a1156667487eb0f6a1f8c59d8339113a1b9c6768a270aae31bc5fc8c7109f60a6c1a486de814b074c28989fb1562029467444558ffe1562052c7e31676074c28989fb0a1a2ac41cc8325129219dc17188b9014a11546b0869f13622ae44fb84fb1575115622a81d30a1a0c9451e89b1116d28f60b58a3c814b1f943c48479156a2acc29080a495b308440f68a0695a3172c5544acf8a6e3a72273c45d09cd2b3630f85ec95971a6c8364ac9811a023c19a4ac7945a194a539c09114e52b160e183308cb70b9432d4ac38b72270c6d049e182fa278232dc4650cb5228e4e188a29583366c2804abf853a0a8c2f64abd819a113255bca4d145a193a54dca2d149928e62bd859514ee28e2543c8b7098a2c0c2e58978950733a445b87e50fc61e2459d8d45125a2a1a540ca2d1bdd29f62fe8594922b01246e541f18cde07c448a4a7b806638da53bc05f0b2529ce1c4803894e317f4326844d01fa193a536c1010265293e52f864e872b0e541f340a9949e02a44a44a35955e0ce451540a9917202a405180ad0bfa19dc4e983970116164c2cd866f0afa15fc13a8277066a05ec51a4a6b819a1542531c145140e39e4530c2ab045d297e157863894bb0c6c1924a5b89363bc251ac039089a))) (q (q (ReplayFast.packedGroup 6 0x19dc7108bb31252009c016803305963bbc5d3865f0cca0c545e8822d178208e40f38752827719943318a65027606c408c4a65804e00b46bf4a3f85e2030405c81ab1bfa2f6c17e8bc6931f19d45ec498981ce110c6ae8078930f19d433c8989130e12fc2618a3e930f262433a8a65130d262633b86751312261c2608b450412263a4c4c6770cea19e425f84c3131124a6169801f010224a2570cae10b42168c5f14ae19792167c5e1492985a219dc7108b5b003e00d433c83b716c616344944ad58672288a567c01f006a0eda532c4c114c921de6a184409083180432686770cf221041d88877076e0e240188d7f0c021ac421082730cca06ea560cacf12e521de33c867707622104358866505a60b2c300801d00be02ac14184210bd221da278c6770cf20a0c45384f092b73c247828282914f00dc0118f1490ef036c56280628c330a5430c48699a3a27dc2b6c015077d15762ae824104762fba2aecc3f048a2fc20ddc33503760cba26bc56d1a3511e629e85f50cea11e435a8c950aba135c352485783e2084a20bc0f1082e113240ec66f0bce0cd2342c673064e17c226bc82709ae18962858abd0a9d157634886691952153c55e81bd183511e633a85f50d6a11e435286910cd614f42ae8507158a15422aec4790d4a1a44335853d158a153a23cc5f508f215746e044798bea18946fa864d0c3e182428e853d09ae15246638b51097a14f42fa885708f21a1435d87f90f1221a456e8aed103a330a434c6851d421aea23ccae108f22b541cd8b0c90af2c7458a85c5130921565548339144920764ad8b008d0f3a7c6a246258bea193444786550a7a209c26e84db09ae153c066881d0c4a142c0e583b120063ddc6ce447996062bc458e8ae108ae1a1c23c484781ea20d60298080904f137426b8548903b0f8c7a1881b9d120ec2404c40709da3d62312c5f51b8114f62fa8f830dca18845a788a70c9a14742b18f7e804b209c40e80250c4a2024018801d10ae14f42ac480981a603446f2889306e214f419c88468a7b14f441a46258c4a209a012c827004a18967898808804b00942e5881a8a7b15e431286950a7a16d241ac62510d1208622e81c8903b009441a85d110aa207419f882090ab209c422c6011e4520d6422882710aa3c4c19f88349013252440448338c6a3fb2413c02510ca174c413480990660d04404483390662032438c091011e3742436c86d0982131443b486d90da130c4384821804a20844224833868620ca410c5d11041202619f880890ab211419c885490d319dc06483970bfa1934327844d0822192a282c091011e023444085050d6619b42f84025804a21a2440c0d1012202345604025804a00c46568031004a32ac42cc68f19ad212e14986dc8a7b00c4312853d19552096335866f0b6900966c380249037209419c8820804b034c06880250192023c046881b10b225246f283351e26320c70488809037206c1a0884a9b0f361c441c6a502d61a9a42cc84b06722162440c8811105382633590049c0f2ffc2c68c0a9bdf153c28385028bbf023c04683670bbd3796047808d1bc9361e3358ac88fbf1f7c6c38f4e928b180c4a24de38c0237026e5c6071909370e01c8183112936f601a825705d6367419a818307cd366e04780911b39365630283af2075363e12b8fb91b130a0c07780b09afb19dc7484d67865a19ca599c6771665359608081ad0265358e0ab83149aa713e46524b3786ee36aa52ec65f0cca19d4777837b1af629724c4cb37041226226a6c40b1c612cce13b8212946f1d8c3c849878cee19e45998987041228da69fcd8915e5341e20280f1089d340e12b8ea8823b2b7408e88ee9a03154c2284cfd8ec61d62679c4151c6133be0d58a6c96b3039c687481790ce205a43cc6750cf22b9c515811d11f121be25e86750cf2036c5ac886f10f13356580902f15bd2d6643380da90d7199456448678cbe198c0378073096d0746428864c838b21ac0e281d1098a219c4358acf92ae0474445486783aa25e20e8c1c50cea260a0e2cacf10d617142e885cf0cc2197c33a86af10ce28ac4348b1b164a047447c81c503a22d6466a864f1af616da66ac6271c552d66357888f124d2b3e33b8675162621ac26286770cf22c040ea8fe290d719dc33c886b15be19d433c85d115cd21ae33c8972907f012c56748178cf221ac40b811d107d2d3e2fa86210c9a2d3c32742338466402c327489b86ae2d6444d8cd499db19e47034ce5893e368266fc35706f933760108dc299a718141424cd18c0a1652482ccd5120a229a666c51507521222308c6110071331634b85470d992b160de8ac4997711941ca4c8783960d747aa81dd03b1317e22e869f028a12da5a8c6791f192d3e4538de119a913ee02684fa969b117472f4b4b80ba1222403c807066929be2fd825706660cbc33781151f8e17c24f3c58113cd27f6301859a9333187c7124997811e0aa4715499398be168c6254991852e08924a9c66913f9171e21b90248b83037c03b44918a2a1242105c5c7169a26544cd85c11331081e4ca89650416254a102c205040e29ba2e3cb4b132e264c2e38990932f170c2e689969697172c2e885d316952d365a88b4f0b922d325a8c5c50b9e2d42641cf2501b53206123807e98f7010403c4c73855e18d2638c031076931be01e809698db) (ReplayFast.packedGroup 6 0x300c69687330f0a1d5c22185250c35169e001800f1c0508662ce81b700e616c4600828b047e009410c8e2d01b630440798beb0dfe169c60746ff8112109c37f48179a261ba464045a7836e01cc012821901b603cc5f585b1180208fc1458b671b4212b42538bfb0fde169c3988c091b26301a10cc5b1180208fc145859d055e0aa43138c091806021c0f58219193a30442138c0f180e368425681670fde2faa402c07f17d51fbe6bb8bfa8e8f3c24601464984862ffa31bc6370c921d1c51747cd8baa0fa2324c6490e8f091c358cbeb0cbf059c60346498c6e0a3c32080e91f7918de14784290e861cfc3a38d290f6e1e1475a8e150fe60dfc1c285d507e20fa460745338d8e207452f44f1885210dc6088c171bbe1b1c7a184490c6d128e14d842d195632b424984ad094a167460a8c130d7206bc30d85330f521f3224ec5a5070210dc1e3429184c2092a11cc4a3093a19ca100c4a7095607e20e2c2e51cf1050e0a1816e8293052434f84b482bf057c61983f71821057e1fc83f3181d04ee0738d271605006e00d813b0402057c0b58b57038a2d92100c01b16be04ee168813b040205a44c7420185a219d409d832502ba07145c8413b82ce01b40a9865f0cca0c541b28928809f28ec2d8803707a100a6027808080370b4433a813b064a006c139808b00520b4c0af816b02aa08040e681d504720a4214ac087109508e63328679065e0bf452e8073100a205c11c8ba5178612645e342918cca2e745c2832f05fa29745c5807310ce08e45cb84991055080609d867505a205540b5815f064a0bc400d82730052097c1008b9d171a2e144c381e90522061c0c98d55170d0a467ea81a3036a04dc5c987151a5e40aa100c13b0cea0b440aa816b064a0bc400d82730052097c0e28bcf175207a40808a3f02621c546978b5b1faa06d48158bda8277006c139866516a219e409d801b013a21e45c8409d83362b0200dc01b16e605ac0af8b67038a2dfa00dc01b01ce00a402080790dd61bdc21d860104020a0c12f8d491ba60fc41fa829505a20b4c12f87dd0036039c014804100f21bac37b8dd31a92180410082830522057c12f801b01ce35241fa83f10052010403c86eb0dee374c21d860104020a0c5ca809d17310a461f881890cee19e414883b117590a46047832b03620a4214ac60117a62f5404ec389013a0fa200dc60100520804141813b05a60b2c12f801b052913a619c895c8037023c0b0815f029a13a40da801b030e07543ee8b7f130e21ba00dc679025a006c32c44e98cbe199418a8c23174e2dcc5e88bc101be0bcc44242958c0200a4100828300ca199416982cb05a2097c14a8b9b16ce192404180df0fba30f45d081870dd209146f48b9f087213a45c381a90f960a6c14c8b93171606d403889bb03c513a632f8de90d920cac81c8984852b1804014820105060b4c168825f052a192404786610cbe0b2c30084e90fb216d44ad8ae089d319940d884e8852b023c5be87dd03122ebc19581b117ae0a4632f86650cea0c940aa8d7b063500a614a80e716c6210413888a70cee1fb4165863b09e20a440148b771a1e1bcc3c28441085610a45c08bb91dd500a62788b63108219dc02f821503da2dbc14a802901ce1fb416982cb1b2224a4777824116d2068c7cd8b74852319dc33c83f10522017c1dc429187e22dc45bb804307e62dec1f489e71e0a32b45b78b7903d60a4470244f1852a2d8c4208271114e04ec33c825f09e21ac41fc87dd030e3fd443c8b948d63039c6a444f181ce19dc33c805f16890a565b1884104e2180427882948a5b037c6a442958cee21043f68b6305960a542968b7d0c922e0c21c843717022ee4716452d852a02f4168884116c609c4453825f16da35243ee83f1030e0fa429686491bd21ac45f4843917cd1ac621983f717c114b65ee83f717c90a565b1884104e2229c33b87ed0d62198433182d30596180414a8b7d0c9217b42968b7b07de1fbc0d881b709fd1fbe330865f0fb235ec2da8ae08a5b19245c182710c0219842f68b710cee1fb432f82cb0bb214b43ec8b790b6a167c43f89288a5b2e0c358865f0cc606c40da81b716d613fc3658b7517021ae42718b42852b097c06f8d4916c6210413888a70cee1fb40328661059618041f8852d16fa2dc45bb8649010e010c2f68b8307d20a545bd838300f21ba43b187cb1d6a068c3ec8b788a5b0fc45b1884104e2229c09d82d104be18ec5b683e917120fdc5ee8bcb0c922f842ec8295007a020c03280790fba1ba40c387350ede1edc3e58de9049a18645ef80170a5a1fba5c4c6790fba061c7fa887917312db601e82710cc2180412f85d513ce17b47828649178a2f340f58291048209346b885c090832d8c03282d305960b44300825f05062db4047808301be00f403c87dd0dd2061c4208bbb0c9237a45df8bbd087236445d181ad0f960a6c14c8bb5176206d40388ece90832d8c5b680df04be35241fc8bb7087621025b1c277027619e45ad887917122b0602a812c90f319dc33c88791fc617445604b5b84e619945a8c19306692d3e1f98b030bb21df43b883da968b3e246a44b1d80ba04b2581c3f317e92bc66868d0e95c319dc33a8ae1163625f42e88b0c925319dc16986011afe36040458df0827704ec0af892894cb25cc2628978925304ec08381091756)) (q (ReplayFast.packedGroup 6 0x2d9c44487df045e049e2d481268fbf00d40168027003e22244fb828701fe00cc06a811308da045c2348bfb07de2ff46078a3b0b3a16c460683310fbe36c460a4a3b846a1e7c31c49f7804e00b46008297051630247778c04931f1b1c4c7846d0aa1236e36486670bd51f5e6ae88408e8f1a7411485b685330a6424d85a5147d013e2168437086630446068c0f01221f62004c1ab00ce08ec00489f70dd21bb43b18713026e04c4249800d002a236c60b804f181a10a43eb88a70b3a1d1a4fbc23b00f100260d580670476000c0048005008204c45ff871d1a3e3c143b6859d0fae30342d88c1711b710b414d8d2a903b08f4559475381aa0a8c0128928878727dc1df41059a0a1cf206ac0d51822041421583c283eb124c655410581aa304411d81051802068c0d981b1036a07d45fd423b81ce1ac20facc0917fa3b1c14b82f316ad03560828c01019a07d45f5823b03ea2fac0668c910e0a381c06a88d512f503560fa8beb019a0204011801f0e0a324470380d501a230bc4a2897a83eb04146008241036606c40da8bfb17fa302417981f50ea632c400386ef00f90dee374807e869b17a46f583ee866f039435841f7851e2d0a0fac1b3036220745fd41058366197c082416d90563022082cbfb17d606d460481b7182a06c45fe837b01b207d4117822d02da16741788c171a2e10e414d871b020a1d543d580e5069907d60da81b103ee07d419b437b8cbe2fac0d180cd01b22d9c0db8245048e30545ff8c07180a403c77c830305f60bc41828bfb03620dec77a8bfd1d8e0b741388d1713ce1c543908f4f02ee303c27088da82db28ec6068b5f01b208b40a08bfb02da126c1e1c1b7182905b606c822d02822fec178822f0b3a068c09b871d19621db4377816d17d601f400483c296bf03641178a3b181a08b4178859d0346304c0a08bfb093204dc38e8cb10eda1bbc1e18fff078a0024605842900fa30446488bea869b0d346024b5b89360f125abc0850db92d460088c03078e16747844b459846021c6014b438c7e0b1a082c105010a068c06c870289db0bc411642958f96001c7d441df80e6009406d8ecf05560a846018c01180a021c0f584ed01ca077c7b3422381ce2d020dfc0f9180905560df814a82470bc4035842901ce0a5437486ed0ec6344c0aa812317f6088c60082fd1e1230245958c02844709042d1822282470a54374876302aa0c0c600824102450a560738c8100fe31ec602824117fe30040f68cf706060a545fd4155885216741e2815517f62cbe24c816b18250a56073829f004a01c421482f105fa0c1417d822f181216740d58e2318160a545ff8c7b0dd21d8c38987d7002a04c214ac1ab16ce21bc02f821101fe09c414a8c02965706ac4534b2181f23642237c071061619cc6b0811308c611ba581c42707060f6a319c2ad0c651d5e6568387181513b601285a11b3e305a251c59d094630441528c03053e30141568c1700ce0a1c77d87ab09da18fc30d44ed81b21adc35c8c150ace153a251c2a51806021c14f8c05055a305c033828701b203a421686410e121c043ab87210c2e186c2ec86b70d72303c60a855109c213e45fe8ec702ed089e60b8641085a03a42ce82870926128c5fd80670356004c60082a50b56300c77d87ab0c2e186c2ec86b9181e30542768ecc802706ac03382f314ba34ac699872d0026089a52ec00d001e371a251c3c9094513b61e482490ffe305c249859d010e0a1c06784ad0a6e13e45fd8bfd00ce06945708c0509da11341f48c110baa19040748f1e89db167427c8bfd15c23014276828716ce29744e28c1095c30a1c14f82a1180230240f582f3147d297607489c6947f089c6888f4c941719046b547ff982e033c2168437087210cc6088c0d182a303c1e4849f18261ffc2c089e71dbe14dc22947ff893e245c65a8f990a6e15046d18a0b0c261ffc59042b988660ae2517c3751b550a46144829093771d8c4158c7d18ea30342ce83c4933712b460a498f83861b1c2f48def0aa1261e603872517fd256e00a801702663444110476b8ed21dac6588d050266004c110423b8e0a08ec5ff492980da03d406d48a7810e0a4c695488582aa301a43fc393195521e6685807e90df3584761486781e63b745f582430082212e0738076908303a43218442846f098411b82c490570bf4603481d9a2e2ff240bc0871f4d03de07b870482db05b460347f381d20a6411e85c68f9b0ffc47446ff804a377a30ac5ff0c9d0f3627c8cb483bf02e42d0823f1a5a1ccc3ab83cd0bb2077c60743cd8c7e168411f80250516375c30a842d08721adc6088c1503860f3400381eb18060a9c5958beb102e01dc11286f105e21d1469b8370879b18fc2d0823f05160f34110872d0e860cec16346ab810e0214601832b17f9077e11f81a30186077c21d8edd00e618fc2d0823f05163b3c60181eb1a5a0f343998d1304c21d5c3748bff0c2e175448b83ff1816389c3828bea83bf18fc2d080c303460a2c6088637181a01cc1c786ab0dfe30240ef8ecf180634b439987850eae1fcc30b83f10f991bfe0d781a7182a13e45fe46ab871e18fc65b83ef07e217542208dd70f561e0a0efcc110c6e303430482b30ca618fc14586ff17fa06940d48bfb182a12b4610815502ae077c3558c131d0a2cbc4cd46ff8b42030c27c8c150656) (ReplayFast.packedGroup 6 0x30140f5829902fa30041798c090a66305424d802d004e036c19b81a5024e0214033834f0e121eb4380872101fe00d42a886b70a6a13842718c0f0bd20fba2a8ca2d0bd228ea299c02d004e036c01a801f00663d74299888920de263c19a434f910a2fec0be8c0105320bcc6048c0503d603dc60b8171026a303401a801f004e00b406a8435085e036c60a8c0f1eba17a415bc88906690a661258c04852b305460986c71ded092e0f58337049604d46068027005a035415b41eb866e03dc60b817d180222140b885af17f6069409a8c0d024e03fc01a80d5055e0aa46048c0305e61c9c1258177086a10bc21484e1182a303c60883ef0c5e15442a684691a7103de0be8c01110a2fec0d28085026a303409385a5086e0a540f58c05066e03dc1a78beb05e6185c60441eb852a04d4606817d180216944428bfb034a03fc06a829d0542300c60481eb15c20bcc14c849309321f841a78c1518261cac11d872118223f2c0bb4295804e00b406a85e7026a303421b817d180222145fd81a5010a019c09387071a0a16a4602823f01ee3d8c14a8bea8b5322145fd817d18020d3c60382f3181204d46068437034a049c04280670e121db438387ab0e021c842d485a501fe00d406a837506e21adc30d861d02ee18ec2ea84e11fce2fac82e8c1107de35bc607434f826a0d3c60645a9826a303421b888517f60694042812701fe0bc43ef86dc82fb00cc0be85a9066e3f4c60245a982fa16a40198b09049516a609a8c0d004e00b406a84370852305c60882ad1c5505f6019817d0556149e415822c869f10dc125c88517f602140d280ff024e1b720becc0902e204d46068885004e00b406a817d055a092c15bc4291dba036a125c885026a05c40be82ad0fbe16a45fd81a5010a3034033812701fe00d400f8027005a00cc06a8b670e0e031c3aa8cb104962b6c7a68c1509260d3c35b855108da292c116417d8b5e20942da866d023104d632f8beb056e167409a888517f6049c013802d02fa30041798c090a4e02e40d28bfd06563bbc6018c0503d608f443c82208a4f05f4600865f17d6090401a802d004e007c4428bfb026a0bcc6048127056e1674293865f17d6185c06a8613180a22243ec8c110476205c601832b023211a46554613910a2fec32f8beb056e167409380ff006a0cdc11e89db1962184a30bc2a1054e30146018337047a205a0bec13505e200cc6a08c23045a301460182ab066e05f460445278d62185c09a82f1005a00cc06a8527019e091c1208c050e5b35ec6004527845a149a30bc617017a01fa30bc03501fe030c4428bfb0dd21c4c309c1f5026516ae4428bfb004e00b406a8de101fa30246bd82f318010d2e6ef834a8a5f010c11d813b0882303c1f887d08a4f090460042358656300a09ac65f17d604d411a8c04826b00d4655813519621bbc1ebc33719010d2e0ef8c16826b22145fd80ff092604d211ac88517f603fc11a82a3053e0a8414e8c171802302460185a10e7a341438d8e108633344439e4235804e00b406a80f901b505f6043888517f6049c07f803301aa06ac0be8c05046a300414f82b90dba013c60b85b1045d0ae614f824b806613b211ac88517f60bcc0f5817d180a06ac0438067024e03fc01a802d046a1ce43a88d2b049e0d3c3098c1705461d4c5f5821993ee1cc20bec88517f606ac0438067024e03fc01a821917fa092c60782b918020bcc11a87511a560d2c1a7842708620dcc35b8c11182a37a40be8c8e85732d9c10c8bfd022a045c2d982b7806a32b2125c21917fa045c08a803516ce092c60085b31959092e10c8bfd110a2fec0d5808700ce049c07f803503d60bcc11a87390ea234ac127824b06960d3c2ea82b7079a33fc60a872f0a5e32c416042359a3e1cb409c8db30e7908664428bfb03560d1412480ff0e7605dc2708235180208646078cb50baa08fc18c421981fe22145fd81ab0e7605dc093808709c208d460082f30a4e30540f58067006a08641e884931a663d341eb8d3c8433167415c8219182d08d60438127110a2fec0d58067049205c452b80c719623bec3d58035006608d460b8b570b3a16ac7668c0f0c7e176430b4b57910a2fec0d5812701fe00d401983d109262d0e6998b0985e208c211ac2ad0b6208d252bc885006a00cc5848ed70b620b9c52b83d09613305c21c8433182a303c5848ecd0cde32e239dc88517f606ac124808700ce049c01a87230e321bb468f80c70e4e300439d8b43192632346058e2717d52d0e15680350ffe32aa39dc88517f600d4013802d0066035406d82350b62305c2168edc846b08d41e882f109263d32393c7270eaa1cec391872d03d60bcc815821f056e369207bc3370b4a3e8c5ff863701ee304251fc0d503bd27de06a823f048230144948bea8fbf009c01680d50bcf037406d45b38b5616cc3394127850e00cc4fb822d147e305c2f38c0d0fbe27dc06280ff01aa2d9c17882e7168616742d4862b024e2734089846d17f6154460a8adb0e3a1db45ad4b4393ee0a1c559c033045d28fe4fb8287006608b414d8ab31811179e4fb8a3f02da0b9c3ef89f7006a2d9c14d8293182e300c2d885e7139a0f42559c82b13ed28fe4fb8287006608b23efc9f7050e00cc3ef822c94773d3c60747df93ee1f7c60b829b02d91f7e0168287004e27dc01a801f0066))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc4bf412780e203540934131851207aa037c06f1809048e1ff844e81af10ec0af813b0706212c30586e90ede0f6a037c65f17d60094037859d047e01bc01280d50b42168c60b8c0d01770a8c49c406f8cbe2fac098807118020904416813100e601c40378e090176035c34e831706ea1a7403980711c1201bc18b85b9181a197c5f581231c1a304206bcc07026202ec03980710b72035c06a8a2f06ea0dc479e82dc8177197c5f580711802090403780bb18120a5c0b64131804a197c5f580d5026209043964131804a197c5f580d5049630046c080db180604c4130c8791a59092e01280d51af508fe11f8c0083f307e4117423b8cbe2012100c99b17f507ae13082c4826f0a8c494402f81aa04dc14f81eb005d04de5b38c0504760f4424984ad04022fec1eb86e90e2608c411782f1055604dc0d58c08847708ec01b837f070e0e3c6058c0f084e3c245198c03182e19045a7423f81aa35ec0f5d00b01fa3044004cc0705e20c0c17e8bfb001230220bec02701aa124c24c8bfb061a052a0bbc23d066e36120b6cbfb03561fba09cc57b0b3102ee0128337180a08ec60880d500ea04c43ec8c0d17f605f45fd8025066e301411d8c1101aa01d409887d9181a02f405c80bb1a3201c460089f70b46256c3b583c082632fac4428bfb066e301414f8c010542302417982410546305c2d0829d180634b468986e90e5e32c405c8131000a01f209ace331815049e01280da820b03540388b0518061bc43a286e90f6e019401280db1af60ab41558c05182e302419b82470c7e10cc71d81f70692186207bc2a31a31009e5b38035026a303407b8bfd022a045c0138437086a10bc2148c17182a303c60884f907de179433986c1191d009e09a8c0d02da30040168027020a305c0bb8c1510a23014093865f17d6168c5a44127820a305c0b68c0102ee3054013802d0cbe21445f5823d180904160828177182a009c0938c05005a3baa093c135181a05b46008177182a0414013802d0cbe38b45f587f318210416125816d180204d4606888517f6049c0f581050532305c2d2801318120a841538c05180608fc31b8d2d18221ccc3b68ef3093a303c6458c0a820b092c0b68c0102ee305409a8c0d110a2fec07f80b904760cdc6088c050b560a8c14e8139182e300c38d85a502090a66125816d180222145fd812701fe0abc1548c09180606ac1798d8a83d7092c0b68c0102ee305407b8bfd110a2fec09380ff09f2303c04481eb0532305c1578c09035635d214cc1eb01ee2ff40bb8c1509f2303c270824b02da300409a8c0d110a2fec09385a50026360c60485d9054e300a0f5c24b02ee30544428bfb01fe02e411d8337182230142d582a3053a04e460b8c030e2a1dc40f5424b826a30344428bfb02fb2cbc603416d82ee305409a8c0d110a2fec033812701aa05b415282ab053e0ab46018c09180a305c04381ab066e1c243ba81eb02fa124c24c854b0aca304a0bec17d0b3a22145fd806702da0a7c6028337024e0a946018087055630240d58d2b1a5204d41e28c0c83d703dc5fe8135181a138427c87e9181d05f60b682a51806021c093829f180a0cdc4428bfb00ce0aac60481ab0e121dd41568c1702ee305407b8bfd026a30340be84930932304c2b28d53194a303c27087e882fb05b414f8c05066e22145fd82ab181206ac1528c03010e049c07f8033168505b60be8135181a22145fd80ff00662acc2ce83c50ed232c411682f1058205b20bec6b1110a2fec249817d0fbe049c07f803303d61c0c0d58c090066149a0f5c177182a03dc5fe803501aa02240018c0f00f213e41f386f30a960fc43c28553087d05f60bb8c15004e00b47168c1082ef00cc0bb8c0102fa0aac2768177180205f4155888517f606b409a8c0d093603dc5fe812701fe1f7c6998087046905f66048135181a03fc4428bfb02fa2b6c38e876d1a3e05dc60081ad0936019c09381eb1a66229c5a841eb866e301414f87de82fb05dc60082b9180a0cdc178888517f606b409a851d01ee2ff408b8033046208b47d984a282ef22145fd817705e6092c604417782ee301409a8c0d02fa305c2d281eb110a2fec0d6849b024e03fc3ef8a5d1a65092e0bb8c05026a30340be8c170b4a07ac07b8bfd110a2fec09380ff004e00b406a832b1806021c2f381ad093634720f5c135181a22145fd80ff053a0a846018c0905e60c6456d417d82ee30144428bfb035a04d4606849b024e03fc15187df1a3a03dc5fe803503d505de3588337110a2fec0d68135181a126c07b8bfd024e00d411e81770b4a305c0be81eb810e02246018c0f0bd2060c1f7417d910a2fec09381ad026a303424d80ff1a3905de71e8c1f078d03de09a8c0d110a2fec0938085056e301419b80f7182a10d452d40f78496302401682b7004e0a640be888502e216bc09a8c0d01ee10bc60784f10b7503de07b8c1704963024363802d056e30140f5802701aa0cdc06d888517f60694042817100ce049c07f8035003e1c04390888902ee0464270846914d5092e15b8c0502fa30044428bfb05e6092a15bc0f7182e05f4600888517f606940428135181a049c07f8027005a035415187df01b603f46088429180e296c36e8c1505e20bcc5178c08853305c401a801f004e00b415b8135181a22145fd8b6701aa05c42d780f7182e) (q (ReplayFast.packedGroup 6 0x13c6088c17085216c460640038006009c60080051056197c5f58cf900110016002806f0dd21cd44428bfb034a2ff400180271802004c602832b1806261c0f48290800b000c0138c010d5622145fd800701ba197c5f5806519f6001402086dd17fe0bc400740278cbe2fac0138bff03ce001c06e800300f601cc3748d13043e1cd40098c050522300c110888517f61aac1958069034a2ff2013c003004e0ddc60340278026301403d8003110a2fec003865f17d61aac08281a5035a2ff460a8edd00de1ba43798d130f0a009c60687f3182e36ac1788cff0469009e003888517f63b740d68c15034a2ff403d80cb0192197c5f5802716ce13dc0938c0b0c8614ba093c05f070e00e40f28caf044212ac2ce8db4820b01ec00380dd0cbe2fac03287cb06f501ee00380cf019227da001c007000606fa004c24517fd000e004865f17d6000c121823d024e2ffc0f68c008007001c06e865f17d622145fd8c090356000c7cd8c008007002432f8beb000601045ff800f83da001c067822c800722145fd8c090356197c5f58065000e037467d8009181222145fd8007019e021c001800f180601ec5ff81ef024e04143748d130262403c600413185e6087a093c007019e197c5f5823d045a3002082c00701ba197c03b8bea80f700244428bfb1812197c5f5824300f63004179882280f72d14004cc0900f60024600400d8aca354a004c009001a000c178888517f606ac00380dd0cbe2fac7838078801322145fd81ab000e037432f8beb00ca1f2c37481270012041409d8c04824f3b740034105910a2fec0d5865f17d6001c06e80cb0192009c5b38009180a301c17d830501ae2ffc02082431681035e0f6886e8013197c0048bea80f722145fd8c090356001c06e865f17d609047cd40738cbe2fac120806f800e037411d401381f2001e03d8c0d0cbe2fac0378105180208f4098800717f606ac60480d5034a2ff40468073035a30546ef8c17002630443208ecf1806057c1458337026a1ba43788d130e8a34b416282370b3a097c5ff8cf507a1001e0af80131822049c03d8c0d00e601bc0828c010516197c5f5823d004e03540a582f1026a1ba46898cff043e089460180070b3a023c6108db501b6303c60582a901ae305a09ac15f0026304403d8c0d0cbe2fac0378105180208f401d813482bf057c6048131024e01ec60680730cbe2fac0378105180208f406a817717f606940d68bfd182a02341a5417780263044093807b181a0414600806f0cbe2fac25284ad182630542aa81770efe21020afc13100f630340d581af040104c6093807b181a01bc0828c010516197c5f5823d066e04c460580431682169c044859d1d26303a098c07b181a0e1c0988c03011e004c608807b181a01cc03780d5195a3b3c06d8cab18120aa4113413180263044093807b181a01bc0828c010516197c5f5823d066e019404388171a56167437687570077010c4254013824e01ec606807300de0414600828b0cbe2fac11e833700ca0354009802501b60aa46018087007634ac40b86ed0b3a389c3ab403b802601ec606807301aa009406d82af0075004e0098c0f0112305c03d8c0d024e01bc0828c010516197c5f5823d066e019406a863f0b42077c604803b13f638ec65183470e7e07da01dcc0901aa06ac0d78bfb182a37542568c9d0ace1d3c2a7401380f63034749859d020a035403d8c0d00e6348403782b3182e04c41588c09071e02440938c0105160cdc0138b671b420f2c249801317f612a42568f010da200e401d8131181201ec6068da1024e01bc19b810518020a2c249801317f612b460a86b9035e197c5f5823d00ca20c467d413180f63034093865f17d601bc0828c01047a28fa093c07b181a01cc037810518020a2c32f8beb047a0cdc06a888502da30247678c03024e04c460b8c931816010c03b86e91a261684696413181aa01ec6068073024e305c2198c0f1a4201bc0828c0105160cdc32f8beb047a22140b68c091d9e1ffc6d04127824e3054037810518020a2c19b865f17d608f4442816d181201ec60680730dfd049e037810518020a2c19b865f17d608f4442816d181201ec606807301aa10e42188c17181e0abc690407b824e030c442807a824f041460085a30cbe2fac037823d05160cdc36a407b824e30441de806f020a3004145865f17d608f419b80d517f6301c03d859d0262305c01286d5086a30542b38b2f02be30243638ddf0a9e05ac7ce8fb482bf08f417989910e5e344c65886e90582001440e41318cbe2fac037810518020a2c11e83370b8d01ee037810518020a2c32f8beb047a0cdc0328131182e169421b886100f504c60938c1100de0414600865f17d608f419b80d50b4604c41308c028263217c4cb412780de0414600828b0cbe2fac11e83370852316a082c127055a305c037810518221904159865f17d6194c1238980820b049c1528c03055a305c03783370cbe2fac123863f020a2ffc39b81310baa17643a18c0f0dda1f3409dce27181504160378127055a305c31f865f17d6091c152828700e20cdc01381ed020a2d546058e27130204ec378874503ee0b141b9825f00c625246f4413b9302279c749897d0b3e3032082c1ed00de197c5f58247024e0a9460182ad182e0a1c0698071004e303c2ec81051c4e302c02f8039071a) (ReplayFast.packedGroup 6 0x95c49d8363115a0d1c3448535147a182435e87fb0e9a027c0dd82df0b1204c445f89e5110d16261768257013e06ec17482eb0a6a013c2fd880b1426178c45e85c116aa164a04fc2ed0a6a28f42c48363009e095c406880b06e2036c19783330cca0bac174818507ca370c279809f02be14141078237117a178c50945898c5a188c29cc5f3142514d61b182ed04ae17ec3378581065e06ec2f9837114260abc16585ef0a0a14d4328436385da095c406880b05c6206419783630a723ee40af80ef01b514e617685890a7224d43098a130ba6221a309c2ed026222fc2e588868b130bb412b8819101a202c2c4857b0b0217cc5098d7f0a0a085602b82148be722fc2e488868bc7173c44345c19f72057c09c80ef1a9914e633a804f04ae02dc34982e31032201c59a8e6c8a0b095c6cc44eb811e40621dcc0851a950d7e24b834a855703941238d571c4d0a9e533852914890896290851f15ed087663b8c791259068602983b882cf119425a406d82e20d7c283806d0cc2089435a406d82e2068403682a7055e0d7c0f08abb055605a40b381b50bda17d410e820b136a13ac29c8f3a89d71704471421d8d52327c10e866b11c50d7e0b881a100da03cc0da81e306be0a9c1578abb055605a40b384eb0d6617d411285050a9e3c3c4e1820a8a0b13fc33486a90b6e082a275c2a7055e2aec12082a102d203cc2f686670b021aa42268651041501b60b380f3036a178c0f1837900da337c06d85f31dc20244282886b0d6613ac335866f0d09178e07981b500da141c2f145f386a6178e06d8ee10ce219fa112c66d0bc6140a0d0c171044a01b407985f3034219842f18f748c1710b450541a182e201b407982250be614340488013048206842f645f38a1a06d428085030cda17cc15780130d8e22040ed8de6834317ec370815d034117c62c082388bcf32cc1a545e5810e0a2469545d98a22111432a842101de107a2e3c25715751706335866f0b6d107e2108875083d16e622e807b09a613440928387091116d607987048b5716ac51245b1803a31c22d7c8f30b96222a2d6c8f70ba6222a149c0e3052516ae2e58956829314fc0a445a9806a008c09645a792da17445534297995a3e72069c0d305ca0a5a2d2ccc116390a5e34f8d1503890a4e1fa84270e2d055614b8293188d044608881548b3b1a0c33e8a90824b049409580388b0703ec00945598cf220822a8c0e5190114d60788ae287af0f5c3a74533885e3e42297c3f316050c36330830c844b01b411245278852377227bc5b10c65105e2af8416826f024409b44f181be30f2276c2d11839139e01e85c089a3134c62f44a98d36160a251c49516610f1e2fa8ab683d700c41e3419b833607aa0fbc19103ed12762fb8df4886f17d44cc443381e233ca1f7c67909cd0da61b4882887af3de44b343c7803a15621e2c69f13bd0f061c38391091d0ed65758aff0a462be21c6c0ed1c610dee7ab8fb71f610dde0768fd0869f016c673434b834a31b2007c277001d0d261318c6e866f13e41f74319855217a4723430d8cce19bc4914305870e0ed20a8c4d102a233c2181c50d14b10bc63008cec858b372c4a442c1845e3c142bf859485731ecc7d542b78d1e244c7b78f9f055a403a158c503037a153a152ca53024e182421d8f7c853f15e47b787a10b690a766d08d4685331af43ea8644852b410c27e4291843631620e8c1d10ca90a2e28a848884c315bc68d424b94f63fd20e4c579039107e618a8317055607e2122c68d1e51054622e8e71091201741da838702a212da09cc5f70271090e0a28cf500a20b9456c404980920e7437e8098848301043368c1a847f16b46e8423d99b20c9211dcc3f18860bcc61a42378c8e1ad211ac361198a0762113ca190736286a112c0f30cb102f63b286eb077e02f403c422182061c3210fc4311db108666af8a5f065d0806084818483ef042482741eb81da079e02a80b083bf26142e88b14837f188470941978be23d6c141417d87c637ca0bbc589008105b62a481c30e9d057e2fd8257050504ee31086ca826b05041718b388263187c54a41278c02392a082c62301b5014602d805102dd035e17d8229139a21ba06ac0911dd1032e168837c818b1804303844e80e301c406b407b89a639c2039c70f024101be25e8a8280d315d43dd404f8bf6095c2f8404187c637da017c66f0cce0c4a013c42b035e1f2a009c2af1dd9003e07780570166321469840098212065a003c29f03da3c1416c8213121e0e5a002c5f91c49000e001800701f230141468c090512300c1478c1705163004062888517f6001460680090dd226ec249817d09360a52004c00701f23014001828d18120a2c6008867130d0016001828d18120a24601828f182e0a2c600882b18f9000e442800701ba197c5f58003001e001476e842b085a002460a8c17180205b46038b37181100160098c050cbe2fac11e8c0100263014001865f17d600143244013801e000c061888517f6001c06e80cf0192197c5f580d501fa013c6088c170856002460a8c01180e28bc60489f71f35003e00180c3110a2fec00380dd019e032432f8beb05e2003c10c8c00801f001c76e80098012303432f8beb085610b460a8c170b6200ba004c00708523b72002c1ed000e033c32f8beb045e00141238c04800b001c06780d501fa))) (q (q (ReplayFast.packedGroup 6 0x176c29e897a826b1a0417b831d0d3a0d4409a80cb100e1dda405c02503ba036a403c0250bea187c396864e8d6f174435b4805819a15323ffc67908c61f623fec61f0b0228f417647518bea187c32647278e4e1d423fdc72f0c99085613f8215050113063fd85d115de130456f47fb92ea13044b947f38a2628123f7c5ff12411cae2e88ad485ef0bdc4ab85d114451c9e5a5848a8e371a8466a85d114c90bde19c85a683a300942ff844503a20bda383c6b30c9d123e1a7848e8d031a84308435d86ba1a02373c52309861b9a381c33913f11b1623387ee8d6f252c1a1888a8c5b1dac3d544dd8fc62cec0bf90290a3a396433888e713410be62ff8d7885e30ed4290852915d909167438b00846b308c56141d78c5a036a0dfc1bf111502fe17c80bf048a075a0dfc34112ad02fe05f82350bd504ee31085f5037e04ec6cb866b0cce1adc1984235817e13740eb82f10e5502fe26e81d7017e1b3c1cd40bf89ba075c05f8235143e0d04381423583ae137417c835705e21d3c11a83038d8a0d0418146c58b8623ca11ac4dd06ae075c3008c6b11262c043628aef03ba08d2381c0bf05e223b2380c79d18fd1b3e17889488d8b130c38d453d8b962c3217cc53d05f20cf429ec53d03ae137417887408bd7275419f8a2a8a7b1c0c46844dd83ae137412285eb0a7a1cac357c5cd0c351a0634c831d0fe5186e47b8617868228a22f5c53d0c2d0b260678c9a82f305e4164453d83a613760eb88a10e0d0c0e51585c31449075e181835703ae224c1ebc3230ff50f1e4998a2283af0c0c30881d703960d5c449872d03ba076430d865283af078418141c786ae224c0eb83c7038e1b140ec86ca878f0d5c44981d7038e076436742b991de0ae4475439b87360d041a189a2873722c419f8898860717ac1eb83c7154e1c9c500905b0cea0b141818a9d15460e6c29e8aaa87af1c9c1e38aa7155e214c2e18aa907ae18043a043c78d5e19d41e382c50e0504765108af9023a336a1e3c6af0e4e137438188b515aa0ce447e83c70d01137638186af0cea1c9c181872709ba1abc56a88fd0e020ce4340ca19143e0e6c51345e38d02178a275c68109d5186634086188b831a042e0446d8d0211b2235c68108d50d8634083608a731a0429c448d8d0212322dcc6810b710d3e340834e824b1a0409240d38d02034a3fdc6811135090e34082428b071a042c147f38d0222a20e8c68103a108fe340823e81ab1a0406a40d78d02035a2c2c6810b091fbe34089a48fd31a045fb41058d02041211ac68104691f86340886e8fbf1a045aa40f78d0203da009c6810025071634081c48fb31a0452547d58d02370a3e8c6811ca91f1e340906e8f6f1a0464347b38d0226c23d5c68111550b2634082c88f431a0471547998d022d1a0ecc68103b11e36340885087db1a041f647878d02249a1f7c68107dd1dd63408a728cb71a0432d476b8d02275a223c681088d0b9634082e48eaf1a0444447558d02225233dc6810cf51d4e34089448ea31a0453a46598d0219623a6c6811b011d0e3408eea8e7f1a04767473d8d023bba39dc6811afd1cde3408e388e671a0471647318d02377a397c6811bc11cb63408cca81b71a0406d40398d0200e2231c68108c50f1e12b83c68e5723e41a08a2a8e03188451e82570cde199c6f983351aa61b22357c727067223f441d87010c020f5a26ec72b154e1abc26e8da312da1714554472b8e4e1abc38186750e551abe393872d154e1c144298aaf0b861cac55486af07ad1cb60ea87028e573f644a447278e4e2ab455385cf12d91c9e1e18ad50b9e292238dc51f05711c1e3098a350b9a13d2382c2f911a11c0e19c8a108dcb28941a088f28bd72a7c19c8a1a878f37cc35883c68bb717442e1897c89cb1a042fa86210c9a1aac37288db0bd63784333813a87370f541cd84591f0612f46a2878d0f0e1f1c3cc85db12061392380ca2b144a170c51146ff8d02306c0c18e6507c617d4195823f0bde377c22480a11c5111ee12b847b009d1bf646189c08bf317e41958c1a8bf317e41f180410bde16046e746e19cca19b428583e300820cac28046dd95ce26bc58946d58d0211ac5ae80388d7b0d0447546b79aa617aa358c58707cd1aae2fa8ab88d5317fc65046858d02022c560803908c60e8e1d1828a8d070e041ce46819ee620e41a081d3102519863e182128cbf146c35a46498a123a0a323c0b900f119162fd8e671cd918fe3fe8eae8c6f260c58d85c5162518ce337866b0ce216ec48c88248c5718ac482462f8c063a6a0f6c57f03da16521b7c36f19890d8634b89a71c261934327836b1a3108d611a83611c2518761fa87d28c3718542264619811a3b9a153c89d054e294230bc8f10682288a308c6111372184e7f08b108c232c944d58fe08be70edc1d986031f3d178e185814508da11ba27acaad07870ce4514401190d200441e1439589ea0e522e0c69f096e3e7433885388b3b1a042ce4589884e0fd421f8d43013514e622f8610891b049424643a188ee012c1d0446d8ce611ae236846b007114d602281891db5106e216864108850b6e07c837905b50d8e7fa8b1d0b310b7e20d8e30813f2034176880b04ae027c16f866f0cce15ec2c08e6d037617cc5098df30c421b247e38d7f1c423ee216fc09f05da095c51e83c70c5614e204fc2ed115e) (ReplayFast.packedGroup 6 0x15e433b8145000e225c34e80251fda16dc11582e3047205bc0a3c787063a175a0a0c1351f3e15e42c9805f0d3a19dc0a08147042233d40ca4147804a33d402f82e50766196c06b81c31699050609a8f9f0af2164c02f869d074a2fcc09a8f9f14f6009409a86770af2164c7cf805f074a0b9406b800700721d1c6398fc51471001e00381350bfa00940a0850f08aa05240a3806108c6071609284d8828f001c09a85fd028e223c32a81e1199d052600f83af029207e20cac1ed0fb5051e00386a1026a00ac0a081470b5e0d0c4e8894a8293115433b80250b2619b4333848e828f112c2fe8455004a1a741cb88d70af2017c16480db17e6117426781488283050435081350056281418e80ca828304d42fe81d1032a04d400386a10056051c0e281d1023605042fe857f059a15ec333866f05da18fc3a541418bfa15fc166857b0cce19bc0a0831b149e0dd415082d70896210a0e8c135000e1a840158147038a17f43f781d105f20a8c1608ef502ae37fc18841c591ae33d41cb88d700be15e434e85fd0cee00943ed811b05ca08a43f782f90bb211b430f8d3107f9051e0a28146832b00dc01182110329051e35081350056001c18a81c5200617f40a3888f0caa1a7c0f88ef5028107160e281478d3e17f42228e73028e158c73d8cad1926398218ac8d719ea235c2fe83150caa34c43a8839700be15e433b80250236196c71785d8862b15e416485fd004a11142258e730236036c1e483c4862719dc2bd8a168387070c2a642cd845e28cc3c542c98d3a189c11585b684df04f42da89ed02dd092e42d890a838b17f442141478bfa39cc14b84b71f0e0e1c08d411d8d3e051a08dc5fd1f0e376c2ca4007800e1a841ad8134823310cc32940a595a225b2017c5fd0cee197a003c02f000e1a8409a802b0bfa0c74065811d023204f405281f90236017c18a411b88aa00942c9866d0afe1232052c5fd063a032c0528cf503e2046c6ed8f8682370c742fe86670afe046a052c31d0bfa1654052866f0cce046e08d81dd06f2293208cc31d0bfa19dc0e281191f0e16542de82a6823319bc08c41c58bfa0c7406581c50b3606542d2805302dd071612582a6823b04d42fe8007063a032c08e86a109be055c0e241f9804a166c2ca83af0fa1071618e85fd0cee07140f881410cce120c7c341c58cee166c2ca847f0cde199c0fc411d863a11bc028c66f00a1046e189822f059a0df208cc667028101460f88594805f1a8409a802b005e0eb418b8359063a0e940128051027a178c01c40518d4204d40158007038a17f41d4802f075a0c5c1ac831d148600941d282e5109a0b2477c80510cd20c6c1a281b5121a3f54183826e80a30c5c18e86a1026a00ac00381c50bfa0ea401783ad02360b244268a4319d21fac3da87e50f1200941d282e5023a11f40308039023201440d888491faa03b4282447d9dea3a3a08ec43b07fe10446f484fd0ab604721acc317063a009409a802f074a0eb417286a1038a17f41d48007005616543a990030cda04f408d811900a3009416481b110923f54028411b8d4221345218ce90fca1e241cc811b08fa22da18bc025026a00bc1d283ad05ca001c0e286a10bfa0ea426f802b0b060c5c317813d007208340f683590592333c4ee897512e6222c37189568c5f17f401282e50b060a9c2fe83a904962bd40308025059208bc18881b503c60c1c73682d3158d160e33b80250b2a1d4c3368667027a07e21accc9119323a3a18bc135005e0eb406583159a9e3aa2153c5b502dd032e0128a53024e160c0654141862e0a9c18a402f800e04d42fe85930cce19bc33686a1005619dc012802f0fa204f40fc831d140900be00381c5026a17f44fe86a10752137c015820f005e0bb2028c307158d00be4fe85fd0b2615fc012831d00a20504317802f06b20de41838e8e8c5f2984782837c8753009422a83a90c5e164c2bf8124852f15f414b45e3841a0bb208ec11d15b911be53181ed140d071600381350d4207141adc02b14090c1e22480da83e70d0451041c583e60eb41d2831d028a17f401282e5038a281c153c1ed14c107ce18e85fd13fa164c0f9866f14c5001e3508135005617f41cb88d7000e0a9c17fc05f0af21a74012835b00be15e434e8677004a231c1d98e7309be0e1c7b785b511821fdc2f182fb02dd0a9e09a839711ae017c1d280250d3a15e400387db045200e417286a10752137c2da88c1022e19dc4f6846d08de05bc17e833082b30a9c1a088fa800f1a7409a8579072e235c02f85fd0cee00940a2800708aa11742698b4d0cb60b9448e81c301ad001e3508135000e0e5c46b805f0bfa19dc1d98e73123d001e012839711ae017c1d282e50cee15e432d8007005617f406b8a170a720bfc3a38627036a0562038c5790d3a19dc0128a17047201c47b740d7828a1a7473780d70635001e1cb88d700be15e434e85fd004a001c183835b88aa1f6c11487fe860f0d6c1cb88d700be1a742fe83b31ce60e1c7b788c1060e0bec06581f086b70e5c46b805f0af21a741d287db04520844069c12708221f0a003c0d311ae0c7434e8025072e017c3f48d1b1d1e049c16a800681a70e5c46b805f074a0094172831d028a39bc069835b1015176e01285da826b04d417b45db8c0214f639d865486071a8418142658ba2172c1328a6885ef)) (q (ReplayFast.packedGroup 6 0x16ca105c4e90da907e637f85f90dc1003e599800e82bf095c537888c814707e403480a309061a840fc8069004a3ee412b826f05a20b3c011820b0b022a5426e81d70ed6060419940a38bf63ee40af80a301161dac0bc444b84ae09bc262844b003e008c32484dd0cde178473644dd87ce013a23eca530c3e257a0bcc25702f20cca132c609148107e6003848303f21a84034858108f907e6241826503f2170c26e45018e5a1dac1be44e9811a024428044dd92a20cfc4af41478eea051a26cc46f09d51236071858886eb134c1ba43af88ba134c2464317875e0e9c18b437588ba13440a28cad052e0e9c1ba44d78c422aea09dc3570275065e12b8196898b09bc02c815e898706f406d44c18d361f1a247c16f0366052a241d00300d111fe28384fe88fb08d4308446f819a152a236cb350c1e12d210ec057043911ae4988911097e246a223c447194d117e183865488af17b435885ee889709bc02a815e876f00c41db86de886f10dc43843e580720f9411f44378cda19fa20dc32f03760dc21fec5151b590fbe6c4827e87c321b4439887d097e21ea1e2c3e11bed0e4e1c984b6876b0f240ef43a98b020de656586c500710dd624486b30b3108d630f8437046a279a1a4c5fd0afe166214cc60d05310d0e1a4834286d3088c5a080df18550d6e1ad85a10b4631a21adcc4f0b3e31621acc05d076d099e61f8c2704ce311a179c2f118c230e41798c5686ab33dc67c837c85e30bc41da82251615000e01f803d00050d267f79079164d0d0e58b8b22862f1f441728f38862b3afc2c287d88627137c62a4283811e022c14143118a3235f2185c4d308ba0a2a17fc60513b10bf62a380da852f15e414b42f785ee18da17dc0e30a690bb6074841a85b7037c1a442d7888a1aa2166c2a105b50b2605f8b14814b15f40524111861204420a8c69102a10b06147860a857303641b442a583522e3a14fc8930fa909be2fd8d8e8497224c5a942438bee28e211cc9c913a908ae44987aa8453092c26284c3120d087613b8eaa842306040f985010ce22b120f9c1810a0507c639d82710375077e3328632838f3e1c33684ba838b0dac662411988b23c7206bcabd0f4101a603480d700d216ac08c8069038a145c0f8411980d2035c03481df042216ac45b80690d4207cc01587c30a1a071c54385cb00d204644bf89770aee25ba0e3c339038e2aa20e2c0690389077e03481de8423144c3e181f380d20bda0f8c7c305ed077e2d581c5868216ba08cc00712d2172c545406980d204640a085170cf21a847d28e910c210466502802500d205040ef860500c215e422a8d9508c6071408c81ed112e0d042d641ed9a36049a09ac1351499077e03481410d4218443008c6b140a049c2df8d1a828325241cd41198af21efa069c277023101ee07881b880e3049403d406980d2225c0a08069112e01c42e9834103a6222a038c34103a623da034c07100d21a8401287b306b501c60388069072e19dc0938fa501a6135a08dc1f311dd01c603488d7072e017c35080250f6600ac2bc85fd0cee1ad453d8d4f03e233d465e832f02360d5440f4069817e1a8430881ed0982001c0f680710c0201a458a8aef1512077c55383470fea14742948afb067a200447841df804a294c09386090c4e1b9c58081cf0f4101a62e8897303be07b40388211000e17444b486010b3a1a8c3f18b3b140a01a410e902909ba18241788fd90036193a034caa112122aac22b8068842308a403841ed817e077c0f682110e36288c1a081d511e108462e8871b12ae0d040ea888a83db01c43508611042208a40f685a68453009452981270c4e072c3d042118d42184433e80070ba2255c4b4897312fe33a42ba87e306821eec59d888b08b225dc4d68ee512f2147415290290b4d01c603885d1078d01c6038895683f3253c19f895c83db1cac27440a5874a2042003c0a5112e001c012835d0281070e2bc8f6f070e1f6a052c0070386029209ac0f1050102960128007026a1ecc05285aa838700941ae419d80721f4422f411d88d20472052c339014906561b686291ea905661d381ec8293150470d414788d613f2038c33f1295001e0388007112e07840a0c33903f101c6003807101af1a847f489810b962c62038c1350af200940a0860500c2164c038845503d901c6350807109be050409a857919a2083c30285930d3a19dc06b83a5070e0bfc7b785b51b5e070c0ce8d7c81af1a84038884d026a15e40a086050b2633441078007112e018434e8677004a0ecc172846d0fb232240ac8341057101c60a28141026a15e4668820f0c0a164c030869d000e19dc01280710b820f2401c82e501ae0c4c13782fd18e6270a038c1350af2050466886050b260b8c0384141829204d400381410bee051c0ca41f992da174c55641c385f60c2c0b7419599ea070a0a3c007028204d42bc85f7028e270c6398194828f05240a081350af2001c2fb822b0c6a3fb40128135000e225c33b82e30472051c12141ed8af20ebc3ff41d189be05ba0a4c1350b2e05042fb869d000e05240e183871fda3dbc1158634829304d42cb81410bee1a740038149070e0a7a0e1c5790d3a1f6c655822b1065052609a85970af219dc0128a17029217cc17283ee829304d40a085f7000e052463986350456065617188ce829304d42cb805d00a6) (ReplayFast.packedGroup 6 0x1cdc61380f317e203e462487d30a061be21e1c0fb18a603e462480cd019e1cdc61380f317e210ac1c283f50786187437c86f51a521dbc579851f07b10f0e07d8c5307ea0374067825f04d6098c61f8c471c8e17541ed87730ede1bb43bd84e70576110201dc0fb18a6315c215803b189e03b461380f301f22fc4624803d01d631441fa8027091a0ad47b040eb81e62fc401e80f9189203ac07d8c5308560374070843f1ec21df44fa86f70fa6097c13183c281c303e462480f317e203ec629842b07e20fe427a8c4d188e0e241f485d501c20bb439c40e184c60a24035824d1d6e079461f87df0a0603840d481ad1876043c61b45038dda111a27ac3f107f229c41c48c4c897331441fa84b9087d03ae62c80eb01f2312225cc2ed0efd12862708f5885db1bb427840eb81f6314c176877f0dda03cc1da403b81f6314c62b842b09ea140c628838f0942309c07580ef17e23124147828909723164623877f14e21bb4053840b063231344fa803a8943315c27a85130a06314406080fb18a610ac06e84f10dd21bcc3d18785087e0fc41fc8cb709423132281c0fb18a610ac281877f0a0b1bb42828c4901de03d41da8c268a0b141461384470a2703cc5f8450581d615445f8450381f6314c06e843f07ea309c0778841189113d61a884c581da309a25cc0fb1082314a1a8c0fb18a6315c21580dd01060d4461b8067035a1f2c384877b0f5a10fc1f883f907ea31346288cb70943138429884931c650d4607d8c5318ae10ac06e80cf019203cc5908bf1189200f41a887d700ed0d461a88bf0804f2fc401e80651892020c07d8c53085603741fa848d087e098c3bd8c470772009c61d832b1895116e6d08c50888f091c27343e59f8e30ea1eac52d008e097c1318c3f07870c6462343b589e22fc21bec24716810d562508c3686a3091c624431d860e38a20bfc17f0c890bd61ab82d1024e294c3b58a5f01e2141216cc2510501060e0c183e485ab1a1c3e441e18ae2144c0f08a04852301a449a420789f20f9a102c0871bd9067618e819d05c62b24497835106fa0b540d8850083330664103419d9d52096c681831d06a206720ccc199040a1de44d9419d86fa077416c4199932a08144f841979c52111c402415180620ed41bc413982722c9434080690c2e23dc0a88a2882f319dc0ce41519172200a09cc597164e05e4583815102722c4430b88f7032e08fc69d87f90f12066456b894715ca24f427a41998c2e23dc33a82c4832f409c27a41798c36076c27a41519452200c2cb8b27032e2a341a38aad14520d14432834111ee0a441998151163e27ac0cc817882a3165c5938197151a28a41a088f7068a0a44199817f15fa05c433a813916220b1456b82e10d1215d41ea82f5047e0d5422c8ae50a2e05421aac7cf0e010bd622d85291c010a4633a81391622165c5938197151a0d1c5568a29068223dc1628ad7068a260410482e10d12092412b8b1f052224f457242918aea3b8c3dc87c10db6390422c83d30dfa2bf20cbc31f09e904e62cc81390d260f0c556850319d504e65468139056613d451482e10b32165c593902706fa0784793823f068a2c1c58c85230b3a0bd209cca291006166454684f51e4e2c642cb813906aa26042cf821b032e12e46244197a04e2a342cc85890b42316209cc605151a16642cb8f9f1632167c020863118ba402c1488980808318142bd88b904ae04e40cb80410989168610d8b1885eb1a2417a89f319c5167e30485c70685167610d89808b330c8c27a42ad8af21a3c3ed900f055a32ac489459794520ce447f8aac89db3cdc80b82b6847f287419c8aa103a61af2109c5f504ae0b442768505042a388401b805705d232fc11f82131ed5162630289131c663cda235c5fd0bba11ac1f344ab841e083401c4003800601e2235c5890bfa12ac2ca84ab0b2d08a6114846a895717f42ee84aa8b2f17f42ee8f8700be1d522c4c4f30f85161e3398caf022a1f7a2c2c0ed037112ae2bd83e8878b01ac044842f1a550abe59f8a97043626320ddce6d0cde013a055c67703f215ec2e38257142a0f141158757055e39b40dd80ab166a1b0a253c4ab094e32ba2c1c57713523f6a03dc05700f63b147ba40e181c217922bbc42707e61fc22b6c7130ec6126c21a856d1f85100620089c485bb036406682dc8ab709a45408e8e8a8f313c21a8c568a7b3c24530832e8a6b18142bf820d0b31118e3368d9508c5146621e8ad2861b0c346da8592875b164c2ca805f0a710e96164852115f50b961d283ad05c9140e17183511ac5108e6d08e33084507fe0ff848888fb075c76544618c0e0dbc0ca83070a790c0e7108ff485ef036431c4235937201a4350858b05ee160411a420b8a1a2784105409f83a6027a0bcc1790a0900de01b9056813f1abc04f80690ffa0c0a055c2570835027e0348025013e162c35b868105a2095c28283c51d7602ac316433d86ae057a0fcc3e3009e11ec33681f88427095c7248ebb0ed5027e2c582130672084c0348373067a027a109c461068217444aa85d10b8601a405186a112c611f4109446180d2028c2e185cd0ba2221c19f889108c21ff446f446188c2187c529821288c32294168812700f61412051c0a31409047601a811c87fb19e41fe43c58b0e0f121d1c461074501be037884c859f0154342426f8cf2)))) (q (q (ReplayFast.packedGroup 6 0x66e20a83ff184e026c628419181ba313c03889010712314404d819b184d06362268c52810301740138080823703746278071020e04246608c371876046c249834b196209ac094c6ef146213c46298415184d046e0388acf023633043018107186e042408680dd189e04a462a84df0d4e1a3411f849b18ae152471a8c1b0f9a210c1a1863118b104a624c823e8237042c0388bc10235037602e8071178235cc06e8b1d0216324c08dc579159627b4347884d06250376038805d1ae60e1c1d986031782321204cc10903220d8a038c0710252046a038c18d189e085c1c3848709020264629802917e2039c06e8c55029a30dc5e0855518ae32b465583cb0926088c61d834b19621bbc2788c7b184e30fc04584a700e1088e02e808d021219ea10bc02917e2026462980dd18aa0634627814d186e11c4626832116b21ba438981a901f2124c10b41a996b21bcc3c286ef0f2a131c2bb849308b500a60138028831b05340d4818d092602646298c37044609ae0ae8bf0844728c46588217869607dc61d41a9831a124c06e809918a610a41de80271e2e053461b84b30a86036c143815d17e2039c3b389c7035630ec625819106a621220c6c0dd18aa044607a823e81f315546528c5681d703ac07ac49901e7053461b40eb9462026c658879518a2131c2aa8c57040e038661d814d069630da06ec0e107e2134c06e40e18132314c2428c4d08e2134c0b18bf100862d64375875b0d060e74627838308b503762428c4d0132314c23880e1189e058c6d08bf118a2010c5ac83f307060372070c485189a02646298471004e0e04094816303ce2fc4613804316b20fe406ecf850dd502660138099089903361588548818f28dc264409982c2026462780c717820a2c334867108ba21fa04cc1610132031e2098e0a8183126404dcd3f09e1026662a8c4d05160c8422e852b03ee053462b8c3b186e125c2f384a2812f0aa4623409585463642043c0e310ee026203ac157186d0126216842b18b21e3462b404787f2012201dcf5918a1009e0238c57019a033c39b80f9184e312401d8c310a0a1c8c0138319187606a40c4810302e5009e28286f9019a033c39b8c2701e62fc401e802701f6314c06e8dd30c3a026c6268c5107e23d6201dc0f301f2009c0238c5703ee30ec0d489dd007603340678737184e020c0798bf1007a03e462480fb18a6011c62b842b06d20a34144818d1895009e023803b0ce203ec62984e1004e01d461d84ff0d66142c0768c27031230c407980f91892021c02d805d13ea30fc1428c4d04d60fe44a64087807613840138075187603b461381891862042c0238ab51b7101d6262803b0652312c1968c47008e315c0d780fb18a610ac06e8075189203d45f8806505da229a03ac03b065a311c0438329189605540238c57035e0acc131851301f6314c0238c57085600ec337866b0ce203745e0807500ca00f411182930e2e27d462883f90b0e3132013c0fb18a6011c62b842b01ba03b461380f301f22fc462480270aaa315404a8157186e025c63280c11875025e01e806501061c8c38c86ed0df6031c27382b5012d030607c8c4901e62fc418c87dc812b011c04a8c4f18ae03ec629855518aa00ec0d481ad035e30ec61b8c4b06123ac2013c0f901e603b4613804718ae03840608351004e313c0758c5081c3037407d8c53008e315c21580ed184e03cc5f880f918920aec10b8c4d007614c4249834f186e0444625828d01c10aee01e87a70f4a1ea437686f70f02139c04b82bb08850d3e0238c570926126c7198c4e842f0fe44cf8914819313847ed404786fa313406480cf0e8631240668737184e03cc5f8803b0cd619c407d8c53178213c43748735008e0fc41fa8c510712081c1f48c3b0baa085c3ee81891862042c02e8039069e07ec61f8eb7188d085e01d80c904d630fc02f8756808f13c437586f7007a00ec335867101ba03245e0852d008e026412f8319187e061c61d805f042e06243ab83a70b5230c21bec0c9019e1d0c62480cd0e6e309c0798bf1007619ac33880fb18a603745e083f906fa30ec6fd852d0312097c1358c31187e042c02d834f042e0dfc2c58d5886fb03340678737184e03ec62983f901921d0c62480f317e214b418cc03b0cde19ac3388bc104c6359c623418d864e311a070cbf1007a312404180dd06f900ee262818d019200ec0678743189203cc5f880fb18a613c429686f304be09ac1318785187e311c69a8e4718b217a4070826d884e31420c6c0c90076033c3a18c4901e62fc407d8c5307e20fd41fc8c51189a0e241038c3b04da06343ee42c197821ad2147c499029e30da123c49315e5082e0038234807703ec62980cd019e315c21580f30e6e03e45f88c27189200ec070c0fb18a6037422386431da100ee01d8095189e033406780fb18a6315c39b8c270aaa31545e083f107ea0fe46288c4d122e38cc2f88e92812b033406780fb18a6315c39b8c2701e62fc401e80f918920f0c62882c107e210f41fc80e1189a31641c48f59051e0fa404a824717f1025662983f9189a31241358263012a30fc623805f03de082c4ee865311210b061e18c51019a033c07d8c530e6e309c04180f317e2019407c8c490856110412f826b04c630fc62383191c8e31642ea828f0c820b0480485251b6e1e0a220c0cd019e) (q (ReplayFast.packedGroup 6 0x246188027069633bc7e18c3b1896315c06a82070e620a841f88c591b1a3122008ce8b184e038c1c48c4f085205a40a98493189e02440138c3709663e7406a82870022271c0d58c3b189613e419b865900263b7a038c0091862062408186e90dd61c7c37b807102e901fe0048c31187606245f8810309e21ba4375871f0dee05cc038c0091862062401381a71896196439e828a80cf0e240298fc080bb1384645405b801230c40818435092a0a942708c8b189a015625187e71b75010e501847f07a219a42db403d804a009c22188410c7a312405d8c58807705a45f840298372028a007cb591aba15da004c0f30012313c0078c4d033600a401a8109187605745f8804302521ba438981f5069500a60078c4d0216066c0148027178200ec62b81b70ace1584629807102ba2fc40408293184e10b432e81e718b209ec275809d03fe0b3a01dc03b1876042c62a80290aa6125c1af871d19621e5c37784c708e20384135403b80ce042c62a803b18ae125c0d6819b001e042c0fb832102ba2fc427080270c3204b414380290aa6015402d8c27187e020c27880df0dd2256439a84391d82025c62c403b833606f47e3820118a213840078c4d0052154c2b3815d18a6160c5f84009801e042c62a819b0052154c00484710a1e1224086814d186e126462287910ec61c4c2b68af30696315c1f28c508013066c01d8c270012058461b40098216315424c823f0216315424c812f007a009c0cd803b184e197430383bd001e31340148bc1096614dc29f8009192a30ec04c8c528077042c62a83bd005200ec629814d186e126411f8567096500f6013819b03ce309c01d8c53077a00a40a68c37007a159c2a3403d8336042c62a800f189a00a42a984991bba1da465887950696132c61d80a302123fd201dc10b18aa003c626819b0052154c214807101c60a4c21f8bf10efe053c6948b2d186d003e014800f0a22141c02e8c4f007a00ea02ec00f090e066c1118b1c807b09ac217819b004e003c16f8c270216315401484f101361bcc24a878518ae03ac2af8c52801f042c0078c5319222fc40cd8433184e00f4627805d18aa13c437486ef0e261e5403f8471025a041c0848c37187612641a5407f821631540148553188a03ca007c03d189e066c013800f0efe1bb403f8c5101ea058c61340f58816079a007c03d189e003c07a84290052154c0ae8bf101ce10fc1f8890081eb10a4013838918a201fc3bf828d01d700a42a980e704da044421f407f8216315469480f515e5003e627810b0852066c0148553004e003c1c483a318a238c461380e307ea020421f8bf10efe073c6948246801f11c4627807f039e2fc4073800f01ce042c62a84290052154c136843f184e0fc407541cf989e042c62a828f047d01fe2388c4f0216315421480290aa6124c26387910f261d8c3bf8af318a229fc29b83e71eb60fc461380e3087d00f613582230216066c014803d18a638cc26a8b1d090201fc2228ccd0c2101fe02e8027051100f603f8c27007a0e1c014855309e21bcc3c2808107e20fd46288091196e245c14e89890c76073c31e8c58839f154c013884118920a8c06d81cf05b90a76013842b085a315c62c85370a76075c1e8408189e21bcc3c286eb0dee037c0148553087e10b42138c5918a202441ea8049189101fe0cd843318a602045f880e704da1dfc3768c7b00fe30fc69889dc84470e1c01380ff020e042461b8c3b034a088c61381f502661c743c2828d04db066c2198c53004e079c014855301ce09b2111c387020e30dc0848c3b034a03fc0fa813319621bbc0b1c15d0769042e0cd802917820ac414e8163189a01742428387163a35cc480810b0a22180c2118cad0af22b2a0b1c02904460ac40b18bf1052610ac2138c5719ca314214ec0270052066c5e0865d03ce181c14e856918a50a7601480270336079c288865d056210ec15984cf090a0a72159c43b0052009c0cd81e70a221974158816317e20acc6268d47052610ac6728c5685670acc02a82b1070e17cc64942b38052009c0cd81e70a2219745e0827a856300a40b18bf10aa6313c1588c530852039c1498c4d090a0acc1f8843f001f003c3bf42b385263134073819b0052154c0138e311202309c1c484b8856315bc0144293833600a42a9807116b235743f8428d906a2fc2136c3f1081609b421f428b988e0b6c6244289860a1f0c22742398e3e3b52111c56f18a5085e65b84b083370754014419189e2037c6fc4161820e2b02094cbf100fa13c44ee855d1a62309a088c3f5184d03763b18713077e005409940c98192152a007cbf1004e1bb400740998bce149a038c02707e20fe40f38c26801f13c403f8c2713ba15746ad800e8053058406e80290c22315403880dd141202646268c55005201c406e8cd511662f0404f89830dba08244b08303187d00a662a807101ba22cc038809901ba00a46268c5517e2010c19c833f068208e43ee8605184e166c13b8d511892311c072828900f21bc43a289dd0585037664f80dd1e1e27a206ecc571e1e31540a68c37092e08fa04cc1610132315406e8111189d046e64f89e88133124c08d80dd189e01c40408bf1032204a4658819b18a610a404c876d0de60386278809d184d026608d80dd189e01740388af3077e31441bf84090eea0d642bf809901c1) (ReplayFast.packedGroup 6 0x9c02e8c4d010202d405984fb030e008c5f88dbb04420f9c38580b909c23732040c00918620174626804b002e30ec0818085008a309c013825f0102008c026805707d22fc461f85d500ca03541438253188e07a412687390dda1b645ac838118a6014c627408180ba31340048c31002e30ec0818045184e315401380b1030e36ec385871f033e01c41f584e102ea02e40d2870d186e01de0a98bf080e32f041dd405d808a309c0138bc11e0620241dd88e8802f01146138091004e01c462b81bd01b6005c0c38fc70066007c01a8115016202bc19b8e49081e094439882a11e66085200bc05d18a631540228c2700e2315c27c8f5b189a00246188477009606f4013809101b601dc61b81011b761c2c38887350ec61d845968c4f196e0f341f8839d002e1754143825b049e311a03bc045184e01c462b819315d101c60228c27032601c40228c2707a60174629806d18aa155428e80091862387c205840d189a124423b8571121501c602e8c53008a309c0c383d300da387c20687290c0e0b02036cbf101ce001a02ec045184e009c5e0840500ba13cc036818701623ff401183bb07d101b602e84f300123a140138045184e101462a8c3100da02c47fe84330372008c62680a307d211dc4f5891080db01140c98c2680bb011461381931599011662a8091001230c40228bf101be13c40368c3b03120884038800b00ba3132036c04517e231540368c4f09e21bbc3ca86eb0eb61ba43b183d30102315c0048c3109f201dc645852b189a124c23b8381012a3ffa036c3d3008a020462b8bf1001201b461d80870016061c574816e810f13e42b381c102dd01b61c780091862062404e404598aa002461880271782021c1c780bb189a11dc04c8cab191a01140368153092630dc0798c3b1f6236fc1a540f3996a160404881b10f32096c23e4099810e00246188bc10016061c0c48c3b0362054c1c78da1079602647e38167030902661c783cb1d2636840488033003e045c08a84b507520f32043c009010e31340338076810f31540a98c37189e0e040048c3108ee040424c80871bba3ffc0618a6d0e2a1c743ad8797012b0e842e184c8810f1d94684818f1b7501de0048c31031e002a036c009186231545e08027008a0ffc626847708063a4c6d0809308ca01b403b8c9708a502065f880df000d01de0048c3118aa313423b8f9905ae368c1cb8cd511ca08d4573406d89c2002461884ad09f230dc61d81a506f501161c78cb7008a113a029c0271782101465b838f1a0e01162268f8b11a5010e06f803a800f3154628800918622fc401f800718a6155403c86e90ec6010c6268477094606a4627404398aa001c629855517e210ac0048c31007e01e43798785087e0fc43748713167a30dc3778795131218ec0488065004e3d6474281b301b60a1c1dc8c3b021e0ec446380990fbe313c24184950995001e0138007089a2f042004007801230c45f8803f000e0fc42028c27031e0642003c5530a3a3154048800918622fc401f8027008a01dc37486ef0ec61c4c3ca8b3d186e014c62684770946131c2668c4f0926245c65b838f184216040038eaf008607340eb405380120e2464587cd1d0a014c7c5881b0af60ec2029c027024501165f88009004e014c6458e85008a048a029c55318aa0024618803f189a11dc03c86e90dde1d8c3ca84a3098e313c2498da0808b0e247c5881b076216442ae40159a7e01e2005c0150102017c0438bf1001631244ee8da704be03ca005c08701ea097c5f880150102017c0048c3100da040c61d808d020230dc00580ff00a6314c0718045004e064427883f107ea1bb462883890eea081c0f78c57188e10ac04a82cd18b2312c0d782048103005405d8053010203d63ee8bf080db00540298009186201140368389010e2fc40c884f10fba0fc43758d09024211c46ed808081e7098c6a78c468103097c04980270102272c133409987e204e403983b11b4210f402f84930906132a043c0bb002901ce1c48fbf196d01b600a8009186201146298c5107ea064405d8bf0802b314c6268dfb17e200246188015008f05a462a4015922a1be438780e308ee36ec00a804680a7314c07180091862011404c8c5500a6313423b8915008e1be400a807280a718ec6298009186201140298c5107ea109c043405380da0e1c04c8c550c76314c0048c31008a03cc62b85550856021c4c483f117e232dc0298fbe81e701b41c38027051a0276048800918620114278819107e232dc103809c80db026431d8c5301c6002461880450126313c214808707e20fd46288091071203cc4048207072a3d641f48c3b091613840368bf100e2000a036c38900da11ac0d040f398a6313c2148c550c76315c2aa898908862fc43bd856d01d7054c61b409982d20262070c3cf02da152a05dc0271069026631d8c5301c60024618804517e237ec62684f103221ba437983f107ea1e1462880910022368462784290886154c04c8c571aa63d6404ecc3b09c201c204cc56d00e9025e0048c31092612946b28c3681032fc461f8c4913ea26fa008c493001230c40088ce5094a315c61b81ad14da32c437784f1007500460088c5300270ffc130401180262fc426980108027124c1c48c4f01c60024618804500f21bcc3c284290dd21d8c1df801500ea28c465884290122))) (q (q (ReplayFast.packedGroup 6 0x2c46134043989e004c62a80010016054c5f88009186200fc0d984930006314421780e7008e01e425f86eb1a12010c0a58eaf01fe30ec0c581208087313c0098c550002002c029815317e20024618803f01ce01e437486eb0dee1dbc24a8c570926010c6268027178204f402a8c27071a0b7c20e4055800206cc627800318a2002461882fb07ea30ec631853280a7313c0098c55092a315c00580010006314421785530ace314c03b8047800631440048c31007e039c0078079189a1bcc3c2843f07e20fd41c68c268027055c000400b8002055c0098bf1030e124c627800918aa125462b8053003e123c0ea800b12a60122005c01d000206cc0058047184e314c02c80431899014e6278c55092a315c0098bf10926075400081b3009230b40008113001230c401f81870366000c6288c4f070a01ac04489530016309c0458193008e30ec629810301ce010c03c8c4d0dd20e2c36981e50071012662a811b00dd011e2a7836d0e65002e00081b3000631446278385085e009c00584f10a56153c374865909c21b1c3b78f2b07b9004e0a98001989e30dc00980010932011a000c001186e000c6288c4f00922bca026c6c714bd0066013808d0e62000c00c4049801230c4080800318a20e1421780270eca1da43b88cb107b63f0c1a58cef18ae30ec625808d0e6200661958f2a802730dc627800318a200246188bf1007e004c0248af28027004c5f88001186e313c249849b0932315c62a8565036e0024618803f00063144627801918a6039c03c86e90ede3f242994019989e000c628852b0032138420a8533184e0bb43b94013801230c45f8803f000230dc080800318a2313c1c2842f189a004c0268c570926126462a85650086314c29584e10a661dcc69486ed0eba310403e85c5073d010e0db800318a22d64374876f019100662b281b7189e000c62880270a56153c22884e10a6600943b981d91a520d6c6204001801230c461b810100063144627842f004e2f041f8800118a6006462683f7184e010c5f8801318ae06dc2b38451009a124c652854f1f0201ec61f88d50aba13942c68069132901360258ddd00931da43b68cb10de6191c5364043801230c4080800318a210bc0268e1f06ee05a40c38c3b18aa069424c8dbb01ba1c2a00ccc370002314c1f88c4f004e0064613804518ae06b402140458ace1132021c04317e205a462a8499001230c40018c5114da1c743b68af28087000c62882610182315200ccc370002314c1f8800318a2313c217800918622f0421981931876069400c8c4919222fc401f80e50086098462a4043893201e406e86e8803310cc02c82791ad900061f88009186204040018c51189e0e140358089004e0fd41f98c27189a01641c68f0306ee061c61d81a50086039c0748bf1189205a4139827718aa311c61f8499000207a400c4043834a00246188101189e000c62880430e2a347c39083c502ea0a1c2718c57036e1cda021c1a5001230c46278a6d093231540b48bf1007e01e411c86e88077005c22689d30161005e20c80c51d1900462528e32801b1d6c3b883f31fb60e7c270858b017e1522003c49f0ac611342298cab079e038428583c11e4e137a001c0070006309c006840504c100360088c4d000e02440138c53002e2fc403280e716b21ba438f803b001a313c1c7804301b6035430c81a3036a315c61d8c4b08560ee414d8155069a3162021c091000e314c00b8157186e00446268bf116b21bc43a286ed01ce019414380431892277432182c706760aaa021c0d9004e0124150874d18962cac623400d800e01d42148007001a00ec0088c4d002e2fc45ac86e90e261bb40738065004e3f0c62b85651aa6035461d8287010a0694695403b801230c40808074802f05a4003400d80223134003800d0dd22d6401d400d8926004462680070ec61c4c2938c4f093e025c62b4003800e05a40068093002231340038bf101be000c24f8c5715e2025a001cbf1092600446268007001230c462780030dd21d8c3898ddd0186151c5368354801b001c0068169012201fa006c083000e00246188157186e04040068c57035a005c3cc82871b42313c2a3849b0086347200bc00702ae30dc0068c57001230c40808011189a314c00b8da1189d005e21480139f86126c38e876d1bb9004600380091862005c61380111b42313c0098c530016038c0c48c3b02d22fc400186e902ae30dc2b6800d18ad004e0098006802f0164013840b01623d6c286802708163c0c1c4807107d1001e0048045184e001c0268053002e31342058072802f016c0c38007002e30ec02e8c57001230c40818c551b760154385405b808a309c003804d00ba315c62a80091862009c05884050816314c626855508ee016c263849701d5016e0048c310f2201563898b3d01d5014e0228c27000e013402e8c5718aa00246188027189e125402980b107e210142058c53189a149c67e883e80a7017462b8c55189e12542a38007001230c400b8c3b02060114613818700aa3134205806718a6155425082a4800f017462b8017187601146138c5507a6009c5e08bf1000e01b40728c5318921014029821d189e02040c3819f00b6192c6804081892a002461884330146313423b80c70945017602e8045184e103c20682c080bb002461880171876040c0228c2718aa) (ReplayFast.packedGroup 6 0x852029c13105ea3922025c049059218047ba81db048a2bea024c61300922a2456a831f154d01260248a23068223c4025804380860b22024ca2312560124025cb0115aa076c553404995aa2a9c3408b130cea04e416285190092011c49e8ade80930b243448a2302723dec2ab833f068a1ebc4e78b3b11c21aec1328b0e808f12fc813823e8087148c11f851d1dca0e9201fc27114f1008610c8ac9004100f62bd8d9b009e22e43ef80ab1b7900ee4f18a988063235c05282ac80530b2c16c4027855a3e7a011c2d1026a049a010c1f10c9d007653b85948037232432640198bfa193a00bc0170bfa19dc00c85670ac2195411b864c803307842fe8677192d005e2b587c2802725ac4b8834713390046008850b0cc2004a00ac6770391004e28587c30a1617fc0098017002a0f7c0318337101d005600c85ff0a16005200cc50b0bfe399c00980190892006c3b5832e803700443a040198bfe142c2108011129235a420f40178bfe142c1f18437048205dc0be8df70bde060c0c0866d0c46041418384fd0142065a00ac01d1e2e0eda009c01307c6005427c8062802b17fc008801307c6005412c81fd03f600cc664808f0a16018c00c80170fde1114501853b05f2357c27581370e5a03bc2128e330b7602a43478371029601a419281990aba08ec4b540198bfe1514183864d0d8e0cc200bc01100260f8c2ff83df00c6005400b8655108607f40fd80210a162b143a6854f01de15642f98424802f004400983e30bfe018c00a825903f6023c5628306802b097441b8b60802717fc28586b50bfe142c33181f3002638a4224874d09d6193a009c6630a1607cc00984490e9a13ac30a40138cc62704008850b0bfe03b420f40118bfe142c00882110f861ad4422801b00260a1413f80a704a213ac1838650802700442ff850b0d6a198c4e087c3108a07e410884730026094413a831c8027006c33288450bfe0a0419780a70ed60a42008c0130bfe142c27c80150d6a199400d8ac506620cd439f80a70892004200ac01307be13e404885ff0066007c175829f158a0cd439f873b014e0a1428587c31c41004e28584e903f2018c28585ff052900462ff8281050a109412a87de801f086c000400d8af2164c71982b6801732ec10b40099e6e3e7c15b805f1b89001e1688d7d03ba072c0ec8706800b1cec74740038a1a05fa000c00d18ae001c0028c4d001230c40058bf1007e00045e08003012e32c43778b5909e2314c613826108320042001c007000a31340058001000631440048c31004e315473b847702de12bc00783f107ee309c00983f30319004e1f8894303aa2b9c2c280a2801f001c00480051862313462a8477001605bc09f8143000631440068c5708620e0c5f8803f073a1d643b0876f0de60f6410f84f109c230ec7e78c26801b001c0058001001212b424f816e800f002c0008009004e32ac018803507220034629800f18ae06dc2b38c9d000e153c02481e30f6e123a007c00d18a600046558023001230c40058bf1007e009c5e0800f09e2309c00b80119ada04a2007c00318a210c40078001195600d40028c4d07060024618800b17e200fc37486eb0ede1d6c1cf83d9043e162c2708c3b017e06c40c281d505e1003e0068c53000232ac0118005189a000c628802717820fc41fb803b184d00360018c51000a31341c180091862002c5f8803f01ce2d6400783f31ab21ba437585530b161dbc00680bf1fb6089462b400580020e1c0fa8001004e2f040098c531926004461b8015184e00246188101004a002c5f88003004e13c4374871302660d2c67781ad1876312c62b87310e5e011400c89dd000a25fa00ac41500b200ea008c001192638cc0128387001230c40058bf1007e000c6288089004e06cc70780111b22315c78782870862005462581af005203dc62489dd01ca2d02014cc4b18ae00041e58c5911461b4435c858100d22ca200ac0250016000c0138dd90cb21cf44518f2b13ba16044bf4013801230c40058bf1007e00040018c51084e039c03c823f0de61e140098c370366383c252803d18ae155462a401380162fc40048c31007e039c03c86e90e2600040978a6d035a315c80b816e801702ec0b48c550016314c0018c51001230c4626804b07060fcc23b839d1ebe1d643af84e10ede1e5429785d500d213342648553092603e2005c169192203ac0058009186231546268477000631441c1804b004e009415e8c2707ee0e743ac8713167a315c0db8de90a023272005c009186231546268477000631441c1804b004e061c0a981d5186e113408083f102421c443b0839c800300040a98bf1001230c401f80150026061c005800318a2313c1c2806b01122f0404d8af3017a309c3b68d0903261bcc61d807d148e040c07286d7023e31241018d6d187e015c13c401598a6000400a80e700ed00560018c510016313c579876d0de600040048c31148e01da009c00b0002313c0018c51001230c40098c5302a62fc401f80e70029004e0058001000631446278385001230c4013815317e2055c01f8c550136309c57980bd08661da43ad8c4d0f2a20fc23b83f100521322005c0010366313c00480270926002c0098c55092a315c02981e30086314c295854f1d0a327c1f0822906ba06cc00180091862009c616814b1d5e007c61d8e350312)) (q (ReplayFast.packedGroup 6 0x12ec7eb824a800301a40058005002e1814000827d0062003c0678029003215f401b8c25009238c46e0802a803309f410780050c0a0082007c00b000a01a4000827d0062181401f800b04fa00c4107800500c2001c00b86050cee106c00e86710cd619bc22a8037184a371402484bb1b8200647eb802b0c1e0cca000c20f00c2001c33b82cb04e2106c338866b0cde3094012801d070e12ec258815b1e162c6c0008023141a003c023401d883619bc335801d0f8d009600384a90062007611580d106e1002e0038605001616546128025003a070c335868f0d3a0c940348ac903e228342da89dc803b002c01286050b2a00140038017061a00cc0348039003a1154022803f065e19ac4414045864a137c4268a9316350076302801d0b2a00fc1154039800e00cc302800b003a30942ca8005002e26f452f8039008a0dc44db80291a46194a022c0d100431d5c0104039937a005c01b844d04d100ce0058c250c0a165400280170cee0b8c019803908aa0e2c6b080b7061e0c0401584df0b520a9a01cc36505c637943028c250b2a001c00b84ab00720cd40bd81e305a628b406982808073181401f859480670b8c302800b0b2a001401f832e804b0184012823105c614f2012c605003a309403080251d92308c197822b070e077a012c6050b2a16d46128061002e19dc6f282e30d3a23040ac87e113da045c08983310e4a3c9c0e84019919a012a005c579000a19bc10c8ac9002e181433b8fa51086193c39d81f10b36104455e4005802e181402d8067000a19bc333857d159201ac00586cd06d61cec747803901ad002e56486771f4a181402d8061002e2b147fc873b0a963a3c01c800b082e146c142820f07d9001603380690c0a016c00b8033038a001400c8ff911261cec7478039008900660128360800b0014003823d1f021a5c0e2860500b60184116801d184a19dc3668f3d1636006402f873b0f8e3a3c6b080f1064e0a02019c06700d2005c036836b0a96001c034806700da0dac302801d184a165433b8fa500b6018400b8f3d00661b240378e1d082209f406d80f105020c9c33984631b5d01be034806700da0dac2ed4033992600ca036cc250c0a165402d8007002e1d3c03686cd1b6a00ca036c8930c0a00742ca801708de130c3aa8333006e09c4526406b8c9e1b2c3fd86c880cf0bfc00382911f0605ac7c0402393fe086c4b240078046294c1548127000e3c4c30286770d6a019c2088307072e127417b4067802e07b2032c04713f1008e30282d10502005c33b81271b52008a003cf13000d007e302857b04ae3a246ce4005803e005c00240558e8223fc02a80690bd5017e06d81d90c9e0a84365401b8036193a02eced3149900d664c88470b3500ce34a868d16361a6434b8325200e0d6c00086c1006a00ca02ac017027615ec2fe86ab157e333a029c209004d013644f8a28803f005c3e1801f00b900462fe86a70196199c53e8f87003a33d400883b280771f3442140398bfe117a01acb1b055e00ec28f8a8f001e262a019c5a318cd00be22a84dc805b174c013401f8f3e13bc46e40158a92209c78d400b803e17ec0058ced0679002e00f83fd003e17ec67684d30cf21a5c22e801f089632bc005850918321c9c0a4400b803e005412b85fb0d2e057c22b836b1b5611b400581ba803f24940348ce1126a1a5c40a83570a82224c15c81dd05f90066417800f109d005600a801905c6007c26883c90d3e117433c8caf0fda38843f083ae803f134433c8f691959005600f801509a633840a282e30d3e117433c8e77091204ac359828307de014c7808124803f0054268801905c6117466e8c290b620e1c2dc8039195a1acc1378059119e1cf4142401589a6051422e8607061637241d5828305c61a7c22e8485096e0e1c656845d0cf2005418a401985c63ce40a284d3052d005601a802d006604946608acf003200540b2802e802b11a417380330029006600f802d00660062017c035003e17cc08e4015802a298a00cc67705ca164429c4005800a150446e400580ca177c00c85fd00aa001407e80f1009a00bc02f8cf514f60c5c1d9404d8cee334c106859105c60eb2002c5df06de00142ef806500320134017c7b306ea2524017404d86de19dc02f85911d1e285c39d831711e9006646a81950bbe1ecc02685fd06de0d9c00c873b10ae233a00cc5df032a1ecc02680191d1d01361178ef90691006603688cf028a177c033806b09ae1a643d98019009a071a00cc5df00aa03f400c406d8cde3e1a035c05501e203f43d985fd032a3c2424e83fb0d32334c29a820f05c60d9c80681790636056c08e40678bbe1ecc6498a55195901962ef819506de0c1c2308e8f0e5a1d02031c3391551017634c879f06ce1e3c46e81bd09b21b2a02dc2cb0c52193a02bc339144100de052803680ab0dbc0ca80da808b03ec022405388ce0e4a025c4e9028d00c62bc86770c0a018400e84c106f20b8c0a8402792ae06fc19c81d312d900262fe8031072e009c1d3800880932a6c38340478682232c19c81d31509010e1e38ad5154e288c0298b131256012442e86011b82084c587867519da27bc0218adf16021e6c02387b10095014e0248ad5154e21740298068808701243008ced15be3dd44b0804315f60464569404393a6010c580405385a2180412b805305d2) (ReplayFast.packedGroup 5 0xc0008ea500061fcc0024003800224fc00080090d16003c382800f00062a7c28b8005800e37040004003801e28045428aa5001a2ac4004800500862314170868900061d24009400380061e743e2801115461164005907111761b6c1a283d302e21ee4199847b00a60924555858f1e320e640568a9c80271a2446280030f7a1f3c029847505dd000e2b985751556000c54a804f154618241e9883c800b003c2388a01001a2ac40048579118a00040028139000e0c4445c80131ce63a244e0400b8a42002a007c00f001a283a007c057004e0ce43818689068e0dcc004800700021d04502800f0086173c09c8da317da1b3c4a084bd143e286c11382d4801f00040028311117204e40078a27057e0a62004c0150012074c372401580122152006c009001a215400a88590001005600080bf000a1a3400380151e6e0adc482862b09ee070a00ac009144a018c006c00100120054006886307ad003600080bf000e003200ad0270001004e5558aa3154a195c54e4011800e2fb4000400b88b21afa004c02700160024000400b8b8a010a004c0050011001e01386b3000e04e42e780431afa0502003c0010d66378c4a480010d66378c1cd40018002004400988b90016001a009c9490003001c0088a050736027c0ce8043000200b409c401180d2001a007c04d1441001e5158d250682074c47c4001800e01840008041007a1272005c20b0085002609c85c9004d001649f800b00aa002400b85fd08f2003c00a80110cd2199c34786910b26156c31280048023003c00484790016015400b85fd0d4e1a94276823d0a9e036417b801a801f0c8c00484790016015400b85fd0d4e3c9c33486670d2232a42c980110a120012004c0190d5a055c00c8ea700160c8c2fe805500220c7c66c80090466003c00b8dff00250066005874080270bcc032400f801601542fe864f127e336400480510432002c2fe864f0caa015449f8cd90012003c00b8d9d0af6127464583e308d6004c35689bd00b9004e26d8e88801f357c2f482428017003c30286771f4a002c00085150a1200ba005c6771f4a002c007c57b0001002e6128001003e101c027400580760332000c0050002001c0f580070016323c46c8de8801706dc00b854d001606dc003801711b21cec0f18653006228b2005c1b7002e153a000c0610cee181400082e3001637941d685790afa19b46568e7c8003002c03080011d9208c444980308003001c034800b000a0184302800111ae33442cd866d0cce15f400782cb006a32b449b84bb1fae33640ad8b1b0aba004c4c9400f84fe0a14656825100b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26971 : (runProg 6 (evenMask 217) (s26971,get4 s26971 0) p26971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h76 h80 h84 h90 h93 h100 h103 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s26971 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3899,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,(R (R (R Z5340 u36 36) u90 90) u100 100),Z864,Z864⟩,⟨Z1952,Z6888,Z1952,Z1952⟩,(R u126 Z2813 126)⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4704,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1126 u94 94),(R Z5416 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2171,(R u57 Z3021 57)⟩,⟨⟨(R u1 Z389 1),Z5008,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1374,(R (R Z5687 u36 36) u100 100),Z1374,Z1374⟩,(R Z2345 u125 125),Z3384⟩,⟨⟨(R u93 Z641 93),(R (R (R Z5135 u36 36) u84 84) u100 100),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u1 Z1663 1),Z6090,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2544 121),Z3692⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4128 u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,(R (R (R Z5356 u36 36) u90 90) u100 100),Z940,Z940⟩,⟨Z1974,Z6928,Z1974,Z1974⟩,Z2853⟩,⟨⟨Z286,Z4930,Z286,Z286⟩,⟨(R u71 Z1163 71),(R (R Z5589 u36 36) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2222,Z3071⟩,⟨⟨(R Z462 u12 12),Z5031,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u76 Z1430 76),(R (R Z5703 u36 36) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2404,Z3443⟩,⟨⟨(R Z703 u94 94),(R Z5195 u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1736 u36 36),Z6166,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u52 Z2620 52),Z3739⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4286 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 Z980 52),(R Z5381 u90 90),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R Z2053 u36 36),(R Z7512 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2888⟩,⟨⟨(R u7 Z314 7),(R Z4948 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1201,Z5617,Z1201,Z1201⟩,Z2245,Z3254⟩,⟨⟨(R u76 Z525 76),Z5053,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5832,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2439,Z3546⟩,⟨⟨(R u71 Z749 71),Z5241,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1788 u36 36),(R Z6410 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u52 Z2667 52),Z3801⟩⟩,⟨⟨⟨Z87,(R (R Z4495 u36 36) u100 100),Z87,Z87⟩,⟨Z1077,(R Z5399 u90 90),Z1077,Z1077⟩,⟨(R u121 Z2117 121),(R Z7738 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z337 7),Z4987,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R (R Z5667 u36 36) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2295,Z3328⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R Z5084 u84 84) u90 90),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨Z1589,Z5994,Z1589,Z1589⟩,(R u80 Z2484 80),Z3641⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z5278,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1903,Z6626,Z1903,Z1903⟩,(R Z2745 u61 61),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4056,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z879,(R Z5344 u90 90),Z879,Z879⟩,⟨Z1956,Z6892,Z1956,Z1956⟩,Z2825⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4908 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5448 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2183,(R u57 Z3031 57)⟩,⟨⟨(R u65 Z418 65),Z5013,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1379,(R (R Z5691 u36 36) u100 100),Z1379,Z1379⟩,(R u126 Z2380 126),Z3390⟩,⟨⟨Z657,(R Z5155 u84 84),Z657,Z657⟩,⟨(R u65 Z1692 65),Z6114,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2551 121),Z3708⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4150 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,(R (R (R Z5360 u36 36) u90 90) u100 100),Z958,Z958⟩,⟨(R u7 Z1984 7),(R Z6992 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2860⟩,⟨⟨Z290,Z4935,Z290,Z290⟩,⟨(R u71 Z1171 71),(R (R Z5593 u36 36) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2230,(R Z3120 u128 128)⟩,⟨⟨(R u76 Z479 76),Z5035,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u93 Z1485 93),(R (R Z5707 u36 36) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2413,Z3498⟩,⟨⟨(R u7 Z720 7),(R Z5200 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,Z6218,Z1755,Z1755⟩,Z2652,Z3754⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4298 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R Z5386 u90 90),Z1023,Z1023⟩,⟨Z2072,(R Z7578 u28 28),Z2072,Z2072⟩,Z2914⟩,⟨⟨(R u71 Z318 71),Z4953,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1210,Z5639,Z1210,Z1210⟩,(R (R Z2266 u12 12) u36 36),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z538,(R (R Z5057 u84 84) u90 90),Z538,Z538⟩,⟨Z1563,Z5848,Z1563,Z1563⟩,(R Z2448 u103 103),Z3566⟩,⟨⟨(R u80 Z788 80),(R (R Z5248 u36 36) u100 100),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1805,Z6446,Z1805,Z1805⟩,(R u52 Z2673 52),Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4508 u36 36) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1084 30),(R Z5403 u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u121 Z2125 121),(R Z7753 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z4992 u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5671 u36 36) u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R (R Z2320 u46 46) u61 61),Z3351⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R (R Z5090 u36 36) u84 84) u100 100),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u93 Z1594 93),Z6034,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2491,Z3647⟩,⟨⟨(R u1 Z817 1),Z5292,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u103 103),Z6670,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2761,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4070,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5348 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1961,Z6896,Z1961,Z1961⟩,Z2836⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4918 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z5480,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2188,(R u121 Z3047 121)⟩,⟨⟨(R u65 Z427 65),Z5019,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,(R (R Z5695 u36 36) u100 100),Z1388,Z1388⟩,(R u126 Z2388 126),Z3420⟩,⟨⟨(R u80 Z679 80),(R Z5178 u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1700 65),(R Z6130 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2596,Z3725⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4187 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R Z5368 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1992 7),(R Z7097 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2872 u103 103)⟩,⟨⟨Z295,(R (R (R Z4940 u36 36) u90 90) u100 100),Z295,Z295⟩,⟨Z1177,(R (R Z5597 u36 36) u100 100),Z1177,Z1177⟩,Z2236,(R u126 Z3205 126)⟩,⟨⟨(R Z514 u12 12),Z5040,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5761,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2423,Z3505⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5204 u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1759 u100 100),Z6350,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2658,Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4422 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1051 93),(R Z5390 u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2080 u103 103),(R Z7591 u28 28),(R Z2080 u103 103),(R Z2080 u103 103)⟩,(R Z2928 u128 128)⟩,⟨⟨(R u71 Z324 71),(R (R Z4979 u36 36) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1223,(R (R Z5656 u36 36) u100 100),Z1223,Z1223⟩,Z2271,(R Z3263 u125 125)⟩,⟨⟨(R u76 Z575 76),(R Z5068 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u93 Z1580 93),Z5866,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2453 u103 103),Z3609⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z5253 u36 36) u100 100),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R Z1817 u103 103),(R Z6534 u28 28),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u52 Z2681 52),Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4564,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R Z5407 u90 90),Z1103,Z1103⟩,⟨Z2136,Z7837,Z2136,Z2136⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z364 71),(R (R Z4996 u36 36) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,(R (R Z5675 u36 36) u100 100),Z1341,Z1341⟩,Z2326,Z3357⟩,⟨⟨Z599,(R Z5125 u84 84),Z599,Z599⟩,⟨Z1604,Z6054,Z1604,Z1604⟩,(R Z2501 u128 128),Z3663⟩,⟨⟨(R u65 Z845 65),Z5301,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R Z6808 u28 28),Z1924,Z1924⟩,(R Z2770 u125 125),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4094,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5352 u36 36) u90 90) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1966,Z6901,Z1966,Z1966⟩,Z2849⟩,⟨⟨Z269,(R (R Z4925 u36 36) u100 100),Z269,Z269⟩,⟨(R u7 Z1148 7),Z5492,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2198,(R u121 Z3057 121)⟩,⟨⟨Z436,Z5025,Z436,Z436⟩,⟨Z1392,(R (R Z5699 u36 36) u100 100),Z1392,Z1392⟩,(R u126 Z2394 126),Z3427⟩,⟨⟨Z687,(R Z5185 u84 84),Z687,Z687⟩,⟨Z1712,Z6146,Z1712,Z1712⟩,Z2611,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4266 u36 36) u90 90) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,(R Z5376 u90 90),Z973,Z973⟩,⟨(R u7 Z1997 7),(R Z7254 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2877 u103 103)⟩,⟨⟨(R u7 Z304 7),(R Z4944 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1194,Z5612,Z1194,Z1194⟩,Z2240,Z3231⟩,⟨⟨Z519,Z5047,Z519,Z519⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5783,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2430,Z3521⟩,⟨⟨(R u71 Z742 71),Z5220,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1763,Z6374,Z1763,Z1763⟩,(R Z2662 u116 116),Z3775⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4464,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1060 93),(R Z5394 u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u57 Z2089 57),(R Z7596 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z330 71),Z4983,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1231 u84 84),(R (R Z5661 u36 36) u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u76 Z2281 76),Z3321⟩,⟨⟨(R u76 Z581 76),(R (R Z5080 u84 84) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1584,Z5962,Z1584,Z1584⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3632⟩,⟨⟨(R u80 Z799 80),Z5271,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1893,(R Z6554 u28 28),Z1893,Z1893⟩,Z2735,Z3833⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4614,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1118,(R Z5412 u90 90),Z1118,Z1118⟩,(R (R Z2157 u46 46) u58 58),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5000 u36 36) u100 100),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1365 u28 28),(R (R Z5680 u36 36) u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2336,Z3375⟩,⟨⟨(R u93 Z628 93),(R (R (R Z5131 u36 36) u84 84) u100 100),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u80 Z1640 80),Z6074,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u121 Z2535 121),Z3677⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5315 u36 36) u90 90) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,Z6878,Z1937,Z1937⟩,(R u126 Z2806 126),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3911 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z866,(R Z5341 u90 90),Z866,Z866⟩,⟨Z1953,Z6889,Z1953,Z1953⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4724,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5417 u90 90),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2173,(R u57 Z3022 57)⟩,⟨⟨(R u1 Z392 1),Z5010,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,(R (R Z5688 u36 36) u100 100),Z1375,Z1375⟩,(R Z2346 u125 125),Z3385⟩,⟨⟨(R u93 Z644 93),(R (R (R Z5136 u36 36) u84 84) u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1666 1),Z6098,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2547 121),Z3694⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4131 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z941,(R (R (R Z5357 u36 36) u90 90) u100 100),Z941,Z941⟩,⟨Z1975,Z6929,Z1975,Z1975⟩,Z2855⟩,⟨⟨Z287,Z4931,Z287,Z287⟩,⟨(R u71 Z1165 71),(R (R Z5590 u36 36) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2223,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u76 Z467 76),Z5032,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1439 76),(R (R Z5704 u36 36) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2407,Z3445⟩,⟨⟨Z705,(R (R (R Z5196 u36 36) u90 90) u100 100),Z705,Z705⟩,⟨Z1743,Z6178,Z1743,Z1743⟩,(R u52 Z2623 52),Z3750⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4290 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,(R Z5382 u90 90),Z982,Z982⟩,⟨(R Z2055 u36 36),(R Z7522 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u52 Z2897 52)⟩,⟨⟨(R u7 Z315 7),(R Z4949 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1203,Z5628,Z1203,Z1203⟩,Z2248,Z3255⟩,⟨⟨(R u76 Z526 76),Z5054,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5834,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,Z2440,Z3547⟩,⟨⟨(R u71 Z751 71),Z5242,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1789 u36 36),Z6422,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u52 Z2668 52),Z3803⟩⟩,⟨⟨⟨Z88,(R (R Z4496 u36 36) u100 100),Z88,Z88⟩,⟨Z1079,(R Z5400 u90 90),Z1079,Z1079⟩,⟨(R u121 Z2119 121),(R Z7744 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z338 7),Z4988,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5668 u36 36) u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2310,Z3337⟩,⟨⟨(R u76 Z587 76),(R (R Z5085 u84 84) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u93 Z1590 93),Z5998,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2485,Z3642⟩,⟨⟨(R u80 Z808 80),Z5286,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1905,Z6650,Z1905,Z1905⟩,Z2751,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4058 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z882,(R Z5345 u90 90),Z882,Z882⟩,⟨Z1957,Z6893,Z1957,Z1957⟩,Z2826⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4909 u36 36) u84 84) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5449 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2185,(R u57 Z3033 57)⟩,⟨⟨(R u65 Z421 65),Z5014,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,(R (R Z5692 u36 36) u100 100),Z1381,Z1381⟩,(R u126 Z2382 126),Z3412⟩,⟨⟨(R u30 Z658 30),(R Z5163 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1694 65),Z6118,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2560,Z3710⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4154 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,(R (R (R Z5361 u36 36) u90 90) u100 100),Z961,Z961⟩,⟨(R u7 Z1986 7),(R Z6996 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2862⟩,⟨⟨Z292,Z4936,Z292,Z292⟩,⟨(R u71 Z1172 71),(R (R Z5594 u36 36) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2232,(R Z3121 u116 116)⟩,⟨⟨(R u76 Z481 76),Z5036,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u93 Z1487 93),Z5753,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2415,Z3500⟩,⟨⟨(R u7 Z722 7),(R Z5201 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1756,(R Z6254 u28 28),Z1756,Z1756⟩,Z2655,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4308 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1044 u29 29),(R Z5387 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2076,(R Z7588 u28 28),Z2076,Z2076⟩,Z2920⟩,⟨⟨(R u71 Z319 71),(R (R Z4954 u36 36) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1212,Z5643,Z1212,Z1212⟩,(R (R Z2267 u12 12) u36 36),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z545,(R (R (R Z5061 u36 36) u84 84) u100 100),Z545,Z545⟩,⟨(R Z1574 u29 29),Z5854,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R Z2449 u103 103),Z3572⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5250 u36 36) u100 100),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6462,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u52 Z2675 52),Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4554,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R Z5404 u90 90),Z1088,Z1088⟩,⟨(R u121 Z2126 121),(R Z7755 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z4993 u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5672 u36 36) u100 100),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2322,Z3352⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z5100 u84 84),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u93 Z1595 93),Z6038,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u80 Z2493 80),Z3649⟩,⟨⟨(R u1 Z823 1),Z5294,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u103 103),Z6713,(R Z1921 u103 103),(R Z1921 u103 103)⟩,(R Z2766 u125 125),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4074 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5349 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1962,Z6897,Z1962,Z1962⟩,Z2839⟩,⟨⟨Z247,(R Z4921 u90 90),Z247,Z247⟩,⟨(R u7 Z1143 7),Z5483,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2189,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z428 65),Z5020,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,(R (R Z5696 u36 36) u100 100),Z1389,Z1389⟩,(R u126 Z2390 126),Z3422⟩,⟨⟨(R u80 Z680 80),(R Z5180 u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1701 65),Z6134,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2607 u116 116),Z3727⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4192 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),(R Z5369 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1993 7),Z7158,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2874 u103 103)⟩,⟨⟨Z296,(R Z4941 u90 90),Z296,Z296⟩,⟨Z1182,Z5609,Z1182,Z1182⟩,Z2237,(R u126 Z3207 126)⟩,⟨⟨(R Z515 u12 12),Z5043,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5768,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2426,Z3506⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5206 u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1760 u100 100),(R Z6362 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2659,Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4424 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1053,(R Z5391 u90 90),Z1053,Z1053⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z7592 u28 28),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u71 Z325 71),Z4980,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1224,(R (R Z5657 u36 36) u100 100),Z1224,Z1224⟩,(R u76 Z2272 76),Z3317⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5071 u84 84),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u93 Z1581 93),Z5869,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2454,Z3610⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5255 u36 36) u100 100),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1871,(R Z6538 u28 28),Z1871,Z1871⟩,(R u52 Z2684 52),Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4584,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R Z5408 u90 90),Z1105,Z1105⟩,Z2140,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4997 u36 36) u100 100),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1358,(R (R Z5676 u36 36) u100 100),Z1358,Z1358⟩,Z2330,Z3359⟩,⟨⟨(R Z620 u29 29),(R (R (R Z5128 u36 36) u84 84) u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1606,(R Z6062 u28 28),Z1606,Z1606⟩,Z2507,Z3665⟩,⟨⟨(R u65 Z847 65),Z5308,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,(R Z6829 u28 28),Z1925,Z1925⟩,(R Z2771 u125 125),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,(R (R (R Z5353 u36 36) u90 90) u100 100),Z926,Z926⟩,⟨Z1968,Z6921,Z1968,Z1968⟩,Z2850⟩,⟨⟨Z270,Z4926,Z270,Z270⟩,⟨(R u7 Z1149 7),Z5502,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2207,(R u121 Z3058 121)⟩,⟨⟨Z440,Z5027,Z440,Z440⟩,⟨Z1393,(R (R Z5700 u36 36) u100 100),Z1393,Z1393⟩,Z2396,Z3428⟩,⟨⟨(R u80 Z689 80),(R Z5190 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1729,Z6150,Z1729,Z1729⟩,(R Z2612 u116 116),Z3735⟩⟩,⟨⟨⟨Z35,(R (R (R Z4268 u36 36) u90 90) u100 100),Z35,Z35⟩,⟨(R u52 Z974 52),(R Z5378 u90 90),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2030,(R Z7322 u28 28),Z2030,Z2030⟩,Z2878⟩,⟨⟨(R u7 Z305 7),(R Z4945 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1195,Z5613,Z1195,Z1195⟩,Z2241,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u76 Z520 76),Z5050,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5799,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,Z2431,Z3524⟩,⟨⟨(R u71 Z745 71),(R (R Z5235 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1764 u100 100),Z6382,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R Z2663 u116 116),Z3776⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4490 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1064 93),(R Z5395 u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u57 Z2095 57),(R Z7649 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4984,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1232,(R (R Z5663 u36 36) u100 100),Z1232,Z1232⟩,(R u76 Z2284 76),Z3323⟩,⟨⟨(R u76 Z582 76),(R (R Z5081 u84 84) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1585,Z5974,Z1585,Z1585⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3633⟩,⟨⟨(R u80 Z800 80),Z5272,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1894,Z6586,Z1894,Z1894⟩,(R (R Z2740 u54 54) u61 61),Z3835⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4616,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1121,(R Z5413 u90 90),Z1121,Z1121⟩,(R (R Z2159 u46 46) u58 58),Z3018⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z5001 u36 36) u100 100),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1369,(R (R Z5681 u36 36) u100 100),Z1369,Z1369⟩,Z2339,Z3376⟩,⟨⟨(R u93 Z631 93),(R (R (R Z5132 u36 36) u84 84) u100 100),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u80 Z1649 80),Z6078,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u121 Z2538 121),Z3689⟩,⟨⟨(R u65 Z854 65),(R Z5321 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6884,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u126 Z2807 126),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4050 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z875,(R Z5342 u90 90),Z875,Z875⟩,⟨Z1954,Z6890,Z1954,Z1954⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4904 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z5431 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2177,(R u57 Z3029 57)⟩,⟨⟨(R u1 Z398 1),Z5011,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,(R (R Z5689 u36 36) u100 100),Z1376,Z1376⟩,(R Z2347 u125 125),Z3386⟩,⟨⟨Z647,(R (R (R Z5137 u36 36) u84 84) u100 100),Z647,Z647⟩,⟨(R u1 Z1672 1),Z6102,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2548 121),Z3696⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4140 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z942,(R (R (R Z5358 u36 36) u90 90) u100 100),Z942,Z942⟩,⟨Z1976,Z6931,Z1976,Z1976⟩,Z2856⟩,⟨⟨Z288,Z4932,Z288,Z288⟩,⟨(R u71 Z1167 71),(R (R Z5591 u36 36) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2224,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u76 Z470 76),Z5033,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5705 u36 36) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2411,Z3446⟩,⟨⟨(R u7 Z716 7),(R Z5197 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,Z6182,Z1744,Z1744⟩,Z2632,Z3752⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4292 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u52 Z986 52),(R Z5383 u90 90),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2070,(R Z7527 u28 28),Z2070,Z2070⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u7 Z316 7),(R Z4950 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1205,Z5633,Z1205,Z1205⟩,Z2254,Z3256⟩,⟨⟨(R u76 Z529 76),Z5055,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1553,Z5841,Z1553,Z1553⟩,Z2443,Z3550⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z5245,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R Z1790 u36 36),Z6430,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u52 Z2670 52),Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4504 u36 36) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u30 Z1081 30),(R Z5401 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2121 121),(R Z7750 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z340 7),Z4989,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R (R Z5669 u36 36) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2316 u46 46) u61 61),Z3339⟩,⟨⟨(R u76 Z588 76),(R (R Z5086 u84 84) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u93 Z1591 93),Z6014,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u80 Z2487 80),Z3644⟩,⟨⟨Z811,Z5288,Z811,Z811⟩,⟨Z1914,Z6654,Z1914,Z1914⟩,Z2757,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4060 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,(R Z5346 u90 90),Z897,Z897⟩,⟨Z1959,Z6894,Z1959,Z1959⟩,Z2827⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4914 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5451 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2186,(R u121 Z3045 121)⟩,⟨⟨(R u65 Z422 65),Z5017,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,(R (R Z5693 u36 36) u100 100),Z1384,Z1384⟩,(R u126 Z2384 126),Z3413⟩,⟨⟨(R u30 Z660 30),(R Z5170 u84 84),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u65 Z1695 65),Z6122,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u52 Z2576 52),Z3712⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4170 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5362 u36 36) u90 90) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1987 7),(R Z6997 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2864⟩,⟨⟨Z293,(R Z4937 u90 90),Z293,Z293⟩,⟨(R u71 Z1174 71),(R (R Z5595 u36 36) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2233,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R Z491 u90 90),Z5038,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1490 93),Z5754,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2417,Z3501⟩,⟨⟨(R u7 Z723 7),(R Z5202 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1757,Z6262,Z1757,Z1757⟩,Z2656,Z3757⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4310 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R Z5388 u90 90),Z1046,Z1046⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z7589 u28 28),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨(R u71 Z320 71),Z4955,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1217,Z5648,Z1217,Z1217⟩,(R (R Z2268 u12 12) u36 36),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R Z5062 u84 84),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1578,Z5855,Z1578,Z1578⟩,(R Z2451 u103 103),Z3575⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5251 u36 36) u100 100),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6474,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u52 Z2677 52),Z3822⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4556,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u30 Z1090 30),(R Z5405 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 Z2128 121),(R Z7763 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4994 u36 36) u100 100),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u30 Z1305 30),(R (R Z5673 u36 36) u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2323,Z3353⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5115 u36 36) u84 84) u100 100),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1597,Z6046,Z1597,Z1597⟩,(R u80 Z2495 80),Z3651⟩,⟨⟨(R u65 Z840 65),Z5296,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1922,Z6715,Z1922,Z1922⟩,(R Z2767 u125 125),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4082,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5350 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1963,Z6898,Z1963,Z1963⟩,Z2847⟩,⟨⟨Z267,Z4922,Z267,Z267⟩,⟨(R u7 Z1145 7),Z5484,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2194,(R u121 Z3055 121)⟩,⟨⟨(R u65 Z430 65),Z5021,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,(R (R Z5697 u36 36) u100 100),Z1390,Z1390⟩,(R u126 Z2391 126),Z3424⟩,⟨⟨(R u80 Z682 80),(R Z5181 u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u65 Z1703 65),Z6138,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2608 u116 116),Z3729⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4232,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,(R Z5374 u90 90),Z969,Z969⟩,⟨(R u7 Z1995 7),(R Z7205 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2875 u103 103)⟩,⟨⟨Z297,(R Z4942 u90 90),Z297,Z297⟩,⟨Z1183,Z5610,Z1183,Z1183⟩,Z2238,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R Z517 u12 12),Z5044,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5771,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2427,Z3517⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5207 u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R Z1761 u100 100),Z6366,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R Z2660 u116 116),Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4448,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1054 93),(R Z5392 u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2083,(R Z7593 u28 28),Z2083,Z2083⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨(R u71 Z327 71),Z4981,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1228,(R (R Z5658 u36 36) u100 100),Z1228,Z1228⟩,Z2274,Z3318⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R Z5075 u84 84) u90 90),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u93 Z1582 93),Z5870,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2459,Z3611⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5256 u36 36) u100 100),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1879,(R Z6546 u28 28),Z1879,Z1879⟩,Z2719,Z3826⟩⟩,⟨⟨⟨Z141,Z4594,Z141,Z141⟩,⟨Z1108,(R Z5409 u90 90),Z1108,Z1108⟩,Z2145,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z366 71),(R (R Z4998 u36 36) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1363 u28 28),(R (R Z5678 u36 36) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2332,Z3372⟩,⟨⟨Z621,(R (R (R Z5129 u36 36) u84 84) u100 100),Z621,Z621⟩,⟨Z1637,Z6066,Z1637,Z1637⟩,(R u57 Z2512 57),Z3670⟩,⟨⟨(R u65 Z849 65),Z5309,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,(R Z6839 u28 28),Z1928,Z1928⟩,(R u126 Z2800 126),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4124 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R (R (R Z5354 u36 36) u90 90) u100 100),Z935,Z935⟩,⟨Z1969,Z6925,Z1969,Z1969⟩,Z2851⟩,⟨⟨Z272,Z4927,Z272,Z272⟩,⟨(R u71 Z1158 71),(R (R Z5587 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2217,(R u121 Z3059 121)⟩,⟨⟨Z459,Z5029,Z459,Z459⟩,⟨(R u76 Z1426 76),(R (R Z5701 u36 36) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2401,Z3430⟩,⟨⟨(R u80 Z691 80),(R Z5192 u84 84),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z1734 u36 36),Z6154,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2613,Z3737⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4274 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z976,(R Z5379 u90 90),Z976,Z976⟩,⟨Z2044,(R Z7358 u28 28),Z2044,Z2044⟩,(R u52 Z2884 52)⟩,⟨⟨(R u7 Z306 7),(R Z4946 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1198,Z5615,Z1198,Z1198⟩,Z2242,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u76 Z522 76),Z5051,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5825,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2433,Z3525⟩,⟨⟨(R u71 Z746 71),Z5239,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,Z6390,Z1765,Z1765⟩,(R Z2664 u116 116),Z3778⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4492 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1072,(R Z5396 u90 90),Z1072,Z1072⟩,⟨(R u121 Z2112 121),(R Z7696 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z334,Z4985,Z334,Z334⟩,⟨(R Z1233 u84 84),(R (R Z5665 u36 36) u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u76 Z2287 76),Z3324⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z5082 u84 84) u90 90),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1586,Z5978,Z1586,Z1586⟩,Z2481,Z3635⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5273,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1897,Z6610,Z1897,Z1897⟩,(R (R Z2743 u54 54) u61 61),Z3837⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4668,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1123 u94 94),(R Z5414 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R Z2162 u46 46) u58 58),(R u57 Z3019 57)⟩,⟨⟨(R u71 Z370 71),Z5003,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,(R (R Z5684 u36 36) u100 100),Z1372,Z1372⟩,(R Z2342 u125 125),Z3380⟩,⟨⟨Z632,(R (R (R Z5133 u36 36) u84 84) u100 100),Z632,Z632⟩,⟨(R (R Z1654 u94 94) u128 128),Z6082,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u121 Z2541 121),Z3690⟩,⟨⟨(R u65 Z856 65),(R Z5323 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6885,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 Z2809 126),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4054,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z877,(R Z5343 u90 90),Z877,Z877⟩,⟨Z1955,(R Z6891 u28 28),Z1955,Z1955⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4905 u84 84) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R (R Z5446 u36 36) u100 100),Z1129,Z1129⟩,Z2180,(R u57 Z3030 57)⟩,⟨⟨(R u65 Z415 65),Z5012,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1378,(R (R Z5690 u36 36) u100 100),Z1378,Z1378⟩,(R u126 Z2377 126),Z3388⟩,⟨⟨Z652,(R Z5150 u84 84),Z652,Z652⟩,⟨(R u65 Z1689 65),Z6106,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2550 121),Z3707⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4144 u36 36) u84 84) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R (R (R Z5359 u36 36) u90 90) u100 100),Z943,Z943⟩,⟨(R u7 Z1981 7),(R Z6961 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2858⟩,⟨⟨Z289,Z4933,Z289,Z289⟩,⟨(R u71 Z1169 71),(R (R Z5592 u36 36) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2226,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u76 Z477 76),Z5034,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u93 Z1484 93),(R (R Z5706 u36 36) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2412,Z3447⟩,⟨⟨(R u7 Z719 7),(R Z5198 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,(R Z6194 u28 28),Z1746,Z1746⟩,Z2651,Z3753⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4296 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u52 Z989 52),(R Z5384 u90 90),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2071,(R Z7568 u28 28),Z2071,Z2071⟩,Z2908⟩,⟨⟨(R u7 Z317 7),(R Z4951 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1207,Z5634,Z1207,Z1207⟩,(R (R Z2264 u12 12) u36 36),Z3257⟩,⟨⟨Z535,Z5056,Z535,Z535⟩,⟨Z1560,Z5845,Z1560,Z1560⟩,Z2446,Z3551⟩,⟨⟨(R u80 Z787 80),Z5246,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1791,Z6434,Z1791,Z1791⟩,(R u52 Z2671 52),Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4506 u36 36) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z5402 u90 90),Z1082,Z1082⟩,⟨(R u121 Z2123 121),(R Z7751 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z341 7),Z4990,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R (R Z5670 u36 36) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2318 u46 46) u61 61),Z3341⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R Z5087 u84 84) u90 90),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u93 Z1592 93),Z6030,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u80 Z2489 80),Z3645⟩,⟨⟨(R u1 Z814 1),Z5290,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1919 u103 103),Z6662,(R Z1919 u103 103),(R Z1919 u103 103)⟩,Z2758,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4062,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R Z5347 u90 90),Z909,Z909⟩,⟨Z1960,Z6895,Z1960,Z1960⟩,Z2830⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4915 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),Z5479,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2187,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z424 65),Z5018,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,(R (R Z5694 u36 36) u100 100),Z1386,Z1386⟩,(R u126 Z2386 126),Z3415⟩,⟨⟨(R u30 Z669 30),(R Z5176 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1698 65),Z6126,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2585 u54 54) u58 58),Z3713⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4184 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z5367 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1990 7),Z7065,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2866⟩,⟨⟨Z294,(R Z4939 u90 90),Z294,Z294⟩,⟨(R u71 Z1175 71),(R (R Z5596 u36 36) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2235,(R u126 Z3204 126)⟩,⟨⟨Z493,Z5039,Z493,Z493⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5758,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2418,Z3503⟩,⟨⟨(R u7 Z725 7),(R Z5203 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,Z6274,Z1758,Z1758⟩,Z2657,Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4364,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1049 u29 29),(R Z5389 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z7590 u28 28),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R u71 Z321 71),Z4965,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,Z5649,Z1222,Z1222⟩,Z2269,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u76 Z574 76),(R Z5067 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1579 u29 29),Z5860,(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R Z2452 u103 103),Z3579⟩,⟨⟨(R u80 Z794 80),(R (R Z5252 u36 36) u100 100),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R Z1816 u100 100) u103 103),Z6478,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,(R u52 Z2679 52),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4562,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u30 Z1093 30),(R Z5406 u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2131,Z7827,Z2131,Z2131⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z4995 u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5674 u36 36) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2325,Z3355⟩,⟨⟨(R u76 Z596 76),(R Z5117 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1598,Z6050,Z1598,Z1598⟩,(R u80 Z2498 80),Z3661⟩,⟨⟨(R u65 Z843 65),Z5298,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1923 u103 103),(R Z6796 u28 28),(R Z1923 u103 103),(R Z1923 u103 103)⟩,(R Z2769 u125 125),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4086,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z915 u90 90),(R Z5351 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1965,Z6900,Z1965,Z1965⟩,Z2848⟩,⟨⟨Z268,Z4924,Z268,Z268⟩,⟨(R u7 Z1146 7),Z5486,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2196,(R u121 Z3056 121)⟩,⟨⟨(R u65 Z431 65),Z5022,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,(R (R Z5698 u36 36) u100 100),Z1391,Z1391⟩,(R u126 Z2393 126),Z3425⟩,⟨⟨Z683,(R Z5184 u84 84),Z683,Z683⟩,⟨(R u65 Z1704 65),Z6142,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2610 u116 116),Z3732⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4262 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,(R Z5375 u90 90),Z971,Z971⟩,⟨(R u7 Z1996 7),(R Z7217 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2876 u103 103)⟩,⟨⟨(R u7 Z302 7),(R Z4943 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1193,Z5611,Z1193,Z1193⟩,Z2239,Z3211⟩,⟨⟨(R Z518 u12 12),Z5046,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5777,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2428,Z3519⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5215,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R Z1762 u100 100),Z6370,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2661 u116 116),Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4452,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1058 93),(R Z5393 u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u57 Z2086 57),(R Z7594 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z328 71),Z4982,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),(R (R Z5660 u36 36) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u76 Z2278 76),Z3319⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R (R (R Z5076 u36 36) u84 84) u90 90) u100 100),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u93 Z1583 93),Z5958,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R Z2475 u46 46) u64 64),Z3613⟩,⟨⟨(R u80 Z798 80),(R (R Z5257 u36 36) u100 100),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1885,(R Z6550 u28 28),Z1885,Z1885⟩,Z2732,Z3830⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4596,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1114,(R Z5411 u90 90),Z1114,Z1114⟩,Z2151,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z367 71),(R (R Z4999 u36 36) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1364 u28 28),(R (R Z5679 u36 36) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2334,Z3373⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5130 u36 36) u84 84) u100 100),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u80 Z1638 80),Z6070,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u57 Z2518 57),Z3672⟩,⟨⟨(R u65 Z851 65),(R Z5314 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,(R Z6844 u28 28),Z1931,Z1931⟩,(R u126 Z2803 126),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4126 u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R (R (R Z5355 u36 36) u90 90) u100 100),Z938,Z938⟩,⟨Z1971,Z6927,Z1971,Z1971⟩,Z2852⟩,⟨⟨Z285,Z4928,Z285,Z285⟩,⟨(R u71 Z1161 71),(R (R Z5588 u36 36) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2220,(R u121 Z3060 121)⟩,⟨⟨(R Z461 u12 12),Z5030,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1427,(R (R Z5702 u36 36) u100 100),Z1427,Z1427⟩,Z2402,Z3441⟩,⟨⟨(R u80 Z693 80),(R Z5193 u90 90),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1735 u36 36),Z6158,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u52 Z2619 52),Z3738⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4278 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u52 Z977 52),(R Z5380 u90 90),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R Z2052 u36 36),(R Z7491 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u52 Z2885 52)⟩,⟨⟨(R u7 Z310 7),(R Z4947 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1200,Z5616,Z1200,Z1200⟩,Z2243,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u76 Z523 76),Z5052,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5830,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,Z2434,Z3545⟩,⟨⟨(R u71 Z748 71),Z5240,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1787 u36 36),Z6398,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2665,Z3782⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4494 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,(R Z5397 u90 90),Z1076,Z1076⟩,⟨(R u121 Z2115 121),(R Z7734 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z335 7),Z4986,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R (R Z5666 u36 36) u100 100),Z1235,Z1235⟩,(R Z2289 u100 100),Z3326⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z5083 u84 84) u90 90),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1588,(R Z5990 u28 28),Z1588,Z1588⟩,Z2482,Z3637⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5275,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1902,Z6618,Z1902,Z1902⟩,(R (R Z2744 u54 54) u61 61),Z3840⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4694,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1124 u94 94),(R Z5415 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2164,(R u57 Z3020 57)⟩,⟨⟨Z387,Z5007,Z387,Z387⟩,⟨Z1373,(R (R Z5686 u36 36) u100 100),Z1373,Z1373⟩,(R Z2344 u125 125),Z3382⟩,⟨⟨(R u93 Z635 93),(R (R (R Z5134 u36 36) u84 84) u100 100),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1659,Z6086,Z1659,Z1659⟩,(R u121 Z2542 121),Z3691⟩,⟨⟨Z859,(R Z5325 u90 90),Z859,Z859⟩,⟨Z1951,Z6887,Z1951,Z1951⟩,(R u126 Z2812 126),Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26971 ok26971)
